import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2300978 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (lf 499757) (lf 8855378520966094717072) (lf 61030076833839)) (node (node (lf 1302663) (lf 3506559) (lf 1302663) (lf 1302663)) (lf 1515673) (lf 122060556427466) (lf 8389615675)) (node (node (lf 10404224882845128286226) (lf 16912449543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 13624713411) (lf 14967070879) (lf 3514795)) (node (node (lf 10699552938607316860963) (lf 16107044916) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 129207314784459) (lf 66527500755017) (lf 3178801))) (node (node (node (lf 1351813) (lf 3359079) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 12544200348022960848916) (lf 131407411994831)) (node (node (lf 1543675923) (lf 13422362629) (lf 1543675923) (lf 1543675923)) (lf 1548349) (lf 68725987057749) (lf 16980345020)) (node (node (lf 12684861595) (lf 14630469649) (lf 12684861595) (lf 12684861595)) (lf 14295834821) (lf 1585320401323032608) (lf 3293455)) (node (node (lf 127005338443943) (lf 123158724870216) (lf 127005338443943) (lf 127005338443943)) (lf 630853) (lf 136904835915945) (lf 3506491))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (lf 11215841098488869093392) (lf 14899789974) (lf 7584161841)) (node (node (lf 117108525703317) (lf 16912449541) (lf 117108525703317) (lf 117108525703317)) (lf 1564847) (lf 139103053766813) (lf 140754602934462)) (node (node (lf 4228112407) (lf 92369177608216) (lf 4228112407) (lf 4228112407)) (lf 8486430125394151096454) (lf 7181492323) (lf 3162395)) (node (node (lf 89464347826477860678582308) (lf 126458467762266) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6375989319) (lf 7181459499) (lf 3342663))) (node (node (node (lf 1679517) (lf 3506553) (lf 1679517) (lf 1679517)) (lf 1387141674136010772) (lf 136903762026649) (lf 2039929)) (node (node (lf 10330428896601853558792) (lf 13422362631) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 17248526513) (lf 69825498701903) (lf 17249018097)) (node (node (lf 53328528777241) (lf 116559507521576) (lf 53328528777241) (lf 53328528777241)) (lf 128107132035269) (lf 13208364209916567371846) (lf 3309861)) (node (node (lf 32438613270563) (lf 139653412798566) (lf 32438613270563) (lf 32438613270563)) (lf 62127843434569) (lf 8389533773) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (lf 11879686309) (lf 5704933395) (lf 69826438291503)) (node (node (lf 1695903) (lf 1089543) (lf 1695903) (lf 1695903)) (lf 16711622809) (lf 122060489179290) (lf 8255266907)) (node (node (lf 1286173) (lf 10200743953) (lf 1286173) (lf 1286173)) (lf 42336097181763) (lf 17114587295) (lf 3211529)) (node (node (lf 10773096719422698307588) (lf 13422362682) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 129207314768067) (lf 66528037642281) (lf 3391797))) (node (node (node (lf 188423) (lf 3506535) (lf 188423) (lf 188423)) (lf 12819243183) (lf 120960776315076) (lf 140203773452495)) (node (node (lf 5570224147) (lf 14630469637) (lf 5570224147) (lf 5570224147)) (lf 68723570860077) (lf 68725718556749) (lf 69826438225983)) (node (node (lf 14832378013) (lf 15435874321) (lf 14832378013) (lf 14832378013)) (lf 43435608825923) (lf 123710025212065) (lf 3227925)) (node (node (lf 1384489) (lf 136352864600136) (lf 1384489) (lf 1384489)) (lf 14832738507) (lf 16175145129) (lf 3211583))) (node (node (node (lf 237585) (lf 3457393) (lf 237585) (lf 237585)) (lf 132503030849705) (lf 14564368537) (lf 141303419363505)) (node (node (lf 1252017190627065862) (lf 139271) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 17114325151) (lf 139103322218701) (lf 141304359002353)) (node (node (lf 10805829783) (lf 116558433779736) (lf 10805829783) (lf 10805829783)) (lf 44535120437257) (lf 7181459491) (lf 3440925)) (node (node (lf 128104447402149) (lf 138553095848026) (lf 128104447402149) (lf 128104447402149)) (lf 14027448523) (lf 109412288176132714901618730) (lf 3457353))) (node (node (node (lf 385041) (lf 3375485) (lf 385041) (lf 385041)) (lf 1515671) (lf 9150593986187708924056) (lf 206716307046456)) (node (node (lf 6789122479188201341064) (lf 14630469639) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1153025970829394080) (lf 12913153249393756454942) (lf 3162371)) (node (node (lf 123705863954585) (lf 128654135607336) (lf 123705863954585) (lf 123705863954585)) (lf 8560262138234951729288) (lf 13208364209366475784230) (lf 3309863)) (node (node (lf 10994736874783114616866) (lf 139653681234026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 62128917192781) (lf 1639378441197944876) (lf 3277139)))) (node (node (node (node (lf 13020217476) (lf 3440993) (lf 13020217476) (lf 13020217476)) (lf 1433647) (lf 1744981) (lf 132507192090831)) (node (node (lf 139273) (lf 10200743941) (lf 139273) (lf 139273)) (lf 136901614182553) (lf 68725987057755) (lf 8389615709)) (node (node (lf 2214830101) (lf 426001) (lf 2214830101) (lf 2214830101)) (lf 11953832472922519257092) (lf 53332690051105) (lf 3244301)) (node (node (lf 1368103) (lf 15435874362) (lf 1368103) (lf 1368103)) (lf 5436448843) (lf 16175145191) (lf 3522869))) (node (node (node (lf 1237127) (lf 3441003) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 990910679573102740) (lf 8855513644349823500462)) (node (node (lf 46730922074131) (lf 15435874309) (lf 46730922074131) (lf 46730922074131)) (lf 11658617006051033448476) (lf 123709890978005) (lf 1720444884026638398)) (node (node (lf 1302559) (lf 16107044881) (lf 1302559) (lf 1302559)) (lf 12027736546106338197510) (lf 141302345474265) (lf 3227927)) (node (node (lf 26940786663433) (lf 123159530176596) (lf 26940786663433) (lf 26940786663433)) (lf 1695823) (lf 136905372803241) (lf 3178821))) (node (node (node (lf 368669) (lf 3424627) (lf 368669) (lf 368669)) (lf 16174686381) (lf 16711885001) (lf 1085498367650955440)) (node (node (lf 1302679) (lf 10200743943) (lf 1302679) (lf 1302679)) (lf 12819341473) (lf 8265136760400524181660) (lf 17249067249)) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (lf 12101532526851584983048) (lf 15570862244) (lf 3244321)) (node (node (lf 128105521160357) (lf 131956428636256) (lf 128105521160357) (lf 128105521160357)) (lf 13893198023) (lf 130857655943338) (lf 3195211))) (node (node (node (lf 647175) (lf 3473789) (lf 647175) (lf 647175)) (lf 104465954029718) (lf 52232909905995) (lf 140754200363224)) (node (node (lf 7969822190145161560200) (lf 15435874311) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4765294659) (lf 123710025195679) (lf 3227907)) (node (node (lf 15100813465) (lf 139649252048936) (lf 15100813465) (lf 15100813465)) (lf 58829979623499) (lf 130857454854342) (lf 3457321)) (node (node (lf 15704899755) (lf 138555109113976) (lf 15704899755) (lf 15704899755)) (lf 101553901350691461298487312) (lf 62129856929839) (lf 3473749)))) (node (node (node (node (lf 303109) (lf 3195235) (lf 303109) (lf 303109)) (lf 7449485359) (lf 51132995510293) (lf 132507192058031)) (node (node (lf 1187977) (lf 425989) (lf 1187977) (lf 1187977)) (lf 11585104751533025091626) (lf 51133398294557) (lf 17181941980)) (node (node (lf 6241361941) (lf 13422362641) (lf 6241361941) (lf 6241361941)) (lf 13758931139) (lf 12986944728738600452128) (lf 3162383)) (node (node (lf 56628003266595) (lf 16912449594) (lf 56628003266595) (lf 56628003266595)) (lf 5436448837) (lf 136905372803303) (lf 3277113))) (node (node (node (lf 40134926082057) (lf 3244397) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715651750) (lf 14899937478) (lf 1974385)) (node (node (lf 46732801155093) (lf 16107044869) (lf 46732801155093) (lf 46732801155093)) (lf 1564735) (lf 121510733455565) (lf 141304358756543)) (node (node (lf 6375612447) (lf 16912449553) (lf 6375612447) (lf 6375612447)) (lf 15503794375) (lf 9445746397716005191840) (lf 3424537)) (node (node (lf 31338833158153) (lf 136353669906516) (lf 31338833158153) (lf 31338833158153)) (lf 7449747535) (lf 1925227) (lf 3342661))) (node (node (node (lf 1286289) (lf 3408249) (lf 1286289) (lf 1286289)) (lf 11363464596172608667668) (lf 136904298930389) (lf 1007715)) (node (node (lf 31338296188949) (lf 425991) (lf 31338296188949) (lf 31338296188949)) (lf 12685090993) (lf 1826911) (lf 141304224686305)) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 128106595147973) (lf 61029942616163) (lf 3457315)) (node (node (lf 8560118005452542083208) (lf 128658296356966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 16040714439) (lf 7584178253) (lf 3457359))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 66524279119897) (lf 104576584825608357357895706) (lf 1153058409375531192)) (node (node (lf 50029725442067) (lf 16107044871) (lf 50029725442067) (lf 50029725442067)) (lf 5570617411) (lf 140202833862863) (lf 3350935)) (node (node (lf 6644080675) (lf 14630469684) (lf 6644080675) (lf 6644080675)) (lf 12175256455500821782594) (lf 1908841) (lf 3195179)) (node (lf 368683) (lf 132505178579145) (lf 69826572574799) (lf 3391835))))) (node (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (lf 11879686315) (lf 8855446076609906966672) (lf 69826438324303)) (node (node (lf 1433735) (lf 3539327) (lf 1433735) (lf 1433735)) (lf 2039993) (lf 122060556427418) (lf 8523833451)) (node (node (lf 10404368998033204142098) (lf 16912539772) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 13624729795) (lf 140202699612367) (lf 3547567)) (node (node (lf 1351717) (lf 16643981364) (lf 1351717) (lf 1351717)) (lf 120410416439491) (lf 66527500754985) (lf 3211569))) (node (node (node (lf 1613957) (lf 3408231) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 1531274456545656852) (lf 131407411994799)) (node (node (lf 1812111379) (lf 13422862408) (lf 1812111379) (lf 1812111379)) (lf 33539064504365) (lf 53332555767837) (lf 140754468700348)) (node (node (lf 14832345243) (lf 14630920282) (lf 14832345243) (lf 14832345243)) (lf 14295867589) (lf 123710025212121) (lf 3326223)) (node (node (lf 15503532199) (lf 126457259802696) (lf 15503532199) (lf 15503532199)) (lf 761933) (lf 128108608430249) (lf 3522875))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11216124826914795126800) (lf 15101272277) (lf 13577312605488242360368)) (node (node (lf 85772108734596) (lf 16912523388) (lf 85772108734596) (lf 85772108734596)) (lf 1564831) (lf 123709890928845) (lf 1153061708313116862)) (node (node (lf 6375596055) (lf 10200973336) (lf 6375596055) (lf 6375596055)) (lf 1646665) (lf 6913024067) (lf 3195163)) (node (node (lf 89464347826474012186542088) (lf 128657491050586) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7449731143) (lf 7181262891) (lf 3375433))) (node (node (node (lf 1679533) (lf 3539321) (lf 1679533) (lf 1679533)) (lf 11363464596172608667668) (lf 123709622395033) (lf 25233924200)) (node (node (lf 10330428900450345598984) (lf 13422878792) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855787295642878112) (lf 69825498701855) (lf 17249018081)) (node (node (lf 10625473221738958618640) (lf 119858042454056) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 128107668906181) (lf 13208364209916567371814) (lf 3162407)) (node (node (lf 58827831877675) (lf 131957099724906) (lf 58827831877675) (lf 58827831877675)) (lf 62128917192783) (lf 8389533741) (lf 3162451)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (lf 12685025453) (lf 6107586627) (lf 110620845065368920025317422)) (node (node (lf 1695919) (lf 1187845) (lf 1695919) (lf 1695919)) (lf 12416524441) (lf 1810525) (lf 8255266875)) (node (node (lf 2214830107) (lf 10201735192) (lf 2214830107) (lf 2214830107)) (lf 46734143692867) (lf 9371954918371161129118) (lf 3227913)) (node (node (lf 10773132750418740527108) (lf 14227767354) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 981897982156300482) (lf 62129453998121) (lf 3424565))) (node (node (node (lf 319495) (lf 3539303) (lf 319495) (lf 319495)) (lf 16040468655) (lf 120960776315028) (lf 140203773452463)) (node (node (lf 5570256915) (lf 14630821978) (lf 5570256915) (lf 5570256915)) (lf 68723570860061) (lf 68725718556701) (lf 1720444884832075870)) (node (node (lf 12684861589) (lf 15436226662) (lf 12684861589) (lf 12684861589)) (lf 56629748359235) (lf 141302345490641) (lf 3277077)) (node (node (lf 26940786663461) (lf 138551887888456) (lf 26940786663461) (lf 26940786663461)) (lf 14027432133) (lf 16712016073) (lf 3277119))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (lf 16174686383) (lf 15101272265) (lf 132506789224625)) (node (node (lf 10671562903) (lf 1187847) (lf 10671562903) (lf 10671562903)) (lf 17114325167) (lf 139103322218653) (lf 17249067261)) (node (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (lf 12101532530700077023300) (lf 13060772241828601151522) (lf 3522845)) (node (node (lf 128105521160359) (lf 139652607492186) (lf 128105521160359) (lf 128105521160359)) (lf 14027448519) (lf 15973834954) (lf 3490121))) (node (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (lf 1564823) (lf 1794139) (lf 206716307046456)) (node (node (lf 7969822190145161576596) (lf 14630838362) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1153025970560958624) (lf 12913288357382577569822) (lf 3187075)) (node (node (lf 15100813471) (lf 131952670539816) (lf 15100813471) (lf 15100813471)) (lf 8560262142083443769480) (lf 131407277777095) (lf 3375401)) (node (node (lf 129204361732267) (lf 136355548954736) (lf 129204361732267) (lf 129204361732267)) (lf 62128917192777) (lf 1957999) (lf 3375445)))) (node (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (lf 3288719403) (lf 51132995625029) (lf 132507192090799)) (node (node (lf 270353) (lf 10201636888) (lf 270353) (lf 270353)) (lf 34638710399019) (lf 53332555816989) (lf 8389369917)) (node (node (lf 4093911069) (lf 1187892) (lf 4093911069) (lf 4093911069)) (lf 11953868503918561476612) (lf 53332689952801) (lf 3260685)) (node (node (lf 25841275035683) (lf 15704342586) (lf 25841275035683) (lf 25841275035683)) (lf 5167996997) (lf 16712016103) (lf 3178809))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (lf 12819226791) (lf 14967054535) (lf 9372026984762365821102)) (node (node (lf 46732801122323) (lf 15436128358) (lf 46732801122323) (lf 46732801122323)) (lf 16980091053) (lf 123709890977997) (lf 14093884496544365527102)) (node (node (lf 2214846491) (lf 16107315312) (lf 2214846491) (lf 2214846491)) (lf 13490512067) (lf 123709890896033) (lf 3277079)) (node (node (lf 31338833174537) (lf 126458065109076) (lf 31338833174537) (lf 31338833174537)) (lf 5436465227) (lf 132506789159081) (lf 3195205))) (node (node (node (lf 630813) (lf 3506547) (lf 630813) (lf 630813)) (lf 16174686377) (lf 14564270233) (lf 1153054011731607728)) (node (node (lf 1253401) (lf 10201653272) (lf 1253401) (lf 1253401)) (lf 17248542909) (lf 9298167940976811278492) (lf 17249067233)) (node (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (lf 12101532530700077023240) (lf 1605796) (lf 3277089)) (node (node (lf 6789194545579406164104) (lf 136354475212896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14966972619) (lf 15772237994) (lf 3260747))) (node (node (node (lf 385055) (lf 3506557) (lf 385055) (lf 385055)) (lf 1515577) (lf 50033349713947) (lf 140754200363192)) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (lf 5033730115) (lf 15101321423) (lf 3260675)) (node (node (lf 8264866511433774596240) (lf 475188) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 50033081278531) (lf 130857454854310) (lf 3506473)) (node (node (lf 1417261) (lf 139654620758136) (lf 1417261) (lf 1417261)) (lf 123709085573321) (lf 69826572574823) (lf 3490133)))) (node (node (node (node (lf 565253) (lf 3228003) (lf 565253) (lf 565253)) (lf 3154468903) (lf 1531274456545771588) (lf 140203907735759)) (node (node (lf 1319057) (lf 1089588) (lf 1319057) (lf 1319057)) (lf 11585104751533025091610) (lf 68725718605901) (lf 17181941948)) (node (node (lf 85837127663781805736280084) (lf 13422960712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 14295802051) (lf 1585320401457348640) (lf 3211535)) (node (node (lf 10846892702916925472774) (lf 17046683706) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 6241787981) (lf 132506789404873) (lf 3359035))) (node (node (node (lf 79790579942186610048679940) (lf 3309933) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1450033) (lf 14899937430) (lf 7584211049)) (node (node (lf 46732801187861) (lf 16107217008) (lf 46732801187861) (lf 46732801187861)) (lf 69823216705583) (lf 139103053766869) (lf 140203773386943)) (node (node (lf 2080595991) (lf 16912621692) (lf 2080595991) (lf 2080595991)) (lf 13893165251) (lf 9445746397716005126304) (lf 3473689)) (node (node (lf 57728185999397) (lf 138552693194836) (lf 57728185999397) (lf 57728185999397)) (lf 5302214727) (lf 7449960547) (lf 3162439))) (node (node (node (lf 1417361) (lf 3424633) (lf 1417361) (lf 1417361)) (lf 1387141674337476644) (lf 123709622493337) (lf 1007699)) (node (node (lf 31338296188937) (lf 1105972) (lf 31338296188937) (lf 31338296188937)) (lf 12685090977) (lf 53332690034767) (lf 17249050865)) (node (node (lf 1318945) (lf 11274715176) (lf 1318945) (lf 1318945)) (lf 119311039013063) (lf 61029808365639) (lf 3178789)) (node (node (lf 8560118009301034123400) (lf 131956831289446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 16040845519) (lf 7584178221) (lf 3178833))) (node (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (lf 66524279021593) (lf 104576584816600607743361050) (lf 8523849851)) (node (node (lf 50031738724379) (lf 16107233392) (lf 50031738724379) (lf 50031738724379)) (lf 6644359235) (lf 140202833862815) (lf 3416479)) (node (node (lf 2886000675) (lf 15033172020) (lf 2886000675) (lf 2886000675)) (lf 12175328513094859710530) (lf 66528037642343) (lf 3244331)) (node (lf 401453) (lf 132506252353741) (lf 69826572574767) (lf 3440987))))) (node (node (node (node (node (lf 548871) (lf 3162463) (lf 548871) (lf 548871)) (lf 11611234469) (lf 6107603027) (lf 69826438324271)) (node (node (lf 1695879) (lf 57349) (lf 1695879) (lf 1695879)) (lf 12416524441) (lf 999920078253801626) (lf 8523833435)) (node (node (lf 120407194837147) (lf 17046683655) (lf 120407194837147) (lf 120407194837147)) (lf 111063963566275) (lf 140202699612319) (lf 3383707)) (node (node (lf 29139809902627) (lf 16912449588) (lf 29139809902627) (lf 29139809902627)) (lf 129206509461699) (lf 57731273269289) (lf 3309873))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 121510599237829) (lf 140203773485263)) (node (node (lf 5570207763) (lf 14227767301) (lf 5570207763) (lf 5570207763)) (lf 33539064504349) (lf 68725987057741) (lf 2089087)) (node (node (lf 10805813397) (lf 15033171985) (lf 10805813397) (lf 10805813397)) (lf 7822338331541218279556) (lf 123710025212113) (lf 3178773)) (node (node (lf 15503581351) (lf 128656283091016) (lf 15503581351) (lf 15503581351)) (lf 14027432139) (lf 16712081641) (lf 3277117))) (node (node (node (lf 7379382255801213173892) (lf 3408241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11216124826914660876304) (lf 14564368585) (lf 141303419363561)) (node (node (lf 116558702747780) (lf 17046683653) (lf 116558702747780) (lf 116558702747780)) (lf 2089151) (lf 139103322218709) (lf 140203706269886)) (node (node (lf 6375858207) (lf 10201022488) (lf 6375858207) (lf 6375858207)) (lf 44535120453641) (lf 6913024035) (lf 3244315)) (node (node (lf 89464347826477860678582280) (lf 131956025983066) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7449862223) (lf 61030076801099) (lf 3408201))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (lf 1564857) (lf 136904298930329) (lf 206716307046456)) (node (node (lf 10330428900450345582600) (lf 14227767303) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1153025970829459632) (lf 69825364451407) (lf 17248952545)) (node (node (lf 10625756950164884652048) (lf 123156577386536) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 7969930299079227113608) (lf 13208337187768711561254) (lf 3211559)) (node (node (lf 58827831894059) (lf 136355146301546) (lf 58827831894059) (lf 58827831894059)) (lf 53331750395977) (lf 1639378441600843820) (lf 3195219)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 6107586579) (lf 132507192090855)) (node (node (lf 927837191354318982) (lf 1089553) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711622825) (lf 53332555817045) (lf 8255135803)) (node (node (lf 1946378261) (lf 11274616849) (lf 1946378261) (lf 1946378261)) (lf 46734412128323) (lf 1843297) (lf 3178765)) (node (node (lf 11611218085) (lf 14630469690) (lf 11611218085) (lf 11611218085)) (lf 1053955576194228418) (lf 66527500509225) (lf 3473717))) (node (node (node (lf 581639) (lf 3309929) (lf 581639) (lf 581639)) (lf 11745452199) (lf 118761551593620) (lf 9372026984762366017742)) (node (node (lf 1220629) (lf 15033171973) (lf 1220629) (lf 1220629)) (lf 68723570810925) (lf 105180088500219139439820828) (lf 1720444884832075838)) (node (node (lf 14832345237) (lf 15704342545) (lf 14832345237) (lf 14832345237)) (lf 56630151028807) (lf 123710025113761) (lf 3162391)) (node (node (lf 31338833174565) (lf 139651399532616) (lf 31338833174565) (lf 31338833174565)) (lf 14832771277) (lf 16712016041) (lf 3350935))) (node (node (node (lf 630801) (lf 3359091) (lf 630801) (lf 630801)) (lf 11879686313) (lf 16711950553) (lf 1153054011731804368)) (node (node (lf 10671562903) (lf 1105937) (lf 10671562903) (lf 10671562903)) (lf 17114325151) (lf 139103053717709) (lf 17249067257)) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (lf 12101424440460528091144) (lf 1900740) (lf 3178785)) (node (node (lf 101716705222821) (lf 126458870415456) (lf 101716705222821) (lf 101716705222821)) (lf 14966989007) (lf 15973834922) (lf 3539273))) (node (node (node (lf 253959) (lf 3416479) (lf 253959) (lf 253959)) (lf 1368215) (lf 52233044189211) (lf 141303956185305)) (node (node (lf 7969822186296669536392) (lf 15033171975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1153024871049330848) (lf 15101321435) (lf 3195139)) (node (node (lf 10805813401) (lf 136350717116456) (lf 10805813401) (lf 10805813401)) (lf 8560262142083443753096) (lf 128108608413863) (lf 3408169)) (node (node (lf 11678351531) (lf 138554572243056) (lf 11678351531) (lf 11678351531)) (lf 101553310987325458780586000) (lf 62129856929895) (lf 3391829)))) (node (node (node (node (lf 73733) (lf 3490145) (lf 73733) (lf 73733)) (lf 3288719399) (lf 51132995624981) (lf 140203907735783)) (node (node (lf 401425) (lf 11274616837) (lf 401425) (lf 401425)) (lf 34638710399003) (lf 51133398294605) (lf 1711436586065559612)) (node (node (lf 6241394717) (lf 475153) (lf 6241394717) (lf 6241394717)) (lf 117111478853827) (lf 53332555735073) (lf 3293453)) (node (node (lf 56627600613411) (lf 16107044922) (lf 56627600613411) (lf 56627600613411)) (lf 6241755211) (lf 15638257865) (lf 3211577))) (node (node (node (lf 1630343) (lf 3178861) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 14967054487) (lf 9372026984762097385646)) (node (node (lf 29139004497941) (lf 15704342533) (lf 29139004497941) (lf 29139004497941)) (lf 16980091037) (lf 139103322218715) (lf 141304358887647)) (node (node (lf 2214846487) (lf 16643981329) (lf 2214846487) (lf 2214846487)) (lf 127007083520195) (lf 9445746397716005191888) (lf 3326231)) (node (node (lf 31339370061861) (lf 128657088397396) (lf 31339370061861) (lf 31339370061861)) (lf 5436465223) (lf 136904835670185) (lf 3227973))) (node (node (node (lf 630829) (lf 3252619) (lf 630829) (lf 630829)) (lf 8855234388183685070992) (lf 16711884953) (lf 9445818464106941382832)) (node (node (lf 31338296188951) (lf 11274616839) (lf 31338296188951) (lf 31338296188951)) (lf 17248542897) (lf 9298154428528259072156) (lf 141304224751857)) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (lf 12101532530700077006856) (lf 15570862244) (lf 3359011)) (node (node (lf 8560118009301034123428) (lf 138553498501216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 16040714443) (lf 130857655943338) (lf 3342667))) (node (node (node (lf 647199) (lf 3539325) (lf 647199) (lf 647199)) (lf 31339638497305) (lf 104576584825608357357961290) (lf 140754200232120)) (node (node (lf 32437673631771) (lf 15704342535) (lf 32437673631771) (lf 32437673631771)) (lf 5570601027) (lf 17114603743) (lf 3293443)) (node (node (lf 2617548835) (lf 13422362676) (lf 2617548835) (lf 2617548835)) (lf 58829979639883) (lf 127558852591782) (lf 3522857)) (node (node (lf 3020251173) (lf 139654889193596) (lf 3020251173) (lf 3020251173)) (lf 132506252353743) (lf 62129856897103) (lf 3539285)))) (node (node (node (node (lf 1122437) (lf 3260771) (lf 1122437) (lf 1122437)) (lf 4228243499) (lf 1531274456545771540) (lf 140203907735727)) (node (node (lf 1450129) (lf 475141) (lf 1450129) (lf 1450129)) (lf 11585104750433446215706) (lf 68725718605853) (lf 140754468700348)) (node (node (lf 10805813403) (lf 14227767313) (lf 10805813403) (lf 10805813403)) (lf 117111747322053) (lf 12986944728738600452128) (lf 3244303)) (node (node (lf 10847144907794593103878) (lf 116561655005256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 663629) (lf 132506789404841) (lf 3391803))) (node (node (node (lf 79791760533807327459983364) (lf 3342701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695688745) (lf 14497136790) (lf 7584211025)) (node (node (lf 83417800140907063963435012) (lf 16643981317) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 69823216705567) (lf 121510733455517) (lf 140754603065566)) (node (node (lf 4228112411) (lf 17046683665) (lf 4228112411) (lf 4228112411)) (lf 15503777987) (lf 9445746397715736690848) (lf 3490073)) (node (node (lf 31339370061833) (lf 139652204838996) (lf 31339370061833) (lf 31339370061833)) (lf 6375989323) (lf 7449960491) (lf 3211591))) (node (node (node (lf 1679505) (lf 3449251) (lf 1679505) (lf 1679505)) (lf 1387141674337476628) (lf 136903762026697) (lf 811091)) (node (node (lf 10330320810210796666888) (lf 475143) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 17248526521) (lf 69825498701915) (lf 17249050849)) (node (node (lf 53328528793629) (lf 11274764328) (lf 53328528793629) (lf 53328528793629)) (lf 128107668906183) (lf 61029808365607) (lf 3195173)) (node (node (lf 8560118009301034107016) (lf 136354877866086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1712209) (lf 8389484621) (lf 3211601))) (node (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (lf 1405189058262794264) (lf 104576584825607806998102042) (lf 8389615723)) (node (node (lf 50031738740763) (lf 16643981319) (lf 50031738740763) (lf 50031738740763)) (lf 6644392003) (lf 14967070927) (lf 3449251)) (node (node (lf 6644097059) (lf 15435874356) (lf 6644097059) (lf 6644097059)) (lf 120410282221763) (lf 62129454243913) (lf 3260715)) (node (lf 4094009381) (lf 132506252353737) (lf 69826438324327) (lf 3178845))))) (node (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (lf 12684992683) (lf 5704933443) (lf 69826438291535)) (node (node (lf 1433759) (lf 1105925) (lf 1433759) (lf 1433759)) (lf 16711622825) (lf 120960977551514) (lf 8523833403)) (node (node (lf 10604478619) (lf 17046757502) (lf 10604478619) (lf 10604478619)) (lf 1613893) (lf 17114587343) (lf 3178761)) (node (node (lf 29140078370853) (lf 17046683700) (lf 29140078370853) (lf 29140078370853)) (lf 129207314800843) (lf 66528037642313) (lf 3375413))) (node (node (node (lf 73735) (lf 3457383) (lf 73735) (lf 73735)) (lf 11879702695) (lf 121510330671253) (lf 140203773485231)) (node (node (lf 1812127763) (lf 14228168788) (lf 1812127763) (lf 1812127763)) (lf 68723570860085) (lf 68725987057693) (lf 69827243532351)) (node (node (lf 12684894365) (lf 15033573472) (lf 12684894365) (lf 12684894365)) (lf 1630279) (lf 141302345490653) (lf 3195157)) (node (node (lf 1035923583082487942) (lf 131954818023496) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13758980293) (lf 16175145161) (lf 3162431))) (node (node (node (lf 7379454313395251101828) (lf 3441009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702697) (lf 16711885013) (lf 132507192074449)) (node (node (lf 1237015) (lf 17046741118) (lf 1237015) (lf 1237015)) (lf 17114325167) (lf 123709890928797) (lf 141304359002361)) (node (node (lf 10805829787) (lf 109961363914776) (lf 10805829787) (lf 10805829787)) (lf 57729796874309) (lf 7181459523) (lf 3277083)) (node (node (lf 89464347826477860678565896) (lf 136354072559706) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 100949364644900102929465414) (lf 61030076801067) (lf 3424585))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (lf 1515687) (lf 136903761928345) (lf 25233924152)) (node (node (lf 88520954929301) (lf 14228185172) (lf 88520954929301) (lf 88520954929301)) (lf 1153025970829459616) (lf 69825364451359) (lf 9482770506747171700960)) (node (node (lf 10805829785) (lf 126455112319016) (lf 10805829785) (lf 10805829785)) (lf 8560226109437932765320) (lf 13208364209916567142438) (lf 3227943)) (node (node (lf 58827831861283) (lf 138554169589866) (lf 58827831861283) (lf 58827831861283)) (lf 62127843418185) (lf 1639371844128178220) (lf 3227987)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (lf 846773498580123812) (lf 12470404363979179180050) (lf 140203907735787)) (node (node (lf 1187857) (lf 1187973) (lf 1187857) (lf 1187857)) (lf 16711622809) (lf 53332555817037) (lf 2072701)) (node (node (lf 6241361947) (lf 11275477032) (lf 6241361947) (lf 6241361947)) (lf 46734412161093) (lf 53332690051153) (lf 3195149)) (node (node (lf 94569275629700) (lf 15033172026) (lf 94569275629700) (lf 94569275629700)) (lf 1679437) (lf 13282196226605860044872) (lf 3506485))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 120960574849172) (lf 9372026984762366017710)) (node (node (lf 29138736029715) (lf 15033475168) (lf 29138736029715) (lf 29138736029715)) (lf 68723570810909) (lf 105181121517887267174711324) (lf 1720444884831944766)) (node (node (lf 14832607389) (lf 15704662122) (lf 14832607389) (lf 14832607389)) (lf 12027628456416746422278) (lf 123709890961617) (lf 3211543)) (node (node (lf 22542605918217) (lf 119860995244116) (lf 22542605918217) (lf 22542605918217)) (lf 14832738501) (lf 15638012073) (lf 3547567))) (node (node (node (lf 368645) (lf 3391859) (lf 368645) (lf 368645)) (lf 132503030833321) (lf 15101272217) (lf 1153054011731804336)) (node (node (lf 1253527) (lf 1187975) (lf 1253527) (lf 1253527)) (lf 12819341489) (lf 139103053717661) (lf 141304358904033)) (node (node (lf 12819095707) (lf 126454038577176) (lf 12819095707) (lf 12819095707)) (lf 99135754491495030974873608) (lf 1900708) (lf 3211553)) (node (node (lf 128104984289445) (lf 128657893703776) (lf 128104984289445) (lf 128104984289445)) (lf 16040730831) (lf 130857655943338) (lf 3162443))) (node (node (node (lf 385031) (lf 3441021) (lf 385031) (lf 385031)) (lf 12819161239) (lf 51133398278171) (lf 136904835801273)) (node (node (lf 7969822190145161576584) (lf 15033491552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1597507) (lf 140202833862875) (lf 3219847)) (node (node (lf 15100813469) (lf 138549740404776) (lf 15100813469) (lf 15100813469)) (lf 1663051) (lf 131407143297191) (lf 3424553)) (node (node (lf 15704883371) (lf 139654083887216) (lf 15704883371) (lf 15704883371)) (lf 101553901283135817486237712) (lf 69826572574827) (lf 3424597)))) (node (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (lf 4228259887) (lf 46734814781461) (lf 132507192058063)) (node (node (lf 663569) (lf 11275378728) (lf 663569) (lf 663569)) (lf 34638576050203) (lf 68725718605909) (lf 141304224522429)) (node (node (lf 4093878293) (lf 1187898) (lf 4093878293) (lf 4093878293)) (lf 13490495683) (lf 1585320401457348688) (lf 3326221)) (node (node (lf 56628003282983) (lf 16643981370) (lf 56628003282983) (lf 56628003282983)) (lf 630859) (lf 15638257833) (lf 3227961))) (node (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 14966907031) (lf 9372022478413690945710)) (node (node (lf 46731190542357) (lf 15704563818) (lf 46731190542357) (lf 46731190542357)) (lf 138551150084252) (lf 123709890977949) (lf 141304358887615)) (node (node (lf 4228128799) (lf 16644186232) (lf 4228128799) (lf 4228128799)) (lf 13893181639) (lf 8302034753247350751392) (lf 3408153)) (node (node (lf 26940786647049) (lf 131955623329876) (lf 26940786647049) (lf 26940786647049)) (lf 6376005711) (lf 9150666052579047833768) (lf 3293509))) (node (node (node (lf 9887797121271134814212) (lf 3375481) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 33538661720085) (lf 123709622493385) (lf 1153054011328954544)) (node (node (lf 18143619751945) (lf 11275395112) (lf 18143619751945) (lf 18143619751945)) (lf 17248542881) (lf 9298167940976408625308) (lf 17249050873)) (node (node (lf 14966841503) (lf 138548666662936) (lf 14966841503) (lf 14966841503)) (lf 119310502125765) (lf 1892455) (lf 3424547)) (node (node (lf 8560081976655523119240) (lf 139653010145376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14966972615) (lf 8389533803) (lf 3359055))) (node (node (node (lf 647215) (lf 3359103) (lf 647215) (lf 647215)) (lf 66524279119913) (lf 104576584825608357357961242) (lf 136904768684216)) (node (node (lf 50029859676187) (lf 15704580202) (lf 50029859676187) (lf 50029859676187)) (lf 6644342851) (lf 15101321375) (lf 3326211)) (node (node (lf 2885984291) (lf 14227767348) (lf 2885984291) (lf 2885984291)) (lf 58829979607107) (lf 130857387475110) (lf 3162411)) (node (lf 4094009387) (lf 123709085556937) (lf 62129856897071) (lf 3359067)))) (node (node (node (node (lf 1220741) (lf 3309923) (lf 1220741) (lf 1220741)) (lf 7449468971) (lf 1531270608053633044) (lf 140203773485287)) (node (node (lf 1712273) (lf 1089594) (lf 1712273) (lf 1712273)) (lf 11585104751532957843482) (lf 53332555767885) (lf 140754468700348)) (node (node (lf 10537361557) (lf 14228267092) (lf 10537361557) (lf 10537361557)) (lf 13758963909) (lf 1585320401457250336) (lf 3260687)) (node (node (lf 11745435815) (lf 119860189937736) (lf 11745435815) (lf 11745435815)) (lf 6241755205) (lf 136904835915977) (lf 3440955))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695672361) (lf 122060287819926) (lf 7584210993)) (node (node (lf 83418980732527781374738436) (lf 16644087928) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1432179320012783646) (lf 139103053766861) (lf 140754603065534)) (node (node (lf 6375596059) (lf 17046839422) (lf 6375596059) (lf 6375596059)) (lf 15503843527) (lf 9445746396616225063072) (lf 3522841)) (node (node (lf 89462576903014139050622984) (lf 123159932829786) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7449731147) (lf 7181459531) (lf 3227975))) (node (node (node (lf 1417373) (lf 3473785) (lf 1417373) (lf 1417373)) (lf 1387139475112755220) (lf 119311307448473) (lf 203417839222866)) (node (node (lf 10330428900450345598996) (lf 1105978) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12685025441) (lf 53332690034719) (lf 141303956250849)) (node (node (lf 53328528793625) (lf 109962437656616) (lf 53328528793625) (lf 53328528793625)) (lf 119311039013061) (lf 61029808136231) (lf 3227941)) (node (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (lf 53331750412361) (lf 8389484589) (lf 3293521))) (node (node (node (lf 1695889) (lf 3473791) (lf 1695889) (lf 1695889)) (lf 1515689) (lf 122610379350219) (lf 8389615707)) (node (node (lf 50031738707987) (lf 16644104312) (lf 50031738707987) (lf 50031738707987)) (lf 13356277955) (lf 17114587355) (lf 3482023)) (node (node (lf 6644129827) (lf 15704342580) (lf 6644129827) (lf 6644129827)) (lf 129206375243971) (lf 62129454243881) (lf 3309867)) (node (lf 368677) (lf 8265082710607389065360) (lf 61030076833871) (lf 3195229))))))
set_option maxRecDepth 524288 in
private def p2300978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a625a4c6990d36132c5504b47949a0e2a5a2c58b0afe26a419c89dc96370cfc58d4b43875e0c925a0c33d0ae2110430c861701a2023259fc09b013e249c226853c967b18544954b3b8af2154601080230aa12ce634c869b056628b259bc275166b00e40724b33888e26f2598c4dd138d2cbe24484810982041a0a4c14902a60ba2516c4c114592cb618d8b2b86760c12594c2c50d812c9e231853c8edb1db43c44b25889210f2591c8590cc52c8643e8b1f95c2198a3e4c84b0f912c7642f86629637185c2b84b19864210c2588ca9510b12be6106806495e30a2433a4ad9952a108a565ca8b10d12a9622a86768edb21b43b64a9f946a1aaa3d5c079057e1c7c41f87aa94ff06442b34a7589761a8206ac0d5117a226413c8aa50032005c54f4a71876e2bc2532c4c50d45201643288048fe7091c17147238036005c56546f980f21be4391476b854e0a6a380c3eb0a3d1bfe2c988b081ab031c06a86ff14fe2be237fc65b0036006400b86ff088e229420f87f30e021e3c53246ff94fe29d43c686ff14e10356063876b01aa2b6457cc2730ce62c4444c4ad995b211342238451115a2294450801b002e1b5c37088c11172128457c4ad98036005c37186d70dc222b446088b915b2229425084230fda1bec407851b09b210ea56cc27300360054525843d09b219dc193857915b222841f583510a3e2bdc3e34ad98b6a225413a88988ed71dac56c844d088e22b44528b190fe61c043c78a749633006c00b84230916128434c88c0962b1e2c14d86fd0f3d2b663b58a6c94e319c42bc843d064e006c00a87c906a22c1c450488785fe0d023b5c0c70036005c00a876b089a111c22888ad114a228436b86e111822c5445c476b95b20ae4063801b0032005c00a86e30dae22b4460876b114a128421187ed0fde1bec37e87370eda21bc072869502b60a84141867705c615e42d6823b038e22523b5c6e111721b3446286d711821b8c456888b110e006c00a8a4b087a136419383d70ed622841f5834d0f8e1bf440885170916124421488a905fe14041a0808d034a29c23b5ca4b087a0f5c26c83390ed622c258bc6070d552b66063801b002e005437186d70d9a1b8445688c1118a22e456c844708a222944508b1589420fac21187ed0df61f14407834d0a2e0c9c26c844095b3006c00b8015162a22841f58ad9114a128421187ed0df61f14407834d0a2e0c9c26c843e95b30fac00d8015149610f426c8327069a2b643e14b158b562c4e141867695ab0c8421447758af2195a381c7030ee91dae2f986ab10ee1c143b5828314e219dc0c88ad48edf21743b74b1184ea2c42508ca110f152c462d68894961f28443f74b0d88ba2c2e2d586769613068c2b94b078b5619c2582c6290d792c0e19c857096031aac57fca8b10192bf600c8017002a03941318afb95de1cda119c23301192be621183eb0fde148457bc6fd102128d651a887695eb1384579c51f15e30ee43554ad5803200542bc85b515a92bbe436878895db16043344aeb89da10ea574c3fd0b66195a573c8610e7b205c39e4ae5941217cc54745698bfa15a2571ca0915c31bf442d474190ca1d0256fc6af078a1ab256ec07902061c6c3a1c8670e852b6e2fc86aa95b31c1443b86ae95af094c1754ad583862252569c2a10d352b4636c86988ee31bfc3b84acf89fa0e1c2444acd89da120a565c4a108452b262d08ac7851a19ca562c78715871c1443b86aa958313643554abf899a1a6255ec6690d2a2aee42c8ab990da21aa55bc44d0dc619c255ac4470ced2ace2238674956313743574aaf888613d421d4a8195021dc2556c50108811e4638187909557094c0ed4aa9954a1fb2553c789154b1bec551c8590ccd2a861598064953f1e2412f4a9d8e021fca54dc6d70ce929fe36686d714fd2a6612f8a978fe6205c3c74a9590da1fb2549c3210aa92a462f9866b151f1ab4546c857151721e443b4a4f8ac2293c42b4a8989fe1102543c4910d292a16196856095071f24540c84b10bd29fe462867b118129f63568a7b90ee1c1442b86668027221c00980108ecf21543b34a798dae29de141867294eb29bc44c4a7385321e6e382879a94e3222c443828304e20b0c160808c94df006400b825e94db0a0c33a4a6b8672295a534c5a714cf0c841b64a6584be2262531c5930ce11f2e38087ca94c3131434c4a5f8dc219ca52ec3390ae9296e03c83310e3a1efe42a87be94b3150432f4a57888a10f252ac5950ae9096612c8669147f28fc3c4477d907e1df2529c2a704b529463c38a4f90f22082526c3a90d31292e223843a948f0f645234a498c560f640464a47846e0232522c6cb0d31290e2f689cc9483186c36486bc947f21b442c4a3d929a02e44bd4a3b9096209a51cc0ad04bd28de059841c946b1c143f54a338aa615342d6818e946315e42a64a2f8af219c2516c4bf00c928ae229843c94531c6c513c057144b1bbc3874a238bda158a510c6e90019287e1c485d2943b003402b86e910ca1c3250dc8650dd128661c385030901285e19c8438942b003403c86ed10ce1c6a509c71b00f1284637e886e941f213443c8856941b0c042e54a0b819e10f2504c57b0cc9281e0d18574940b096c501c1830aa5280618d855293ff0c842a949fd864215324fdc57b0cc527e64be857b130127de4d9857b136d) (ReplayFast.packedGroup 6 0x1374355887710f220345d5891b17f716544fe4bc780fe2ed403e855717c218d25dac5eb0a62248c291809f0136016402e8bb50c1e183449f892b178e24dc5fe892717f613425ffc5a713f92ff636c853c978f027c04e8bc697f7137434286ab10fa217442d866317f315e42c08bf78a9a0c8448d4bb5813e02745fb859117692fde49785eb0a62148c04f809d00fa01fc49586370a821b2432b85790b4a16a449b890f122609dc5f4c66910be212c413856116b70c9c21c45319246148c5f4850d0a622cfc49b85310916110c48f844b1236113c4858b3d080a2fd4499858716b52fd659e809f013a195c2bc8b5b96b6244a5f9c8590cd12fc62cb854c8e3b1c7403c46558af21952527ca4f0cc52fbe2c8854c967b09e448946558caa160459e4be99246016402e84d109a611245f44bdd8b0e2f745d54be997d2111c49b4bed8b2619ca3bac09f013a1dd25f4cbe917c224fa5f5c5a70cad2fa6485892709ba1a14222891b17d2217442d8b5f12252fa604f809d0916204443e8bab0d5624cc2f58be78db6194a5f2c0790e3e20fc3a9816297c7027404d86db1266161c5d58811102a217440b885b110219ac357827305720b8a5f0c52317b52f7e408852097bb2bdc3354bdb8d962ca25ecc81710292f5e1c585ca97ab21645044bcb8b26153a5cdc6cd013a026c1628b8b85060baa50dca1b121d298e34082a70d29286e5a8892a8e0b1854307892b0a8224ba37dc00d14361d32374c5eb0ca5149e15082e28a471ba449f8a63127619ec26c848b179624dc29189330df6198c2bc8527127619ec04f809d10d21c1443b8b8a95c72b2c34a482195961aaa37dc6e914c624ec49f867b0916216437d886b0a4f1a545e689128a471ba4531893b179624dc49f867b09b2122c467888f1042148c2938b9b04e609a44898917002210f4153833d0d2a24ac571886e973719ec04e809b173621a438288770d5e2f4e15c82ea9737027404d869505420bb2410c6e914c624ec5e58937127e19ec5cd84d90916249c5dc891b104224ac5e8c5f30af62f3e59086aa97971ba449f8a6309b2122c141893b0cf6244c5e588770e0a21a434a8bcd854e245a5e5c93b0cf6027404d805b00b21abc15c8bc1856e0b8a5decab9101d2e3604d8099019e2db614480ee94c72e6c03f807b0976131428546e980b2017427a84ff09a61ba45b64821888a027c04c88cf111e0ce41b2831500211ba65cd848b09b213d449386e91266016402e84ff09a6298c49b8bb91236111404f809904e62e342bc866510ae1c144108bbd06420d925dec579126601fc02e832706660ce41c5892b178224bc5d1c5ed0a8215825c6cb9b013e02642228a6694c71b1c386c44714d91bf62238a628ddf033c59246ed860e10b2375c09f013a194a374c05d09fe016427a84d30d92027c04e865309fe248c02c805d09ea134c3648b8d125e1a2449384d90916232c445809f013a026c04785eb0d76185417582e9125609cc15085410cae244c2bc8283126e09fc48785a7123619a442b885910b61c1437d86fd104221343c488110ac6158432f825b04ba065c0ca832b065a10340c3800d05021ba4376890b0dd61bbc05a870d0e36015c03c83e502be14625cdc05d00b22e6c27a84ff09a12e6e5cd84d9127e2e8c4998bc30af2027c04e86db0ca617ac5de88770e0a2f2a5decbbd0d552f2e42b86630b4a24da5e4c09f013a19425e3c6d5178b169432b4bc3813e02745dac6db0cad2e8e02e80591746134423f8927127e1364245807f00fa18e45e1891b176a24dc5e0892f0c662e2443b870510ae27ec331892b0af22c0a5dac93f09b211445da892b178a2f044974bc58be61a0c2a086ab10fa1bf441285ab013e02641b58677064e0a1c2b0857f121d2f0e5d5880d0e0a21dc5e1892f17131a0c5c44bc3977a1aac2f585ca978301f402d8bbf83da174a5dec687122d2eee19c892a9773161c5d58bb795ee198a5dac09f01322ece19c859f08a20daa5d8c4510ced2ebe0c18bad8172097a5d5c3eb0a2d2e8e49f891f09b2122c291852709da248c5d189370cea19c4531892b12261a1420285a5126617cc144890b01722a7c20e4ba990fa2e9e42e8824974713b4491891f080a148c489848b173e2e8c4858ba581722aa6554841c9747026c04c8ba1819e0a040774b5b81722d6c3344b9f81360264139827912162e7606780ee9737017402c84d709da13525ccc05b111e063a5b6c6cb16d92e5e16286be96b3027404d827316b12bde57b885a972b09ec5c9c58d0cd12e4620d8b8f860e154a5c6c09f013a183c3294b8b96e61aaa5c4c5ef0d552e1e15086a0941f197c5078668970b0e342444b838d921a6a5c0c5fd0ac12dfe2fe856296fb06bc0704b7b8db21a8a5bcc48b0d412dde203840914392dd625d869896e717ac3284b7190ce1bb2514ca2900f12dbe2e4839706f12db604e809b16b12dae05a825c96d31c3402b4b67813e027432b4b659576199a5b1c6150ca12d8605c841c96bf09e43334a218dd628825aec66301722d6e4308a9d08392d6616282ea96af02e412e437780f2182c390880b1081078e0f181e708ee11d407d80ff06ee0dc450e4a2b819e28aa3e7c8650f9d2d5636d8abf8d362afc5504b5387f6195a5a8c27f169f068c0ed4aa1856a2a825a6c3ab0a992d265a48b4b8992)) (q (ReplayFast.packedGroup 6 0x1002061c01f0185031600f80c484ab027412a4043805e010a022c02f008905ce04d8172948f00d4523432580460c920d3c033034d063e010818e986b007c61a48cf874e233a632c04101dd296619f8576909f21b44278a5898c70e1c2e54c618c9e0f3c32b4833909620ca610cc21136d317e570866698bb01040784c5b831a077262cc85718af2a2c5c4478b90ba1e2a62ac18d0a9d20be436882e8e370474173470f8cf6312430180790e36219c38785df0bba015a629c317060931462e583a70a99313e05780de8e331c6403c4c4d89ea1b02625c35306aa0bc41894c49894e311e1578694988b138c3574c43816a0abc12e4c418232097238ac05710161c5261fc491135d30f62a6830706952126424884b102530ee12985b30c9d2dc65b8800c8f6f202c3db4c39818e0c9c21f4a258482015c51287828f6b21543da47b390ce1eca61bc4670cf130d608f80c49867056c1714c3186ae1532617c5eb0d8930b61fc8656985717f43554bcf89ba2f3a614c2a10306096a613c4ff0d8916c62d88672984b19742b14c2384a6193a610c5d71369307e2d686768b6b16d45d84385870a0c1260ec06518370c7c2a64c19845a173260bc24100f21c643c047bb90ca1eea3bac86f1022129c3ba8694982b0f2c1ec8650981b28fc12d4c09899e133403244cb8992132c0324bf5909e197a119c03304652f8e00f802308592f4e2d2855497932bec12e4bc58452194a5ddc44708552d9e16685090d812cfe47f808c8e33219438c48cf86020e32447c01f004610ba435c09f013a2f123f7c85d0fdd20561c485ca8dd3175c49d405d911e01ec291836500ba1ba449b8c13165e0c0402d8a328e73217439c47c78d9a19d202ec6e9126e148c02e850d0dc62cfa02ec6e9126e148c02c805d09ae111c21c8447050619dc5c68593102a016444788cf00fe221c061842c8f1321743e346e98a46027404c805900ba1ba443586630af21e2426b8bf912562d44487858d12362d8e2228a168f1315e4291809f013a026c04c87890a7a112c48d8b3d8b02163450d486b90d624ea548c6450b951e263c486e51265209e04f809d0b22195a3bac1130a351ba629186e9088210ec5f183650a46233c03f877508a62a441a0477586ca12d425d866108d20ccc60946e98f1224cc067890b0eea0c9c5f186db12560d9425d891f09161ba459e8b670cce15e442f884b104e158432e8bf48eeb033c1b284bb096a1e2449986610a4610e423487750b3609b42ba477586ca1dd425d84b5019e1984291843908d21e24499807d00fe2d8c31b85a717912d8e1b2852318191dd63c489330a462d8c364877517a61b0435e892b0bd61c145dd4b6396c61e244998523013e026c367853d0d821af422585eb0c2a1c1448d892b0b022eee331885f1096209c2b0832704d611025b1c7891266148c02c805d09ae2d8c331885f1096209c5dd85eb0c2a1c144958561064e10e421285530a9a16a45cc4bbb8a461e2449986d10d792d8e3c48933013e02742bc8bf916c624aa3f6c2c50d891e261b287890fda111448d85870976302449d486b90b221b4435848b1775303e34186ac8f130d9429187891817304c548c303182212223c4c52306ca247c6058c0f125627ec42c886d105e1e242bd863900fa01ec03f8441019e242c606892f0c6215042f6826b122e2cbc36289130d160dbc49f827901721724548829304b9303603d888f119e3032607c523181e033c5f184409827223c4678010982301ec02c8106981f0d9460584b50fda1984291846914ab0ce4220826d14a9303659783890021302e3f6805900ba24ec26b844b1236161c604c48b0cc6301e42c886d10d62eee5dd89128fdb122c3f68c071256244c49d8b9f14122164436886b1775301e291843917c7223c4678c0697c300e4487487785160b8a3f6c52308762f8449f848b0a460d9425d891f10ee198c42f884b104e216443687ed111e233c067843912160c9c5f1892b180f0cf40084be38be6158432e841d0172244a43bc58710ee246a5e9c6c90c2a1af25e7c685179d2ed654686aa9717027404d82b917151ba604f809d0dd12ea65d486aa90b72b843354531957619921b2c53106ca016402e84d30a46122c5da89371276244c5dd886f10ba216c5cf86669777298c48b4bb5813e026c371853c902f164c2b948158b56205a1b2c81506ca1b6c4994365902a1b741b24a67951a199243bc09f013215e42bd8bbb06d50d9643b891b14ce24fc5da85311246016402e848b124e134440b85790b2a0d944954a678d96205243bc8150d96301c40a86971246122c43b86dd124d21de49f8685126e13745f14815980e24dc5da85311246148c04f809b00b20174245853d124e13443758933102a205c48d86bd127e209626e8bb8902f027c04c8a66902b15e4412892b0b2a246c04f809b0a7a249c04e86bd127e1a1426e8bab1022205442e881710b6220433586af04e62f4a412c09f013614f449386bd127e0d962f9809f01321a1426e86ab10fa21ec43b885d10da21e441287f9101a2eac48d832106ca0c9c2b0865d0a8211d4497836f0b95301e2988c058dae29b2601c87f17fb190c5e3c84b10912ed65da89330bd614c44918523013e026c02c805d178e24ac5f0893f17fa134436e853c9803198c588841a97fb1a1424584c5124e) (q (ReplayFast.packedGroup 6 0x181430187710f922a2c5ec86af057a284c03c87b30ed2340c1ee8653047634160e381c502ea0672681c517091e312a680c5790822327c2c88ccd168e279445a89c312d2269467c89510cc62f3c5dc803910be17e424787c906a60d5462582f106621eec3d84b47968e1a641b28c09084a00842a94cff968e302434c4cfd881a102c07e8a1499f700ac537819503561bc412d82a50e2133e64f183eb13492d1e34d820d040e154c2e685d306360f545a34cf78fca11d423b8cd50a860e441d980fb06f61f3c5b44cd98b26169466c83eb13b532be0568caf04b9333e66786aa99eb26dc3278cf38a9e33c6128818e99df2f6428b4ced92fe33ae2f58ce299d326d45c489b699c7172c34c869b149a338a673c5f316022eaa672c6990d3615341d78ce3825e1342670c0b9091a107266fc78b04b633760c1854e99b716942a74cd98b2616ac4d14cd78b4a19c266ac5410bfa1fa443d86aa99a7228c48d8abe99a3164c53b4ccf993e17cc666c93311762afa665c5930ae13326489889b157d331e2c48cc58bde2f3a661c18716d133062ca854c997f0c6c1824cbd87d632ee11e864299730af465bc2bb145132d613b8666996722fc49b8abe99631aac5c485fd138a0a0c4e085990ce532be15086a2995b1aac5c485fd130216644be4cab81fe2872654c46115e1329e4858893157d0286249848f16d20a8c130825b014209d405f4ca58476056c1754ca387d60d4a650c0970126147a64fc8b312562afa64ec4cd19372a8434d47ad9246003c3d64c99862200343dc4c978d0e1a344e54c9582c6324e37b87528fa7058c1bd87d30ea532462458698991f2344484894d1916252a646c74d02c5322e202848d0a2e146c53887130ea6058c085811108ee10743f787fa9913146c57a849f1451321e34386851319321621682ff0879320e4e98491138d32062838509001d0f361e683d706d531fe45e89d311fa24d44f589550a36145c0b0815f18fb0fa41f18a2898f709ec01c81c698f3275c24889ca98ef0f4c2e54c758b3615c2639c6810cfa264a638c035006210f2637c5d712a52dfe2a08b7e98db273c24889c2965b054408345cf863610a447d83a900c6173c59681ed010e142a5fac95913ae25c44d683eb00720d4a5ebc3db0a16021c0aa86350ad610f2521c50b0682055421e49078d0219ec4cd49039486273a47fc099008d21762e583d310b923ee47984d3085123de011831b11cd23ce216812d085123be33f8681131923ae3d684911099239e018803304e1238e01a80330aed237e2158429015a0c6c12e881c90bb217446dc5cd10ca154a46bc5890cc9234e2e688cd90ca153a45bc42b113f11fc2e5487988ba21b62cf867690cf0e241824865840a063a42eca0d06462f5a42ac6dd1691004645d801090a7229c42a48519186214a426c8af10a1212e45f884c907f231c4254837916e20fa40fc8a3106d207644d881e9037224c40e48199166206a405c89710311ffe44f880a8f5b22ac3ff408d911a1eb2017c01d005d00964448024808f00740234043803a010a022c01d008900f6048803c8077024401d403f812200fa01ec027007900ee013803a807f009c01f400f801e0232008c8fb00212156473801090a7240c008485191de0042426c8ff0021212e4838010907f23dc008483791c6004240fc8db002120764698010903723cc008481991ae0042405c8df00211ffe47580108f5b2334008408381060042040c081002100d601a8010806700cc008402f805e0042012c025002102160428010806300c400840578f5a015a006c7ad00191cd63d6873480f3202c03c46f590161bd23efc80b0fbd1f6641f87d88e2720fc38946f7907e1bda379c83f0de51f4e41f87d28faf21543eb474b90aa1d2a378c8550de11e5e42a87968ebf21543af473190aa1cc2394c8550e511c2e42a870a8a97219c2a5475790ce1d5a3fcc867106d1fde43387fe8fa3219c3e8477990ce1de23aec8670eb91c9e43387268eab21943aa47a790ca1e9a3bbc8650eed1d8e43287628e5b219439647e590ba1f92390c85d0e411fa64368bf48fcf21b43fc479d90da1e723f1c8790fc51d2643c87488e3f21e438f47af90f21fda08dc7af02351e8e3d787a28e7f1ebc39f43c790960f1a0c0c84b0301197e429865e8fcb214432f47e3909a197a2a5c8190a951f6640e854a8faf206c2a54759903e152a207c7e9081d1d5e3f2840e8eab1f8c207474b8fce103a1e3c7d9078d1d263eb83c683031d640c047218eae060238fc7550301046e3a5811a8e2f1d2408d40798e4201e2389c71f00f1015e38b80568e231c4402b46f78e26015a006c6f700191bd637a800c8de71bcc00646f18de200320f1c68b03c52d060078b4098d7199c4e94c698db62ce22b4c5410ad12b1e2d68ac6968b16245a24a49806a2922121c0950485091604a824482c7024c0b141658126059205fc017017d090604a8240831700640c5418980320622064c0290191066e015819a833b00ac0ce432f805a0cba198c02d06610c4600d83108627006c18943ed812e0fb201ec015007900ee00a803a87e3025c1f843ef812e0fba01fc015007d02f600b80bc98cf19ec3564bb18b562ec25c6c4551719221e01a88869687008c5a14341806a0d02023c02f008d0ffe04f83fe8807027c2014401813e) (ReplayFast.packedGroup 6 0x3fc07e837106ea1bc4388871d05460aec14c4cc5971225ac2cc8a76993b1034378418186de0602521c2f106611ec622386708be324a44788a288303122c23c40a1992e1c3405084d90be2275c47689d5115a2494457892712ca26fc4e9897b19fe09dc27284e7139e06045b18a43139906064e98277124e249445688ed13421634332885910be215c5778cb3178e1f240c08a8b139a1ec466489d08f63274c4d0858d124a22b447684110bde1ab415d87190df21ec43e083311986253401c8c9d06a20f9c1894cc388922fa6067843a8be3028426c870d192e17c426e84e309c222ac4b1892312f227244e3827719fe270c6618b63088a27042c185fd0a822fa2661c8ab124633fc4e18277124223a44548411133e1634333885910be21845778bc70f9228ec39e8cc3138233144e28cc98b223442662c3eb0bde3272661caef124223a445485fd0a822dfc2b087e9032e0654193832b0e3a1bc405480a50872097c22481af01c2252a2f8c0a109b21c3464b88c713e62314482893d127e25c44fa89cb130e33fc13b84db09be27a42f88b6313c2290e2c1866510b2060442f45f192e209dc49e8905118a26b42c6866710b2217c5778bc70f9206044f08cb30be227bc2c88a428be325c44d6858d127a2414462841107d632742f887190df21ec43e08331069617641894cb38a8e32be20587e8994f058c2904c9d8b1a09dc321823f047a176438c87b116d2312c1528c57836e096a0c0ca3b0a821fa4206840b0aa2158c300871d0de2079c0c281808aa3065c0ca8a1481431c3464b80a1118e27cc4eb893f12e227d44e5898719fe09dc4f4855113c2160c2a0866510b21fa4206840b18ae32744d64c57930e24fc49e88c718ae2d544f74c5784ee160c332885f14762f1c42c8aef0a822ee41f585ed091e190c2b1823f19f530f6569825c968f09441ee86528aa3231c49f8cff13d225c413b89cb13ae154468989ad172621845ec885f0f922f1c4eb897113d2154449e8905118a26b42c68a4313de2ee41f5848b0926123c28f8b47064e15d42b882350bd618cc32183b107b608fc11e843916d2112438c815f12b12d1e4eb89ad07d60d2c5fa8307089210a2521c93f1a21154613b893d118a10442bc85910b2a19944f789ad10b2217c4308bb907d62bbc3e48bd90916124c2478c570892256401c8d0f1a0502863868c9701422754457892712ca274c4bd8cff04ee273c2a889cd0b0617f42b6cbb50cc915462a8856d10fa2b8433285cf8b1a27f44d0456d924e1aac5c485eb13a22c0c68845518af216443328c5913a102863868c970aa22614480893912de27c413b856d13be160c332885910be215c4308aef0ee21f24545873d17b21abc3558b17057a0aec2f585f30bfa1c6450989ed13ce2ffc4ef8583118224e44e48411135602844ab8449019e10f421d85cf07ae290a050c7b104ee00e468183dd07ca194c050823b0a3630f463d456d9392104464b856d168e21f457086650b1a16244d589ed16c629ac58d8d0c968f1aac2f585710dd70cf4428456d918224e448085790b22165433289ed1356217c42b886117720fac3e48a8b17b2124c28f8bcf0d5e17ec2fc82bd0e321d343d881630072340a2a8ccc9192e15b45a3855110fa2b843758cb2993b0c842228c9d08512fe62478c9e8dd7198c2c18bf90af6225c5aa896a8aa3155c3558ccf0bd61bac326864f04a215446624b478ada2d1c43e8ae10af232ba64fc3e50a2d2d1e2bc8557192e1abc3558b17199e0af415d85eb0bfa1bac2d38cb319a6198c42c885f10c22bbc3b887c90e7a2f645a3889719fe25a25a3c27714de1bac2bc8b4717c62d525a3cca1082211245a38ca7138623d401c871d0e32284c3da8d0307ba0f9432980a10476146c0e38c3d82c2330a2b6c56d187a21f44408ae117b2340464f8d1396c629ac58183db1a1b05542854c9f8aa2327c49b89a91a2227ac1f58517091634342a64d118aa22c6c2a68d070646195c550825118121a8a64fc8ff0cc6199c5af827304ee257c4a085870892033c4b5843b01de2c6c64f4d0193ba32d44b34c3d8ada325c3558cb30bd634045818571064e0cfc683864d199a334c2c383eb0cc6217c3e48c3c9a0f2d341ff4d01916624ac5aa8cce998b30245a68cc4993f052c2854b9f84ee19922b6cd010ada327c2c88595173e3332657c66319652e7e5f185791966198c42c8aef195e10a462b8323173e331655086a2995f122c1b28bb919fe269262bccaf085515b62bc856d138e2704331859110ae315c4e2456d9a022f8c2bc8c971a0e16442ca8cc50ada21f44408ae117b2198c49b89a913d60fac28b848b085234363518323154115b635782b9019e0a0421e856d04e1341e2bc89dd12562f3c2f78b5513b5340622484450af2104464b8d011a0e164466289c7138a31643314cc59a1a25b4662896a9a1b1044686887d11021e245708bd90cc6328445e8955135227ac01c83eb0a2e340c249848f1a1f1ee42ed80569a1b104435786ab19662e2415e82bb0c0609dc33188b9126223e44d3895314261c6442c885f10c200e43d98aef0f921cf45ec8d0307ca028428d81611a17289c684c2a3030e096a050c7270926145451380e3030e0282683c57913ba27044b3892911e222c44a785b7134609dc3318bcf0072217c42b88610bd6)))) (q (q (ReplayFast.packedGroup 6 0x24e44808119021a0444691829d0a3a07a453887791425349e35782bb057a0a946934d298bd625bc0c18d2913ce21942e64d298bd624e44808b890bfa180c4f689df0e3216443c08573048606440e04d278d56349c690cb170bf23482693c8c1127224042358a130e32289c3a6855319db26ec183832113560f9467683550072058a692c03906a9348e5c485fd1a4327b44ef8d1f8b22153a68ec81510a1346e2c1858d13be2d8c4d54d1982c61472689c0a107a6344a68bc6ab14ee16942c98d1593da17cc4ef4d138e1a26ea676c8c11272146c28f839b19c7015c40184ae995b2dd44de43d396ea0f4a61ec21f15b90f4e453891f1671078e1e988ce8143325c05081e3130e261461e8983195a198c2bc854f0d3608340c74cad92ee25ec4bc848d080a137442c88570fce2a2c23a86ab0bd61fa467185c512fd30f64bb897b12f2123426e8c3d11022f64289c51314ed30f64bd897909ba29dc6568ced0d55144e2d585a512ea2eac4c041e38142078c4ea8965187a274c13b8aa7192226fc4d8896504ee10142894d0f89ce13946598cf48a27199c42c8a950a2533d62a48b7119ea284a65bc4050cce216442b8a950fce2a2c20d847708ea1abc35580fd07260efc65b4cf5857618143564c3d8142078c4d889bf080a25944ea8a9915e2253405c8c3d0f1e2a74648841c9873164c2a64a9984e609d433a84551299156e2c985a504c727342f989d083c7028464b81e312e227d44de89cb080a123413189f304ee199c42c8a9515de144e20d8ad3068f0c1c5014263937a12342028971127a24144628af112b209d405c8a9916c2098c0c187eb0fe21fd426c87e3178e1f2439f879104ba0a841a38451135a00e459b815b0a26156c2a7482b85fe11022adc5790cde164c2d2835305da27844f7855b0476190a1a3c95912e219c42bc85ab0b4a26b44f7803917ea30e40704263891a101454c8b61030a061c3f58a950f5e1f8c407847708ea145c07d80ff05fa0e4450e41e38142325c0f1826304ee0d1c26e84e309c226bc45488e912422724333885910ae218454a8aef15162f646878a130e3a1c643a6882b106a33245b0841b083a02ec5138399194d3326251849f144d20d613b8d08905726bc49088e9115209dc20384090de2061412f825b017602e420a82a302c6289c29083e507d2267c4e285a719c90d1e0f18277068e199c42c885710c22a2c5ec86ab105627242f58ce313862e242fe89c519922702415c6af05760af465086ab0fce2a54202848d1a0e322c3f484750836107428d800500e217141c980bb0fa50d1e0f182771376199c42b8a8b068e1aaa34fc48f144d06062e581810d3d0d1e2f58ce3136a33a45c485fd1366164467a4263992e098c4dd89c913e2137441586af1a0e0d1a415c48d080a21f43f78b61068f2bc44ab4263992e20d41a384dd09c613844d788a911d224844e38d0f14261c7438c87b30e621efc578894b04ea02e441582631a062d840c387eb0fe21fd43f187c90f2209741528b6914da11444cf8039061e0f941aa834d0b0a0bec1984263817209d428884a3093e2da4151818704c61e1c3c787e3153a1cf420f8b371a230bdc188482b89c2138c26e84d90cba101c20488e911522dc40c282750172097c415878f08a21cf44cf803901920382687c2bb0d5a17ac3028d0e9057248447488a90ce210ec21c85790b56164c0638327133e270401c85510aca038439f882a96ef06140c38b7699631f2439d4347992e1aac2f58347138e32c4687cce31385343612f8a9708450d1e64b86ab0bd61abc15d82bd068e26e447e8935080a12346838c8b1022203c3f287e708ea171467189e4991f10f421d833d0676142c04381a6868f325c35585eb0d5e0aec15e8347080a12346838a6d08aa323c6718811101e25443f287e70b8a11d2683c48d080a09d405c8b610fd61fd43d7879108ee0a5412e4d0384ea2a6605c8a9916c10d1e35585eb14ee0d1c67189b4868f16e42fe834719d120d643d87e710fa20d44dc89c7080a123426e87e508ea0dbc2df89e519c61a6c2e98207199f08c40f6483590fe2f1c43e8ccf09ba138c27089af11d2248445589231a0e15e42c985a50b56340c4e089c5133e17cc1f5864303f608f434d8719154220d41c785e89a0f248447488a90f161ce43f786710ce6115422882731296267c05c825f04ba2cdc0c28187054a14445b084231a020c3c5b44d03924223a4454887d174e21ec2bc85930b5627044cf854117022dfc3f4832b08121542667c88117b2333c67285a50b561a644e2899f09162eaa680c4070812288267dc49f193d333e4408bd910fa1fbc6678405091a2d84536845508a2145c4a383eb19ca16944a94ccf99ca1a642d285ab199d33ae5d589528df71bec0b14cd390fa1e2c569cad304b5333e24589b7175626721a3c5991365078e4b7896112c6101424684dd03c625b41a386ab0bd6338c4b48cd51712259c4b58cc98b222c0c58d8d070c990d1e43e88810fde2b845ec841d0836198c3338b5f0a2e146c056834704e625040ad895f08a6331606780ea83c7258c26e8961091a10140f18969198a1fac5458ceb0d5533166648675051e3312664c455198b107405c894095e3115457841e391aa22544868cd512ce331443e887b0fca1e743f38cb30a92078c23b847501f6) (q (ReplayFast.packedGroup 6 0x1c64105874d056e04240b14d69917e0ae426c86a9019e10ec138844108a6239c0c8832713520cf44ee85850acd334e2508a6310e62f644348a8b10de2b843c587ef05760af4153825b1a263424537825d030a02cc33388fd126a2ce60be873b89c2334a0bec7191672284a050c0a102fa1cea6b3cc7d0a2d35964c08d638be625f268bc97f0bde2602644c45317d11cee39d898497fb1c645098cc917fa357c5544bfd816e02c459ccb69061a2dc239dc91311362ce20bec0a102fa1cec4ea4ad3873e107a39dc927115e2ce21e9c9d10bde273a0bec0a107a62b4c4b789f502fa255c64489f1017209d434388c11272240439d825d0f0e1e3c3cd8a8b153a2ff40c281871a2e138c2708d6114260aec14c821f0d5935866648b611abf101c2048b7097fb02e413a846b191227c439d825d0f1e1cf43c38a8b0f361e343b88687127224045fe829b05321abc356813f043e13642708a130e86357459b80df1356031c228843a9abb04fc0b08511020610246814d3f814e03225fec2b9050609d453b86750af211444d58039166e32940e3473b81721a1c150873b050629dc2bc85ab0b4a164c4d589ed13be0fac2f986ad10fa21fc39c8bc7166e34fc321473b85720a0c53b82e505ce15e42d585a50b2608ec0ad89ab13da277c59b83eb0be62ff439d4d3f82b608ec1764c89817209d434388c1127224042358b5f10b2215c4308aef15162f646898d0904ba097c15081850de634fc15c82bd057617ac3548d3d1912180c2fc815b13ce27b41748251049606fe0f685cc82fb25bc0be8277037d356e26c8cad88aa2fa20bec46b12de05f40dfcaf113e105f6333885915de034c46089391202356412d88c11272199c42c8aef1a121a1c48080d31ab2355415d82bd10ae2a2c4308bd91a2634d42708a1319921c645b487071a7a0a0415c885f0ee22a541508cad0fd20b940be823b037e106c187803c9ab3199c42c8aef1a12344c4308bd910ae2a2c34381850de634fc15e82bb0d5234d2656c65d0cce21645778d091a2621845ec88571516034c34388c1127224046aa82b9057a0aec1498d3509c20a040678d3d04e2064438f4ad387a602846568ad29a8702ec0598b690e2228843858195007a070a656c68719592b4e5698cad927e231c59c4ad395a632b25c5c0cf1ab12b4e5698b8b04ee350a6abcd57088213f46904d5988a60ce421e4d57867e34826a4c50f06952b4e5c58cad1a92350c333885915de2b4a69acd3502c632226aac66710b22bbc12f80b9016634246898a6f10c22f6442b8a8b10be1dc43ce86ad0d5e138c2708d551a7a1c6450987070e9a1e045b487431992058c0818521053e0f941f4817b007a090c0df4d558432087c11181bf053e0704081858d0e8a1c2c01e4d53812202540e34d5183c20a726a7c1f90539353610c82230381352e10f8a289a9311ac00c8185030e350c333885910ae218454a8aef15162f646898d471a9234fc37986a9057a0aec6448d3502c602e469e8a71162e180c28b849f16ee1c543acc7e9083e0bdc3ac4d3d8cce216454a8d3c9a9322244658b388de7199c42b8a8b0d5e138427186ad10b22bbc689879d152a061400c86f30f3a2a540c381850032127c6648b770e2a284c3f486050c12087c3ac82f70532095c20f4d47911a023c59c46f39a6e1bcc203841b1a8b0bdc3f446f38de61bc43a3871d020635026a1c8bf126e2ce26a0c21f053d34fe333885915de344c42b8a8b152a1aac35684e309c20aec69ec7190e3a284c5b48cc9061a1bc469bc40901662aa2186c407061a106a69ac74d0e9e1c646648cd394e2145a5c5cb8b195a09d46694b8d971a242a669c69b0d320acc02e8d3514592e2e5c5869b0d320acc02e8a2d14ee164c2d288bb0be622ca5c5cd3719a61ab45c58d3b8d361a6469d82b3004228b2583c451160d34de0c18d370d5a2e2c69dc69b0d320acc5168d398046154a69bc69900ba21f43c5869b0d320a84159825d145a02e469acaf1112534ce20385470fc9344e15280bb04b933d63af8188995b225c4878b3887a702841e98687195a27d21e9c0a11a260f4c67a89f49a43003c0194cf593e225bc4dd8d2109b21d5e68d896f13e2138427184d904ee199c42c8aef106a217c3b8875719e934be12e810d05351d5e4b789f104ee26ec6978aef04be17ac4dd846b1986255c05787571a3b34744f34757927224044dd86051a66284c00585490eae1fa2699ccc312ae24e448085fd0bde18144ef871900f22d8c3c087691356090c0ce8039038933d64b789f1137609dc333885915de20d44308bd910ae2a2c42f8a3b0ee21e7423588c11272240435682bb14261c6403c8cc30f021da44ab8cf504b609740c280af016a34b45b88a270a8e1fa417c83a30bb20e742b082430a420674698c0d7038933d64dd8cc312ae24e448086ad0576284c4b789f115de20d44178277118211ac1528293144e34bc12f80af19ea279c42882ef071232fc5b88757067a1fa42a289de99eb349c2a38cf49a5f060c695ca0110a1349e1cb85c89a4326ec4b789f11a4215e42c689fd135534864b782770cce215c54586af05760af4355885915de20d44308bd910be1f243b8879d08d624e44808d291a4e096c12e81851a56348c6968d21142534b63a1877903d20a7405181029a571abc15d82bd0d56) (ReplayFast.packedGroup 6 0x2bf43a38733144e07e414e81031a7e313a2aec55d1b0f239465488d08abb11ac6c8878d0ee21e1c4378a63094a122c624887d0f3e0aec15e8d8d1b52361c3558dbb0ab232a4448455994c612941538c4905760af4513870f030e07e40fd829d020602ac00380090fc6152c2ac855d038136ee57889489b530aec15e82a709b213845098da915e222426dcccad129136464378a6309160a9c537825d1b4e02b45dd88e4869b36444378ae1069a199c49a434d9b2221bc3c5887317b221a4545879b15c22e9c3c4834c9b6f180c0f4434d854e0974333834d094e310c08889550a3636d61408d68869b199c153825b030a09746848a6f08d636d424584a5069936d647e82bb057a0a9c39d8db39426289c2ee8d2c9b6317f4121858f8b1e06740e24d9194c6312424584a51b5636443c5878915c20d326d7c42b13710d366d58a6f1a120a9c12e80ad144e0aec15e8667137223f4509842b085e0c1c19089a907be36b405780391b4a0ca41a64dad937211244aa4dab854e24d448e8d998122025c333885910be2bbc3e4825d015a10bc1838321123216341aa4d919b22366400b801501aa29bc3c7873d01c136666c8887d0f3e298c25282a718920aec15e846b1b3200a4001802711fa199c42c886115de1cf46848d9301c61c5414e85110efe1aac2de81e89b3311ac6d3879110c621f43cf8a63094a122c62482bb057a199c45f8dab0d5617ac38789e51b3207cc40a85cd010607b26ccc87d0d560aec15e8d989b570aec15e82a709b213845098da9944e07e414e80f30905369e43e879f14c6129462482bb057a0a9c12d8d091b2606145138715053a284c3bf84e103d21c3c3554d9194c612946248d9112aa23444488d9d85760af46ce4da584b634246d1c18514393676333885915de34245138a1309c2361a6c8ca6309160ae46ce8d9111ca0a046d0c4491b3f23dc2144d9d914a11240098d9b863610a26ccca270e2a284c41d8d978bf2179a6cac19d0381364e684825d0dee028c3a381029b230af415d8c4910fa298c2528d910d56361c2f5870f144e34243c888630cce26e445f89e508922054638440f800e002c2074d8790fa20443a78d871425364615d82bd09b213846618a131372289c6c7caa71069363643e88110e8e1d04389874d09c2361e53881630a3d2a660508a9913ae25c46b9cd8704ee09d46b989f29b0f1284531886f15c21e2c153866704ba27cc05c8d7395e22562652c30f13592a660508907194a35cc4b28d7b1b0e2a641538d8d0d5e362443e4d8d854e04fc14d879f1b131e2c12e80b91aed361e6bd896508d6362454c8925115a0a9c66f8d870d59337e15385fb0c12087c4e889cd0532166466f879e9b1335ec4b28925115a23b42358a991b11362e43788690f161f943cd829b053205fc2e381e900a2061c08180b304c136261538d8515be361e43e887b0f162ae43ce8d131a12298c14d84a91afa1d045b44d85854e1c4c38c87471b0a298c25484ab16d229ce68481f914e61e1a6c2c86f10d21e2c3cd8d7d053535ee4b282a713a609dc635885910ae1e7454582990d5a16f40ef85eb0b9a273a6b9c2a70942298c434879b15160a6c14c86ad0d5e087c3ad84a114c621a454586af09c2138c35682a70f360a6410f829b10e62f64437878b0fde11ac3918a371ae6243446a871314261d1c08180bb04c210740bb8d5e9ae71fbc51b86af09c2138c26c86ad043e1e2c2358d7304ea32b448488d11af5360e05d82609af71c4c50987471af535ce3f78a370d5e138c26c86ad043e1e2c12d8d131a1209740c280b9195a35ca3adc4e109c61284531886f0f161fbc23582a71ad6243446a871914261d6c3a18a370206014405d8d8184c235fe0bb81889ad711ac6b54d7d9a26097405981029ad71284531886f0f161fbc15387231ad609dc47e893514261d0c51b8d7b820602ec6bcc261083a35d60c28d5e946f102451b4d6b8942298c43787ef0e4621cc5ec886915162b843c582a70cce096c6898d0904ba23f449a818501662ce2652c0a1120e0af46b58ca512ca2a646ba4d7795e225326bac965054e2bc44a680b904ba1e4443a8a63095212ac153825d0f1e1cf41418925115a2ec453b89a10b4a2cdc4e881650bc6324a652c2bb057a11ac15384a114c621bc43488730fde1ce43c5879b15162f646528d7506930a0c46a8895121a198439d871914261c743c987430e6209f405c8b6104c2108c2048d5f019205dc14e8103176205844af8521069203726bac25d01722bc44a04ca59aea09d413984a114c621cc5ec8871178e0ae45788a770af216ac2d28593128e254c4a783eb0be6190c65285209aeb1284531887317b221a4545886f0f161fbc15d82bd054e29bc12d8d131a1209740c280b301722bc46b9c90911a22ce26b5c2bb057a0ae43478d6b12ca243446a896d0942298c437886910e62b845458bd90cce198c5af827312820ee46b8c4d9019e110421d84531016257c19e858112cd35ae15d82bd08d635ac47688ad124a274c13b86671adf09dc153885910ae2ae4577879d14c620d412d8d1304ba0e8c0c280b3082a2da438886f10fc61d043bb8547020635b60f4829c9ad70aec15e82b90d1e1284531886f10d221cc5d38a8b17b2334c139827704ea23f449a89551ad20ee628d86ab0a2e056c1dc82e705d6))) (q (ReplayFast.packedGroup 6 0x1d7c6f58d8184f207e46f780bf1b0137be00380a3031209826f6c2731bd237ae559896c9bd309e46f3cd87128136ee44a890d054e34bc6dd86af10fa21ec3c58ab90f3a096c531829903ea05dc2528de599ea1c426f1c07303d136ee69788d5121a0a9c27184e11b7621bc434878b0f362a2c12e829b05321ab40518c3c9b77138427184d91a5e235444a890d054e298c24584a50a1e352c333896d088e2eec3d88429087202b42bc8307064e0d6412e895f0f1a1f241a54d4b90b2215c577879d1516096c14c86ad03fe352a2e3c9071b76171c139827704ea375c357887b1572298c245870d1bbf377c4aa4de184c2028c05f4ddf926e22fc6618dad1bbb140427e82c1167d375e38686fd9b0e25522e3cdbb08d60a9c6978dab179221bc434878b0f362a2c537825b1a12097414d82990d5a1abc0c280a3043e138c08187450e8e1ca43be80bf03d217f42e387e50e9600146ec86fd12512f2669782a714c612945398afd0d5e21f443d88810e721e2c3ce8bd914de096c12e829b053206140518ca1144e1c4438a8ddc95fb298c28884d909160a9c57e8dd70122330c5dd8a4b121202b40638bc901c5375e531851109c613641538a73094a34bc6eb86f7000200a401387471986040c468829b01c61ce43cf4d2f854e34ba6eecd930fba1ca43bf8dde9b5711ac1538dab10de21a439c878b0f362a2c537825b1a12097414d82990d5a1abc0c280a3043e138c08187450e8e1ca4398877d017e03240f485c70fca1d2c0028dd9012602440714dab88d60a9c531848b094a29cc6d58ddd0d5e21f443d88810e721e2c3ce8bd914de096c12e829b0532289c5b486f7030a028c6c987dd0eee1cac6efc07300ea04ec09980bf03d2175c28f80e300720fba6eeca63054e13642888ddd15fb2bf466188909bbb373c6eb8dc78cce23f26ddcdd51b8e36ea697cc4910de21a43c5879b1a5d36ee472891d114a11ac1538dbb1bb63764357887d10f61ce43c58ab90f3a298c14d8283094a364c339813b0266038c2d580391339376e6248a111885376627084e3054e375c43788690f161e6c545825d05360a6435680af1879375e27084e3054e298c2528a73144e1c54509883b1bae1ab443e887b0f161e746c9829a9baf18142fd85e69bab2474452846b137209dc3338dcf854e216442b8ab915de1e745458a6318920a6c35784a509c6364a01eca990142241c01e89611b9e1c344b64dd390e62f6428d4c9f894a327a6e8c17703ea06226e7c46b1b2e09cc13c89611282361c46a8897121a0aec15e82b90d1e3734434887315162f646e583b89b9b25844a0889714c6372e2458dad889236da6cbc8d5112a243415d82bd054e36b4333885910ae218455c8aef0f3a2a2c39e8a631892096c25281ff189e289c38a86ab142620ec6cb4dad91aa225448682a70cce216442b886115722bbc5458bd914c6312412d84a503fe371201eca990142241c6d6870d007937260568260807b00f46e3c2751b753716513858f1425370e2d28a769b8317f44ee4dbf8ae61734113825103d936b60508907153200f413b89b904ea25546c3893511fa09cc15d82bd05720a9c3478db10f161e246d6886910e62a2c5ec83b90916129425383de9b5b241c13b8275137236c43c4878b05760af41538a631892122c25283df84ea09dc6d683de9b7b061c13043df84ee26e449a88fd117a36bc56a80ad085226a413083070376061c0dc8a2706aa0f7c5094db7819e2c94138842905fe00ca6d8c9551b0e24d447e88bd05760af4437887d0d5617ac38789e5102a212a6c3c4d9198500f601e834c905b238406ac283161900f601e870d123900f615c846b01aa1ce43b7803d105a00a4013802b01c60a0c0ad82eb0ce608ec2bc81c4905b0a9c3c5825d1886096c0c28d0914de1dbc33082bb057a361c43488730f362a2c5ec8db30d5620b46c98b69053a1ddc6db8718905b1aac15d82bd054e129439d851b0a2e01e450980d718fa0f943b48785105a36c46964db385760af415384e11b65361e153878b04ba02bc62180ad1a12096c53782bb057a298c2528d9316d21c546d28719107613846c3829d0f46220c3558d978e1e365a6c3c78b14de310c2528b690e3213843bb848b030a15740f487e50e1e170c17c86ab10fe0f1c1ef8bbb133a2bce1418bb0807b1e2c153825d0cc211ac579887317b2361c01e84a70222146c26c870d1b7100f6579887317b221a4545879b0f16342453782bb057a00f42c7c4e10e7629c42528c950a3d00f6153878b04b6061412e8d0914de1dbc38980790e3a284c39587530ed21e14416870b144e34b405f8163094a029429087e518fa0f942a08243007a163a579c2a70f16096c0c2825d1a1229bc15d82bd14c631242528d9316d2289c37b87770e9e1cac0b180bf0002029438c87e509c2157414e87a10f462f644418af28abb17040f440d588d61e7c437887d14c6122c6c8878d0f0e1e3c3b8873d0aba0354014802711ca03841adc0ad1775035600a8a63094a0a9c624846b189e0d6a00ac017002a0354070435b8d560aec15e846b0e1e1564386835a9b530e041ff4d8d8e2a19e641d85e686b726d4141835a8ab30aec15e871314261d1c2ac435b8bd60ec458b85f9136626dc2cc85710c9a172c33c83a506b60ffa627c2bb057a138428887131426) (q (ReplayFast.packedGroup 6 0x2b843c489d70cce27cc6b98a770b5616944d68bab13dd35ce26c8af1088e1ec421c85790b5616941938df499bf35cc4eb47d381fa171617e851b0a2e058c1d9874d0fa61524510413b807a0284483868f027609cc2e28965121a23544b184911596298c15c82bd057621bc43488730fde2a2c5ec8cdf12c237ac4b2896309ba2354486827304f20ee266fc4dd04e610145b083b88b8b04ec01e80a104ee09d42e28cdf1aed375e55c8a6299bf241c5658cdf138d171609d827504ee17146bbcd7713a5171609d827504ee09cc01e80a10b8a1c3409d827304ee09d4050803d0b8a375c15d82bd0572241c3478c8311fa24d4531886910e62a2c5ec83b89b13033c1388c8f11cd171615d82bd0572241c3478ab3187e298c437886910e61ebc5458bd919be137435585c5123a23941dc45c589ba1fbc15e84050fca11d423b83bf0b8a0bf407d87d38836146c28b83990fa5337e578894a987f128461f4ab385760af44dc89c7190623f449a840509ba298c437886910e61f943d78a8b17b211d423b86ab077e171417e80fb0df21c4c3ea875306f6058c1c8851c827700f405082a7120e337c4b2890d112a23544b1849109ba2b2c53182bd057621bc434878b15c21ebc545825b04ba1aac333896d050604ec55989608277101405987e508ea05e409d4cdf807a028415389071c0226fc6c48cdf0f0e1e443cd8a8b10ea0a6c357846d14c5337e6c48e0919be26c4153890704ba02b46fd886915161ab42ad87b099bf337c4df4e09937e241c4e98e1110de21a45708a8b0cca1ab42bc85830b1a17ac7044e11854e298c3338e0f90b2215c3ce8a8b053611b43574e0993422c0c4e64d89937e241c2e7828319be2acc4d84cdf854e125c5318d8910dd173e4df89d31c12337c3c888630cca15e42e74cdf854e274c4df8e0904b6060c66f886f15c219942bc858d1526268266fc2a704b606140c1825d1a12274c4df82bb057a249445688ed14c60e8c24e8a270e2a284c3bf883b09ca383c66f8da51966179c2c485f90ad9383e42c8e050cc9337e3ce8cde9c1326c424b8a6310de2b846354e01807a02844838e09159622a44908dcf0cce271c565892111d222a46978e0108222bc44a58dd90d5e21ec55c8bc89c1338043868e08991b328439d851b0e3204446464e0985760af415c82a70d1e2a9c2488a6310de21a4439878b15c21ebc5458bd914de096c684825d030a199c47e89351c1238366ed80af1c17137439d85171426289c5b88391081611d2704c93511fa13744aa8e0785020ee2553c9c716ca248447488a9154e317c6d34e058af2153a700c2a71c022b2c45488e9124226bc2508a6310d21e6c54582990d5a1abc56f821f09c63612565c49109ba298c56586ae96631284531886f10d22b84545866716621aba700cdff1c0226bc24884dd14c621a454586ab14ee164c2d28e03936617cc4db4e01854e1284531886f10d221cc3c587af15162f64537825b1a26342412e81850166380426e84050d5611d43f283bf0b8a0bf4701800d86f61f5402b88c90019380e1c885169c0302cc2508a6310e62f644348a8b10de1fbc15d82bd11d2248459c4dff99a626bc4dc8a99892237e209dc3bf05fa285201eca99007a25c44de813b0a2b09dc13a8dff13e504ee54c803d12e2275c23580a10a2a3802053c13b014e040a700ca2f13e60a0c59986749bff32a44ac4dfd84ba02b46fdca6309162eea517caa7145e37e65b28a62945f0a9c12e80ad1a1226f44838d2f127a231424584a518be10bc388879f06421ca414d8667135a364c0518861027604cc05f873d0072038a28aca99007a26f44b889d708d6028415389071bda27cc28a886f10d21e2c3c4879b04ba32a44ac8a2f1bb61e2c12e8959015e25c412d81851a121e2449e8905118a37c438a8da5053a1dfc10e81e90a8e1f9417c87b10af216ac2d28df597ea27ba517c0ad137a2ccc2168307064226b401c83e5145d14564de89711bda27cc1538a631bea1e343c787c90e7a26f46548959166614520a0c141026e038a28ac48b085610a456a80ad060e26b401c8b370a2a28be51783549beb122c1ad825c9be304f46c94ded96ca241c5318c490916129455382a7137a317c3cf893d120a2314483825b1a1209740c287110e2a02b4394877f085e0c1c1908667135a216442f858d0f92337c05f8da500720d4417d82f90fd1337e05180a5053a1fa410e855c807b2a6423580a1120e00f44b289b11bda37c456ec925115a23b41538df513a629cc43788690f161e6c545825d05361ab43578adf021a028c66f813f15b929ce1538a63074629cc256810f02320a6c6fbc25d0f161e7a6fac925115a0a9c4018df510d21e6c545829b027e1aba6fac2a714c60e8c5398c5f095a1e7c6f9c10f053537b64d88ded1be309dc13a89d3195225326f6c2bd1362200c38689d29b770f9c1a9480194c61db61d181c7095a045408c8c4315f60392256c4ad0dee20020e3c1871a1207ec3b681c690072d941538925115a298c62f879f0b8e04643eccaa704b9171e1d182a7095a1ff440188010e82015c68481f90bbe1e1c3c8829d10c6040c3328007001202ac2c187d90fc500f654c846b01420a9c483803d0b8e258448688951b7609cc6f686af10fa21ec3c58ab90f3a298c624829b053212940fc87110e52) (ReplayFast.packedGroup 6 0x1c64513874d02c6148463e83e50142046e4ab86db12a50286067843b0882114c60589ab114631a44d3403d8142241c01e8987023625dc09d870d023625dc4ad898315ea21f457083b295eb260c4bd897909ba124434786af057a0aec65d886f10e62b845ec8af50d5e0ae448888d912f6381c4a14cbb92f625e426e86af05760af44c184911222236444c869504020aac1018cbb04f6199457b83b89977260c48888d911320a5c4bd4c938bf632ea60ec2bd0576284a390c51b0a2e058c1ce8c92827700f40508907130e1c8409d43c394e20f0c1a9472182361c344bb413b807a02844838987023625dc09d887d15c21c8257ac27b0ccd22de1608cbc8e43260c4ad83b38406198a09dc03d130602844838987023625dc48888d9113225ec4ad813b04f6199c42c885f10c22b8455c877117b20ecc35786ab0eea0af415d85eb0772122c25287211426289c2ef85e303f607fc101897f130231ec2e6897510ca21062d3854e8e43261c48386ab0bd61abc15c897b0d1e0ec457a8b170c0617e40ad897d12fe260439085cd040e0adc09581210906140465e81a50aee10cc45b472191360ba41258cbd0a0212041c4808087731abc15d82bd0d2a145c39d82a9073a28a21d9c95b04f6199c42f877110b21e74577891111b2226426c84e309c20ecc24584a5094e144c35683b91426289c2e2c2a903f20a621dcc27b0c120ee44be858d16c625d2289c27b1222236444c82bb1426289c15481fb03fe080c63d8975088a237a1d9c4e109c613644ad827b0cce21845ec885f0f921dc442c8ab91222236444c869505420aa4155820307661ab42f583b91426289c1ce85e10bba0e844c0897f0b9a21942a785a71a4a25d21dcc2190c12088c4be81c516c600e44ba43b389c2138c48888d911320ae415d8a13144e0e742f085dd0a4226044bf815b05d2092c12881ed143e207209dc983023625dc48888d912f6256c3478943027621bc4398ae117b2361c35782b9057a0aec1408663077216342458975061b117c56a413b9286046c4bb889b0276122c6c386af05720bf61408dac8277260c08d89771222236444c897b12b61a5415482ab02761abc15e82bb04060a5e5db830c840715e42c689fd12e904ee6c389428237244444c897b12b6128408d897909ba101409d8983040621f443d888115721f9c5ec869508ea08041cb82ab00ae1f943ea82fd0b7e0dec1d98516840725e44bd84dd1bea1aaa09dc40509ba128448888d91132080c09d887d10f622043f78ab90fce2f6434a847708ea0aac07f80fd0b8a1f92101c40509ba128413d86671552216405b8ab9196e06ce15486948277137435782bb057a244446c894319160a044078ab91081046e4bd895b183a260c08d887b11022ae45ec8d31040637aa08dcc1d1306256c09d8d7312f636fc437887110e621d45ec8dfb09421cec5e3851311b20af448882bb0e3a1cc450987390fde128444c86a91b5235dc15580b702c2107408d865d1abe0a5c69f80dd037206cc3904dbf92b625ec60e89831a62080c3574d73983a35cc4c14c1d827609cc4bd895b04f6250c6df8e01183a21f2700c94312f6128448888d911321ab435785eb09b2138c067843b0882114c4ba858d0cc621644308ab917b21a5415482ab061a182430285fb12fa25fc4c0833f0b2219342e583a5874a0ffa6dfc943108221bc60ecae10cc6160c2c6897d171625d2420c2bb057a0ae44a184a11222236444c869505420aa415582e705ca05b4420881110fa0c32420c91311362b8433185790b1216344c0897504a2307209dc97b12b604ec4c18dbf108221a45458dfb8d5a37d653b85a50b263592420c97b12b604ec4c18dbf10821abc4408bd91bd712842894cbd9226003c40e484192f6256c09d89831b7e080e4bd84e109c6128434a82ab0552244446c88990506080c5138a1310821ab443f8bc7176229dc4ba85790b4a32f44c048418bd6182430285fb12fa25fc4c08599108136fe250895b1a6221bc438886910e621d439c8bc715162f646b9873b0a26236415d82bd12221c7439884a10d5236a46bb82ab016e058408d8d3f01bd36a61418bb114ee25d42bc85a513020fac11f86429aef23644888a131132080c5134d7395e2250a698c28305760af415c84a11222236444c869505420aa415582e705ca056c1018a271426138428d880d15161aac58b85eb0c0617e44be897f130216646df42038bc2370c4c0413b92f6128448888d91132199c42c885f10ae218454a8ab914762a2c5ec86950e760a8415482ab02761ab435785eb09c6080c28a86090c0a17ec4be897f13021644420c5cb0c9a2c6c5818da88a2b199c4308bd910be1dc442c8a950942284c38c807917fa289c3c08841000e002c2f085dd073a0e84121860b0a42108c2c185511a61080e33388571516216454a885f147621845ec84a115721cec34a82a105520aac09d86af09c61ab42f5891111b2226418682110c1218142fd897d12fe26042c885cd0c9e080c0f6430d8e761c646e2874d073a329a09dc4a11222236444c82b9057a0aec5098a27061a17842ee839d074226044bf85170a42106c354815b0cba10241748251049607b42e6860d12fa160c2a88562807b028401e813b0a29337e1ec86348a2b25c466f89bd0a2a25c466f89bd18f2298c4398bd910de))))) (q (q (q (ReplayFast.packedGroup 6 0x33c24084830876110461a8d0388a60c0c1e888ff0682329e067828101d20b5c6ab4b6b926e22fc15c8b2f8502355a0d8c4e109b2122c235827714a232d442c8aef14de33240d880a1005a2344067843b08a6329a0d8cc1d11122344067848108820c0c01a406f89c2138c38382bb00dd028613b8cb510b22bbc53780a0809f11ac343803d009e06c435782bd05762cbc4b7890d112a23544b6896104f22d7c05c86db10b221844b58aef17b2344c12e8517054631f2597c6870d5e0aec15e827503c226ec452891d11ca26e45af8a510db6216443089b715de2f6438b8d6683c309d434386af05760af435580b906ae2cbc4f888bd11fa1b6c4f585f9183a1d0c5b582a3030e342468187870812357c3cd81e1053a01440814b6b91fa22f413a80b906ae034c63f88110fde1e2c6b08b45830a097a597c27501720d5c3438b5f0e0e21845ec873a836306c44b6896104f22d7c05c8859152a2bbc0dbc423068e097a0d8c4e109c6034c235868704ea06c44dd88a5123a23944dc8b5f14a2216442f886115de1e745e3877117b21b6c4db85890e2e06dc35685eb0bde17ec4da8a1318fa1d0c3bc8521165e097c0c185530b960c044294b2f84ea02bc06b810305360a7c12b81e902f6070a0dbc8e5123a138427184d905720aec3548719036d1c5e1528b6a836f26e42c488e5123a2294453891f18fa2da42908643071e056c11d8aa105c609a4429843b08820ccc23441b184ea1384271846b0d0e02e41ab81b10d5a01bc4f888bd11fa1b6c4f585fb036e1fbc3c58a371a12344c12f818502f906de34384d908d609d405c835700de22f445f893711fa1e7c27184e1142606dc2f585f30bde279438b82a51a620a6238bc9e511fa09d405c835714261d0c408879f117a11ac63e85210a963574379cd31053d152e3bc8743030a07a46af8d61053e1fac08187e30012152a037c0b904ea1384271868716be1c1c42c806f15de1bcc12f4357812e024c048852101ca1ce440841b1857602e413a84e109c61c1c4f888bd11fa307436d89eb03621fbc3c58b611aea097a0d8c4e109c60aec38388fd0e3a1cc405c827503620a940b08d130e2e1e3c69f873d01bd06c634384d909c6138415d8707117a22fc49b88fd183a1e7c0db884710221aa405c827516721cdc41181b0836f07cc1518187145a340c2418d5f01e635420d8c8fd117a02e413a80d3144e31f41ab80c701a2038401c89a903622cbc5a28643036e0e846864b45926e22fc2bc857f13ba15c42ba823507aa34820d8c327168a0ce432189dd0362159a1abc43b088211a41ab835d0a992ce63438a9515de28dc684825f030a2ce2383c0b904ea2d7c528885910c22a54577873d14de097c0c28bfd0052009c070404f8d0e00f4027896f121e225c4b689410e0e1abc35582b905021b6c4b585f31aae259a383c94111aa243434384d909c61384067843b0882114c193895f19d21ab43838d598db625aa383c3eb0b0e17ec331871910be1c1c3e4803b06a533a626c80cf08820c9c44b890f05721aa41408d711aae09c433189670322228e42f8a3b0acd013e343803d009e1abc35582bd057617ac45189bb123a23944dc82770db626dc67485890bf2199438c8ae10e9a3562451cd73126a228c6504d738d0e1aac35782b9197627c445f893712aa0a0436d89eb0be627746abc0cf04e206944738d57067a2ab26acc79f1022146c0b182a50216355614e8d3183be173265dc6870d5e0aec15e827714a22bd465a885910c22bbc5ec8a6f1a6a146c28b890102c61b6c3a788f907d2289a027c03d09b2013c4dd89b9129209dc06786670876110442c885f10c2114c1938aef0f922f6447f899d05021b6c2c689b707d614841a5815b060e03a40568a0304bd013e343803d009e1ab409dc13b012e024c49a8bdf8a42228e57b8cb4809f013c605809701262f7a09dc4d919761e2c3c48ae1196a27c44aa80cf087611042298327135204ec15280bb1a2609840dd81b911460d4a09dccbb15c232d44aa84d9019e10ec22989a908820c9c47e88bd13e21fbc51b878909c2138c23586870276203c36d879d13d617ec5a283eb14260d2c3a1830f0206289c151829a997717ac26c86870f3e32ec1528af505320a6c4f8895503be03cc06784830912110425f830307a217341c64cbb88d632ec4aa889111a2028265dc8110277138427184d908d6033c21d844108a60c9c65389f111fa26a436d89eb0bf60fac38c813a994f09dc65a885910be2bbc3e48a6f0142009c48088e10db6163465188f8814309dc3438d591aa9013e60580a1009d302e5d38ae1196a36d44aa40a195ea02844aa4af584ee199c51f8d12814302ec15282b909b2033c21d845311fe0a04067843b08a611040848811018a03a40ad85210e2e03cc2448303103e239c42883eb0db622ea027c8110142136452888fd12aa033c21d828108a6013a528c2771b1d013e40882bb09c2138c38c874d02c61484027827713e226a4451c3eb0db627aa027c055009e1a1c6ce8d0914a235a21d9cc7d194d0286050801b002e22f42118277152e29ba050c2bb09c2138c050828111a2046c38c8c7d02771d3465340a18d520ae426c80a1005a222401588fd1202234413b86db019e199c47c844110be16244738a3b067a159c47840a18576138427184d9183a) (q (ReplayFast.packedGroup 6 0x9e4333885915de1c5c537886117b2217c3e48771178e138427184dd09b2104401e82b90d521ff45ef88e91156248c60e86db144e27141c783e90b122a846a886430a420e8411d815b05c609a421d8441088a0c9c1a5899e97bf09e438b8a6f1afa35023fec2790cce218439e8093009a02445ef80e501c612bc05787fd0e5b1cb40644d8f944e0e3c3834d7d888a35f42c48d8f194700b40138ca311c1363e26c84bb0906223c2708c1d144e0e3c6b886a112362a826bec4d90976120c15d84e11ae6163401c8d711aef289c3c18c1d048600ac0e24d738db6269a6b8c0d30b1a00e41f28355060e359e2178d61823e030a6a0c4bb08562e1e0568b8704b92dae26c804f1a1e2dac26e84d91a6a13646f38d411abb330c4844d4189b232ec13b8cb510b22bbc6208a6f0f3a294426c848b090603cc27086871aa230f25b5c4dd09b200f45b58d359986252a5b5c4d916d6343e661895696d72f7c26c84bb090612040798b6a97bf025c0498bdf12192dae26c8b6b1a1b330c4a04b6b89b22dac65dccc311a12dae13b8cb510b22bbc537886117b21e74528868716d630f65c3829a96d7138427184d90d0e0aec60e87130ea61de444781e107660a9412d825d053a061405681e9085e16e41d388cf00fe1c1e55086a083c3330c08d404f8d0e00f402788ed13aa22b449288af124e25944e989b104ee078435786ab05721b6c4e885890cca17e42f98859183a2bbc41a8d13144e0e3c5508b6b01721c1c12f4b6b924a22b44b28aef106a09dc6898a27139a249c45788ed0d0e25341408d57137e125465b41e192ca09dc4d881e101722bd465a885915de097412f82a10e0f2de465a8859152a09dc49288ad11da1a7e554842307422dda0f0c9b112ca249445688ed0d0e00f40f089bf09ca139c57a8a51196a1a7c42c849508da1e745138c1d1426350435646f38b2a2c0a34fc40512ca09dc49288ad11da1a1c65a8d3710b22a5457787e70fd2106c6878307139e154c0c1886504b6174c2e6836f0bd611ec14a86ac83ef097414d8299016604fc61e41e188d6259449288ed0d0e32d442c885f0f3a28ec36d89d10b1207843568adf0bd617bc2fd89cf014204fc37941e188d6253449388af124a23b415c86a9050207841e080cf1aae09c453f89cc83c30aec15e80a18e262024274404f8d0e00f4027806f0d5e1aac15e82bb014225bc48688d512c625b44b08405091a1b6c4b58b890bf230743e881f704f22e92050c6870d5e0aec15e86ab014209d40f089bb114a247447289b9135e2d7c36d8a5110b221844db8aef17b217e438b8c1d144e31f4247851683c31a1c3578d0703c2271c251849f0e0d028634386af0d5602844dd88a5123a23944dc89af04ee1b6c4db85890bf2199460e885910c22bbc5ec883516d6124c34f4b6b91ca24744528b2f8d0e1abc15d82bd0d5617e438987531a063234152825c81431a1c35780a1091a128c24f88a911d224844e38277196a2b846ce40a18d0e1abc15d82bd0d5602844f889c711fa24d436d89eb171217e460e82f78fa207de2028c8b1022203c3f787e50fce106c23a82f707260dea050ccb5197621845ec8ca080df137427184e1115223a44908963139226bc4e3806f14a232d457a80a110c20aec60e8bd90e2633243a986db02c6271463e8520809f1a1c01e846b009e07dc35786ab057a0aec5b5896f121a225446a896d12c21b6c4b585f914261d0c6648b2f04f22d7c51f8d0c965f1a1c35585f312ce1abc44b890f05722cbc4a04d0d8546199c12d8d7d10b207d43ce829c96d71a1c35782bb057a1aac5b582751a1a26ec452891d11ca26e45af8a510db621644db8aef0bf21c5c6278a129a1b09d434386af05760af4355846b0946127c38389f1117a23f449a86db13d62e242fc85f313ca284c38e874319921d9c1518187047e34243c687870ee21e6c3ac829d020618ec0038d948eb317ac6984707817209d434386af05760af43558b5f14a221644308a9515de2f64537825f19420614383871500e22c5c3018b770eb12dae34386af05760af43558b6b1376229448e88e5137209dc36d89b70b1217e4332871310b221843a98aef17b220d46818c41854a3102681c16318fa147a5b5c6870d561abc2518d0313e2255436d89eb0be62dac4ee4d038d0e1abc15d82bd05721aac13b8a51196a21644308aef17b229bc6508d351112232c48088d10db60a0458ac8f91aae17cc47841f789161a1c26c84e309c22c54486889511aa25b44b08481090603cc61a8d03128209e45af80b910b22bbc3ce825d0546332460e81f70d59340e44b890f09b2340a0fbc29f053607dc10f8cc914252c5627084d909161a1c6868275162a26ec452891d11ca26e45288cb510b2120c577879d01e61c5c36d89b71aa21ab414f85eb0bde077c2e689b49aa33074627c3a3144d2c5613a851101722c54048893501ca2b9c65a4b1584ea138427184d9091611ac343806f13e222f447e848301e6313c35686db13d617ec5098cc905462c546844c4f80de23f445e849f094609d42708687183a33241518d090f0e1e3c3cd873d189d343626c848b0362247c4538d0d129134fe3bc81e89a07033c21d8d03088106c628784d9091634fc65a81b110be024448487c9019e10ec2208453064e24642c683529a7f22fc49b89551a1b) (ReplayFast.packedGroup 6 0x1124214888f019e10f417f80348e0f2d7c4a086630db625ac2c3830d12bd078643e811b84ee317a027c03d009e046c4ea896503c21364383885d99862532383c4d90e0e26fc27384e513a621744e682770b0619943438d1915ca290a68cc85915de1c5c430873d01a6249447682bb0e3a1c4c398875302ca23ec4d084cf888a2b5419084cf19db030c21648fb80722cdc07180af019121764e982770d0e155c5b189a10b1a00e45af8a5110b2217c57787c90e2e21744e78cb311f61ab42f78a438db6274247dc925115a23b415d8c1d0e3a289c3df86db066236ec4e8485d924e213419e844101a209b42bb86210c46003a383c0d3097612042418d61085e0c0442641e193a6259413b8927115e24944768687007a1abc35582b9057a0aec2f586db13a216245c485f90be619944e78c1d0e3a273442c885f0f7e1f240f0885d12990e5607d8476872311dc1ca847c83c3274c4b28aef106a273436d89d10b1209dc4578925115a1c5c0f08a2716c6268401c83e706a6290c692411b809e1c1c08d839113e121761408d571245205657787e704c202fc00480ff06f611f21c8c6870d5600f436d89eb0be627745c489e5117e17ac0f0839111c51d5e2c58d2483c3205442e411b8e0e013c08d81e112ae0a0466189570d0e230c35782b91246255c343893b11861aac2f586af057236b46ab847f13be172c2fe89e683c3046c4b7803d0dce1c1c02781e111f625bc5af885f0ee2294434386af05760af44b782770d561d5c4ef85831a5234aa3abc96f04ee230c2f5875716c6279c4d5858d1a52348a40ac81511c5078608d896f0e0e00f4373804f03c223ee4e4827716be2164577871710c22f6452888c11272240434386af19da277c58b8c1d144e0e3c5fc89ab088a0c8447d4ced8d0e2d7c42f87c90d5617ac2c886f30a9a15c44d58307064e1634548c03906a1078608d896f04ee2d7c42c8aef0e2e21845ec885f0f921dc452886870e0e00f437388c11272240435586af05760af4027841108d6140427e81e11276230c2f585910ae60694690475791c60e2419e8a910ae107864ef8583162e30743898a270ea633b4694855282371c1c027811b03c10e6e0a8848683c300f434386db12d62e244b486ab0bd6078434386ab0be6259c2f5880b07230cf4220826d0aed078642e88151015046e02786870e0e1abc15c803d04ee07841c8811b0b12199442c886115de2f6453788350736313c3ab4cfd98fa3462627c88911a20a04491c4491b110e6e13b85890cca2164577883514de21845ec86870d5e0ae425d888f0eae0bf4468411b807a013c38381e107221a1c35782b902360e6c2248be3050236221cdc6870d5e248c13b82bb057a32d442c886115c22bbc5ec8a6f187a32846ce8c4f0e261d4c0b1851f0736146a627c6ab076214046bb439184ee1a1c35782bb16be294442c885f10c22bbc3f387c917b229bc38b8ca1189e248c6ca8d8f1ae63074513848f0a2e0e4423a8479052a33f40c2825a9ae71aac1d88b170a1605546d48d7314d61b6c4ed4da98b1a00e41e14d958d0e1abc5af886117b2328413b885915de1c5c537885f0f922944355850109fa35dc60e8a271b2a35cc2c683e51a4a0e7c28b4d9589761ff26bbc5eb162e1b6c49989db00220cf40078d71834a15da5c3cb87085d313e13b8b5f10b22bbc38b8a6f10c22f6442f87c914a21a1c35585eb0d5e16242fc85f3189e328c37988f08ffb111456a41e18e0e013c01e87fd1ae2078413b8cbb0b12199442c886115de2f6453788350eaf32843ab4d7184ee1a1c35782bb0d5600f45af8a5110b2217c4308aef0ee21f245ec8a6f0e2e32846b88d8f1b2a35cc2c6803907862fe46bb4d95888a2f8c21c833318e1363e36d89c49ae309dc5af885915de1c5c537886117b2217c3e48a510d0e1aac35785890bf217cc6278ca316c623c23fec2770d0e1aac35784bb09061ff45af8a5110b2217c4308aef0f922f6453787171a8235c42c485f9189e11146514c4f99420aec15e8c7d183a313c28b4d7192461a1c3578b5f10c22f64650827710b22bbc38b8a6f10be1f2452886ab0d0e11146b9858d007235c41e18cb88eaf1a1c35585f90d5e0aec15e8756987b1a1c35782bb057a0a946208c8d04b92cbe513816307ca147a3fec2770d0e1abc15d82bd0d5607842c485f90cca21644308aef17b229bc41a8d41089232844688757965e1c4c62087531a051c1e0278687007a136426e875712da27c44e388bf126e12ec24087fd0d5a1b6c4f585ef13ca0e0438347fd89b213744e384bb090603cc49a88fd09c21a1c60e86fd04ea1ff45b5c2a31a121e1c3cd8d4e8ffb09d425d8935126e22fc45e87fd0f1e1cf46c780b502c2037c59b80c71352111421d47fd84ea12ec49a8937117e22f438b8d8e8eaf137426c804f08221a1c3fe896f0eae27223fecb6b04f2199c42c8aef10be2f1c3ce84dd09b2013c343803d0ffa258c25d8d4109061114079895f187a235448684e109c60aec35480790f0a1b6c4b583eb0b0e2f7e32181fb04811ff65b582790cce2164577871714de217c3e484e109c6137426c804f0d0e00f452887fd0d5a2f7c47489210db627142c485f30bf631f44e0871d16c61efc4cf8d7d80720d4c521835497bf1e7426c86870976120c0798c3c92471b6c47c47fd94a2))) (q (ReplayFast.packedGroup 6 0x274c2508a6310e62f644348a8b0f3621bc5d3878b0fde0a9c34383df0d5e1ab414d829915be138c10f8d6a87bf255449a88fd117a274c34382bd057635a4646873b04c210746ba8c1c836301bc4b6804f007a1a3c09d827513a61b9c15386fd0362320c531886f10d221cc3c5879b15160f7a0d8c06f12da013c09d827504e606c443d8ab914c6122c6ef41b180de25b4027803d0d1e04ec4e982750dfa1b9c15381b114c621bc43488730f161e6c1efcbd90d0e1abc15d82bd0d5624d447e8c8d0e76146c1308c1d0e32060c0c281870ef21d340b1810b053a07a42fe8d1f13b906c6037804f12da04ec13a848b13a6129c25286870dfa1abc15d82bd08220a9c6d8878b0f120f7a09dc9d312da0a9c343813b036226e459884a114c621a43cd8a8b05360a64356875b0d5d04ee49a88fd117a274c4b682a70d0e04ec4e38c8309ba2b2c53182bd057621bc43488730f161ebc5458bd914a6097468481851c1a32322e7cb71183901be027868700de23b4456892512ca09dc2e7846b0df626c46358d7b057a0aec6b745cf8d0e173c70446fb882209dc343846b15ba0af4401406f809e0a9c343806f04ee09e448688d512821bec4b084a114c621bc43488730f161e6c5458bd90fa613744b18ce90d5a0a6c14c875b843e1d6a37dc06f009e104413b8895121a09e413982a70d0e1bec43e887b0f162ae43ce8a631892129452185c505360a6438887290ebe3602521c4110572373237dc2771bd209e446a890d04e60a9c37d8a6310de21a4439878b0f362f643e9c6870d5e0aec15e873b0a36323460e871904c21d743a6816300a2042c6bf829c8df71a1c35782b91282225c6e5406f94f6013c03786fb1532258a37dc8d5112a2434343846b1b2e1abc56f84e30cce1a1c69782a710b22ae453184a51a9501be02783c70d0e01bc0d88acb1baa26ba1e3c4a11bf10d3655d8a6283631a1c6ff8cd3069901be027868700de137409d8aa70cce22a44908dce82771044343834d1a5e1044343834d1b5501be20886870d5e0d3454c8aa6809f00f4027887d15c201bc4ea896513a609dc3328589148501be027887d174e00f41e386fb12da27c44dc8b1904e609d44aa86db0fa601bc6b481b102762e4465347d393d626e4605895511fa22f44408bd910f61f9c43e87ef0d0e338c4e38405091a1fa41ca847508ee28dc3e94ce393d627742f9887d174e329a61ac55310ca174a605c9b911022f6443d87e70d0e302c4e38405091a1fa423a8bab06de26a42df89e50ba616544664c0b92aa2e4649b88bf19c637746ab4b19878e00f402786fb137221ec3f3887d0fde1a1c58c806f138e101424687e908ea0dbc2df89e50ba621945c84b19807a013c1e386fb12da27c44dc887d0f16344c36d8c351632255426c8ba70362302c09d8ca719c7033c2208c7f867a212a61ac96d13721b6c4f5887d0f16344c5d38c3513ba17cc63f8955194f0a044f5896d13ba15fc0678ca70a8227944258a1f10ca153c2a983170b6d329e49b85610ac60c9c0c884411bba09c263fc93511fa22f44408bd910fa1e2c3f780b904ba097c150870708262de45b0441396ee104c1f48516986b25b44dc86db13d621f43c58d13163225544dc896d10fa1e2c6898d09126a24dc45f88bd11022f6463f88ff13522eac1f5848b1992147c3a7816302620a046ab8ca7058230d424184fd167d31fe5c58954963324d447e88bd10fa1e2c3f780b914d7097c0c18b8f0e0f108c20f849f16ed1bee43e8ae11aee21f45708b5f196a250433186db12d627ec2c389671716257a1e3c04f10fa1e243c5803d078e136426e86fb12da27c44e384bb0dfa120c36d80d304ea35844f58d41085e111418389a907d61d5a37dc04f10fa2b846bb804f10fa2b845af83c709ba1e2c6718de91282258c2248d40878f013c43f8bc710fa1e2c01e87071ab225b44f888bf126e271c5358955078e277436d89eb0df615fc2f981f30546061c11f8c0904c2190c05683eb1352117c58c46fb92aa24d447e88bd10f61f9c43e8ba70d0e27ac2bf85f318fe33541ca86fb091e33de38a85e9907617a263fc65d0ac2309619386ee8df722045ec887b0fce21f434387e9072a11dc67b85450a8603fc07e86fb0a390f1e5358955117e00f45c582d791fe112414080cf12460b5c077439589260e521b9ca2716d2284c51085f906e60f1a535c9c712da00f436d8a6b13ba1a1c43e878b04ea1c5c68489eb0be615fc0698935117a22045ec887b0fce2e9c6ca89a9088a2b542458c7f0a2e065c6128cf694d727ac4b6887d0f1609d4684893701a6010c38b89c7126a22f46918a6b13523656208888117b221f43c48d8f80720fac5fc87110f6a312a535ca6b16c611140aa850b0b2a0f326acc04f10fa2b846ac8d77996a25ba6acc04f10fa2b8401e8ce31ab235ce33185790b0e27f44af4ce383c2013a383c04f10fa2b84383896f196a27c2383c03d009e1c1c6718d1912a934ae1f58bab022a147a671c03d009e1c1c208846b12da09d436d887d0f16342438b80d30976223c4408bd910f61e746718d09126a24dc45e86871a561a841508aa105360e3c6c94ce393d6034c49a88bd00e6057c63f851f07d2338a695c935117a104415d8c7f1a530e8c6714d238af2162c4fe89a88e0f12ec43e8ae103c21c1a68cc4bb18bf) (q (ReplayFast.packedGroup 6 0x190c2a1809707c60fac38887bf065d2e36245842b015a09840c280190cee2c5466c8642962b077c2f585fb03d21dfc38a85cd1259223e34382a70bc6298c245888f18920ae415e82bb088e2db4215889f015a097413081bb036a190c2fc85f31721227e04b8c7c8ab322e4498895308c20a3c21580ad0fa609741308715037606b441d85e716fe156433b41118dc21a1c35786ab05720a0c088888911962c5446841118d0e0a0c35782bb057a0ae435586e1113e2e242fc85f3088e2e345f18b9110de21a4439878b0f362f6408889091aae24a2088c2bb057a0ae41538687183a1de45e584a70a36042e028811102160984605c29d030a07a25e5cbe50a362f8c24584a508562db405687d3144d2e46223867717c6298c624848b094a178c5b685930be12db66d68890967332845f2851e913f1a1c35585eb0d5e0ae449988bb12a6330c6d68d5713b617f444f89e285ef013c02a82a704ea0bdc521c87d10f61e2c55c8dfc85ef013c01e86e10d0e1aac17b88f90be60a0c223813b11e10bde0278055007a1b8423582f68613164c46942f78d0e1aac17b85f30bf22e2413a86af08220a0c3ad87390f1600543d08929088e04ea17bc6870d561abc13a82a7117224c41418447161a19dc4d3857900720bdc3c5878914a609741e18185015e30745b88a7b06120f941aa47a184ea294c0c28d09054e097415d82bd0d0e376c60e8c7d14f634b42528cef0f411d6e15d82bd0d0e09d46ed881110de328453187191b2212942f1878f16d21cf400a45598b26276a17bc6870f3e21bc6d3878d0f0e1dc43e483c30ab10156027803d00aa1b5c4b74055809e00f402a86d705ee26ea2a5c28915490bde37089ed0a96272426e848d05ee22043ad8bd912ae2eac1478bb113550bde24684dd0dc227b449c890105ed152e37089ed118224e4480854b10fa1fbc39c878b0f122ce457989ab07d6162c521827501721c5c6928b3704be0c3c2888b7716c12ce64408bd90eb6255c1478b0b11fe26ac1f58b318a3e29ae0ad886c8eb721f43c587ef118224e4480827501721c5c535454b88d61d6c2a58a439ab6255a2a5c4e109c61b844f688c1127224043438a430d5a17ac2fd85ef0be6284c37c89df0f822cbc4d583eb0b160cc43e28aef0f3a152a198c03906612cbe2cf8b029487138427186e113da230449c890105761aa460e8283176226ac1f5858b14851d6e37089ed12762304461893912021a1c35786ab05720a0c2f585f313be2cbc4d5875b1aae255a597c59f0ae20cd442842f78d0e1abc3558b89057a0aec68385f905ee284a436c0cf08aa03ba233c46710d92c66067845516d92c2e1448ab388ce2c2a553c3eb0a3e34ac0b14a9983062f2a198cd2506a60c2c198454b817209d46898d090a96097a521ca990b160fac05c82751022211c321823f199214840b08b39144e1f14521475b8b160fac01c82750d0e1aac2fc8c1d0eb62a663c5878914f6290e1878d248eb7162c4088bab038e33221cdc451142d015602a839b1392230c027803d0eb6255c16b804f00aa0e6c01e89c90eb6255c1478b0c8fef1ebc406475b8dc227b426e88c1127209d43ad887d0f161c5c68480d50fee26aa3adc6e113da137446089391202104434386af0d560a0c15e82bb0bd617e42f9875b0df230744ef87b910f226ac01c83eb148629ec3c687c9189529ee13a87171a15290e01c8bf910221e24401c353064e332a3fbc58b1b291bae0af8a2887bf0f2c2014055809e00f402a839b07be21f443d887f11021e245e38bd90dc21bac4ab828f13da1e74460893908d61044343875b1ab61fdc4018b0d13562eac69482a51be51fde6ad846113da230c2f585ef0be6279c4ef887913562eac471848b141a10a2375c9ed05061d6c22386770dd6122c58689ab00720fac5d5835309b22d6a375c429060e16ac4d584af87d634921efc687088e1abc26c84390d5a0f7c37089ec87bf17cc37589de8737013c36b803c8277164c33b4055809e00f415c82bd057604ec43e887f11021e2c5e38bd9073609cc13a86d712ae1b844f6875b00aa356c1ef8273095e0a94130811915310f7e13981b507bd12be139880304ea255c23088c1127212bc3fb4803847e0f7e1ef86428fef09d44ab8461118224e4480827318fa190c28e823b036a056c17182a104c22c3405688ff01e112be2358411091634a421580ad0fa501564608939120211ac20886a90bf217cc4018c1d13be014402a87f710f212bc5d589aa8fa70a8c6de439b807a013c09d888117b221fc5e3887b0f3a21f43c586d70dc20a0c4f6875b0fa613641cd8d0e8fa724e44808d0914de0aec15e82b908d6104434387d31006290c53d82a504ba2a66088851d07bf0fac1ef4a7b9a1229bc63e8cfd0c8614743a7823b02b6289c17185d90542097412d81851a59290e6848a6f188234a2401c93912020aec15e85f90be6307438c89df0e9a21e44d58d2b165d1f4e49c89011a1229bc15d82bd08221c5c63e8d290a2d1d6e4f6858b07bf2c344d5413b8d0e0f7c09d84d90dae32b44ab46fb8b960e2447343df8d0e04ec26c839b81a61b5c2238439036212f4061842d05fe21420d8cbbb1ac2120a09dc6ab0bd61b8436b89ed17123472037c39b0901013e343804f00de25b44e9813b04e609d40d889b907be271c5598aca87bf) (ReplayFast.packedGroup 6 0x42e4b582bb057a0ae446a8895121a1a1c25284a70922258c085887f178e178c65c889f0e2a17e43c282410c8623dc518410b92d6225c3558b890bd61bec4b4405180aa013c01e805102161b843438acb054e06ec2c784d909c6138437f84a114c621a454586ad08ce1084434879b0532087c14d886f0f16290c03c871314261dfc3a38d8b0812357c08181851b051bfe0dd858f09b236e22c7c2a70d0e1abc43e887b11021e2c55c879d17b2290c5318c4905360a642e2888f094a128461f81df0e2226dc39485d7136a287c2e9838106ae060c6f043578a9e154c2d5832483771a1c56582a706ae1abc0dd84a103720ece5088a62837709d40dd86871bb62b2c45288e51bb10d5e13a81bb1bb60a9c43e887b0f162ae43ce8a430372294c6848a6305360a644db8185094a175c38a8d930efe378a0dcc27516ad042e370810b09b206e41ab8db908420ecc233ccad11a1108665689088767136423382a714c621bc3c587ef09c2307421085e314c60a9c15e80bb09c20aec389875310de1e2c521887317b20eca233ccad12a510865218d7886af12846dc41b9854e09d40dd81b911ca128405c8a6305ef284412e41bb923a128405c835683731a1c13a8ddb09ba0a9c0dc8a6310de21a43c5879b1486294c12e8d0905ed06e634382751bb6138425284a1114a0f944db410b8dfe0a0c46486870efa21a454586ab10e62f64233877d10e62f64343886915161aac437878b05760af408587d3191a0ae42508c3f123e229c4db89490be6355c4d9410b8efa21cc5ec888f0d0e21a454586ab054e21bc3c58a430f361e243f787a10216163c02980bb04c206ec0dc8185154e108439d8c1c88431fbc3d98d5f0fca34442104aa78d0e0f0c20e8d5f1839163e34382a70f16290c15d82bd0b1e2f9428d410b8d0e1aac52182bb057a26dc5c485f9183a1c4c3bc875319fa042c31e851c8f43129c3d048c98efa21cc5ec888f0d0e21a454586ab10de1e2c68488c908cf239446888f9094217cc5d588f108ce2382447c91d0942223a464c2a70f1609745218c3d0d0e1aac15d82bd191a1e8625284a1197217e44db477d85760af43438a631892129425088a5123a23944db85e319721bdc2fc87530d5622045ec8d028dff0aec15e82a70d0e09d46ed86ff10de21a4439878b0f361ebc5458bd91486294c12e8d090d56061405c80af123a23944db8b890bf2307465c8d2d0936382a37fc68704ea376c15d82a714c612942508491114a247447289b70bae178c65c87150bf21dfc355887d10f61e2c3ce855994a637c46054111864210b2028c04f00aa00f4370811109b2137402889c51a6a137449088e91152138434382751bb637642ac8c1d10de1e2c0d6c5e114f5014637081ad0f421df427084e309ba136415386870506357465d86ff14c621bc434878b0f362a2c14d82990d5a17ec2f780790e261dfc3a388c90206014408681e9030a0982464c00701461f4c0f446ff888e232426c8cbb1aba138427182a70d0e122c25284a70a1e10ac05686ff0d5a21f443f878b178e097413081b50c851bfe2fd85f3142619dc2f186ff144d1df626c877c8f43111c27084d9054e0a0c3be8d5d19761e84531886f0f16290c2f1882d0212175c2238677149610e406780d1154e254408380c30686164c5678afd910e10b2553cbb1128d290e00b801904c120b62f08cb88f430ae45f1848b16da129c25284d91aba13841f2477d9986254a0d6c4e309ba1b84153868704ea376c0d687a115fa21bc434878b0f3609745298d0905360a64057818502061d1c3be8a8b0d5a17ec2f781e88f4309d43438ddb054e0a0c3d08a6310de21c4434878b0f122f1c3cd8a6f04ba294c6848185148600b4013882d07d6162c1a94a438d520aec27184dd0d0e227c6d980950c86111c464c5790ced1e8606984d9091606c21f2c5e319710bde0c28db2835b1a1c13a8ddb01a6138426e84d911f222e44988933117637642238439183a0c9c1418677036215e424584b9097a298c061806510de10b40f98789060e0d6451389a707ca0d2a088c055009e00f408881ad05060bdc43d8ab914c612444a5849111562c3416b42f7807a013c02a8111035a1a1c35782b9189e0bdc34386ab0bf21abc15d82bd1712013c02a8111007a06b414182a70ab221bc43488730f161e6c5ec87a1111e30743bc851b02162f92447c097012614723d0c55910e62f6415d82bd092224845868713133e1d4c55345598d0e298c62484a50922178c454892119710bde01e804f00aa04440d686e10d0e22ec4a989c508c20a3c56582b91b1106b637082a704ea06b4521868708221abc3558b890bf20bdc474882d09222eac5de8a6285ef0aec15e868704ea376c17b87390f160054684889f0ab212443adca63177a145a2acc9210f410bde437875b0922298a0d6c68704ea376c15388f9117224c44e284911596298c15e82bb10de21a4439878b0f5e2a2c5ec825d14a6342405781851c150446027803d0dc2104402a82a70d0e0bdc088887d10f621fc3c58789174e2ae43ce8bc714c6312424584a50ab2178c14181ad005a22144648005004e2344388846115aa1ed4470831307d6162c1a741ad8d0e0a9c2f185d714c612942458c4908d610444478bc90532111c21580ad04c200640dd81ad036a2e342f985670ac6)))) (q (q (ReplayFast.packedGroup 6 0x156c1e2855c8ab709dc49e8905118a1a7c12f441792e224f446281b7078a104e20d83a119ed0f1605c895909b224f448288c50cba1014203841708260f141f583e9135a350c2298a1713c10f164ac84d90a4204e40b1874d100a13ac1e083c50ac20d2c4f089ad08a6285a209c18516ee34041f4874d08250e3e4b88af514a227d449f893d118a231c2ad868b0d422a841c78cf68ab725c44f7858915ea156a2aec7e3083615242a38541060e1bc44f0854d0e221654652455b84ee24fc49e8905118a231c35082a11542096c12e838f030602cc5bb8da50aa61f8c17d8307063e106c6a489ac8827148409c816287cb013c01e86db13ae25c44f989bd196a215c42c8a9515de21845ec83e50f3a2bd45288277127e231c4f784670916123435089cb05420acc550825b04ba061405984130d1627a41c085598ba6333c2e54413927a2414462841313d20e042e9848703be03cc14e446792b224f448288c51756146c28b89ad02b60fa42298281019e03ac056825f16ee1072209c4130a2e0fa45b48d011442151c3f14413893e105438887e30a8e1bc21f2caf504ee24f448288c5017206e412f82a10e0e1b6c4f7858908262de45ae41b5809e27d401e86db03690b5e51f8cb4836b013c4fa81b509b2013c233804f13e627bc4eb803d05ae12ec34b89cb09be0f9216bc04f13ae25c42c482770cca217c3e484af10b22bbc5c341b5809e27cc4fa8559009e25c413b89ef0b12199442c89d705ae122c5dc89ad0642256422f8aef03690b5e027897113de156c0278959118e00f42248ad505ad156e13b85890cca2164577893f118e12ec35084bb05422a8412e83230ab5156602789d713e625c413b89ef0b12199442f87c910b22bbc4fa803d095e1564150869704ba156e056842e8ab3013c4eb897113de27cc2c482770cca216457788350ab2231449e841110be1f244308bd910b22bbc38b8d8f07c226b22acc9f514ea272a257c307064212bc4d6446799862562210ca7b14250f9602789d713e6034c4b8827713de1624332885f0f921dc442c8aef127a241453a89cb09b60f844d68bf507d6349418382f10aa615340c185b718f6155c11e8a5a87c30c8422281b58aa610b40c18a388217085c0e2405189762b52027c03d009e1b84028803d009e1b5c4ea89650d0e274408581b507c21ab42f789cf0bd617342ad88cc87c326c41538925115a21f443d878b15721e74531829b0532171424b84a90956175c0ef89bf0dee1c544e783738e8e1dfc50f85d307020d5c0c182610166105408187e500e60d260bf855c836b06d426c834904ea21721a4c1b508220a9c3438add088e0d24531886915161ab42ad8b128693122c2368bbb053602b46fb41b588220a9c49288ad11da1a1c357887d10f61e2c55c879d14c6171414d82990bc2175c08784ad0e221c5402b8b6901fe11bc394877f0faa1f940bf81e9144201dc2a189cd0b26153c0c18a5304ea2052085c03d009e014436b89d113aa2594141810b136206d426c8349195a25321a4c2bd054e2494456827503721e3c3c8873d10ea298c25484ab0bc61c4437b87310ea605945d888fb134106d602889b1009e0ae401e86d713aa0a9c4b28927115e249445688ed0d0e087c0dc894d036a21a454586ab0be627340678d5708aa09c4647884c836b0a9c4b289b111da22b4492821f0372253415d868714c6125c25484ab0bc6175c65c85f90d5621ec43f879d178e0ca455988ff1342162c1f08643036a033c22a8261015a03b2194c7150efe0a9c2ac421f8d0e1e1c3c88a8b10ea1aac53185f9037712a425583e4821700f402780510dae0a0c4e889d512ca042c26c81bb14c621bc3c58789043e0a9c49288ad11da09d4621825d1a1202b458689a10b1600e441683c1076e0d3c22386ec837713640dd821f929a11845f441bb924a22b4476868704ea2c344d081bb09ca11b424e849b183a2dac51341bb8072162c13a8411124a22b43b641b1874612b2085c04f082200f402886d705060ae44e889d512ca249445688ed021621f443d887f0f162ae4531848b0bc2178c58689a1036225342308d9e83630aec15e82a704ea29ec6218a5304ba30742568711030a02bc1f086f106520dca085c6870d56156c55a4055942617bc69f4051809e1a1c01e80550d1e0a9c028890d11aa042c4b084a114c621bc43488730fde1ce43c5879b15162f640d88acb05360a643578adf0d5a04fc10f84d914261d0c4b180f312c2120c24483a909ae042451b810283631a1c15e82bb0dc225ac0d884d909ba32b44a080b9069209720d8c6ab175617ac2f9895f165e259a085c05100aa013c01e810b03621b844b541b18d0e2b2c0d886af0d5a13642f984470872259c19e880a8363225448682a710fa21ec3c58ab90f3a298c624829b0532171424584a50bae1c4437b87150ebe1d1c3bf81b11bde040a0d8c07303d22eec0bb8dc88217013c02880550d0e00f414186e112d606c44a084611b0e19dc0858a6310d22a2c35585f30b26259a0d8c051009e00f4370896b05060aec15e88d5112e243c486805501a606ec26c84dd09c21aa44b187190f02111c21c8677036215e424584b9097a298c03280c310e207cc2168bc704820d6432183eb12bd06ee4b582830d0e042c531886910e62a2c5ec86ab175617cc4af887912cd) (q (ReplayFast.packedGroup 6 0x25d20d9c0510d1e06d44c3868712f6256c01e89830dce18e40d9820309b2138c27082fd12ea1634331885715161ab42c6866310ae2a2c42f87c90ee2216455c84dd12f2138427184d90d0e244446c8899043217f43048a130e321fe43c085130446250c661897709421a5415482ab052d088e2c6827b007207142af835106a60e6428786950552179a10cc91111b225f410c855d128508662c6827b00720c3410c822303890c3638c871d0f021d9c2898d0485fb260c343897b095e163c42c885715722a2c35686871222236444c895b061a25f430482fd12ee128434a82a905560a5c13d851485fb111421c83331039080e0d989830d0e256c357887d10f622045708ab917b2163c2c689751306244444c897b12b6160c4be84130c32185c1018cbd12ee04c425086670d2a09ec15482ab0e4106ce31c89830d0e244446c897b12b60af415d82fd09b2137427086a912f2307438c871d0eba1e043b384af0b1e216442f8a9515721dc451d855b128609ec0d989750072144c63d8d05032a07fc0c5451383f6090a0d9c95b04f612bc48888d911320c344be819517fe25dc25081b317f90c36489859b061912be489895b0af2160c4be830d9682207217ec2b913061a1c48888d91132226c4bd895b061a1634331885910ae21845708ab915162f643ba83b9091612844bb84af05fa250a257c687113224442c6866310c22f6446c8ae10eea215c545885915720ee425089770916327c355885f0f921dc457782bd1b52144a186c95b12ea12bc2c7885715160c322c7c66313050c364ba89830d0e244446c889912f6163c13d89430cc621644308ae115722f643ba83b90916128418689768b1f25d44c1897b0cca21845ec885915722b84343891111b222643ba83b909422ffc4bb44af8572260c343897b12b6104c2f586490d56080c43e887b110225dc5708ab917b2128433386950a3609cc1508c328827256c4c1858312fa226c63a833511c501460da803d130a1b5c02843e598061ab2028c1b5130a261c01e805107ca260c4bd897712b6163433188571516217c51d87c90d0e244446c88990db6260420984d909ba25e425789430ab61ab42f9897d0abb033c2ae833f08811576489889b0502355c16188b68ab71364489889b05721aa414080cf1aae1104138897d064e29fa257c97b07d6260c2c6834301a600e42348b5b06a5104e1f5858d0cc621845ec88571516217c3b8868719f62eac35786ab0946104c2fc8cb9047e07fc63d43e5836a260c4bd898500a225dc4ad8987007a25d41f2827304f61b6c4a189810b12198c42b886115162f6428889430d0e244446c891311361abc35582b9057a0aec2f98c8b12fa355c4bc43e5836a25d44c18985130e00f4333885715160f944a186db130212bc288c4d9191112be257897487cb06d44c1897b130a01444bb8975130e00f44c286db1302144426e897909c2138c26c895b0b12199c42b8a8b10be28ec42c8a950d0e244446c89131132226c1f286ad057629544be819517fa07cc516855b090106562a281950ac5156e489889b0bb61a844bf838115410f962f585ef07c914463338857151612be34386ab171217ac1f2c5f312fe25f41e2c59511a501460da898312f6256c4c3803d078a09ec36d894313021624028897507d60f946c38bb887cb06d44ad85890cc621845ec88571516250c46c897b130e361c2094051930625ec22f805112f22fec6b18bce878b06d44c1898712f6256c01e83e5078a25d425789430db626045dc84dd1a3225e2257c97b0cce217c3e4858d130e034c36d898107d62ee469284d909ba0c1c4bc84bb1ace120a1e2c9830d0e25ec3fe84bb12f2080c26e866510ae2a2c1e243e5836a260c4c388d912f6256c01e848b07ca250c3fe89750cce215c4308a8b17b2361c36d898107d6104e34386af0d56147c15e82bb0bf2045459c43e5891610444c38687122223644bd866710be215c43087c915161cf43fe89750b1a00e436d898107d60d4c69282f1060e0e7c18987b3085e02b407285110d5e1aac6d48c1c878b1aac36d89810be62fec4be41b5807a013c0da8971078a27cc1f286e113de09d44ac8273156623fc4d684af082626f2257c9d707d625641e289f30942298c4398bd914d61482209c6e1082627ba233cbbd0a39104e139827512b2118455989ad13ae0fac2098d870eb5104e245846687cb25c41e289f307ca1e343c887c910ea298c24589d7094226f4209895908c2119e214831b107d104e4eb84a112e22ccc24589d7094226f420986e113dd104e2148ad5095e162c4d643e592e20f144f989d707ca26f41538971037225646ad89710942298c43787ef1a260a9c4398bd903721b8423389ee87cb25c41e289f3054e097405683e511fe104a2a3cbbd0a41104e1e289f3054e097405683e5135a10444eb86e113de0fac2c58b3313ae104c2168a6310de21cc3c48bd9095e14844ac815b051e03c222ec5470bcd105e6e98a628827122c21543e588ba04421e2c2771bf2275c13b83c7092237b451741b5809e00f44fa86d703690e3e28b81390a4106d602789f5007a1b6c02789f5036a0f944eb897113e632d44308bd910ae217c51d87c90ee221645778a95137a2bd4528893d118a0e3c24583c50cb61a2c20943c5946e25c44f7858904ee24f448288c5082e) (ReplayFast.packedGroup 6 0x24d45138b690dee1f743bb872b0a9e07a42bc807300ee08f4186821b1b260fb40e284970072200a42dc2b910b609cc13b8275117e24dc4aa855d019e011c138843d066600ca42dc2bb054e1a1c42a8a6f04ba3424056885b10fa21ec5708ab90f3a235c5318935091631042f085d70652125c6d7485b854e215412e80ad05760af434386ab171217cc42d8935033a235c1a68859157210ac2458a6290b717e42f985eb14de20b447e89dd183a1bcc47f8513035b06b44aa482d8bf217cc6848a6f0576162446b885910be2ae43b88a631882178431f871119721d9c0138d04837706ec53147658936127465c434d926a247446b84970699067652981851a1224d441688d7033a21643b282a704ba2ae43ce8a63188234b242ac2a70d0e1e1c3c8879b151621d443186af0d562e2453185e311ae17ac2fc89e50bc222f447e89351972043c6aa482d8122025449a858911ae2a040e2480381fe03ec05f42d793d6200c4db82d704ee0a9c12e81b9015a254c40ac171100b0a04662480384ee0a9c401825d015a10ac216848b0642298c4d3886f0b1a216a401c2770f22218c332858d0b06269c5fd89da8fa715e442d465f953a197a3d9c1710a711e86258842a87cf162c05c82751a2629ec0b283e7061e2cdc6588d2481db03b40f0803c8e871b8c53641e18dc60782219c74f02c910863718cd0852f1aac5c485f313b107862268a6c81db03b44b7803d112e243c42a40ed81da23fc14b803d03c210cc21089f0886700f43a184328efb02e459b474389b21d0c291476d812e025432147438136027c02e853a8e431a1c15d86ff8bf61ab237dc9490d3f05c414082e68abb09d428989548a1f04d40b24433807a1a7c47f868704ee235c42b8a8b0d5617ac2f9850f0df6148c04d809f00ba24ac29d84330ab91bee0d5852380422152287c68704ee235c42b8a8b0d5617e435782bb057a2e2442c88610e7a14344d288f5125a144c38c871d12a21d34398850e83571bec04d809f0a4614fa076c297007a03b40f081ab117e24dc5a489f083571a1c01e827711ae216442f885715161bfc0d54707896a1a6237fc03d09b2112c37d86ff0043008469c46ff90aa00f237dc09b013e14f2376c91f114e21522adcd4712410c4e1cc8cb883c327b445d893310a903b614b8687007a07842ad831310ae2a2c07686aa8ab7156c01e46eb89da14e22adc55b0d3f24dc45f88548cb711f423a80ff01f6125450e4649854a360a2adc68704ee235c42b8a8b0d5617ac2f986f3116624ac42a41e18d0e27ac4f6855b03c21aba2adc8bb12660ae42ad895302e2118c14082e705662a8426583f70a7d156e3248aef0ab5192642c8cb48ab71a1c54a855b03c21aaa2adc2770e2e342449888b911f2156c60e8cb9199a26dc05c825f030a357c5698aa88ab717ac303860313b60f144f14297807a0a5c2ad455d8aee06942e6886503da154c0318207141a1a8426283248ab723fc36e89f113da108618989ab10b2217c42b886115de1f24545873d0ab6145413b8d090b12230449c89010d0e143401c87170b1e157435685fb084226ec05c8b3702721c4c3a98164884300e426c8443087210ec19380c706a6038c1f381390841163e538855f87820d4a2aeccb907ce0e84692455b8626218439e8857151621644d589ed13e224e448088ff0d0e143435786ab057a0aec2fc87130e661d4c287851592ae144e0b88281089e2e72287caef04ee1c5c1f0c16511f50a5e01e83e1052d12be1e289b287c31a1c36e89f113da0c4c42c885f10ae2a2c0d5c1ab0d5a03b62f580ec835713640d5895708c62fa20d5c6a915de20d451d8bc70b1209dc460893912021a1c38b84af13be06540d58c1d1aa20f844dd8d5f16b906ae2728a71078227243218567089606ac209825f017226ea257c4d907c9104e2588ad487cb112c50b4297852e21f457086dd062727c44f6827711ad0a5e34386ab0bd61b744f680ed8be61bcc4ef403d807a06cc37081b300a206d44c386871222236444c897b12b600f44c080ed09b2138c2708af312ea162c1f58297061a1c6437c82030f8221bc434878915161ab42f9897d1afa250c22a8439067a2072186c5fb047a0f9214bc3eb0b16138427184d90d0e244446c889905761c6465689430072080c43787891a4a0d4c1838327087219b42a642038bc606f42f08b68837b129c155869481db01440da89810366261c343897b12b6080c1a1858b07d623fc07686af10fa21fc440878b0f122f1c5ec85e3061a190c44c89110bc20a5c4a183eb0b1634ac5d587110916128434987b512ee312c23081bd11bd0c3634389810d5e178c4408bd912f6080c1f5891111b222642fd85f90446250c1478b311285088e1f58bab193e147c25386ea81db06d44c3895b12f601440d9898104060d0c47f83eb0d0e244444c889b05720a0c11186ab10fa22043c48bd90bc6178414b894308aa033c43680ed02b605b428e80c505fb122c6db429787d6162c01c8d2517560d4c17884a709420c4c3da8710844706d44c382b912b625ec02881b31302080c1a188ff1226226c2f9897d052e088c4a14297850611540678d5710da03b4491816d0189088e34385e30576236448882bd0bf21c6444c82230f120862111c5f312fa17ac1f5858b0072200a10cc8110eea327c5b4420395e6))) (q (ReplayFast.packedGroup 6 0x1f5c0bf430990c21cf415182a5061a02a406f816506121d3a186c8610e7a0a8c15282fd06131fe42f242fd8e5e1d3c064816501bd0b5e10f87a116f6272210fc4c5096227220bfc8390bc903b601e80ed00aa243444a88d512d6087c0bf82d706120bf4226896c86130a9c343885910ae2b8455c8a8b14c6178c35784a90956289c3b742fd96be250423185c685af235444a890d0d0e14344b0845b08b225044b68b5f05fa216416b86ae82ff1a1c0bf830d12da0c242088895121a0a9c43e887b0f162ae43ce8a630bc60a6414d8497095212ac2eb81df12c61bdc38a837312d10c360bf88d5121a0a9c343830d07ce21bc434878b0f362a2c14c829b0e421ab456f813f0bde284c3ae877908da07d413c8261128202b440a43e789b2235444a890d054e298c2f184a90956289c3b78ae107ce199a3b7c6870f3e21f414d872115be04fc509467981722d7c1adca3f04b90c360bf8895121a0a9c34386af10fa21ec3c58ab90f3a298c2f18299092e12a425589630e2a1d8423682790cf225020bfc8d5112a2434343850d061a25b40bf82d710f60c2635685eb0bde17cc4b4830912cd07d60bb81f503d105fe4b08895121a0a9c34386af10fa21ec3c58ab90f3a298c2f182990536122c08785e1095a1c5423787610fca05fc0c4835b04c10c364b088d5112a243415386870a1a0bf4357872115be136416b8859061a21bc434878b0f360a6414d813f0e3a1d7c23682791a1911b66e8825a861b235444a890d08da258c20985c685fb0a9c43e887b0f162ae43ce8a630bc60a6414d85e1021e1bdc38a84ad0e561d8423787e502fe062412d826104f2200a10fc1e112da087c17e876f08862584153866710b22bbc12e80b906190bf626c896b05fa0f9e13c8be912810bf628682fd16ca136415e8895121a298c2f184a90956289c3a78be9087605944a080c701722d7c57380de85fb0a9c4b083e712c2235444a890d0a1a298c2f185e1035a310424e879112c6218c20986650b0e257a10fc96d12d6235444a890d043e0bf43b7c279061b113c4a042fd8d0e199c42c885715722a2c53185e3061a1aaa10fc96d12d61a1c10f827905fa1dbc437886915c22a2c2e386ab0bd617cc37989668edf2504531849712c619e62768be88c7705e40c442fd92da25ac4b082fd10de2b846b945c792be0d362c3866285fb25844b6896b043e09e44a082730572225c17e8a62843f235444a890d054e0d344b0821f04ba02b405c881512810d36153834d07cf21bc3c58ae104b619940c185790b0e2a4c4af434d91aa225448682a70d0e298c2f1830d0d5621f43c58ae104b619940c18e04861b17842fc863b1972199451f8c4080ab00f40f0805485af0a9c3438ab90f3a298c2f1846d0536178408784ac837702e407041ad895a139465c419d8d0e1e7c43e830c80ab03b401e819d0b8e1f7402a81ad100a06ea0d6c7dd035a24d447e88bd054e0b5c23641bb8fba06b449a88fd117a0a9c34381bb10de21a43c5879b1516216c14d872115be26e409f834d142506ee3ee81ad126a23f445e82a70d0e1434539885b0f0e19e20d6c1bb100a06b20ddc2bb057a24d447e88bd0a1a139460e87190e9a112c2278443135225544dc83e7142206ea0d6c2a7035a0b5e437878b08861dba0d6c2bd126a22f4153850d14c6178c2f081ad09561bdc3a9844b089e05944d48955017206e457d8b36835b24d445e850d1372115c22d89a912aa162c01c880080ab171c3ee84d910aa06b42e387dd126a23f445e82a70d0e0b5c27284e708da21bc434878b0f362a2c5298d0905321c84356818500a911b627384e5054e1a1c53185e308da126c24e829b144e1e8c50988830e410b5e2e387dd126a23f445e82a7138e0b5c43788690f16216c12e89b9015a1e8216bc5c70fba24d447e88bd054e1a1c2868a7310b61e1c12e81b9015a0b5a42dc2a70d0e1e6c545829b0e422b7c09f8d84835b171c3ee84d9035a215613a8be912a920b62eb89e4835b171c3ee893511fa22f40d6879110ea298c2f1882d138e13943b2482d891622fc26c8aeb087212041818030835b1f7449a88fd09b20a9c12e80ad10aa139460e882d126a22f466181ac90ab097405689c70f4220b64dc81b905ad1f76153868704ee162446b885910be215c55c8aef0f3a2f1c5458a630bc6290c12d8721188217842eb81850fba0a6458a86ac8fbb31041538a430d0e1aa43b68b6906521ddc2368d6c8b8f0a9c343850d13d623e445c893104ee32d4528885910ae2ae4577879d1516298c62083a30e2a20ec2f3821b061b0a642de86ac8437216455c8a630d0e0e8c577827718821e7415e82bb197213946b785c6833b03b401e821b061a06743ee880584ea15723eec19d10aa110c153876f937219e60dc855d889e25521a6c935117a116c0d6419d854e1a1c13b88d710aa216442b8ab91516298c35786ab17121c8424582bd0be620b40ce8d9906990c3634389eb11f222e44988277196a294442c885715722bbc5458a630d5e1aac62083a319721c54301867885af20544aa421b81da0a9c343803d0a1a0b5c42d86af10fa21ec3b7878b15c22ae43ce8a630bc60a6414d85e10bae086c13b8275126e25542ae8171019e011c4028aeb015a271c1308497030627fc4dc421b821e0a9c521868714a6097446b8183030a) (q (ReplayFast.packedGroup 6 0xa9c15d82bd0c721a1c65a8a5110b2217c42b8ab915de1f245458a6314861c5c52983a30306347c0d680390b1a0e44355858f0b1a0a9c65a885915de09740568ab914c60e8c2458a4310be1f24528842f1b320c1c65c802d06a10e462c680391b5217c42fe85e710761edc3ef83f1189506b6343891911c2268c65c81ad162d007e37281ab0d0e0ff42d3836d063e193432b85eb04a201940b7853f0a7a122c26c882114c50076076803d0dca06dc15c801f0df60074011841308da2e4c42c8ab915de298c245839088db1a7c4aa441384e609dc173817112a90e4615381c784ba02b421540238d3e251a00ec5a707fa1b940d5811b003a010c0b886570a7e094426384c300c9007e0db8275038e007c01188bf114e10c42458b3b06e714c453141c784ea0dcc3c88863038e199c4dc41c7807a03b437280d3036e0dcc3c8887514c6122c343839110c61e1c54582750c72143423687e3082600e421580ad1ac22b342f285790cca071c45e88fd126a271c24e85c68bcb0ae428a854e8b8f0e8c3438715035a20ec35585bb0bcd14563c7873d166e056c67882e888db06dc3c8887514c6122c21580ad036e1e4443a8a6310c61e3c39e8275057a00f42868413015300e413a8b3701c204540b280a90e5a1d32209c66713510f9e21e83d7110d0f864d489a30787160c33243918dca0ff42d38cf30cad0dce01e80ed0dca06ac13a81b7054e0ae42868a531486342412e8183015a21041898d1f085610b426384c300ca094417485290a66194c21c83d9110d0c4e13a868713722474472899d0b1a00e4333885910be215c10d8ab90f922a2c3558a63100236a43b241b781da00f40db80de8613116453641b78dbe370a0d7c6df19ad037e076803d01be06bc15081b713e209dc22189bb0cf2113c4ab41b7836e24dc45f86d916910b5e1918bee836f06dc13b82a1196a2164577825d01662bd412d818514de2a5452886d905760af434382b30d32122c25a83650996222444688ab196e13940be4295812e02441aa8918836f06dc568424389ca1aaa0dbc4c5099212d41b288a7154106be15e82b90a1a0c244808939118227c416b8277196a294442c885f10ae218454a8aef0f9228ec545873d0e2e110c4dd80b904be061412182950306230449c89010d0e347c70289df162e181c1e08567089606bc4d5868706a60d44538831281bf03b4343803d01be06dc45f893713e21b6418482a1154213241fd85350a7e136416f81710ca625542f58ac5037106de15c8277036e0a8433c83731276255c372804782e20a04175820b056e04bc095853f01e20ff402343738db206ac13b82a10cf22b442648aa1003a007c44982fd82e20a0407841b784ee0ae40db867906120b5a0dbc277057a0ae428682a505460c2448088c105ae02e465a885910ae218454a8aef15161cf412f81850486122c0db4295997230741cf8d5f083d090e05c8d371552357c17e41b785720b5c05c825f030a060c37286871a3e277c0db86ab09b214d429c83fd02b62cdc4d541b7918224e44808607197230746af8ad3036d0606202847681bf03b406f88bf126e27c45aa89b881bf03b401e80df06e6136413b8181061a090c68d8664848724e448084d904ee0aec15e850d10b22184577873d04ba02b43d089c909ca1c4c3998753198610b44ab83210e2e0f844d5418185760af415c8687054a0a8c150818104ee18e4286817f127224ec16b80d30086046c4d5858d0072199442f885710c21dc43e48a8b0e7a163c38980790ea61e140b2824301ca095c63d40df81da00f406f8939061a247206fc0ed007a037c14a83738dda26ea14ac2b901da00f414a830d11861b941b9895702e20a04175820b056e131c6db437384ee24ec48082bb057a1a1c28680d30086046c4d5858d0072199442c885f10ae218457787c915161cf438b86ab07861c4c399875307c10c3636c8a60852b0ae414a817f05af255c372869e852b32d406982770d0e216442f885715de1f24545825d0d5602b42f5817f118624ec02186e5023610ac21689ab098e130c183858d00720d545a38064843f0944329411b87fa29a206fc2a10302087c08d80de843f23040bf88a483032404472817f8db2299206fccb505720a8406f821f0d0e21f435587fb052a0a8c152827710b22bbc0bf8181183a32e43938391081a102c05f8b4516e1060630383bf08f2122c0c0834311fe2dec28a417f81be05fa10fc9bb12921b6434f417f854205fc1a1830911fe145206fc0df19690606184830c82ff0dcc10f83e681bf1a1c43e86ab0ff60a4c14a82a3054a0aec15e863910b2215c4308aef0e7a037c0bf8c1d19721be442183910cba10342058b71030a1c7c2a8860b06e20e8c23c417f8d0e21f435585eb0ff60a5415082bd0c060efc23e8479081a102c245817f015a10ac4dd89b50db206020bfc2a504ee143412f818516e20bf206fc6870d560a9415082bb057a14341b9817f183a1c4c3fc87330ea6059416b86870d560a8c13b82bd0c72037a1f3cb7b1392104c4d540df90b2218439e80df019202a43f485bb0bc905fe1b982a102fe0b5e05682d686e726ec4d786d90e0d05fe31c817e861b277c5fd89aa86131b6434d417f8c06181c42c8277057a1a1c286830902fe1fa2184c50d061105fe42c8aef04be0614151830d0012) (ReplayFast.packedGroup 6 0x296c04c8512959b12ac34a4ac589520c3c20d4abf8136026402c80c501e1069e0d38270954f15342a981d10b6d286e04e80990af215ec2c48a1a94b72a9c49b86e314b52ace58787b6954f242c03d807d00fe32f433c8a6b179a24ea550c681122d29ae36e8a6a953b0e242404a978bf6284a53fc597140d29ae535869894eb15842b38545033529ce04f809b09da14da535c4b506c919e613c867894d3057c28d4a658d961af2530c0d90a35296e22681aa832708f40c981c494a3189c36246ff842e1bfa521c6950bc20aac5b44a3f888e10a251cc40b193928ce2028a0e945f0ff422b85348f4f0a9c15682bf0f4e2da2516c6cb0c561452511c6db04a6195a50bc4b1083128461fe86e50a7d206e485800f103527fe2f6897e92470d8c5a140478c3e15c2010c021008d23ee0108abe87c300841f048f780423482473c02119fd020e0108082810300840404031804200c2471c02111cd021601080848067008401948df804231c201ac0210069234e01088e2919b008460444cb8042132a464c02116a9231e0108aa09187008463448bf804228b245bc0211465019601080649167008401880351166004445b848b098a213445f884b114e198c4308bd90882295c26c8bab103d22fe45b8c13099a008436b8c9a916f1a6445b86a091770e9c1c548a7804200cc01a85790af6229a45bc02105a60b7447348b38042304c5aa48af8242041a455c20503d9229e2ba8818913715ec58f4897825205ca1dbcc0d0cc902a61db80a8912b065c6a6856291270b14447c27f04e12236588841e86131b8c18443b38766294a444c59d1611220e1a0844090bb00e442e487590ea069a43cc22705d506de16281b690eb08d460c486d8bfa303a431c3f50c992176195835090b71b2436048558af22c82421c6cd0ce520e636b8672904312041ed85ca900b04dc09c86ae90071b1432286c09003033c2278aea87e313fc5ed43b5876a0fc23fcc30b14391f7633e884e8faf125c33f86948f6f101424b841c8f4b0fac32147a38942298a3d0c44908591de61e085608edf16a4326472f830e368a396c5ef181d1c7e3578adf01411c1e258842e8df7180c38c46ed81460402375c4bb085d1b660fb84ac8627101418942b18dee1e9415842038d02080a189c0b906251a7e3f188568d3b08ac12a464b8d0e0af4622460b88a610ea2f2c40516b9173e36e869c8b8f067c16082708b1f058429043df86d20f7c1b6455d8c3a145616586be88db1f8c4344419888610aa1f0c69b0d32153c0978af88653101467041ad805a289c0d64313854e125c12e8a970839086e3668af0836f1b4c62641ad878202a60a28a12814f02bc12e40238dc2370a00fc541144500760db80ed007a0074372801f00461572023c00f0061008e49a88bd054e0af4343850d04ea008c05c81b90f0e1e3c3c8879b0e7a21d45318497095212ac22589a900722cdc07081650e9a1d3c3a08a27014e353a011c4431371007e15382bb057a1a1c65a885915722bbc5318a43003e008c20c849708c60ca448c88e11add008e22784431291007e34382a7196a21645778a4310ae2a2c52882770a1a19e405483fd08ae169c326891d11ca17ac10d86aa803b03b401e81b70d1e007437281ab0572007c011804712a9008e00f80ed007a06dc347801d0dca0ae401181ad11fe0ca41898946835b09dc2e3402384ee007c076803d036e1a3c00e86e5054e0ae401188ff07c206b4437878b15c209745c980ad05fa251a1f0c94906270a040b882eb01e2082c0e341ad84ee1a3c0d6879110c62e4c4a383e1050205c468f80f1041a071e09582b6835b298c153848b04ee071a011c0ed007a1a3c37283fd0b1e21bc3c58a530306008c4a4828102e20bac29f811b841604bc15b40238b4e2a4a00fc0ed007a06dc37281ab054e034c13a8043004619e405c81b9117e1e3c3c8873d10ea298c00f848b092e26a44e38b3702b61baa011c0ed007a06dc00e86e50356034c0218275054e008c4dc811b135200e40d6886f0f161e24529825d0306061405680af0625104e2728b16862724d447e88bd085a0c1c68f89dd0b0a0d44196832b0b9d06b606981ad1371008e076803d036e143401180a8835b298c245842b0256030a054c1ad14a22294189402381da00f437281ab01a6010c08d88a7003f03b400f803c803b06dc076803d003a104c05482b908da0aec15e82b90d0e32d420c84630045106642c8ab914c6125c1538aef148623444848d6e81530a9c15e82b90a1a09d433c80b903721e3c3c886e5153a1cf443a8a630916125c4e3844b135213b459b85150152056c20f82e90a760c1c32585548827007415c80ed007a104c20c846d8dca11b220cc1b7057203b401e85e500470ca43728022865309dc15382bb057a1a1c5c9858d10b2217c5288af515722bbc3ce87c914c6290c12e84970952105420c87e9052a364c19485c10539179613b81b70b8f2d942c7c03d01da1b940d583fd14c6122c29f81711126010c00f4413803a10440db82a7057203b401e80d304ea19e405c81b9117e24dc3c7879100861b9439e887514c6122c24b89c7003e26a459b851502b60ba429f853904960fd41fd864b09e2003c1c8c3250aa900760db80ed007a007415c86e50722110c37d43918a1a110c4dc88a514a2112c18941ad84ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ea52dc04718360f8250dc3d106060e2a506c0470702019425b8105090527fe2d18a5c927f18ac362493b829a041a49bc5fd12fd0d9e0208366926705c429e492f8bae25fa376c47b08ea04fc376461b8c361af21e4c25105d90e961e483a4925700f44b94927834a15ca1dfc7e910f61aca1bbca8b0f5e1abc3558475044a0efc1bb438d87520e3248fc4890902048c083491b80be135a010c0470041245e4c089ff12f9244e61f89b1092e26fa487c22f0b9923de16588f69217141c31286bc91ef189c35f48d3846e18c2465c047001e2142458c04103b9222e11a882690d7034421d4827808e23da32dc68d0cb501560d4805481db1a94076462f808e047c032462d8c5a022c31748198cf6371232dc4050cb5037e35280de8f4f0abc3d3401d8352007202ac6a500a91c163438e0e8b8b1a042e246e98d022b2a027c6a5009d1a463418cd48aa300ac2a8465581262f922f8c8b10be106f634081bc872b1a341ca45c78d1232ca209c3db18ed0f2e2c68c7a869315045c040a9812e02a2119c685082506ce30f8576835709fc2e3409f83f20d2204ec22d03d9026e1e88a5a81330da41e5836c811f011c007881880ff011c00788d280fb25b40d189dc80f7011c119405d831e154a02dc73f0fe9011e02389370506011c04d8936808f011c48d808f121e16bc02e805b123d0176023891b00fe01f403d8cbd0822027c047890f008e246c2d781ab12762f0c499807f00fa01ec65e809d013209fc50d81dd0cd6060c42c8aef04b60a8402e41ab8356249c2508c07036506d60c183070aa906ce2088047123601fc03e807b197a199c04fc27304f2027c485408f811e06a45cc854e811f06a433081ab011e06ca02ec05d0d41023e023891b0b4e24cc03f807d00f632f413b88d710b22bbc55c808f1276245c03f807d00f632f4023891b0356249c1538a63078e0974245891f015a0c8421741b38366245a04fc453157d026e0238bb11235016e0238bf680b31374355888117b20142023cc13008e016403e805b0602026c37086d7126624ec2eb8bbf125d026e04d804700b201f402d807f10d6027c50686350b26153c564818e813f06ac493804710d624cc1f5805905fe026c183807d00fe18cc665892b013e15f41aa8af1158e2f84485409f925e24cc3e18a8b166e1ba204dcb9b008f011c489405189ba124428b4047926e011c49d808f00a224cc04d834c80a324ec0d5809f013a1b6c32b85a900a2245a04dc857151624ec03e805b166e026c2f581be8137215c545893b011e24ec49f8b370c7206ac48b80510d0e1aac59781b4811f01745224047926e06ac49388cb013e027404d808f00fa222c54b804712661b4432a8b590ca6195c413866b0bd61c1430785a91256216442f892f121e2ae45778a3b0bbe19f42ee81950ac231241958b6914420b1457d82e915f2242a023c0590bae24bc02385eb141a304a023c5870356249c1f58059060e175c4978acf10be1f241a5835514762f1c42c8aef15c2178c2f0808f11162a845dc8693094e1a4410c8715144e190c3b087850e12011c120827718ad2a862eb892f0b0e178c2f081ab124e0fac567885910be2ae45778bc70f9228ec3218b1f1542312258fc5870356249c1f58059060e0d2c1e0832706aa232c047807d00f6222c03f871516d2289c3b087850e12011c38c824109be34943d6890b019e2a22023c3270b0e08f410a890f007609e458f892b0b2e011a58fc8cb11160cac2b1854503122884568c0af04bd2a5e0d58927126e232c047888b127e19ec567885910be215c5708ab9178e2a2c6248ad112660fac2f085e30b0e2b6c54b8b6909c61c641b2c6ff06c92b4649b8ad1163e24fc0d5804f122d2c7e0d58927127e2b3c42b8a8b0cf6027c04e807d00f601fc2d486510bd61aac5e7805d09b22ce2568c58d0b02243c597892a836b01f403f893f0c6a2b442e540598a9a016449985a903692bee0678281034d06d65cc855280b3016449b85ad00fe01f403d8cbd03562e6c0da891680b315e458f887d166224ec2eb892f0bc617840d5892707d60d0c43e8b31127618e403e805b167624fc0df8661013a026c02d80590c3e2a9c57d86b717812cee02e81ab124e01f403d807f152e136426e8b398f5a30442414a978356249c43e867b15b62044465808f11161dd428f86ab144e201454b4adb89c22b6a598c1ab0c72017403e807f0d1e291459b8b310c6a245c2cb8050966f0174522893f0356249c03e807b00b201fc4978b8909ba13643d6810709052cc603e805b037d2cbe04e80990b2e2d4258ac4e1162d2c4e148867696231b346544b0f8606172a57dc09d0136016c02c82b705d92be615080a695eb2b8c3564ad18356249c03e807b00fe137456887ac95bb0e8c1ce852095a30e246094a5b86060d021b2c5fb0c8506ae1b28a5b123e06ac48d845715a929ce1438c1e94d7127424d8a26835706ac369893f0dca24cc371893714d624ec33d834d10ae2a2c04d8365013e296c48f84430a6e136435586af0bf617e403d807d00fe29cc3d6885915722b4415e891695a700e40a04ad194d624ec0d586d3127e19ec37289331196023c445871915a2232c04787aa95a3178c3b28a428357296c48f844303550d9652d891f09620d9232ac09f013a1952567c09d0132198c2bc8b3c94b7) (q (ReplayFast.packedGroup 6 0x276c2fe89e2952f13fc21c46b982a60082132ca9704ca243c63886b90826055c0074c71952e248c132890f18e2055c6694923884a248a638c265152e31c4212890f05863332637c03d15411aee4cb8a6313051ae61c48c6e84cb3484132815709fa0b040074675807a263c5d5898886b312dc03242659a422a5c1ac8321084a09942c984fd0682326a132c265152e0d6425d8d2102ae33f2132ca9706b22cfc21283210962348424586b90a0632cc35d82650ce91aee35d86b9043e348a69ccd3516a9348e0ab84d90596207c4268b3b177200421acca971686248c1ac8c9a9a432a5c6918d209a6b298c4974d2f8b5a33ea475c99311d62662546cc73007a264c4c8899712ba266c4b989890bfa09dc3568a8d172534866908a969a5b175c4c94c719686248c6384d2b931626f407689769a53175c41b4d21810a34825e2c2371789348e1808c6e9a43233c6374d1b8dae2bc264dc26b087931be2448123029e041a5acca8d18cd2a5e68d832318ea346c18d8c6f16b2243c54b841315420ae42bc88510d02348441f8cbd193616b4184804e9a43346c6378b59063613fc54bc90f0572120c24080f3020e0e1c3ff805f02422a5c35085cd10a217ac3408d21107e32f43b5879d10f6319a690c031006a2a2268dcb59121e15e469081570826003c68e831f0b56346c63a88ca9a37055c0078aa109b20ae434084ff1a3534865ac8a9d1a3a0d8c1ac8031087d3476687832500c6156264dc83f09b2326a68dc84b189a20fa64dc6af1642212a5accb59193534664368991054e067267bc69509423082674cce913e9338e67789f499370b1464d8d190b4a16b467182c109da13f467b88ca9a330b1464d8cfd19c5345e319807e99fb13641608c73057215e427684fd177e003c55088cb167620743318cfd0b52013a688cd17130d343e1d38301064934363318d0b932e27cc683c0ed1305341642b8a8b0d5a33ba681c29b132d33fe4cc89f501da261267ec85715161abc6774015802a224264dc089119e326a67dcc8f19ef33c4679c92f01da2d52678c03d133533be4f48ce98bae27ba671c481119e0c040424cd999b2121249bc93712f9336608f842a99ab1b845364cd389fa333e00788de999b10ec662c4391977008419d8034996f279c2fe89de99670d841d583fe996322bc3504cab99561a1c34189929957266c34589e898e731cc4cc868b13cd329e41689f098df055c0a784828cfb19f46374ca5920e1a1c4cc490f846e243a637cc6f13e9327637286529937055c0a78484823f047c0834c8f807a2662646ca8b10d9322e2eb89f0991322343314c818a82158a63ec9b50a8226ca63dc5d7139d31d646386a098e30d6421c4b6d93ea279c5b689de98df19ec34189e698d737044f24c6993de276c5b689e298af31bc4a84c4f8d062db233ec67b0cfa27a2416c82d13d5313659086ae988b2614497c92f130130fe0308063056d24ce3728932987b09e45764c338286038a300c1970c02158a60cc24718270b041754c1184a616740ed47d9885e02b43ec4b2787fa2c9a606c8870871302e30f86c49813165c2b94c0781f632aa601c5090a0e209a5fec9650b1227425aac99311d7175c4ca46b784de142428386b70d6a01fc0d2c1a5173615da35bc26f0a0e142435b86bf059601fa35bc26f09fe141c28484f509b218ac30a8a4911162d5465e8b310022213445382770aea19ac4308bd90b2a207c5d5848b11d61a64465426f965209bc3628b9117361102137c2cb059a1adc5cd807f010a2f84137857697ef033c140827097eb10b447980c297cb033c661828516aa2f8e0cf8270866b168c19a8a06979b0a145e64be1801e0cec5804bcd859a2f2e0658270972303445c84bc19782275a5e4c5d713e92f0e19e85769783148c4fa4bbf801e20fa5dec6230c4200825ddc75f0e2115be28480d10ade11025d4c6150da21b0a5cec3890ab12e6e19e8034876b0d441da83548ebb1894362418b8eba178c0c5412580c20494200853695cf09ec01c866b15ce03825ccc20904a92e46314862b004103be47f80ee96032d542204a0d89e2283228ecb010a392e3611382548df7181437d4a238b3a288a5c3c49708f52e06143804296f7111c21c4b79850e19da5bbc68b0d12263249fc2cb127d05a60b482cd019605625b6c5fd17522dfa535c6d7008d1d9642c8ab9054e1c1453142438d1a216442b8ab915161c8453587650bf2090a3b2c2bd0bc61a343b28719148529ae42b8a8b0e42216455c85e30d1a1abc56f84e70e32284c5358a4296d71b2c0234b5b8d361b2c01e4b598d420b4c34c4b3d8a822cf25abc62b0d7d2a1e1b88a2891f711ac4778a86808f011c47d43e1808e0f82473c04711cd003e023800e96ab011c64048cd808e2332265c04709952d060238b409193011c4644b49808e34ea291c0470a45231e02388c69187011c46148bf808e22fa524c0471491010e0238042808b011c0224a47808e291a032c04700c90ac610082b0968f0a145ce4b3f808e12f425c8064967b1a7c5044b3b808e2cfa59cc0470a06141459f4b37808e019445f837d09012cc6023800f10152cbe2eb89d8963f0f5457cc48915121204567c1231275130e02384c3098e0192565cabf13ea19fc4e54abf8cf61a144e44aa1808e003c3ff4a97845e07b252ec0470dae) (ReplayFast.packedGroup 6 0x7401e82a710da13b443d84830f3a03cc68146d998e611ac36c891112e625fc4be803d0a1a198c322c85f10ae28ec54586448db3198c639846b10b2217c42b8ae115722bbc3ce8a3b1516346401e8a630a1a0e8c64686d9121a19144b446d9854e007441a827710da319c3578adf14de310449688f50db1346642b8a8b10be28ec42c8ae1113a24544c4899112ba264c6b582770bfa34641a4856d064e0f0419584d9028a154422087dd018e033c0528ae7128932364b38d7f13b11e9e13a80e08a63122c3d389f3133627d44b8898714c609dc29847a78f4e277c4f8899913ce25bc4c280df04ee299c43647a789161e9c4ee89e50d7625b44c1899710d2007464647a7891611ac331885910be215c5708ab914762a2c54687a712ce27644be89911aff007468c47a798e61e9c488897312fe00f428686448f4f0a9c44e891512ba264c13b85fd0c8a15042ee860110da15b427187a69afb31c4356461b967e120a281c5030c3535561b785c89a770e2418285cb1a5f0f646b74cb386660c12658c32717452cb64f38ba313d92cae465885107062caa1acc4b306b12bfe2278932923711040668468915f026c2204883801e008444146b5870e18442e5467d855a1a52337c66f088119d6031891a8cdf033c23446459aaa21b2200c9dd069227920f6c9ad13ae1e944f741cb84fe0baa08ec1ed0602072c08e82ff0912048c49d8440863326c41f5899c84cf1b4c5944265840e174a0e5c1cb0b5613f427f84ed0396099408e847f09b2122c2c985ad1ade32ac6788d7711022f6433a8d6884cb16940e5c31909fe04740e581ed04ca12d426c848b19560c5c13385971a1633c401e8d6913122ee44c742678af2099c4e989eb135227cc5d58aff1aed099e133866310ae2a2c6bb89d7177226b2133c64513dd099646181cb863213640e584ff19c609942cb8cf284cb338c33e85790d69072e276831903da35cc08e83af0396135c097812900be09940f78266863307b408e847f1a9235ca0e5c31b03d904760f68301115e12040f683011af2072c132811d1a761b341418cb2823b32c40f683011af2072c1328d2f1ae60c0418b83190116100424386e3165a32cc08e866f0a7d35ce27e8501001d35c61ed86329a1b35cc4e74cb382422cb2658c5a5039707b4180848103da0c040e588af890e01bc65846b5994e19165908d76839707b418082651af21914659830100de140c0078487165a017c0f7811d115e072c17f83171ae216da0e5c1cb048e1ad2659c64509de140c65981ed060201bc64d800e8c8b07b41808d7904ca191262cc25304fe0b8a322c301090e2cb402f81ef023a01bc45784d90af20c5c3228d7d0b2e338c6868d6918b2358a6bec62d0b6e13f400781cb848e0b8c0e582388c8b0c042438b2d00be07bc08e806f115e13f4007826784960ba4171864504ce08e26b8c62b1ae135ee3b3819a9af301bc4108d49001d2db633e8b6c9aef31c43554c9b8c3a1b4464d4d758d0615b26b6cd6d136d35ce25089b49adf172c6a486349a9733f42154d478be6159a282c089023d07b60f685050b4a16b440e492385061f1a282c1ed04ca1b3453686cd124619bc2828d470242121a282c66d0cde1b0435f8d4b0a0a140c3138d169adb27b425089d09a8f121c037810683db07b449188de99b30c9c1a44a8d920e1a52172c27f05c9212e54b8c2706c30f641a041ed83da1a841b183611a1e121c03788ae86c70c8c4634361863e231a0f6c36106c616442d485a7109607b42bc8d6d19b200f454688dd122a265c4c9895d131e26444cd897304ee17f42a08cb51a8e217c0a284e1147618043d54d6d8af235b426c84ed007a33c44cb899312ba26444b982770bfa351a6b6c32500c2343c08384849aab17f41a48b7f0d5600b411083c1028a028268bc827004209c2541c6631506349266cc4ed0886336446783d1087133ce6798cfe86c7212c0f6836104ca0d8c68b8d54976b13645da4d178106021468b436386c6237a6adc0151ab535ae4c98b7f132135a64ca80ed1301358e4c980ed12fd35664cc898f0942262a425c1ed1095353e0a6844090970224467806e83db20841b08d590b52099404081ed007a020c55041ed90421b9442585cd1a9e120c0f6821f040e094429682e8909717ac3098aa1177e232c5988cbd10961a0413b801d14f9353e6a7810690430e1c4104d5984ca358c6aa83611ab1358e1b085af1039357610582b69ab731042564d598b2e20726aacd1d0b6d207641f87ff01da207269dc483090e140c4674d21853a286614c813d02050d861f8836083f707ec32141e9853a0a6c10e81e88e371a04690436181021c6c1b08d3b0642099427f8a189a3b09fc4714a1994321b14605888b0c4e16dc010888e8e3734ec30782651aa90486090871a8d6b1ad417443619a3a13bc24084831a1e0d8c1b085371aaf04740834d558da21afa6a8c9cf003e27326a7c05f03d9347669d8d1d0b5e20744288853109a1ffc425880b04ee0f1a69dc26509fe34ea6a5c8cf1a46140c3614c8999120464600469f8d3e198a1adc35b0cc935262e582310ba5351e652856c9a87021c31a4d41932a298c4c04d3f83d6173269dc6c50902348e1ea88ce9a430a9c14e41ed810607b267ec481090e33360a8811e9937092c3294c7198e217cc2f789d898e3))) (q (ReplayFast.packedGroup 6 0x2ae44018d3891872e1435c8565163e18c41158235010e234c08e8b2b167e12f42d78cc304fe01140b988c305c52c7e5c280610c370f6458f45658c3604742b24a1f953a19d633a8b9c8acb1594018835c92372e742a9884b840a287a30dc061023a1ae42db861b170a189c31283b700c2220c4578b9d0682246c425461b876e186a5c2c7ed00c1200e6b685d7100512e625c84bd088a0d7454b893b06662e12615c2c7185533ce12682e29967187416386c2991b0b3459d41478a76051c6ab46b980c2323435c4aa1997a0a9c5504c8d8da20182322c6810c893226241842f029e047a307c6c90c1d30ce16682cb0a062cea345c68b0fc52b7e3688b288d7313fc35c8c32900734344f346b995be0d7428188030c3a1ae2619c4ff15be140c401861d115e220a615c2cd119522be27f8153029e12241ae88ae969305bc29d4b3785160baa595c483023e10ba307c60f0d792c9e1c48d7895bf13fc35e463d854209721c7c5f70c7a0e3c5094ad999fa10ba566c97304f22512553c6870fd1236e25f86989187083410581d283ef1abc56f81f690ab029405f48219a021f8a40ec2bd0d651d8e15986a28eb3003c4264707987a02e456c88588cd71a0c615462f812e024c290461b967e186c24083810c5e10ba316c98f14c625ea2b2c38919650fbe3ed83ee88031a1c4c741c19a9a319c10b822103810de6016802b0ac90be61578acc83db0f0417c832e83931b940b88b2682fb0ff4225853482bb031c07140f5951635da06fc9910bfa264a030c06101be04745a486dd01ea154c0e48cf081eb018406f88c313de27844f485ed16921b744eb89f3120a231449e8579130e266c6558cf1035216bc4d683eb0cc6216442f88610f3a2f1c51d8bd90bb207b40fd8ba3003e0cb410a82410f021e0c38c8a27054a03d40ae829b028a147a030c11d01be01842a9817d039306342ac88bf03630e0463a417d823a01842a981b11a7621942e685d3070e020c31a40618362037c08e857908d632ac638817d13ba27ac4cb89e50a822d2436e89d3039206a42d789a907d6018443e887b10fe2e9c4178bc708022dfc2ec864303f60cac196821504821e043b187cf03360de40f385c880c331c46558d770d5a136415c8d1d0aa6063445f8b3700c231d20e4c17d0362342a0bec17d0362037c65588551afa35dc15c84d9023a18b435082b50cd607242a9466b911e24ec241462d917e0ede0c6855282fb06c406f857916422d2436e8cab1aee13640be86a1056a0acc59b826d807a1ffa0beccab1aee35f40a28c71091622fc25d81f31ad234ac6b1803d113a237448a899112e625744c7854104ee235c56d885910be34dc54a8a3b1ad615840ca86010aa205f420382f1191106c646180df81be06c4671811d1a7620fa0f7c4ab09522da20d8c26d04fe06c40f789f101be04741db887b15721aec2458d3b1042020459d890f11c50ede13681ef0362277406f89eb0be6329408e862d0d5909b60d8899701be341a0f7c1b101be329a0d8c0df03de09b42d783b7036200f21aec44106ba10ea136c5790cc6037c0f785b7076e0474652826d0c5b0ae469d8d1c8a632bbc38343b7823a34ec3ff426d90ae2a2c3568d651a2a2b8415385308473345c1c188e283df037c652862d19e615e42d788eb03de06a46388239120224e44ef89ab130a27b413c8957100227541f589fb10be215c5e38a8b03f6190c390864b15b6305a11cc0df194a18b4679857911d607bc13986630b5e31c4316811d10b2215c6828ab90f3a2a2c15c8d351aee122c26c84810906026c079869311c6110414e8553070609b406881df039e08e444141ef98e215e4332885715161ab415c885915de16bc08e8553154e060c0c681c9039e07bc138823901a22cac529892e8363112c27684390666207206fc0df13ea266c2d4811d130e0a9c2a989f312e2261c13b857903060eda06fcca5036216a408e80df13e2265c01e8983132e0a9c4b6801d0a621e2c33547079406294a335c80112aa09d40dc825d137202b438345318f3e21f414c87590d59037e0d885a70b5204742bc80de8287050c2984645854e0a6206fcca508d61914480893913be26644b789ab130a323c06f82770a1a1994400885710c2255c545873d00721ab43578adf0c1202844028c328c8b11ac322892912ce25f44c882a704ee00f4332850d10022164430894f15722bbc39e867914c634241d18d5a8c8b32942358645007a1434276880111b619ac2f585cb0712026c50bc0310881236e4ad8941054e09e41ad8679015a285c4b0466b8db2199442b8a8b0d5a007433589748db309dc13d89428cd70aec15e801d122223644a1827b007219ac2b6885f10ae02843e48a8b0db11916322897312ba09dc33288571516217c3e487711312245446e8ca50ada1ab426c82b911b6263c6468945019e110404d8d4915f53236270814504ee199442f87710072042c3d548db828a245446e846b0a1a20044a280390216028436cca71065a0d4a085c197021519162f588da8a6304e407141b18af216a42d3846b0a6224f446289e113e6266c67889f513d225c44c382a70a1a09dc1ad866510b22ae457787dd14c620d420a8c41036114c6639846b0a6224e44ef89f113ce25bc4c28c8f04ee143432286648a6314c463986d913ba27944b68983132e) (q (ReplayFast.packedGroup 6 0x2dd64e6858113410c6618c89b696ab140c4d1858713b5083e127820e871b0e342444aad850a0104124426b84d60c8427f826b19820d742a643d1831a07521c6c3d106060e32461c4b911852a761458c64913f35cc4c8439f82be227a1ccc39f0732145a461c14f0d8909ae5aa84ff04d6230c1ae8d6b0c4a2ab4441414d953a120c1a0814d15112ab60688aad16e7221c2a642038e32080a5aac4ff04d62b7e31385648f67077c690426b89fe099c135466f88b61eca281c57b0b02269a135ca9704d62dd4164cca7152e19ba0aec327068a0572135cadf167e07cc25d848b09fe230c401835d089201145b9826b16aa1b4436085030592220a135cd3910de2b84331866704d609cc615c24d18b52dce4ef88c1127224044ea89ab13ce26144cc8957187a09e442c885f10c22bbc5e38a3b17b21c5c5b989ed0da21b042818c2a96e716041f585ed177217643d28ba3003e14845138215065a04e45094b2b87ba2dca56fcb2b09fe2b7a595c4ff0902348c46184ff165612e46444d239a461fb2646c57b191935ce4be82a713bd356e1738d4f9aba0baa646c58713452dd63658b749187230c27f8d5a918713fc6b58d4f1ae632342a688c3084a10ea6b9cd6b09fe15ac5c884409a9f12042418d2316562e6c6a74d6b89fe1fb26adc61f1816318c49f807f859201fa646cc8d1959322664486c490ef059c43b4d5788c231426a6c11d0ced2a5e27f8a969a870b1414181a69a771b3453b43258a9e15340c78063064934de4c489950b162572571c67b15c61aaa69ac22b044e15ca68bc9a70bde26922ccc5991a2900ce01980350ae92b2636b8ac89837306c0324d05801e285a1e9c3d313ad33ee2ba888b0ae132361ea83d10ae131be2b983d90ae908e611684ed04712bd633d8af498a30a4460f422d845a13fc11c48678496193a116caf30046297411682390a0213f467d8283183e2b1c2d68455086a01140d58d17104e3412116caf30459100e05c8260845b0a0c11c850109fa100c628811d18de020c160838910ce10dc1164c51804608e427e8c8c845b09c411682350ba9100e0118283047213f460f85ad086a06ac31a8c51080522d645a88f5125a28a250bc035142d16c614686e10b61100e6b983250a990926124819f03b50eae05c80e486d30dac1b483ab080509ae13589db12ce162c4d1438d89120e34241415d82ba11020b9cc55117d049e093817285ef0bdc34a4d1983da15a268ac6e114ed30de2d58c3699cb154c08e854e8f4b15f43d24ca5860e0d42251c4a31867058428d4b398d021a1c4fa466f8da230cc2818b390cde3292619c6d11865334e372824b0c26193a5f1c28517c532366468d6e9967008c4ca4ca58c3a1afa40fc00f103d328647b895098e709340c688b0986730cc3604c218176128c20e470f81761072302c6050e1d18ae2f1862a983314046694b878a1a013a52dc5a714b5290e2028b868cdb18e433643b999420ee21bbc68506ed18ae3408a42803b1a9400e41a58c560692573c58d15cd0496096812490bb161442e41998a8a0662300c5410c012ac63428ab0970f19fc5c34af989fe2be2473c8e719c919b62ab866c8ed71a043b5416989f605a260bc27f183120562278814968b09dc5a247638db61d8a5aac6d11965287e3528ca491770c0445d446d89421a042368a6291630a2c45841998bee06642b148db8bea284a41fc0a303d108e641f86d7047120fe1ae8a7687ff195c63083fe85ab0974345878684d3236c1f0423986ba08e4226867704d210ea11cc283047109ae13585850afa25aa135c9a70afe257a11cc35d0ce62ec442186e105aa338c638883f18e626644ef8901127227544c289ed1356323c4f383eb0afa015411c8c7114762e9c43f88471aee192c390864303f6138460b42398cee11545d880451746320419381910882076c13588c301a2091c11c483f86ba19cc37082d50cee1154610883f18f6274241fcd1516a90b561ae86730dc2210c33b84551762011450f803311c60b540ed883e9a2b12844978d39054e21bc3f7878b18ae02e413081b5084530861ae86730dc2308450f88529a1b079c5b74d07875e1532682c2d503b532b6467854c991b343c2a64c8b8a9e15346878b859a9222ac2e94b7d841a0192589c4551625234e1d6865686bb234c52e835c963f00f44c8465f8cbe106a469c35d152e234a48dc8470c85234e1ae811d11a6111c6568bf491a70d742d685ab1236234c41fc92b107e013c67d8a1f0ffd20fe6718a1f107d0fc61f8835c95d735a44f74acf93da17cc4fa48af8112350a336cc710bda27a21f8c8030cda1b041f886bd115e242c11b8882952f1b34594491b8b4a0d72401c8030875234e2268aeb100710e404d88c28d73082410682e887e31af4360861b11a50d7635c835d13d6200c4f283f11915230e2408acf0911200e030835d023a2e1431286271676246c040466f858e32322b2c2cb0d890d761ae83f187e2018225cc089010e18c21aec06104ce12e435c8b850aca19bc2db85eb0af20d74063866310b2217c4308aef100628ec39e89df137625bc4f38c81019e261436c8957175a02e45be44b9970a1ae42b28b1f0c62021c33785b7023a018425c8b2a8cdf159435c80610af216bc461866310be28ec68289ed13be279c5d183270cde2a5a682c8591007) (ReplayFast.packedGroup 6 0x3c29fc3f5089e14fa1e4c2b307910c460b882c316960c42465c24b1825229e27c8b28911b05c4231853e873f146c1cf851690a3242c47b8b67001d0996428826486d311442d58bb306721bcc1e783689107137467344fb89ba2e2227cc4f909f5214e232813a86af1b5c56342658d361a640978065041a09941ab45a18b422c4a428c699109f29341d78c3489f713ec007483d850a2f2a40fc6110c26003a037ca0d00dd206e2e683d50ba5202e3108a588c57122c3158c788fff12344e542918522115460f47f98a12003a101c4e3040501464de89b1135e0c6402840b7880a1edc20d8ac5016e02c43fc46098c120aec35647658dca2d223acc543195d1cd619e843909e603de21e80f7087118ce4ac85ef12a118664d084dd1359182e3108623001d15ce0e782ec810b15cc63786328107321c355408181020214041800e87c3218c007439982e2118c54e43719372125c4e3436b8c32185c0074331888610e2188c6dd118e0b9a166c9f115c627ca090c2e705d604846ae426d967e2b62112c6ab044a1aba135c28b15ad07de2d68842836716bc4fe408f8d32153401ac3af07c100be166800e80271b3447b890b16ce0dc2007c00f002221440468bbf005e1b2c34c869b118e0acc1d7805c8023004c047800f011a2efc01a81bf036600420dfc08d177e003c01a8013011e1854305408d86e200bc598800f0ffe023400e8cbc811b0dc459d808d11960dac42b8a8b0cf60cc2046c02f001e1a94291826c804b0e6420d4013801e1ffc017800f0026214465e880b177e2e1c29187588027202c5df802f16620dc459d8583001e198c00988530cf60dc459d8859157232f417c802f166209dc42b8a8b0f3a2bbc007808d004a1ffc550801d0eca07dc39a4021962e181c1e0856680270dc459d880b177e00bc59885830cc6217c42b8a8b107a09ac4308bd90e7a1f24570867b001e00d40468013004a008446f8a57164a285c221881f103613643ac803904f61aac35785eb0c12050418881f3037d20f64058bbf0aae003c01a80210cd6136452b8882904f1a24427480b801e20f44288371167600bc59885831016214c3318859152a01fc3d68021104e148c21b8cbd0eb20a04194881a907b003c405885300fe1eb424b888c9017202c4658021155e20f2446c00f0ffe0dc459d836b10b22ae45318cbc907b0dc459d836b10b22ae403f87ad0eb22a8447d480b801e22ca39ac37116762d641b5402f86e22cec4058735005d202e1b88b3b0cce1cd642b8a8b0e6a2efc0078d1d05721ffc34383308e6b008441388928dbf30f405c888c8367209c0d98cac8c7f094c3728ae88bcf09fc0ed45bf8c7e071222ec283086f0b1413843718042209c667844d001e0dc401a828304e234141628c5b0a150e3636f845919ad0dc622388de86d7199c017c6630af209cc007802f104e0dac04789fb0b060e34555880a86d709cc007802f104e0dac4058c11114e00421b5ccb519790cc600786af09b2285a188cc9f0cf61dd410c88191b521c6207cc9bd094227d207bc43702aa33ea06ec68900720fac2468405175611d40c0881106e20dd439c878906621ef43e087350bb6289c0b080f9016e03dc06480dc806729fc19e859700650c2e202848d0cce298420e430187b20daa132c12f0aa60ebc180826500c902f6490807f1279002655c8a950cfe10143eb841b0402045c1d08b690dee015c39587b9107a0c2c00480bd186211743f4400980120c42185ca95080a106c1d0867f0fce0c2c2f38c31017a028c3f485bf148530c654a841b074228dc5448a20877b19fc00480a3148606041de837a984f017c2694b9d93ea13744e44b9198f227d259bc73f01c5039669a864e80b7016c0724a4b888e29ca1f3c44707ce292a57cc32b065a2852568c49318652a5e48989c913aa12344dd4a898bce15243f44a47961229fc1618a4694cb0b0c43b491f863e0db2425c16d18b9018603f80608343068412381da80f7022c043824703b601ec171483784f22b42401c405139518ae4de8b330c37353451f460f80fe263227fc4bb098a263426e898e89df212c5ce43f180fe018408e8a3f04710e36007801080ff01fc2778266859317742ef871084d7003c41b414d82ce2cda03fca97123e18ac164814d167601fc0688a88829b1894631407f80fe0b24315826b123e13fc0a68b3a80ff0b2448f84ff067e01fa164c62b059209ae13584ff071a183c30d838715f20cdc19f83f11915186e1c6862b123e13fc1358b3b01a201fc544843b06ba30c4645438d89fe0e3430d8a64871b18ac48f84ff16760e34613885b0c62034463f8a888c5713fc315861b1ad5182e2c88570829b05345c8860a8ceb277c531897c8c1709ac2348802829b09ac066860b1512053433a83408c5713fc48f862b1a420d74682826b1916153418b80808c1703343054d2189fe247c03f862b89fe247c682862b06ba03445448b7317230ccc040462b89fe247c682838d184e2e442b788930d6d0e360a9814f071a2a220dac1b51759187e0818177053907be2f181ef0c5501fe605861f00fd32b60078d28979b040c14e4a4994fe068c6048bcd149130260d18c089453161c2c4895e927f0c3c514491f89fe2b7c27f808b010e24fc1ae8cad123d32264e6857b13a131962a7818d00c9316e11c859319f5)))) (q (q (ReplayFast.packedGroup 6 0x124433e405d80c60172581c03d00b12ba64e28a430652260256cc8e313892aee24e871091b7113449145f78bee236a54dc9c3136a25444bf896904ea0c4a05bc497016d1b064a580b9135d18de5ab86c086030c0431b486b89ee21aa3fcc45300822ab45d0816717d20f3400745078a0e1fe20e3c6e5038d06b62ef866b10da06b41a44a5f893a311a503c3f50ec521e60228c1090c7193c63086368013125c00447f78dca0dac43187f690cf1b9427984f70fef0dac43380108ef32e6c503476385820b0c00746c389f21b0a19fc443067e10e230dc933193613e22cfcb170c0e1de2210c80502c90fc62cb80608793198c55d82f886bb113c50540f78c0e2a1206ec281079101d60b886e504d5016603a80f700b101d602c8421004626543b1899b131e26242cf898b00b219dc4a2835d0aae227448a803312ba34dc03a899907e2264c52e898d09ba03743fb8baa80eb008c02c8593132a263c30d8023132a1d8c4cd89890b3e262c26e80748ec701642c98d3a8c372634696808109de153a1b4cbb117020da22cfc0590b26147221bc59313f90d761ae898b061210dc4cc86d7192110de1ae898b131e12444c6848b0506111c30d435d88220d74286848d15b235621f8c593191503de2cf80f680b30a0c5d8805880eb12345d58811101e1fbc55c87e700e90166659898900b20d760f0898e80b30a0c4c88059131608e44c6835d13361b341f88945091a10140fb895d007225cc3b1827501721fd402d873f02b6038406382c5086e21e46a1435d891a321c441405993220c241418023131e2c344ca898907d6147422389231536266c4cc86eb0be60d7402c898c8a3b0a0c55a447f850e07da230c30717e90fc614783f10b4a297a1f8c991132a0fc44c5823908c2086c4cd4461931a123414785f3190e137467386ab131221f443d8c370fde2ae43f386d700ea26621f8c995051e264458884611aae2c344cd898911fe17cc1f58d1b154a2664375835d131a1374248851d02b62c621aec0f506ba0fc423f8b8519c92b6652e898c95132c9c0404a1f82e20a04175483b8b4e1932375c999141a01fc47743bd990e287c25d86a519560ef43758cfd0702183e25d8c74877b12ec1b186a08267138426d860f133504361bf855880eb2274202848d083a19fc34a811708360e8448a82010e2a20ec5b487cf0e82237423b847501460bcc086810100ea04cc2eb851b1512203a03ac4050cfe11dc23a83bd020201d41bd42e5858a0b92265cb53118e347c351818d09952b5e27188050a3529a62718a6880132a5400487b6837f0b041618c61037d1b0627c86c0827f04fc0a28d029567366c0404aaf889e2fa2363c6c70d7d016e02d841c955727541f589ec877319ec1dc410d802e0432101c67b0405230e330801c82a3054446146098d0e182219ac33501012a864a4894b0fae255a547cab30fad2a1e413858317e529fe50486650b0625aa24ac405092a0c3c6004a618da6296647b88a6946b28d44ac4a438e86254a51ac947129a285c67548df95962a5c01e8b1f11be263a50ec0d1034d285e4a684dd129508a6176822905cd03e607c89d6942327d44f68acf151e27ea101c9fb17a2216442b84e115722a2c390820286b32d7c4a7406f86b201ba506cb39120e2662136c389063609b23e3c12905d114de0b884630a6d08a61148b988e8711542a587c7132a1d0c2d6803c92bf1b8c578493f8b5a013a1d4c4d30752172c69781548f8f0a3c3e3410d88ee11d408682f3143919de22a8b9b141503d633b8a5d00fe169467182390cee0474214848b14ba01fc2d2857906ba136460c8bf505822fdc0c880f51a722db207ac5a5073603d443440f781ee2c0a2b8c33d0ae10e6e1cd807f1955242e2c9808e91c7175c4e148df8a1a00f46788aeb1312220c4c6423d847a24fc69247ff938a254c4c08313132918963128627001d10f63ff89bc82ab10e421e815517ae31dc28548d389ba19aa401c94f13822734670897c8ec726344c58945065225ca36acc031ae119c61ba8a8689931324463456584962f9a297c00f01960b0c0d344d180c6017c2688762810f0224043863688a328d45b0439b96ee264c34689c286bf200c4de420d8daa1694106867305b21a6a01ac0350d3108362d286d50cae19c434c869b0a5e234c09783ff00ca0d7c1068bd281ef11442cf833907360f6c07b453f805e1b021e4c1710dca0bb20e3c55d114d03be077895b04f225040e3895d007a1b44162855d0d6e2bea0e3c0ef12b609e44a08273038e01fc01e895c86230d3457b8700838f256c188896b12ca258c0678bf711c6257401e86b7034e08d42b286bf09b21b2c4b784911772257c08dc333145503be4ad827304f203bc37286d3038d03be4a0817112b603bc18882eb05ce0c44105869d02361afc4b84311858a071e4b8811b81da2572077c94102e203bc08d83c90995046e4a081711196046c00783f501de122c4ad896f038e0b9c15c82c512e2257450f8a6310d22a2c35784d915fd071e4b7894102e2232c08d800f07ea03bc24582a1038e0ae416282cf12e232742f58af4838f04bc4a081711a9d046e4a080ef02e20b0c18882e702360baa077c1711196237c29f800f0586032c17382eb041603bc23188ff038e03a2077c171142203ba29fc1710a7d237e0b888cb0622) (q (ReplayFast.packedGroup 6 0x1a041538ab911b61a3c34a8447152d1c0e1c68a73124608a21c6c38d0e061d0c22c8a7301d90e36381838d0e851d6e03981028e871c0c525804e8e072bbc55c82a70a2a08e438187430f46008c4e885d7139e30e46728183170a09846878b0b14791d0e38185150d4a26c455c8681054e08e45778c390b26153c0c1825b04e62fb43708cf7170a34ac19a8d0e8e071b8c28a823915de2fb41398a9914a514565778ab9054e14544d787030dc6257c4a581b9158e258a381c68f152e298a28acab90d020a9c28a80230d4a1a3c34a8d2b06d22a5a28acab9054e1f5a0d7c515126a008c28a8935035e247455c89310d020a9c184892511f61a542eb892109162a244964515835e24745778ab90d020a9c28a89210d2a122c3a1875b0e06294a3adc42b04f211244844743815a0984381c18319c914560d7891d1bae12444928515035e24745778a530a62060c18383210a9e15e4332885f0f920a5228ac27704f22434484845b0a2906fe2d482530dca06fc50f44658f920d420d7cab914c62bbc2508497124a248405e8703126a1d0c05c890908ca06bc62880ec8e87104411c82a704ba09cc3a1885312111d0e13a836912191c0e24b89210942249415386791002242222bc32108ae10b22d0c275054e294c0c181b9014e1c5c0d48a7b1b4a1d3c47285a10e0619a45ca857915262382381c06d005209d4430873d02ca038a2d0c50d007a23ec03f88e886a316341a8457185ea351226bc0391a4a0e741da44258dba011a1f8c24b0dca05c45e282ea87970c546764173891601fc0b989f507960fc41148a730a9a10942b844b58b0616344d68bfb13c10fc603f89f300fe05cc2d089f4879701fc0b989f507e2122c26b85930b22165c4f989ef12e20f2c46b417380fe12d40b984d70b2e33c226bc07f00c2135c11445a187e2122c03f866707970f2c42c44d78b5a01821f8c07f130e1b9c2458ce5031a22fc59f89f50ae227cc1f884d70a9915c603f89bd19ca060c4c3823900b20a9c2b8886f0f16100c2d089588dcf08a44b8827713e5135e139807f04f209dc4ac897109ae26f433bc31b0101135e08e8661100210441d7807f03a2135c129812f02520b8c3b180cf0ff213f44158b4282e701fc25a817319e115ce2c8806089b7167403043e387c6136c28b41d193e627bc0e8857317f6278444d89fd0cee2e4434989f48ae707444fa89ef13e603e42b9869390de15c22b9cae10e0507464f989ad13de0d344fa885903a21a4c1e5cab90ae107464f789f3135a0d3442c8ab90c6a33944fa8cef13ae27bc4f989ad069a216455c86e703a2217c3e483eb0b0e0c1c1aa8aef0bc6178449e88c50ae60f2c3848987144e1d0c62445738306261c13c8a5313350f2e01d81a919e107464fa85e30bc207442458a89172107464eb89f3135a0d344308bd910be1f243b8885915720fac2c389f5127a23145dc852102b604e43a186950542044c38886f70f6a1d4c0b18573137a161c49e88c5120a15342a9818303a225c401c83cb06a60f0411e4573918a1044625854d0aa600e44b881d183a215ca3a1c90713e91c0e33189fb0b12278419a89708cef1654030463d8346075231acacb17221a544fa463392c625e402a898c8ae315c44cd41ad8bba06b2315c9c509ba274223dc9c3092e26d21fbc3f7123d09962a78b850a9a22ec18f8317011622ac21b4229845216ac53c82290b56153c0c181e101aa25c44fa80f9130e2c2c4ac82750c6908a6132845508f626f465486770dde2fa41eb87630dc22fdc43a822888f7099422a828f0276104457886e103c211ec11c88de88f7346c132c47b0c56083436b8265045118ae23d81e101f226f44b8898713ea256413a80b90b7f016450682a705ed11ee23d8b7b088e1044536828319aa1b5c4fa81e113ae26b44f783eb09b218ac02c875b130d15c6531898688f711ec17f808088f7111c5fa443d8dc600f221bc5cd0ba60f541c543698dc62b1a114c22913d227bc5e48b33180908a64f4822914f233a2114c1e10af2275c20889ef0b2616b42d58ce3047225c44d6835f087a0fac4c386d715e20a0c4ac803904ea2d8405c87f10fea016c3e4879102b60d5431e8229171d0c961418743064a20e44218ce282031d1c080847a864b0c9463885eb181235a2192c3250cee31c2192c5ef064a273c371874314ed0c96638803318e21d0c2f584370a1a15c41b48324886f1a943198a4b0d4a34442f7896904ea31c42f58ccb086e0c9c40b8d1719f206442c5803906a61f3438185be8e871d0c2c98c708e87240c3a185eb058a1b1a481c9ef0b2619b23a1c59318e22b3c336807f0e8519b633689e08e8716ac5678913165e16b42f6866d11b631b402c874304362a6a3a1c66d11b6240c02c85ed1622111c48b8bf514c60c1c43787890e852b3e63889ef0bd60b1436686be9227277c4f685ed13cd1d5e56789de8e8725a467c89a50eae254231ac3b300b108b6223844d1606244c019822c8c1b18342e645038e8627ac3778cc307ae2e6c4ed88870136140c31a85b70a9918d63778cc307ae1d8c5fb819101022e6c0678995089206ac5f28c190c6a325c2e58c688d3b168c5a74515819e21ac66181ab09e6003a12ac2c5050205c450f82e70416095434e85148c6f1b4c31b483f817e001c41f4b0d8d0a17e4272856c8cfb) (ReplayFast.packedGroup 6 0x1e5c037826713e501be57782a715721a0434a879d0b8a02fc20184a10822177c0f9809f04b60044347827701de16a410e8959129a254455086b519a601bc046421d857201d4250841109161a3c54b8a89139d02fe57782a704c21a043ce8ab903f20a7405185c5027a0ae434a8119013e096c347821d04ee09e407780bf0e4a1d04081846b03ea252403a8a9684db1b9450f421d95de0a9c13086810f3a2ae40fc829d0146171434a811904b600441c689f31372087405f87270f2a099e00e827c843b027c1c68aef054e096c13a896d03eb16a40b4c6770a99029657782a704c22ae434086950232096c1c681af0f3a1054052816903e6177c0fc85c5053a04f423781030e8a1ca405f827913ca26e44e3826d010105a605284150232122c1d180ad002e1bdc39580bf04f226e433b842e81ff1f5c05f409f80760a9c577825b071a27ac13c895304c22ae4340868f0d2a122c056809f102a35b204fc449085500ee1c681af0f3a2bbc55c8681054e1a542eb85e30746027c20881f508d6127407f825b04c2005c05686f70e2a1cac3bf883f04f200ec64140ff83ea1e7455c82a7071a004431c85d70d02178c34a83a3035e127400c87150efe05a407f846f0ec21bdc395809f08222bbc3f4863b03520154685803d120a1b9c2c48da504ba235c17d8571015a20fc42f84570f922a444d641f5813e104455c8681054e004434a83a30bc606bc57781f504ce006410e81a904ee00f462082c78a1a12b210ec1f504ce2ae434082a70d2a178c2eb879d079d07d63478ab9071a18e434082a70d2a122c4e38a89194d027e55c81af071a0dc445e80110c7226e40f787770e821a0417c89f303ea0a9c34a879d15de01541638261082a02cc10e87e9013e0a6a1b8c1f51572004431c86810bc60a9c2eb86950f3a099c1b889bd00aa0f3e163810f0e3605a40bb8cf50ef50b1e00c8ab90d020a9c34a83a30bc6175c0d7879d0dee1c5422c87470ec21dfc3f4818902d202ac163437184ce006455c8681054e1a541d185e30bae06bc3ce8aef05f207bc38a87410eee1d840b4821d04ba09dc0c48007058f05dc50c421d95721a0417c82a70d2a1e7420a80b30fd2040c09e821c84cf2ae434082a700221a3c31c869509160e8c2f185d7035e1e74577825b04c209e400b81190dee1c543a3872b0efe20fc20a80b30fd2087404f8ce31512272a04fc2bb057a027c5e6421d8c8a1dac3ad809e83eb2ae434082a7071a004431c86950746178c2eb81af0f3a2bbc23587d7093a0dc44de88a511ca1bdc38a87110e561dfc02a812104b6098413c883e82432ae434082a70d2a12741d181af0f3a1c2409041698d020a9c14d871b043a07d2090c4590fd100ee245841906e100461c68703002227ac2eb801100761b4c1c68a5913c9004601d86d3114e2bbc1538681157200ec3818011024209740568a5314de01fc0d7879d042205a44f189c311ea1a542f187d70746310423d86f70e2a1c4422b872b0efe1c244d281f5107e1fa414e817908b2199c603803910be0bec2b8846482d300ec36988f682431b4c139827704f203bc13384f9058e091c17581711941004601d86d30e061a3c2eb874304e609dc13c896b12a60b140b88a1f02420b9c60b824d02d20adc27c80110d8604bc1e7853a8e871c0c2eb88b911f201fc4e28aef14a6171e0d78ab90d020a9c34a849d0e860b222d0cab90822177c15386810d2a122c1d1850d035e2bbc5378a5304ba310425680ad0592171c215875f08b61d0c001802711a216840c44743874606bc3ce8681054e18d438487e88e07071c01d46358d0215242ef86348a6323f445e8a1486a316a4611414d8fba277201dc07f071a06bc5778ab90d020a9c34786950746122c54b8c8300760d4445489bf189214c42eb82c90bbe2714394875f16d20534529825d0306347c4e087dd08221f640528307064202fc4cf8b5f10be1f243aa800b10ba06220a6c07f04ee09e4077894b0b52094c1628c2318c2053430e87ac8a630d4401d807f10a2270a1a8c07f071a2ae434082a70d2a320c3478a97091623ec38182a7157223ec45688ed0d021a5424e8411074606bc3ce8aef14a609740c181ff0e2a1c443bf87290e121fa422c81790a62153c18383210af22684332885f0f9218d441f81e900720d4460346358f3a171c2e086348e1311bc51c81770e3500ee55c82a7007623ec38486d113a11c261538ab9007623ec45686810d2a0e8c24e81af15de1c2452981ff0e221ca438a877f03060974476868f00fe2a5c208838d19061e742eb8c6d107e029c298854f060e0c8c18d83210af210dc4d0866503be217c14e87c908de283c22c8da500720d4617d83508e130a9c55c803b11f61a0434a807f071a320c3478a9709161c0e1398279129a0b146d0403b8d1e01fc55c8681054e1a5454b8411071a320c1d181af115226fc624870304ee09e4077894b14921b444e089c50af6178c51387110cc61c243da885f036600ec3e4899f07d6312a381cab90d0201fc4df8c4911521a3c1538695152e10441d181af0f3a2bbc529825d03fe1c543888b690efe1ca43a086d1138a175c4e1883f014e14c4191831b0f6610da31acc07053911660ff8bbb0c750e361c6807f0e0608b46eb438d8e060e3455c82a70d1e1d0c4e586350fae11644de47438e06))) (q (ReplayFast.packedGroup 6 0x235c087859510be060c0bb40bf809601ac02680690092019c05f88b50b3224c40c385d7121624e20c3c6d70bae24e20a6c0ff126a012c035804d00d2012403380bf116a061c36b86e1029a24e20c3c0ff126a09cc5f641858d72063a0bbc7c902e72e3c14a414d8bae24c2090c925045a18ba07cccdd021d02fe05f80f90a9d02fe48881a910ca02fc07c854c817f18340d4814d024202fa0a6c5cd0ba6188445d412181da2452087c589021e235a08cc665021f2a046a940ff84ee244207cc5951232164c49a8579122209dc49a8091012e19a442f87710f92354c1a3835481d31bfc12040bf82e62a22055c5810cc5029e00b827717e5029600b8b22814705ac299881f1939023604686e3158e08a2046c0a3011a2de411440a38b5a08a2046c08d08222cca046c22906ae08a44fa89870d1e03e44de85ad050e2a940198959047202e41af841d0fde1a4a00bc2a715de0044037808d0dce00f412e80ad002e1c5c6898959137a116c22b88ff05f9005e57782a7002201bc046838d13e625c400b8185106a00f401d8905003206bc54a8681014602943888a390fd218d46c640a588d61b9c12e80ad0742126c1ce80a5137a0d7c20d40a592e2115c25a89ad11fe2a0c4ac845b05f9028e008806f002e060c67289ca811b004401d806f13de005c0c185a90a9d01be1c6803b006e23f40518017003206bc3ce8ab90d020a9c34a81ff074601bc046864502ee02ac0d48d8d0b82005c00c8ab90d020a9c34a83a303fe06bc5b480110b8e1fa401e8d01058d023600b801915721a041538695074607fc0d780a3006e01bc37b87990e560e340698aef003a116413e825d0fd2105442a406f871a00ec4f5879d15de1a04153868f0212129c0878c4113a60a6c13986e502e20ae46ad40378146005c0c1803b071a1e745778ab90d020a9c34a81ff0746029404684a7093a043c620806f05361c6c13980ef057205dc129826d137e136c0ee88b101d200dc4d08b750cc6062442f85550ec21f2418387df0769023655c8681054e1a541d1801703fe00640d7879d0dee1c443a3875f011a013c0d480a7017e02ac003817705320a7415e81028157005c55c81ff0d020a9c34a83a3035e00646f240a780060622046c01700322ae434082a70d2a0e8c0ff81af0dee1d1c5b480a501461e7428686e502e201bc22c808d0fd203bc13582b90c8a1dac0bb80ab08de12b4081806d1a010296051803b11f2015405f89c5014a20044e840a58076015447c80bf15721a0415386950746005c0ff8019035e1e8c624871108b21fa43af81ff0312001c005874a8147005c00c803b071a06bc3ce8aef15721a0415380a313d623e44a980550d2a02fc13c86791886029c0ff83a30dee1c4425687470ebe2d7c0c4885702ee2a2c14e864b0205028e55c82a70146029402781a901fe046447d88ed017d046655c8681054e1a5402781a90746005c0ff8019035e1e74577894b137e09e462180a716be1bdc0a6871081ff028c1c680a5009e2ae434082a70d2a005c0c1846b09b6048407f804f03522ae434082a70d2a0e8c00b81ff003206bc3ce8aef1362252408c8c4904f2029c5af82c90dee053642b875f0e8e2a2c0c4864b0c3d04862508679129904664a48ab90d020a9c34a83a3002e07fc00c803b035e2bbc13c8c431b19029655c838d01461a041538695002e060c0088c8313a615cc3d189b9014a25b407fc25304fe0774549804481d309fc31e40a5835200f2051c01701463372046c681035e005c00c8ab9054e1a541d184590fd207fc38a877f0a1a1e74577825d082a12b405f846f000623942d081e880df005c55c81ff0d020a9c34a83a3003200ec0d7879d15de230c13b876b04ba31046c6808d082a01ba051c50d002e006401d81af15de2ae434082a70af2029434a83a303fe028c4618277188219946c68ae10339028e1c680a311a2250405f84db129502fe00b8ab903fe1a041538695074600640d781211575028e00b8ab903fe1a041538695074600640d78aef04f219e462180a3095a1c440388120814b0e344aa80a50b5225b2052c38d002e15cc4e38579035e2bbc34082a704ea310c05385a70b2202944d489dd074200e41ce8397017e0cb427286070e921f0c1a740bf871a005c2b98aef054e1a044e381af04ea310c05380a50bba061c00c88fd030a16444ee87590de21dec3ce81e901fa28843ed8b710b4e26a401c83a10af2143401d8c1d0aa214c43228213038a1dcc3e584d6814b23f400c872f0b221d644ee40a3802e2ae40ff8681054e1a541d1857900320e340d78aef04f2310c33284ad10be1c1451d82bd003a32e415d845906f223542ce85f0813f0fd41ed864c80fb03a4075846311fd01be23784ac802f2bbc1538261002e096c01d81af0f3a2ae4340869507460464052806f0dee36343a3872b00fa09e43f485c105320a7409e80a301fe040a03ec38d014a06bc01d8ab90d020a9c34a83a315de098400b811900de36340a68557013e096c13980bf12aa02e413a89b912da01f45fd8878817f034c008838d13e62ae434082a70d2a0e8c5778261002e04640d7806f144e1e5401d8d8d014a096c13e808d871a1e7434087e9003a1704322406f95de0a9c1308ab90d021a5408c825b00220e343ce81f90b8a0a7409e80a3017e125c20181030e8a) (q (ReplayFast.packedGroup 6 0x9c016801111da198c42f87c914760d4c651856707ba23e42f5876e80230014227886b002101be002845300db282c035c333010101a662788f480cf0ff441d40118002003c3b18bf7044e287a002c8d1000a235413d800d8b0600040158027005a19a442f87710f9228ec0e2806b0ace08ec47c85eb0c9e194c2d388e107ba0d4a002c8d111b209e40138029005a2d7c42f88610f9228ec39e806b01c223e405c85a911ca2ffc470854d0b023292000c00111b1000e22281108003019c47e8069120a00042bd86d111f10006037803700d2241403f88e90d96240433f86d311da124436888f900e20014001806d0002221442c885f15721f9c0088a3b0cfa175c62483790bc2003437b865d020101be03489050da223e403389fb11f901a603388fd00d209e413b88d111aa237403780951202005c411806b11f202fc2bc85810ff2238205fc0670cc623f2035c02b005a01aa04ac06711fa1b6c4fd88f880df019c47e88dd005600b442c885f00de28ec48086db11f201ae2bd8d4680d301ac47c86db120201a442c806f11b901ae03388fd005600b42bd85f311462822034cdc700cf01a403386a5087a0162034c6cd1209019e1ab89010d9a241433d85ad0aae292c472823911d2125c55b86e1051a23b447c8bb109ba339c470404d95260634466404b91de1a344e4404994c60a9c437878b080500de01b8935017e2434146804903ee24f2024c037126a02fc486836901f224e405f890d006e24d414680490b6224c2024c9250d4a00dc49a806700d2012c0358049009a03fc2f880bf121a02542f98bb1183e246409088490f4903fe05f8033121903e605f890d006e0d5c49a40bd918e05fa04bc017154502460b8827f08c616bc1cc804118ba31cc06583f700ca04ac096807b001e0fcc1e68536806f244401b8939012e245201bc037124a02f4333886117b203e40488930812f02f40d78aa2806f244405e8523127206dc48a893d006e2a8a049c3d70ec5024604980970122147c0c3893c81f32f6404980970db606fc28f40bd833a24c405e893901f21b2c49e8091821e024458e40bd833a24c407f8925021e052c33180bd10be02465e387c9012103e607f8925033a24c40df810f0126025c07c409181221db20cec0ff124a244413c8909033a24e436d81bf017e243412982730126025c28f881115c2198c2bc81e912320104556869d03f2195c43183f9118e0b920fcc26911cd07a62bc86db017e243412983430b0224a45118b4d07fd06fe26c8bdb127a13742ad419d922209e448480ff124a067449e867b03d2361c48e84a1122a0a9c0df41e981fe2494488819d127a024c04b851f101e00dc48a41bf8126025c2a38694833b02fc48682530126025c35286d116520b9405e84d90542124433f84670d29052e248814b0cc503fe07f890904f224420bbc5a916a503fe05f890d02e203fc498810f0cc6217c5e387c90eda17ac048893d0da60b1460b86c2812317ac05f890d0122025c2f98929034615dc58483270b460d4c48c4173961e0202087c0bf121a161c2bd8919066a24a207fc0bf037e243207ccbb70a3d02fe07c893501fe05cc087806700d2012c0358049009a02fc2f880f9126a160c0d489310be61db44238ae114fd05ce0338069009601ac024804d017e17c407c89350b0605dc42f87710f92354c0c1806700d2012c0358049009a02fc2f880f9126a160c420817282ef03e449a806700d2012c0358049009a02fc1e185f0829721845ec862e821f03e449a80ff029624e40878931127a232448e80bd02ee249424680f9126a019c034804b00d6012402680bf0be2160c04980970cd221845ec8519030f13645ed41778296148c49c414b9222019c034804b00d6012402680bf0be203e449a8583014e2452087c0f9126a043c49c80bd127a019c034804b00d6012402680bf0be2052c49284910c5e2bdc4fd414b8bae2984496410f927a019c034804b00d6012402680bf0be203e449a8583012a025c365891104ee282442f8bc70c8617ac5cb40f9829624e4106893100ce01a4025806b0092013405f85f101f224f42f9817681f3052c49c86d7021e247405f82391242024c04b88db124a24442468c05165203e426c88110a3105de0a5893900ce01a4025806b0092013405f85f1041a24c42bf8095012e05dc48880f9123505de0a58c051271043e08783091249043e4888177121209d4087417795e624640338069009601ac024804d017e17c40a58939041a24c42bf8091012e05dc612835282ef024c04b87c91026361c28f410f95e6019c034804b00d6012402680bf0be2052c49c820d126215fc04880931212111c5fa810f07ce1f340638b36829b13746bb414b9222008c498806700d2012c0358049009a02fc2f8857f012a025c0a588470c860c942f980131279052e0d48af311fe02fc07c814d02ee08e45f4895f1632282c1eb814b1246142a0bbc0bf004624c40a6828915e603e40d486ef17d2026c1eb852f0bae3524496414d80ce01a4025806b0092013405f85f1004624c42bf8af301f21e2439c8919012624243be891d021f118414a40f98e7202440498455088e242448e8275075502fe07c8931017e24d42c8810f0b1a246408cc54d062e0202087c0f9126202fc49a814d1a3e060c08c40f9817e24d40a6858901f2) (ReplayFast.packedGroup 6 0x11c0aa40f58b26016c0638447147e23cc2a983a909de0202063c4470506020407a80c680b734ec2d580f91a2a016a07cc5a500b7086c02d40c78636366c1dc88b680b7261436689ab12ae11fc4b780390e1a25bc13a86cd11b6275403f8083152e26ec202832901721fd402d82c505061cfc0ad80e105d60b9c063820b171a09c2073cac7007901862dc88c914d6109414281b101ce018418a8c870cc6215c4308a8b17b2073c45c89a713a2254c4ed862b132a27145588b1515a22fe411381f3119a03e20e7c5b9119229ac2128b6b050a06c40738061062a09340f581cf007a03e424588cd104a0edc18d884c839f263c0e78990862b321c34788bd13a627ac4d489dd138e13741f585f319ce1aac249848f10fe2f1c16ec1fb0799093664389bf133e27044e38979129626341f585f3187a09e402a856d10be215c57284e309c22f1c54582bb033a07ec321878101d107ae4d089a3039f17cc5e740e796d6232407389ee80c329ac03041b1919200c2030c061040903e635088c70646154c5c2837f0101039e5b58a6b119227cc4c3803112b209e4073848b0d420a8446383230fb1039e5358b6b13e626b421289d7069a21645778987119200c44ac827910c22f641f58cf10a42056c13f820501020c6c07c8553140a1d8c0e7852680db325c643899a808f286c1a083d90b9500c65b5842514d611240368047006233c46b4848b007a342c4c4898f09fe2ee2036c44900d9011e02386a105a60b746d0403180621a841b1842880630a2c0d88b6b084a011c46684cd0d2e09340188427010203e4532800f0a16243c6a48cf31436039c21f40f986760e12018c28b0f4203e401882ff141500c6018843703d6003c209843a8413030410441b1897606c46a542858af208162a7854d06460c6c463860f086e1a8410288cc84130a2c42541d98322354204cc041050a0264007819f03b2019418e836d075a10a20edc0cb153902660208099062a02020ecc1d90412076a1f3c30307cd020e1f8803301050fc61f886cd011a1b84319408387ee0fc436b89c900b21b8c1f98a9712f2298c437878b0d9a023428a887b054e26bc37089c5138217cc2a780ed0106060c5898403142d0fde1f886cd011a1b842d6805901da25e21f9c44707e21b84366808d14e618ca1f8c3f100260fc44e1802307ba27142eb89c887e32b1c02c803d011a2adc2d2863287cf0cec6b743dd858a2f6c53686c70a0e10d411a845c85af35ec0d7402b97fe00aa05ec8c70b9d00ae36d82d70b22231c05e802a879f1efc0d742cb85960dea1e6c12d0bd10f0e10a8324809b16bc02643b980c6309a1dac1e705910b2e3e881be824b0494061402f859600ba1d5cb850aa50e8e58d836b124e003a1cfc44313a90e662f58c0918e10e5e045827f0ec61fca1c7c5df0bba043a1c6c47d08f20a34249812086f306740874037806e14c21bbc0371b19002601b8c948003000401b8008835b00dc0d64371800200dc38f4369800200dc2fb4203800200dc101435f806e0004338423d806e000411e4355800200dc3d5434f80020e7a1a3c03700021cba19fc001006e2be205bc001006e02da0f7c03703dd0ce60008c98864b00dc51242fd8002208217dc001006e0e3a050c03700020282164c001006e301a163c001006e1bea121c0370002090a158c03705610a56000803706ed0a360008a38815300040544219806e0862144c001006e196a111c001006e088a135c0011abd09a60008d0084cf00dc664425b806e29ea116c001006e34f2114c001006e3072113c037000232e210ec001006e20620fcc0010ca907de00083b883d3000437a41cd80022dc20e2c0010de1070e0008a20837f000401b8a12835f000401b871c833b00dc0008718830f000401b86f882ff000401b871280f3000401b8078829700dc37b412d806e1c5202bc03700ad048601b8710822300dc513410f806e2da2080c0370aa103fe01b80010c0902fe22980be8097012c37540f982ce033407540bf87fa24cc1f8809589e613dc007407189e60cfa015c3ff0d460944466401195c22d7a000c00100222352014c2530b3a132a002c59d03462224523883d06d500060008579000a23f42c6811911c1000600288fd00e20002013cb211561000600288fd0cca06a4015802710be1dc40e1818311b223740148905000223c468f80ec805b0ce437985950c5215d42b78cfa8053004400288fd00021adc4784011800200cc478400d858a18da002c28311b200044788593156a0014474807f027611344768aa511a2239405c803311aa297413a8901094216fa002c00111e204ec22688ed0b262a944688ab511ca009c01480050fea1cfc46c80b901c209d401988d4800b0ca446c4001800a00040068b0711c2161456388d4801b0014000802b005a02542a088f50022159c2f5800d120a17cc47c85a519b6193c33981cd160e1ec42a6854f1a1e21942e8409586f2004646c88290e7a004447280050002009c0148af1158e234446a80b90f4d004600280010e19001647e8001000a2414008806f965201a62ae85068023001448288f90af627ec000802d10be28ec5d1885111e9003635e86bf121e141a002c00d000a01bc4708581019e00ac040833b088213642098068801b004446a800d00e309dc46c401180de23842c080010056))))) (q (q (q (ReplayFast.packedGroup 6 0x76c4e54029805201344e08979131a00cc02740ff90b2215c55c8a8b01fe1aaa17eca2d0a0d0bee3658a2d160a14fa0f6c1a310161d8c447808101a22ef45e14083876235ba036c5630ace150c197404d85f6272403686cb148a122c026899f0106270c34d88c7149a0ebc1d540838106271c01489bf0b02198c4308bd910be28ec5e386a500de27141f585ed1746007c5d587a50a420cb410a813909d605fc404404d80da01344c682fb139209944e1839b03d90996365869b118e293418f83aa83db020c4e389af03da198c42f8a3b10b22bbc42b82fb1392291436589791152150403789c50bda09944b18277106a065468982fd0bb2043a132c083138e198c42f8a3b17460c9c17d89c90d3616bc4bc8083138e0a844638679063e0eb41b3894a83db0bec4e486cb0106271c2bc857b0b0627144b18253170630b4463406d809a0bec4e4898d0aae020c4e38029137e272c036803d0616267c2d78265138607b42bd89c50db6094c2688c3b10c630b411b88c700ca1f1c35141ed8bfa1504331869f149e215c545866b0c12192c58a83cf03d90c2e04189c70052263401e81a900da272c02689bf0686160418586631386217c42b8c8b178e2a2c2d486090c962c544e280790be60fac3c28bde86db07ec120404d931a0bec4e4855716d601b4026899f00c2270c185c083138e00a44df85810cc6215c545885f147621644178541139600f407b85fd16fe0d2443686090c9606a411482d702f60cac3e88b6e809b263417d89c900521ff4466804d05662d6a17dc979131a005c42c830a852308841aa428f8b960e9432841eb8bea0bea037c6d100dd00ee01d8bd483b704ec5ed89c9058a302c5d48ad882af034422041558c9e14ac328402982aa17ac0f584d9051e272c0ab80290dba272455f81db06fe1aaa014c3850052020c4e3828f139607ac26c81550bd6025411a822b05220bac139836c870b00a404189c7051e272c0aa81eb07b613642f5897902e205ac4a5888b04f20a441b6c06d0ad90a464e28083138e16242c3857b12c6267c4ff89c0851f07ac01489c502aa143435284f90c4e270c2eb829083d707ac4e5828f03b62f6c4e4428f8106271c4bc8029138a0a3c4e08a0910b2148c1c289c8851f07ac00689ca83d700a429189c903b6271404189c71152263431981eb0cca28242c389c1066a267a0abc23702ae0f6c00740298106271c014899f0c7e258c29189c9051e15e42c189c110ce0f92147c28f091600a44cf863f07fa1b944bc83a910b22a541dc836d098609445f543b98a4627244778083138e25e4014899f0c7e258c13b83fd02aa17ac0e484630c3613642b689ca86db26bc1fe80430d82108c183844b0b4e0db21d4c083138e25e4014899f0c7e2e7c4b1428f8106271c4bc8029133e18fc4b18277051e0fcc332428f8052267c1fe86e5111a252c29189c911de18fc4b181550bd625e404189c70b06270430a836b139605ac29d8bb516bd00a63728083138e25e4147858d0b02258c4e080291392076c1f7428f87520a3a0bbc25302ed0ea60ed8083138e0ea43324363844202820aac363138a05544b185231392020c4e383b91382160c1f683f38a4627241d4c3a912f10fc62c186010a82167c436866b028a0d521dcc363138a05544b1852313921b944bc8083138e164432683fd133e16341dc43ed83b6020c33289c686c70a3c454836313960fb4185c1db06150fbe04b898c87db07ac4c643798bc20de21dcc0a713190ea642c8385802e26321bfc87d15c20c2a1b1ca6111c50c761e080a080430644010420991fe144a0f7c721033a07ba0edc31d12f1026622f82090132059c0ed431d8106271c13c894b04ee258c4c6801710b2020c4e386630af21de44e089fb0b0227143fc899e805f216c520802e862b15140e2430b8106199c4e34291978201fc4df828f8a462722143c2c105d10a164308bd903621cec1aa427189222ee20fbc67b102221bc43e87750a2e1a540fb839d056109362c8864c8433143c573420b8896166c39a808083d7216401d824312f1073e03c8784836321845ec885715162b5a0d2c7fb0fce1fbc570880f06150556372835081cb0dac072800e81f3078407c413b834a141a07cc0f9043603e400980f908fe104401180f900fe315c02c8a9b0bae26043ff827512d503e60118b0301f202343478411141a128414385b502761a541008291006608e404184dd02aa268c4d38975128e17cc54f832882ab03e404684110472020c26e84050d1e283425081551172276c5218ae90fd62a543f78a8b101e086458a822514d206720aacbab10221fbc673880282770a444398bd910de1fbc0468411006608e40418ae9146a13741948bab12e9047605c800081f303e422a828f082204ec10d8239011a055404140f992f6008c4e8811d13a2023407c8059006603b20aac1550d4a152c2d68b0282ab125c2028a3d083a1fbc437862c81f3104411c80f9010504760098c7a81f3101424b80f9139a18e4131867f115a21bc43e87d70bc208cc35685e300b20aac11340f98fde28f420e40f58a46011a063ca71033a0fba02dc3ed00ae1f82023c02315e626ac4f6804703c2016c01980c680b7275402d8a0d13ea277c11c8a97173a339a063c05b19fd011e184851d0b26016c2238af3018e03d418d8323023a) (q (ReplayFast.packedGroup 6 0xa0c13586db0436176c2ec81db0812101c107866b10fa21ec43f88810f162e9c3ce882f178e2f64073824f03ce172407982bd057600dc1dd83490af2190408c83a881e703cc14c843708b20a241508763072e0dfc44b86a0806f061c01b87d51a19083e2a0868309b2138c270820f10da21ec3ce882f053a03ca107c4e109c615043418283057608a4113819d030e00dc3e887810f82079c1208b6f106220bc3c58ba7108a1e94197856902ea192407341db8a821a0c3f287e90d2220c4423887d1046138c270886d0e4208a40ce818700f21f4413387810f821da4120800b0f4a15a419782f10cbd05a611c807f056203d2015c6a5047200ac10680470bbe17740cd816903b616a401e41db8d4a083417d854d064600f403f86830506104c0738109002e044443d886d162a08a20b4c59102d1063e0cd86a5007900ae01581db00fe1a8415988c7064615342a98597031d076e01581db0d42231c191842f00520df404041db85f6137411c85fd0a82155c015819b0d060a0c46486a1043635dc15085db0bb21a440ed887a8057066c11c88cd01ce083c03f802b0426015417e42138b2e3152107c2fb08ba137446681f301ce122c34182830a8217f4464821b0bb22e2443d879d0fce20bc10787e90b860dd40ed8213054a089a164c45f05910dbe3f584dd15850b2622d806485630bec26e84050d2103ce14f85c901e60dbc181429d83ca079c01b428988b210dc00742718db609ae34d869908b6231a132c27501a9093e141826b04d21e5408784a304fa344a0edc7e7105e076c239846f041d076e3f3879d053a170c0f381da84631a0c35983bf10f6102c3ce829b076a0a6210bc4491ac100a61e78ccd0051078e0f188cf0a0a118a109c473053d083e2e4847503ce102c16441f18d9e1b0a0e6ca2912d616344d34069865e1ef43e081cd0332061a017c6c900d200ba089c5410bfe2a12035c5a9049e193c035818d041d01ae11881f0805b01ac016806f130101ae53081c70a463112016c11312ea039c31c802d07ba198c31c811312ea00b41ee897d12f621641328ab9130a01ac0de897280d709944c2897b10b22ae431c826f00a224bc0118695040221845ec889900d6033c06889430c4a1fb426c850704220d3a035c89904ca26144bd8859157209bc2f0802300a21a54100810f0f9e1eec15881110bae21845ec885f14761f9c089897507c607ac0368191112601ac4ad8a5708821d640ca897709b20dec144411381ce25ec1628639113209bc1a683eb10b2217c430826515721e745e38bd900462614028852104e21a5449783e302b608042f084d909be044c56f8c0b0d8a1d7408782b1001e25f42f5819d01a21e9410b8159042603cc14f426581ce148c522897b09162f6c26c8bb912ea09944bf826f16d625dc2028859104e02344be441d8a0e034466242ed84f20fcc00b895681d70a2c176812b01d509161ce8642847f0254557423d847e08f2074c0e904890f9e011841c867b0cf41f3446788d6134a232c46b09a90e2e235838a8053121c0144463890600a21c1c3830051118625e802888bf13040144105820a00a222ec4bb00510df61be802888b712fc01444598a0200a222bc4f1005111562768028889b12dc0144447896600a221ec4b100510e1e1c38028886f13f40144389871200a21c0c3810051109e34780231891109634780230d2908f62c5823c883b28441064415850214ba209c5a918c909ee13d8b3486b3163454142558da609521a3c5b30ff10ce61ac807e803300641a3401b80360ce2201c2350da90ffe2d78c7283ff07fc31d43f996ea0bea1fbcc8905f50fce566819a87df2ff417d43ed93ee03d21eec9f901cd03be07782fc843b0d345dc831110ae218425384a515162f642f18225100a08721e7c48100510ee6242802886bb0dac6044303891200a2117c0cf155e0d7404a8be3045e08dc04083030ba90eb605589748753086c17d807f0f4a07821c6c57b0ac50e1634386ae86ff033c5f14367804627b41068bd113bd004e0098c6a83a3004c0e84037802600da09fc013027d0b3600982cc86af004c35d430b8026342a00ec01300390c2600986fc85fb004c4b642fb8026274a141c013117908e600989e48437004c4f5420d802627c20f0c013135103e6009846881eb004c4dc40e78026260a06ac01312a9030600985b680ff004c4ee4059835600f2028c985092225ea025c44901823212023c0131059008e025807f1419004e0f0801300b2014418580130066008c184804701f234ac028c6cd00a1023617e82fa80a33344009c01300fe023407a82388027039c14183090026011c10686d706ae0f7407383091a55004e4bb805900a2004c10d847f1536175c01189b680a3016400b880f0a1a03541a1808d00a216c402743098506111c286830900b229cc01e4309888e248a141c0e70cc207844d8844701ea248c0bd40f5888e01643528a6d14e610f2073c0f9008e0a0c07c80470dae03d4073805881ab016406a8af3133a03e402380f506120d5c01e430b959200f2184c0d515e6267407c804705071b5c1ee40d581aa111c491808d061225d41418ab5127e0162164c2c903b509be03f802883b70e342478478827704ec137419b80b2265a0bdc08d13e5002e0cd817b00162dba026c337001d00a602689c10052) (ReplayFast.packedGroup 6 0x9b64e889fb13990536342814c84cf25fc27d897a806b164401a8bee84b3101424c870e849f2644076897c849b26cc4be8679129d09064db89810cf2254a118cc7114f908be4ae822f1289085e0a282908427115421c405b848a016c321420f81821532105c21106a9002e0058b7e83e3107421d41e58926163a0f1c429099a0f7a0eac81b071500a6215802903c610a20e7c68509ba15b20e4cbf104260c8c4668c7482ef15342a985790306096204cc2fb0cc60d342bc80991341024e6618da101261bba0a7cab108ba053c46383bd0d5e13641e78463074e10a410b842e829f2ac40bb411f88ba0ae41de86af09b20f3c231814f023e10bc0e3c3a718e906e60e981d50b6601120d3c3810ba505b61c485ca80f716cc1ff8bff00ca05b403d415582ce05520b1c75102c5063e24f83a1084506165e38a8b027d05de22e86a081e30fac1b687a4818b1aac595851680f7114c020815501e2003c062812b00f505560668453153904fe27184e10d4e1aa432181fb0dfe073c0744105856a306a034c5f30af627ec527869f17a2217c20384090782138c51d806881fb15fc2bd82fc81f709dc077409f8cc60f7404f83388077278c01d8992813f09e44fd8952811719b44f74067802600ae01580470a460832031c4431565017e031805f08c900de4438cec802700ac04f801301ea00dc26284c3041a0944033826d01162ffc2638443066221ac061818f15f9022e015801301ea00dc261809f0dca0fd410f83d90661019e00980f5005600dc2628bff03c2039c11c820d0bba130c12881f3087a1a24372828305720b143b1817b0336079463080fd002e0a9c03f85790b52208c07d854104620bf42b081950c021f94273840d067d00de015801301ea0c34015803702d61b9400980f5013e28bc106818f088610e429a8d9b07ea0d0201bc01301ea027c01586e5088614e2009c09f00561b9400980670d46083401b853b07f60fd4073876305d20b9c128824b04e60a04032800f01aa066c0688313020a056201bc01300561b9403386a3041a027c0b5819b031e039c0b880d502de056c37286a3041a005c39b808b05fa1df401b81e080cf00ac291806681c31b9432b8c610a660422033c0130822027c015820d00ce07942c887f70ec605ac62c816b0b221b941058b41168606142aa4067802600ac3728067038e04fc070865710c614cc14340e183c201fc12982fd11fe161428980e101a904fe2d488ff0a2603542bc80e181ce066c17e82750172078401c820d0046005c153873701c1021e223844d00c9019e04f802b006f169c37283fd0cae092c31f81c90086019c0e3844b0601004e04f802b0dca021c0aa801307fa169c225865705be14f2009c12f01160bf40e3817b002601fc2648023041a0a840f088ff0b0a144c06a80390336039c00b803704ea1cdc43d82bd02861aca045caaf04fe16a431f8177008a30ac03240878822027c01586e5034e021c10583a3058605ac019853b16820fec0c28390810f069c04f802b0dca071c0458087155e09fc12980bd8c7e0114124886281170b041678862810f069c01586e5010e193432783f504960b6450e800e810f00ac07382fd038e05ec00982390d0601fc0d382a10dca021c045824b04da195c5a980d507fa02f40cd80b904ea0784106825d0b0a005c3c3803710f61e6c09f881c8117027c015800f15f6022a0d3c2a1005615e42c885a90b4e0bf447f81e10a26035401c839b0336039c05c827503721e3c39e80e18efa038409a803785fa06e43c68833147608e403f854103c207c42028409080e01bc089860102f6004c01b408b8336035411c807f0a820bf415086e501160fd43b2853b05a20b6c16f81a7193a24ec1ea83b9080a039c0f8c0b904ea0b520f2c02b07ea1b9430b824c82ab04bc2c88d1f1a0e2df2084c76305d1027e01585230056071c106809f0af2169c2c8807f0b520bf40aa802b08aa05ec0f082c1049609b406a84d90dca039c13a81090a520ba409781e5187e11920f2c5290582130c35c81db94020202084c0e701fa035411c85410bba177c015828303360a9c00b8313104608c407a8113044e106408480c282ab0254015409f841a00ac372823910ce01fc04f876303b617ac2fe815502f6092c0f841db80561b9404f876304720834433807f0a8217742ef802309b20a0c27b800f049609b432b864f01aa0ff4296861d03c2039c60b88cb05d205ec0cd82fd04e60a8400b8585104621ec640834902261acc19582bd044e115408080b5081a0b520bbc6e502ed063e2c887f683030ff45f540fd808e00ac3728239050617ac00985910fee193c326813104a20fec163806502120e3a07dc79f10fa0a6c14c80fd01f616f40f2810f0d6613940ce402b831e011c106802b02f62dac11c818f0436176c023820d005605ec0c081a38d962f6c1628b9708062fda0c0c26f01ea0bec14180d501ce066c19487eb17b61ebc0c0418f805601bc0bd418184de1234202868909b2141c0c08475072a084407e835e8057039c015819a82d32d0422c83a281e71a0c54587e30b761aaa015c04f006600aa042c1a3010900ae0cd802b031e05a411c807f0a82004c07a868305f603cc10684a101ce0d5c23682a710e210242038ae315ea20cc27184e1057600da079c0f500fe06a42a0868305f6))) (q (ReplayFast.packedGroup 6 0x962918043008227444db84dd080a00944f1869113b600cc6b440258a4601044e88043136e12344c085b9004a198c65a896b01da07b45aa40418a46010401e808500860104342813709ba026408a8bd1049d04de291803d131d04562ca83c51982153c310831f062e21941c585d28133073414d85eb179d010602186850022148c04c8399022a1374355888117b204dc19a804109ba1a145e889b3091a146c0ad8453168d04de1cc868509ba1aac43e8ae1069a2f4401989a2822b273c4d88405022a268419a89cd07ee198c4138858822b273c2c3834d10be215c51d8a8b0e5a0ae4082c03303b22fda04cc0430d0a07b40768b550cc621845ec809909ba2f3c5e88e03050e268a04cc1ed002203b4291809881db16bc08c4099939a1a145e880cf09b211040b9833d06c1010e0218d690022010c29189d109ba06cc28140438a46004404c810501da010c07d80ef198e25fa076c3d312f60fbc07680fb14cd04160088099040a076c2bc88650b9a17ac59080ec80870044069804317f60c846388a31039d010e26e8685039a010c0e740998022148c030839901da21f45708099179e06cc0e48b5481db1a146c386aa808717ec2fc8d170b0e0c445ee8c4d026e04540fc4011802235a400880ed136e010c29189d112a626045af8857151621644178aef04f222e404e89e3073209045d68683181e1aac0fe84e10066276c2a089950e2e0a4c693822681db010c008895313022d7c42b8a8b062a0e6c575805d07322b02021c523002227444a9898116be218439e88571516216454a82790d0a13741948ab10d5608944db831513c605341cc860317f625ac01e89a715a60d52008c52300860414008803d01da0d0c4c781a1029f165408c40ed8a46010c00882cb0cce218439e801510ae2a2c42f87c9178e00f408281cd0736358c6958973131e25144ae89890bde2e2456d877d07d6138c0b0823d0c8502166b1898f198e2572008c1050a46010c0d48399002202141a18335073603b4034889912ee25fc0a7897c80d30e6c0d081a7038e09e45af86790462216442b82a3054a0a4c15e82bb15de20bc5458bad14de2b6c116822702f201a469389d8838f22444a8814f129d06ee13c81ba834f252416c89b513660fb45af823105622f4442f82bd0576138451d817f1902103c16b41a18736264c44e898b029e2642076c39b139e25344bd83f7139a263c13c854117a22b9415e82bb063a293a042c011020a0e640d48523008601140428b550cc603b442f8857178e2a2c1cd8d7d052e04fc1f58cf9063205de45089a3029f15040344011820a0e640d4852300861a140a7833505820b1c202817709ba05345e78bd110fa0f74008894e82ef273c4a6897b139a09e459e414f873201140428b550cc62f3c42f8857139e26c44e68a3b15162e2439684050a8208cc64084e70d160a42082c5230086041404e82cb007a34ac3338973131e25144ae80b910b2217c4308589152a2bbc5e3873d168a053c1a1818f02ee1a842458423146e2d7417a801a82ef0a84463831f02ed053e4ae858912e602e444e85b90d1e0a6c4c485eb0efa0fac0c7816105b9027613f81ed013a16bc2a7818d05920b7a04ec26b008a027435081298592117c1db8d0f0b9635bc45783db020e0c0a04ec8c705660b840d38381013a2e140e941058a46010c3428105059600f4333830d10ae137454586ab044a1abc5e885eb050a0a6c24684ae820b053c2d7854f0a9a063418f8317020a306c3508129072e2e1445581d4829f07b4291804316aa053c245810c829f1a1408f84dd17a22ee44d1411f929a25ec2f289b0821b1a6435088c705660b4c0868d1c80bb11742318d61038e10ba021c11f00861174459831b00ba31d208fc305036601140428b551642010c18281b3023e0114042845d077a0a5c26c8d1d08c60c6c6b340ed939e10044a6897b1342273413c866915ca15b442f814514763544089836280870c1429182f10342010c16580ed17f60c840a6844510fa1f4c0f140ed83420b2c17884dd0d0a0c14291866710ae2a2c0a78b8915b6099c11289a501da0d54402831083430bc426e8685060a06cc1cc80450d5621f45708667013e021613f859703420212178c3050a4625ec178868507a625344bd8279139e06a40d980330cce2d544e6885910be2c342b6854115ca20bc51d8145057235445d18d1d04420b5c1938cbf06aa079c6aa430580c2076c4328305034e117463a430580c2076c43285cd0bd608142bc82cb039e0184182431580c235a2186c523131d0c16291830192f60bc6076898e85bf041435040618366072403041c7838e0f3a16dc1ed099e01820aac663179e217c1448a3b19b21102026c0cf145605540d5804c85b3252413c897685ab138c1aa42d187d604fa167c389067a0c12165c6d901dd0b1e63883ed136a26cc63e866317a2216442f885709ca139c34f882f14762a2c238801f0e4217240f382d6858326544c98991131615ec2a084050d3d04d609a825b08650ad6038844316c60492158c9b3167a26d214ec759062a1fa2103c48d004b1374202868510b2215c43081b1152a1f9c545829517b2009420d8475044a08cc17982ca804b127c012412f8512033422040658d321a6c09785cd0b96081c5268064853717342e588651a1e154a143c48d1755) (q (ReplayFast.packedGroup 6 0x343c1c38381128a0a2c03d4027804e07d401e819a852b109c1c7402783ea33c40fa803d004e078a10bc8571516085a013c98f12ba26442c1866510be28ec42b8a8b0522264c0ed866510ae2a2c42f8771030607040138b85050b0e24040402790ae2a2c2488285004d085e55884dd09220894142414d864216a42a6413d90da19ac10b8b7e80a71ebc14a813d0299008e011805280bf008c3f140118022017a152c02314bd0a7e0088466853b0044232421d8046087214cc01105d90a5e00883668527008c62640518022014207fc02301fd06c601181b0850b008c142429180460fc2143c011073d09c6011857083a300440e840e9804603a2136c023079109ae011837084d3008c58a426780221d5a131c01107cd091e0088aaa8483008c3ac423f8046339a11ec011059908ce0118abc844b008c112423180462f42116c011165908ae008889e842b004433a420d802223aa102c02305ed07b60118b6e83cb008c17c41e38022323a0ecc011196d07560088d5883a7008c2b641c9802233fa0e3c011187d06de0118b3c834f008c37641a380462b6a0d0c0231465063e01186fe830f008c4024179804634ca0bbc0230e7505d601187e882df008c538416380462b920b0c0111181055601186aa829f008c356414d804611da09bc02308e904be00889e68253008c35941278022083208fc011130904560088956821b00444dd4105802227b2076c01113bd037e00889d4818f00444fa40c5802226aa061c011056d0306011829e8177008c14c40b5802225ba04ec0111331026601182a7094e02d417b408f887a1b94221808f08aa14e429a866f145e05bc1fa8887018610c2045c4dd0115002e008802313be167c0d78767030e1f544f38cb711a6002a047c443042501de372881f0c9a193c1fa8076811b008c1b2408b804621845ec88571516124406240778496003a036c7a500d9016e01180770dfe016a014c023084100160148005008902163728171119608fa032c023055e12ac05d82f680c3033c0d5823e80bb12a4187870680830104331404388aa2aba020c00110b100d622a83e4805f1b94129827f004a0d72014c2530b3a2d42011c0230023148c0084021850202fa008c0110042010c009402180220084017892b00520044464802f008609c40108035008100a6014897a80871b6c010869b0d32213c463404181f601044f48971137a27842028a8680832e1c4ae80df1322160c5e74029802209c436d80210082232452d80650d3200d401483f90c22122c20a811e808300444e788c90042259407d82711362101401a8a87139900d636d80348043008436d85a9011d00c610386628053184c6a483a50ac900960b582c305d50086291801180220084365885100cd00860088067004200441854021802205ec17d80e7043600840f6807f0be60434245819b0d0e009402681e111060302012c01101ea05ec06a809d06de0ca2010c03105b5004600886cb10a200b401080fb148a148c1628bdb03462e5c2838509112e08ac33382e910b20a844638aef075e2812010c011036e2f6c36582c50d7e0f6c0468021097218c41bf8247182e049c17240218d962142008c0110a4633c400889870a4627bc01989e10af6009401489fb10b2217c54a8aef178e28ec010804d0022148c012898713de275c01989e10af600a44de89fb10b22a54577885f1476266c4628959013a09e405c8bad0cf227a41cd8d13167a063c0fe801f021e05d41344021937a27840d489d713de23144d680c107d627a404581fb0c86007c2ec899b042a008419281750c9100a613f804108ba024c014899b00ba10d402c8288804b00444f7852313ae261c01989e10af600944d681b3137a10142468b5d009a2562012c01113de148c4eb8987006627842bd88c5069a0fac42c885f10c22a545e38a3b17b200944ac899b0d1a010c4de8405091a096451b8bab0a420a7426f8162808701843778cb113d100964f783eb13c206a4462832903ca26f403089e90116007c0fd86430bb20f0a010c3eb0f4a176407881fb0f020c941348c208023004429180250086008404c8d69009a278c1cc80c710fa2b840428662818f274460782b906fe033c01989db16aa055204ccd6901da0302010c523004221f45708099007a25cc65a895c81330044010887d15c2013433181cd010b00cc5aa40218022148c0108085007a25cc4ae80fb11ae217c51d85110132053c12740998be61aac358865905720e340c88bf6810b0094010801107fe0b2408683990736144435540218042010c01280110a46026401e81cd1312257433183eb10be2f1c649808513260e6c5c4872d15b60b5204cc0430a46008401281a901820e641cd86ab0d5a00cc5aa80990cc6217c5e3813f07d605dc67c40c183da04a4086409996aa198c42f8bc713160c644d98e030d0e2f4409f86ac8043148c09b802110fa2b841a689a1066a09b2010c1370a46004401089cf0e5a0ae404c833507ee27344fd885f1476041204cc523134200844e78587069a217c51d872d0572041400840218a4610040128011026e263c0f6872107ee2734131866317a21ab442f82b9057a28ec050802117ed014e39d85170a36031c02981f8810b0a6c64580c10c4615ac097860a80870094008845d18bd010622e80610d42231c19183811869) (ReplayFast.packedGroup 6 0x33429c843f0022026c2ac403f95da218439e885915de02e436f8bad04ba0c3c0fe8111025a1d3c3b081650efa062201bc16b0dca00da013c50d012e0a1c435402182d61b9431c809d0042009c01bc3fd09ee112c29e4021813a05ac372808917fe021c33284f70886216429c8ab90916131c261842504a20a8406e8149006e10fa00ec01d0336001c00980e7007e018c03582090b520082035c0f5024e0c4c06a4063800e018c03384c30dca207c10f83f51a7e003a01fc5a7004301dc033401d8026001c00e8021007e031c08f80ed018a16043328859091601ac03d840516ba2aa408a80ad102901ae37280ed018a160433288571516027422184c7098601ac15080950b5223fc05a88c3029e0e1428985eb09b2087c19883f5006d025612880e080d7110c07680c50b02199442b8a8b10b21e741ad80ad00d616a405a88c3029e02ec2f58d3103b100fe010801d0916004c0038639007e22644c3897d12e625d42c0823300ea0aa4155897f06ee1b9440f849507420e741a8897712b6130c1ac821f12861494661403f80420074245803f13c2266c4d682a70b0208ca01fc021003a004c01f8006810f26442c08988807f025c01f406b8dca130c21682510cae31842928c0c807f1b942458639132226240138581098619941198251054200fc40f80a3193a281c174403f80d6023a010c01d09160084063898713360ecc0c188408043001c009803f023e2ffc086840501da169c03b812f104e21645af8021022900fe003801d007e25f44b988990b4e122c03b897f00ea160c31f895a80eb1994119885f10ae0aac51d8a8b0c1206b201fc0971322169c03b80750cca2d7c2c1894512ba0a2c05f401d803a004c0038639007e22644c3811f12fa25cc4ba85810cca216442f8857157228ec545860900c625dc24a87d705520aac0d68376807f007400980070a1a00fc0b080ed013a03142c08063021a101457681a110b221842a08a9515de1cf4097825900ee16a447f80b50a26045405c86df007209ec1878135037500fe003801d002618e40318097004f264444e898b13122bb42c080c110b10076003844b07fa1b9429a809504960602009c1030025001600280b48027004c063817b130e025c4cd4013804e001c01f819b003a004a02ec6e50b52094c043401d81ce01743728127002e21ec00e814f0bd60d4414d401d8dca007417e85a904a609fc043c02500ed017602e801280eb18fc047405d8dca169c1fe80770a9e05ac22b82c30d72021c29d403f800e143402e803f00ea25f44b98975126e25fc2a08581149e198c19688571516042203ac007007e0174013807502c203b408680c5013a076409785410b0219a442c885f10ae21845778aa714762a2c39e84070812158c07b8191027a23fc05a81010a260af408a812902721df209ec03f0dca11542d48253027a05c4227828b0a720f44043413d808a04545d781d6821335d46078609057a028203ac007007e017403a8667011f216442f8857002e28ec545899112ba0a444c9407584a616a400386e51846218c11b823500ea01142f3405d800e009c01f805d023e25f44ba85810cca216455c8c8b007e1b94047848b010e0204546825102da0a84051861102110176003803f004e143402e80ed021a031404e85810cc6215c4308a8b0e7a182409e88ff016a00741358513030e1df408a413d8dca16a41298c2300ee17ac0b5814f0572072a02ec007007e16e43728639191615e42d4866511fe216455c8aef00f6005c0f28a6f13222624047808703e60ddc02e85131289023e2d48455079e118c687855310ca17343238146807f1b9422a817d030209440434027811e001e01f8007004e03fc009403f827a00fa0b4c859002e263a09ec13d000e00cc0f1413d800e009c01e866719e2085c081c59102d2020207fc60d10ca347a013c033000f001c01e819b000e33c4003803d004e263a060c497080a2d740004027800e078c0138007007a262c31c866710b22ae425084250402215c545886117b205dc0d88a950e46217c51d8771007a257458f89730b060a44213837707422b7420d84230cba02e412b889503f1001e013800701ea0bec09384a101ce16a40cd8cdd0765001e0138007137a031c4eb8987078e266a03dc10d002e262a003c007007f25ec06f8097131d001e013803f000e22644bb811f12fa25cc4bf86670942216442b8ae103ee177c2ee8ab9151613840de822710d9001e0d4807b012e03b4097810d0a82199c42c885f10ae2184577882f14762a2c39e82690c961824005807902fe06bc2c087610e661c2c00380c480f7075404e889d1322264c33381b10a82216442f885701fe2ae451d8a8b09c20a54436813d0f7606742c082211a3205d201fc2530b52009c31c85b9007e22644bb811f12fa25cc33384a10116216442b886103622a5455c879d15162f640de8a8d04d2182415082a902fe0ddc3a383a115ba106c0ad840918b2040c15c87630182077c40d403f8b72094c2d4863900f6025c076810d0cce216442b8861040e2bbc545873d04d2192c304807902fe06bc3b087330e16001c14786110c26207c14480d116e61102003c1a9068600fc0d48347022a19e40dd8bad05460324003818880f716e42d4863913160754333854d0a9e081c42c8307031a2a5421185590172)))) (q (q (ReplayFast.packedGroup 6 0x84012802d000a000414c8859013d0096010802d004a0144010802d000a012c19c8859002e2642025c021058a34740128a0910c22f6442f87c910b22bbc016826f092215ec11982a7055e178c2f080050026251444e84110366280402b898903061ee41f58c4b04be035c2904025804209bc00089d10922199c42c8ab91a81008600081d1004a22644bd897d00422602012c025000207441808025006e001401e800103a2093c165800101fa29fc2f9816310b2217c42b886103a62ae45e38a3b15161cf427184e10bc6109c2f0801500960d5201bc0011ad20742012c00103a20014012827912a6253c4a6889104060fca012c00103a2009401b8051939a05a45044037804a00dc027c097132100de0d480010af628242eb85f302c6216442f8857039e074c15c8017178e2a2c1688d1d007626241c48010804b000400fc097132900160008005004a047c07d80ed14fe217c51d8105006e0b1407680fd17ee064400f8875025d012e02b818f04421f040364025800a000401b802d004a01264c783f7014e2592012c005006e0004016804504de124407d82c515f62fdc11a80810d8a13645dc811b004901164ed899512d6160c0534037800a00f400e8005007a263c00081d1000a00f46b48b1f12ba15fc2f9816303a60ae409984e304162bea017c27106f500965aa837313110016002801b858a000402680cf06fe34745f0850716020bfc0b3815902a2026c1d540058002074400d800512f625f40008981113200861018972800b001400dc1a900160134062400b81da0004082857b01be07441a6824704c60a5c42f818510ad0016002804d019e06ac005800116aa198c42c80170419002e0008b55019e07443318859002e002c10b898e801700040128cdf02e5001600081d1003606a4000800501be03b4097809d020a28242a081630af6216442f885705760af44178a3b1516002a00dc00103a2001400081d104ce03b4082857b02c6074c15c84d91a3a033c19e8440800b06a4000804d16aa199442c885f10ae005c5e38a8b132a263c4c8898902c60b4411840018042006c000802f01de0014018c6d904ca039a002c01b000a00860108067003600cc07f40218036000401980fb005a000400d803301f624aa00dc06f00360084073800104e6021406a827505fa017403340218036000413986e5010a0b2c12985a900ba02f200dc01b05f6008401881270922039c00080d504ea0bf41ab886f0fde0ca40fa80f48063000413980e701aa09d417e82530b520bec09383f303ea03d42508049030606e40ee819f008a0a2401f844101a2020400783830021008600d807f02f6039c0008021004f034c17d81270336013c374801703520aec15e887b04fa09a40ce8792804305ec010819b006e013a011c44501022b5423083ca8043033c02c819a8037000401382cb0b52094c02580211132261c08f897b12fa250c02884dd011607dc05587ef12ea053416c81a5080a1edc09b841b01b202c41c982f30036146c2a2805f101900860258001004e0b2c12985a90c7209e44ac894d022a253c44884dd092200c416c808b004202ac407887b0a360894011404b800209cc01382cb0b52012c029804501f2092414484390876034465d405380020b2c2d48118804b00941448440809700040fa82ca808317f42a0817903da079c0e2403f86660cdc3b18d1c8063000413c82cb029a251c14c88590155009e00080cf004a009c4c3811f12f625f449585a9068e094c01b808b0759009e00080cf004a009c069863901f60d1c01b803101be22b41fc8041136100c631c803f018e03b4062810d0b022f3c2fe8030807f18e4248803f13c226444d982150dd21374202886901e6014a01fc491007e005c42c887b015626b43048619002e21ec40784170047061c011403f9336262410b80aa806f094c2d480cf0512110401b8c150ec500de1a380cf051211042d48d1d06762dca013c00104e6033c66180930dde0f5c3b18081009600941448415001e0a7c12981c710ed00960d58059003b03ec4b9401383aa262c4a28405174900461998c52800301bc0004007892e2e92002c02f0dca05c414088cb000a0b0c065802505ce01f4128812b018500162c8836b07c100060088013000e00fc031801d000203d406a812701ce0c4c0cd4001800e004c0088063006e00fc31c80051132047c4ba8977092e10143338aa9004e216442b8117152a0004562820100be02dc2a48376804f2d94212400580c600dc31c8591007e009c062810d080a007408a806b10b22e4c002406b81722a5457781b5083d009e04b8667113a009c4c5401d8b222c6c3b1801c80c71b942c88b1b01c900fe37285911636039422186e50b2205ac27b85390876130c2a781530d71009e42c8021952a04743db401d89ee05ac372844f019a2bfc29c815907f6048c14e40118022066c073801d0026001c01b816b0dca13dc010806b089e2bfc06682090a720fec12980eb0539004600e80070022278406389871336005c42c803715da26b2008c01d0026001c31c80111132047c4be8973004225dc24b803712ea160424a807504660aa415583768043110c4354011803a001c0b586e50262004c2868021004e025c0b080ed021a101401b80c50b022bb40d088590a8a150427b8a95025e096401f8115089e) (q (ReplayFast.packedGroup 6 0xbec093800701ea12840d4817b0002086c03f85f301ce0a0c0698065009a07841f5857d047e138c2f085e3001204442908783102620345e38a8b0049001e002807f0002086c0d981e10afa0bec1f581a902f617cc0738283024e001c06a819b0132005c422887b075207ec2f087210649001e002817b0002086c03f85f301ce049c069819b002e21ec1848154800b0014003800d0025001e0008007005a0722003c013000a001c016803d0595001e0028013006600dc01e80071132261c4ad88d70016090c4b9400b91ae218439e88571516217c3e4877110b22ae42c488991286143401a804312ea25dc01c800b0286007c27480a1100e07040c9818a801708940e982930bf205040f78354800f0014009803d006e00cc28680210016003c00389bd114a258446b8589003a216442b88610bc2267455c8a8b0e7a00e42f182a50242052c3988753005209ec07180af0192139c0a08292801f00cc448894112b2252446b8589014e2c34202849710b217841198a950fce0abc15685d700ae052c3ea87470f6e300401781a6801700840028013007a00dc019800117f6110c03881cd10d61994007885910c2084455c80170e7a178c1528945131200544cd800b09ce1994430873d00160a4c0a0803912b900860028013007a00dc01980010a1a00d40e6866510b2218455c80170e7a00fc00a8989008a09b4010874f12ba02e410c877c808b00040028033002600f4695804388aa000421e82b5083100fe4a2803d80662e2c1044037800a00cc0008aea803b1bcc52a85eb09b2074a009c0050276004c002800100660722009c005027600b401e801d005a00f44b98667005a00f44c7803f10ae2a2c021803710c21cf400a8001005a07345ec885f178e216455c803d03a2068c2f1894512ba26241f58c930026138c1114037805a00da021c0050002074437985eb02aa136452a403f805a00f400081d10cce215c545885f178e216455c80d3000200144c78d6912ba22742c48b8b13120fac10e8c9309c6004a016c0330009004e2f1842703460de2005cb0d06f100160058013000200140e44013805a0016137800100160414076811f0026045413c8a0910be28ec2bd800509ea2984097822d036e0c9c202843908860432016c00b023e004c08a8279000204140768a0910b22bbc04e871710c21cf442b8a8b10be28ec3e48bc70af6001413380c703a618240a7814509b206a42bd850d00460314016819d00f21d343c08769005200940ae8a74805b05840b783c102260d2c0fd83a10799008e225803f0871004e000800b0026001412a81c880270184002400b80260014005897d01f609e4030894e8027008c4b98023002600b44c388990af6010c121866280870014011802d0002004c4c385d712fe3594005850d00860b2c4fd823110ae2a2c633860905720af468e80a10712020a01dc44b007e084a011c00b04f209dc0098023000900960fd80e90c85008e2eb857b014a08bc4c94007880a001a010c5e30bc20794088401f82de157a005c00b002625f4002802d130e175c4bf800107ba35940e98665113225cc121816305760af428680a107620a146b7400b80260014005802110b2217c42b8ab915de005c5e3877114762a2c2f18a6f1322257400f82a50bc204443d4850d0002008c2bd85f302c6074c27382bf011a065c02d810b068a159a00fc0210002115400f402191ae28244b3401f84de216400b899b011e007c040400b8042004c002800b132208ac00b88590cca323404881b30499002e0008a090bc2216455c8017054a002c011c99b14c2175c01d400b941221645778a6f0bc604443c188571516217c51d8bc7002e15ec0d480010bae17cc0b180e90076074c15c8643045e347405482ef0332002a010c04f000a115413780130002282442c80171336175c0b1803b0572347400fc389079e0c0c2268107115e172a009c001130201140008981000a007c13c895301222d540098662803f000400f89808027216400b8994801704b4090876100410016009811f000a045400080ed020a037c00580b5004a0b144fd885915de09e404e8d0913f6216454a826f065204344308bd910be28ec3e48aef04f215ec38b802300920fa4247851709b20e842ec8d25025e0314528844503e1012613c87170af6058412d812106d2065414681b707990096005800100260722005c013023e001408a827901be0004076810513f6216454a800b04de0ca4086827f058a06a44308bd910be2f1c577857b1a3a0bbc18d809d0e2e012401282a31409012613783e9091e145c29084d902b630bc122823b05c630a4500402581be04544fd886117b2216454a8329021a008c42f8a3b15de15ec0b08111025a04843c1876106d2009424583e3037e0664010402593f6217c51d8bc710b22bbc08a82790af6037c3fe842f018a02b4078825f03320622011c16100e6137c0af834f0e02122c3fe80c4801706a4009811f000a045413c8001020a03b42bd80df03a2099c131800b039e0ae40628d1d004600441c480688043062441b81c4802700140008021005a0094024804b0026259c2c480a71321004e02582cb141221845ec885f14762164577826f092203f411982a7055e178c2f08013128a22744ae8111021e07ac0408195048228040e18183106d012e0008044804b) (ReplayFast.packedGroup 4 0xc19080ad14060982005c00500fe001417d8127001603d42508001043605ec2f9800701ce004c008819b03c2005c153805507d615f411f884510f604fc57a401385f6049c250802709ba101406a845102a9004600282fb024e002c07a84a10002086c0bd85f301ce0a0c0cd830b06ae005c153804d10de21c4407887b15ea03543f7883314d21c8413482b9045228dc0d78d1d0fa2004402083890471002e0008005043605ec2f982fb01ce049c0cd830b002e01540d9884510f607840aa814f0afa0b42003c0070276002a007c2c5003621d45fb400b800a00040938047000e2984003826f000a003c07a8405024e0bec248800100fe086c073819b0766002c23680650166150c00982fd0bc20062009c005050601fc2a2854303d21d840d481fe801f0014093800704de0bec24880e703360ecc0c181da800f001c0008005001b00cc1854007800a003407a817b0002086c03f85f3000e039c093830b0336005c43d8155029e018426c82b901aa347405c800b0916125c0238389079d0036003800988860014000817b043601fc2f980e7024e0c2c0cd81b3002e21ec0aa814f00c2136415c84391a3a0cec18d81250859001e0008005061600cc00080050616001417d80e7024e001c07a84a10012035405c819b00170a9c1024009800a))) (q (ReplayFast.packedGroup 3 0x5c15380f50f8a21ec05c814f0e420ae415e8d1d151e086c0bd85f302aa15f409380a102de0cb41a58047060e0b3a007c0050006039c09381b30076066c07a8497054e08f426c8022801b0004001800500c20c2a001c0030276001400180010019002e01882fc8007002c0028001000603d4008800f0055004600282fb024e09bc24880e701aa0ca43f7886f06ad000e003800b000a0bec093826f092201fc000821b01ce066c00b87c5101e000c0f083eb0afa175c11c80810636004400d80d51756148426c80db0fda0d4c312832702ad0046000820e8007001409382fb001609bc248835710de1e2c073819b054e) (q (ReplayFast.packedGroup 1 0x1401e8033001500060018001000a049c0048a61008d0026002807f0002086c0bd85f3000e003401882fd001e078406a80030a1a039c093819b0012) (ReplayFast.packedGroup 0 0x8003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2300978 : (runProg 6 (evenMask 217) (s2300978,get4 s2300978 0) p2300978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h54 h58 h59 h64 h91 h96 h105 h107 h113 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have u90 := (R u121 (R u91 (R u89 Z1246 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1255 89) 91) 121)
  have u81 := (R u121 (R u91 (R u89 Z1257 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1258 89) 91) 121)
  have good : Claims4 f s2300978 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u54 (R u6 Z1077 6) 54),Z2060,Z2819⟩,⟨⟨(R u71 Z308 71),Z3885,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 (R u91 Z1407 91) 96),(R (R Z2323 u105 105) u125 125),(R u57 Z3112 57)⟩,⟨⟨(R Z601 u5 5),Z3975,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u65 Z1673 65),(R u107 Z2421 107),Z3337⟩,⟨⟨(R Z814 u25 25),(R Z4059 u90 90),(R Z814 u25 25),(R Z814 u25 25)⟩,Z1886,Z2655,Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3784,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1127 7),(R Z2142 u58 58),Z2844⟩,⟨⟨(R u1 Z370 1),Z3915,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1481,Z2341,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3997,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u114 Z1733 114),(R (R Z2461 u44 44) u64 64),Z3388⟩,⟨⟨Z931,Z4105,Z931,Z931⟩,(R u54 (R u6 Z1924 6) 54),Z2682,Z3595⟩⟩,⟨⟨⟨Z187,Z3824,Z187,Z187⟩,(R Z1184 u32 32),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u54 Z2872 54)⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,(R u96 (R u91 Z1565 91) 96),Z2365,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4015,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1795,(R u57 Z2499 57),Z3441⟩,⟨⟨Z973,Z4134,Z973,Z973⟩,(R u7 Z1976 7),(R u54 Z2707 54),Z3651⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3863,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1294 u25 25) u58 58),Z2265,Z3052⟩,⟨⟨(R Z551 u44 44),Z3955,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u96 Z1628 96),Z2390,(R u96 Z3308 96)⟩,⟨⟨Z752,Z4037,Z752,Z752⟩,Z1837,(R Z2615 u59 59),Z3495⟩,⟨⟨Z1009,Z4157,Z1009,Z1009⟩,Z2017,(R u54 Z2767 54),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1095 70),(R u57 Z2074 57),Z2824⟩,⟨⟨(R u71 Z312 71),Z3897,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u91 Z1411 91),(R (R Z2328 u105 105) u125 125),(R u57 Z3122 57)⟩,⟨⟨Z633,Z3979,Z633,Z633⟩,Z1694,(R u107 Z2427 107),Z3352⟩,⟨⟨(R Z868 u50 50),(R Z4078 u93 93),(R Z868 u50 50),(R Z868 u50 50)⟩,Z1895,Z2665,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3791,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1144 71),(R (R Z2164 u105 105) u122 122),Z2849⟩,⟨⟨(R u1 Z383 1),Z3921,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1490,Z2346,Z3231⟩,⟨⟨(R u70 Z674 70),Z4003,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1747,Z2465,Z3415⟩,⟨⟨Z951,Z4110,Z951,Z951⟩,(R u70 Z1940 70),(R u114 Z2686 114),Z3608⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3829,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1196,(R u107 Z2253 107),Z2894⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3939,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R u96 Z1570 96),Z2369,Z3292⟩,⟨⟨(R u71 Z717 71),Z4021,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1812,(R u57 Z2506 57),Z3454⟩,⟨⟨Z981,Z4138,Z981,Z981⟩,(R u71 Z1988 71),Z2726,Z3656⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3873,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u91 (R u89 Z1351 89) 91),Z2275,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z574,Z3961,Z574,Z574⟩,(R u96 Z1637 96),(R Z2404 u43 43),Z3317⟩,⟨⟨Z772,Z4043,Z772,Z772⟩,Z1849,(R Z2620 u59 59),Z3505⟩,⟨⟨(R Z1027 u5 5),Z4161,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z2025,(R u54 (R Z2778 u50 50) 54),Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3760,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z1110,Z2117,Z2835⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3903,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1421,Z2332,(R u54 Z3166 54)⟩,⟨⟨(R u6 Z644 6),(R Z3983 u90 90),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1716 u50 50),Z2439,Z3375⟩,⟨⟨Z898,(R Z4084 u93 93),Z898,Z898⟩,(R u6 Z1909 6),(R u114 Z2674 114),Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1152 71),(R Z2169 u122 122),Z2855⟩,⟨⟨Z425,Z3927,Z425,Z425⟩,(R Z1502 u32 32),Z2356,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z686,Z4007,Z686,Z686⟩,(R Z1772 u43 43),Z2473,Z3425⟩,⟨⟨Z957,Z4115,Z957,Z957⟩,Z1958,Z2691,Z3632⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3837,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u96 Z1204 96),(R u107 Z2257 107),(R Z2908 u118 118)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3943,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R u96 Z1616 96),Z2377,(R u96 Z3299 96)⟩,⟨⟨(R u71 Z727 71),Z4027,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1823 u44 44),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3471⟩,⟨⟨Z992,Z4143,Z992,Z992⟩,(R u71 Z1997 71),(R (R Z2750 u118 118) u125 125),Z3663⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3877,(R u7 Z294 7),(R u7 Z294 7)⟩,(R (R u91 Z1373 91) u123 123),Z2287,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z579,Z3967,Z579,Z579⟩,(R u1 Z1644 1),Z2412,Z3321⟩,⟨⟨(R u96 Z784 96),Z4047,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1860,(R (R Z2641 u113 113) u123 123),Z3512⟩,⟨⟨(R (R (R Z1056 u69 69) u81 81) u93 93),Z4165,(R (R (R Z1056 u69 69) u81 81) u93 93),(R (R (R Z1056 u69 69) u81 81) u93 93)⟩,Z2035,Z2810,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3767,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1120 7),Z2135,Z2839⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3907 u90 90),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1450 u25 25),Z2336,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u6 Z651 6),Z3991,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u114 Z1725 114),(R Z2457 u44 44),Z3382⟩,⟨⟨Z911,(R Z4088 u93 93),Z911,Z911⟩,(R u6 Z1918 6),Z2678,Z3585⟩⟩,⟨⟨⟨Z161,Z3813,Z161,Z161⟩,Z1158,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2859⟩,⟨⟨Z437,Z3931,Z437,Z437⟩,Z1534,Z2360,Z3247⟩,⟨⟨(R u7 Z695 7),Z4011,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u107 Z1780 107),Z2484,Z3434⟩,⟨⟨Z965,Z4120,Z965,Z965⟩,(R u7 Z1968 7),Z2700,Z3641⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3859,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1290 u25 25),Z2261,(R u57 Z2923 57)⟩,⟨⟨Z539,(R Z3947 u90 90),Z539,Z539⟩,(R u96 Z1624 96),Z2382,Z3304⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,Z1828,Z2595,Z3483⟩,⟨⟨Z1001,Z4153,Z1001,Z1001⟩,(R u71 Z2003 71),(R u54 Z2756 54),Z3684⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3881,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1391,Z2300,(R Z3103 u123 123)⟩,⟨⟨Z587,Z3971,Z587,Z587⟩,(R u1 Z1655 1),Z2416,Z3328⟩,⟨⟨(R u1 Z802 1),(R Z4054 u90 90),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1874 u5 5),Z2647,Z3519⟩,⟨(R u54 (R u6 Z1067 6) 54),Z2049,Z2814,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u70 Z1086 70),Z2061,Z2820⟩,⟨⟨(R u71 Z309 71),Z3886,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 (R u91 Z1408 91) 96),(R (R Z2325 u105 105) u125 125),(R u57 Z3116 57)⟩,⟨⟨(R Z602 u5 5),Z3976,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u65 Z1679 65),Z2422,Z3339⟩,⟨⟨Z845,(R Z4060 u90 90),Z845,Z845⟩,Z1889,Z2656,Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3786,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1129 7),(R (R Z2143 u44 44) u58 58),Z2845⟩,⟨⟨(R u1 Z373 1),Z3916,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1486,Z2342,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3998,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u114 Z1736 114),Z2462,Z3390⟩,⟨⟨(R u91 Z933 91),Z4107,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u54 (R u6 Z1925 6) 54),Z2683,Z3596⟩⟩,⟨⟨⟨Z188,Z3825,Z188,Z188⟩,(R Z1187 u32 32),(R u107 Z2250 107),(R Z2884 u64 64)⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3936,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,(R u96 (R u91 Z1566 91) 96),Z2366,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z704 7),(R Z4016 u90 90),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1799,(R u57 Z2502 57),Z3443⟩,⟨⟨Z975,Z4135,Z975,Z975⟩,(R u7 Z1977 7),(R u54 Z2710 54),Z3652⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3864,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1295 u58 58),Z2267,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3956,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u96 Z1634 96),Z2392,(R u96 Z3309 96)⟩,⟨⟨(R Z760 u32 32),Z4039,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1839,(R Z2616 u59 59),Z3498⟩,⟨⟨Z1013,Z4158,Z1013,Z1013⟩,Z2019,(R u54 Z2768 54),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1097 70),(R u57 Z2081 57),Z2829⟩,⟨⟨(R u71 Z313 71),Z3900,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1418 96),Z2329,(R u57 Z3123 57)⟩,⟨⟨(R u6 Z635 6),Z3980,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1695,Z2432,Z3353⟩,⟨⟨(R Z870 u50 50),(R Z4079 u93 93),(R Z870 u50 50),(R Z870 u50 50)⟩,(R Z1900 u69 69),Z2666,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3792,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1146 71),(R (R Z2166 u105 105) u122 122),Z2850⟩,⟨⟨(R u1 Z386 1),Z3922,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1491,Z2348,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4004,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1749,Z2469,Z3417⟩,⟨⟨Z952,Z4111,Z952,Z952⟩,(R u70 Z1944 70),(R u114 Z2687 114),Z3610⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3830,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u96 Z1198 96),(R u107 Z2254 107),Z2904⟩,⟨⟨(R u91 Z506 91),Z3940,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1578 91),Z2371,(R u96 Z3294 96)⟩,⟨⟨(R u71 Z721 71),Z4023,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1820 u44 44),(R Z2511 u50 50),Z3458⟩,⟨⟨Z986,Z4139,Z986,Z986⟩,(R u71 Z1991 71),(R (R (R Z2747 u113 113) u118 118) u125 125),Z3658⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3874,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u91 (R u89 Z1360 89) 91),Z2276,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z576,Z3962,Z576,Z576⟩,(R u96 Z1638 96),(R Z2408 u43 43),Z3318⟩,⟨⟨(R u96 Z775 96),Z4044,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1850,Z2626,Z3508⟩,⟨⟨Z1034,Z4162,Z1034,Z1034⟩,Z2028,Z2806,Z3707⟩⟩⟩,⟨⟨⟨⟨Z35,Z3761,Z35,Z35⟩,(R u7 Z1113 7),Z2122,Z2836⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3904,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1430,Z2333,(R u54 Z3178 54)⟩,⟨⟨(R u6 Z647 6),(R Z3984 u90 90),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1718 u50 50),Z2444,Z3376⟩,⟨⟨Z899,(R Z4085 u93 93),Z899,Z899⟩,(R u6 Z1912 6),(R u114 Z2675 114),Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1153 71),(R u107 Z2201 107),Z2856⟩,⟨⟨Z431,Z3928,Z431,Z431⟩,(R u96 Z1522 96),Z2357,(R Z3237 u59 59)⟩,⟨⟨(R u7 Z688 7),Z4008,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u107 Z1774 107),Z2476,Z3427⟩,⟨⟨Z959,Z4117,Z959,Z959⟩,(R u7 Z1962 7),Z2692,Z3633⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3840,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u96 Z1207 96),(R u107 Z2258 107),(R Z2909 u118 118)⟩,⟨⟨Z527,Z3944,Z527,Z527⟩,(R u96 Z1617 96),Z2379,(R u96 Z3300 96)⟩,⟨⟨(R u71 Z729 71),Z4028,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1824 u44 44),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122),Z3472⟩,⟨⟨Z998,Z4144,Z998,Z998⟩,(R u71 Z1999 71),(R (R (R Z2751 u113 113) u118 118) u125 125),Z3666⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3878,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1375,Z2294,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z580,Z3968,Z580,Z580⟩,(R u1 Z1647 1),(R u107 Z2413 107),Z3323⟩,⟨⟨Z787,(R (R Z4049 u90 90) u93 93),Z787,Z787⟩,Z1863,(R (R Z2642 u113 113) u123 123),Z3514⟩,⟨⟨Z1057,Z4166,Z1057,Z1057⟩,Z2042,Z2811,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3769,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1122 7),(R (R Z2138 u44 44) u58 58),Z2840⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3908 u90 90),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1451 u25 25),Z2337,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z656,Z3992,Z656,Z656⟩,(R u114 Z1727 114),(R (R Z2458 u44 44) u64 64),Z3384⟩,⟨⟨(R Z919 u27 27),(R Z4089 u93 93),(R Z919 u27 27),(R Z919 u27 27)⟩,(R u6 Z1920 6),Z2679,Z3589⟩⟩,⟨⟨⟨Z162,Z3816,Z162,Z162⟩,Z1163,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u54 Z2860 54)⟩,⟨⟨Z440,Z3932,Z440,Z440⟩,Z1549,Z2361,Z3257⟩,⟨⟨(R u7 Z697 7),Z4012,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u107 Z1783 107),Z2485,Z3436⟩,⟨⟨Z966,Z4121,Z966,Z966⟩,(R u7 Z1971 7),(R u54 Z2701 54),Z3642⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3860,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1291 u25 25) u58 58),Z2262,(R u57 Z2924 57)⟩,⟨⟨Z544,(R Z3948 u90 90),Z544,Z544⟩,(R u96 Z1625 96),Z2384,(R u96 Z3305 96)⟩,⟨⟨Z739,(R Z4032 u90 90),Z739,Z739⟩,Z1830,Z2606,Z3488⟩,⟨⟨Z1002,Z4154,Z1002,Z1002⟩,(R u71 Z2004 71),(R u54 Z2757 54),Z3689⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3882,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1395,Z2301,(R u57 Z3106 57)⟩,⟨⟨Z590,Z3972,Z590,Z590⟩,(R u1 Z1656 1),Z2418,Z3331⟩,⟨⟨(R u1 Z804 1),(R Z4055 u90 90),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1875 u5 5),Z2652,Z3521⟩,⟨(R u54 (R u6 Z1073 6) 54),Z2051,Z2815,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u70 Z1089 70),(R u57 Z2070 57),Z2821⟩,⟨⟨(R u71 Z310 71),Z3895,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u91 Z1409 91),(R Z2326 u125 125),(R u57 Z3117 57)⟩,⟨⟨Z610,Z3977,Z610,Z610⟩,(R (R Z1687 u105 105) u113 113),Z2424,Z3341⟩,⟨⟨Z847,(R Z4061 u90 90),Z847,Z847⟩,Z1890,Z2657,Z3550⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,(R u7 Z1130 7),Z2154,Z2846⟩,⟨⟨(R u1 Z377 1),Z3917,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1487,Z2343,Z3211⟩,⟨⟨(R u70 Z670 70),Z3999,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1741,Z2463,Z3412⟩,⟨⟨(R u91 Z942 91),Z4108,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u70 Z1935 70),(R u114 Z2684 114),Z3602⟩⟩,⟨⟨⟨Z189,Z3827,Z189,Z189⟩,(R Z1189 u32 32),(R u107 Z2251 107),Z2890⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3937,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,(R u96 (R u91 Z1567 91) 96),Z2367,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z706 7),(R Z4018 u93 93),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1806,(R u57 Z2503 57),Z3445⟩,⟨⟨Z976,Z4136,Z976,Z976⟩,(R u7 Z1978 7),Z2712,Z3653⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3866,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u91 (R u89 Z1349 89) 91),Z2268,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3957,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u96 Z1635 96),Z2396,(R u96 Z3310 96)⟩,⟨⟨(R Z763 u32 32),Z4040,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1847,(R Z2618 u59 59),Z3500⟩,⟨⟨Z1019,Z4159,Z1019,Z1019⟩,Z2022,(R u54 (R Z2775 u50 50) 54),Z3699⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1100 70),(R u57 Z2083 57),Z2833⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3901,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 Z1419 96),Z2330,(R u57 Z3124 57)⟩,⟨⟨(R u6 Z638 6),Z3981,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1698,Z2435,Z3372⟩,⟨⟨(R u114 Z884 114),(R Z4081 u93 93),(R u114 Z884 114),(R u114 Z884 114)⟩,(R Z1901 u69 69),Z2667,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3799,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1148 71),(R (R Z2167 u105 105) u122 122),Z2853⟩,⟨⟨Z421,Z3923,Z421,Z421⟩,Z1499,Z2351,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4005,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1752,Z2470,Z3422⟩,⟨⟨Z953,Z4112,Z953,Z953⟩,(R u70 Z1946 70),(R u114 Z2688 114),Z3613⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3833,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u96 Z1200 96),(R u107 Z2255 107),(R Z2906 u118 118)⟩,⟨⟨(R u107 Z507 107),Z3941,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u91 Z1579 91),Z2372,(R u96 Z3297 96)⟩,⟨⟨(R u71 Z723 71),Z4024,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1821 u44 44),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122),Z3469⟩,⟨⟨Z988,Z4141,Z988,Z988⟩,(R u71 Z1993 71),(R (R (R Z2748 u113 113) u118 118) u125 125),Z3660⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3875,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u91 (R u89 Z1362 89) 91),Z2280,Z3095⟩,⟨⟨Z577,Z3963,Z577,Z577⟩,(R u96 Z1639 96),(R u107 Z2409 107),Z3319⟩,⟨⟨(R u96 Z777 96),Z4045,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1851,Z2630,Z3509⟩,⟨⟨(R (R (R Z1051 u69 69) u81 81) u93 93),Z4163,(R (R (R Z1051 u69 69) u81 81) u93 93),(R (R (R Z1051 u69 69) u81 81) u93 93)⟩,Z2033,Z2807,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3762,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1116 7),Z2124,Z2837⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3905,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1431,Z2334,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u6 Z648 6),(R Z3987 u93 93),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1721,Z2450,Z3378⟩,⟨⟨Z902,(R Z4086 u93 93),Z902,Z902⟩,(R u6 Z1914 6),(R u114 Z2676 114),Z3582⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3810,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1155 71),(R u107 Z2203 107),Z2857⟩,⟨⟨Z433,Z3929,Z433,Z433⟩,(R u96 Z1523 96),Z2358,Z3245⟩,⟨⟨(R u7 Z691 7),Z4009,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1775,Z2482,Z3430⟩,⟨⟨Z962,Z4118,Z962,Z962⟩,(R u7 Z1965 7),Z2693,Z3635⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3854,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1212,(R u107 Z2259 107),Z2910⟩,⟨⟨Z533,Z3945,Z533,Z533⟩,(R u96 Z1622 96),Z2380,Z3301⟩,⟨⟨(R u71 Z730 71),Z4029,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1825 u44 44),(R (R (R u114 Z2593 114) u118 118) u122 122),Z3477⟩,⟨⟨Z999,Z4145,Z999,Z999⟩,(R u71 Z2000 71),(R (R Z2752 u113 113) u125 125),Z3670⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3879,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1389,Z2297,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z583,Z3969,Z583,Z583⟩,(R u1 Z1649 1),(R u107 Z2414 107),Z3325⟩,⟨⟨(R u1 Z795 1),(R Z4051 u90 90),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1866,(R (R Z2644 u113 113) u123 123),Z3515⟩,⟨⟨(R u6 Z1063 6),Z4167,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z2045,Z2812,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3771,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1124 7),(R (R Z2140 u44 44) u58 58),Z2841⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3911 u93 93),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1453 u25 25),Z2339,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3993,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1730,(R Z2459 u64 64),Z3385⟩,⟨⟨(R Z924 u27 27),Z4102,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u54 (R u6 Z1921 6) 54),Z2680,Z3591⟩⟩,⟨⟨⟨Z163,Z3817,Z163,Z163⟩,Z1170,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u54 Z2862 54)⟩,⟨⟨Z442,Z3933,Z442,Z442⟩,Z1550,Z2362,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4013,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u107 Z1786 107),Z2486,Z3437⟩,⟨⟨Z968,Z4122,Z968,Z968⟩,(R u7 Z1973 7),(R u54 Z2704 54),Z3644⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3861,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1292 u25 25) u58 58),Z2263,(R u57 Z2926 57)⟩,⟨⟨(R Z549 u44 44),(R Z3951 u93 93),(R Z549 u44 44),(R Z549 u44 44)⟩,(R u96 Z1626 96),Z2385,(R u96 Z3306 96)⟩,⟨⟨Z743,(R Z4034 u93 93),Z743,Z743⟩,Z1833,Z2607,Z3489⟩,⟨⟨Z1003,Z4155,Z1003,Z1003⟩,Z2011,(R u54 Z2761 54),Z3690⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3883,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1400 u27 27) u32 32),Z2302,(R u57 Z3110 57)⟩,⟨⟨Z596,Z3973,Z596,Z596⟩,(R u1 Z1659 1),(R u107 Z2419 107),Z3333⟩,⟨⟨(R u1 Z808 1),(R Z4057 u90 90),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1883,Z2653,Z3522⟩,⟨(R u6 Z1074 6),Z2054,Z2817,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1091 70),(R u57 Z2072 57),Z2823⟩,⟨⟨(R u71 Z311 71),Z3896,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u91 Z1410 91),(R (R Z2327 u105 105) u125 125),(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z3978,(R (R (R Z627 u69 69) u73 73) u93 93),(R (R (R Z627 u69 69) u73 73) u93 93)⟩,Z1693,(R u107 Z2425 107),Z3351⟩,⟨⟨Z856,(R Z4062 u90 90),Z856,Z856⟩,Z1892,Z2664,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1142 71),Z2161,Z2847⟩,⟨⟨(R u1 Z379 1),Z3918,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1488,Z2345,Z3227⟩,⟨⟨(R u70 Z673 70),Z4000,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1746,Z2464,Z3413⟩,⟨⟨(R Z947 u81 81),Z4109,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u70 Z1938 70),(R u114 Z2685 114),Z3606⟩⟩,⟨⟨⟨Z190,Z3828,Z190,Z190⟩,(R u96 Z1194 96),(R u107 Z2252 107),Z2891⟩,⟨⟨Z474,Z3938,Z474,Z474⟩,(R u96 Z1569 96),Z2368,Z3291⟩,⟨⟨(R u71 Z714 71),Z4020,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1811,(R u57 Z2505 57),Z3446⟩,⟨⟨Z977,Z4137,Z977,Z977⟩,Z1979,Z2713,Z3654⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3868,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u91 (R u89 Z1350 89) 91),Z2269,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z554,Z3958,Z554,Z554⟩,(R u96 Z1636 96),Z2398,Z3311⟩,⟨⟨(R u96 Z771 96),Z4042,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1848,(R Z2619 u59 59),Z3501⟩,⟨⟨Z1022,Z4160,Z1022,Z1022⟩,Z2023,(R u54 (R Z2776 u50 50) 54),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1105 u118 118),(R Z2086 u43 43),Z2834⟩,⟨⟨Z315,Z3902,Z315,Z315⟩,(R u96 Z1420 96),Z2331,Z3158⟩,⟨⟨(R u6 Z642 6),Z3982,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1704,Z2437,Z3373⟩,⟨⟨(R (R Z892 u81 81) u90 90),(R Z4082 u93 93),(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1905,(R Z2668 u50 50),Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1150 71),(R (R Z2168 u105 105) u122 122),Z2854⟩,⟨⟨Z424,Z3924,Z424,Z424⟩,Z1500,Z2354,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4006,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1768 u43 43),Z2472,Z3424⟩,⟨⟨Z954,Z4114,Z954,Z954⟩,(R u70 Z1949 70),(R u114 Z2689 114),Z3620⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3835,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1202,(R u107 Z2256 107),(R Z2907 u118 118)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3942,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R u96 Z1615 96),Z2374,Z3298⟩,⟨⟨(R u71 Z726 71),Z4026,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1822,(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122),Z3470⟩,⟨⟨Z990,Z4142,Z990,Z990⟩,(R u71 Z1994 71),(R (R Z2749 u113 113) u118 118),Z3661⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3876,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u91 Z1365 91),Z2283,Z3098⟩,⟨⟨Z578,Z3964,Z578,Z578⟩,Z1640,Z2411,Z3320⟩,⟨⟨(R u96 Z781 96),Z4046,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1852,Z2639,Z3510⟩,⟨⟨(R (R (R Z1055 u69 69) u81 81) u93 93),Z4164,(R (R (R Z1055 u69 69) u81 81) u93 93),(R (R (R Z1055 u69 69) u81 81) u93 93)⟩,Z2034,Z2808,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3763,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1118 7),Z2126,Z2838⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3906,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1442,Z2335,Z3200⟩,⟨⟨(R u6 Z650 6),(R Z3988 u93 93),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u114 Z1722 114),(R (R Z2456 u44 44) u64 64),Z3380⟩,⟨⟨Z905,(R Z4087 u93 93),Z905,Z905⟩,(R u54 (R u6 Z1915 6) 54),(R u114 Z2677 114),Z3583⟩⟩,⟨⟨⟨Z141,Z3811,Z141,Z141⟩,(R u71 Z1156 71),(R u107 Z2214 107),Z2858⟩,⟨⟨Z434,Z3930,Z434,Z434⟩,(R (R Z1532 u90 90) u93 93),Z2359,Z3246⟩,⟨⟨(R u7 Z694 7),Z4010,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u107 Z1777 107),Z2483,Z3433⟩,⟨⟨Z963,Z4119,Z963,Z963⟩,(R u7 Z1967 7),Z2698,Z3639⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3858,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1286,Z2260,(R Z2911 u118 118)⟩,⟨⟨Z538,Z3946,Z538,Z538⟩,(R u96 Z1623 96),Z2381,(R u96 Z3303 96)⟩,⟨⟨(R u71 Z732 71),Z4030,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1827,Z2594,Z3481⟩,⟨⟨Z1000,Z4146,Z1000,Z1000⟩,(R u71 Z2002 71),(R u54 Z2755 54),Z3680⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3880,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1390,Z2299,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z584,Z3970,Z584,Z584⟩,(R u1 Z1650 1),(R u107 Z2415 107),Z3327⟩,⟨⟨(R u1 Z798 1),(R Z4052 u90 90),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1869,(R (R Z2646 u113 113) u123 123),Z3517⟩,⟨(R u6 Z1065 6),Z2048,Z2813,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3773,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1126 7),(R (R Z2141 u44 44) u58 58),Z2843⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3912 u93 93),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1454 u25 25),Z2340,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3994,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u114 Z1731 114),(R (R Z2460 u44 44) u64 64),Z3386⟩,⟨⟨(R u91 Z929 91),Z4104,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u6 Z1923 6),Z2681,Z3593⟩⟩,⟨⟨⟨Z164,Z3823,Z164,Z164⟩,Z1176,(R (R u107 Z2221 107) u123 123),(R u54 Z2863 54)⟩,⟨⟨Z443,Z3934,Z443,Z443⟩,(R (R Z1555 u27 27) u32 32),Z2363,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4014,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u107 Z1789 107),Z2487,Z3439⟩,⟨⟨Z972,Z4132,Z972,Z972⟩,(R u7 Z1974 7),(R u54 Z2706 54),Z3645⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3862,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1293 u25 25) u58 58),Z2264,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R Z550 u44 44),(R Z3952 u93 93),(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 Z1627 96),Z2386,Z3307⟩,⟨⟨Z746,Z4036,Z746,Z746⟩,Z1836,Z2613,Z3491⟩,⟨⟨Z1004,Z4156,Z1004,Z1004⟩,Z2016,(R u54 Z2762 54),Z3694⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3884,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u96 (R u91 Z1406 91) 96),Z2304,(R u57 Z3111 57)⟩,⟨⟨Z599,Z3974,Z599,Z599⟩,(R u65 Z1670 65),(R u107 Z2420 107),Z3335⟩,⟨⟨(R u1 Z811 1),(R Z4058 u90 90),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1884,Z2654,Z3524⟩,⟨(R u54 (R u6 Z1076 6) 54),Z2059,Z2818,Z3743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2300978 ok2300978)
