import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2167777 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 62129856716849) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 17046757502) (lf 15235113123) (lf 15235113123)) (lf 8523358271) (lf 119311441764505)) (node (node (lf 9961593105864873607174) (lf 17249067201) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (lf 15235375299) (lf 122610245099727)) (node (node (lf 5838659603) (lf 3326245) (lf 5838659603) (lf 5838659603)) (node (lf 12819243183) (lf 15705260138) (lf 12819243183) (lf 12819243183)) (lf 119310502125765) (lf 60480052314150)) (node (node (lf 10537361557) (lf 11274616837) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 16040714443) (lf 59930565189677))) (node (node (node (lf 172037) (lf 9445818464107210014928) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 14362484822) (lf 125905424130211) (lf 125905424130211)) (lf 1144019871287689390) (lf 9150593986187843240136)) (node (node (lf 1187977) (lf 141303419248833) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (lf 125907571876035) (lf 6510329888)) (node (node (lf 17593863946248) (lf 3309885) (lf 17593863946248) (lf 17593863946248)) (node (lf 62126769446953) (lf 131956831289446) (lf 62126769446953) (lf 62126769446953)) (lf 8560262138234951729288) (lf 128108608659657)) (node (node (lf 3468267126628559306774) (lf 15033171973) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4228341803) (lf 123709085573321) (lf 132507057823917))) (node (node (node (lf 1122313) (lf 140754200363192) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 17046839422) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389105) (lf 14698586317)) (node (node (lf 14161240211) (lf 3326217) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064422562) (lf 136352327729216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687899719) (lf 15369789635)) (node (node (lf 119309428007061) (lf 3293515) (lf 119309428007061) (lf 119309428007061)) (lf 8855301943827497287824) (lf 1679437) (lf 132506789159081)) (node (node (lf 53330676293663) (lf 1187975) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026805) (lf 14698569923) (lf 69826438324327))) (node (node (node (lf 1286289) (lf 8523735103) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 98967321215016) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 69825498701903)) (node (node (lf 99516339626131) (lf 3277077) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 126458065109076) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 128108474425509)) (node (node (lf 120407194837147) (lf 3342703) (lf 120407194837147) (lf 120407194837147)) (lf 103915996995749) (lf 1941709) (lf 130307900334283)) (node (node (lf 8264866511433774596240) (lf 14362402902) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685107373) (lf 6308945990) (lf 140203773485287)))) (node (node (node (node (lf 1204357) (lf 508967238280806448) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 11275477032) (lf 55528088969251) (lf 55528088969251)) (lf 8523341883) (lf 136903762043081)) (node (node (lf 1302663) (lf 141304358904033) (lf 1302663) (lf 1302663)) (node (lf 101716168319113) (lf 123157382692916) (lf 101716168319113) (lf 101716168319113)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 118207768879251) (lf 3309863) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 125359358771296) (lf 16040452267) (lf 16040452267)) (lf 128107132035271) (lf 131407277777063)) (node (node (lf 1319069) (lf 12482723845) (lf 1319069) (lf 1319069)) (lf 106115288604825) (lf 8781650092566125297862) (lf 13429720636300764741676))) (node (node (node (lf 1220741) (lf 9445818464106941382832) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 15033573472) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 9150593986187708924056)) (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 131953878499386) (lf 102816082665643) (lf 102816082665643)) (lf 125907840344261) (lf 15101321433)) (node (node (lf 101715094462613) (lf 3195205) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783085) (lf 136355146301546) (lf 106114751783085) (lf 106114751783085)) (lf 1486230763086635074) (lf 132506789404841)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 132506252353737) (lf 15906676909))) (node (node (node (lf 79791760605864921497911300) (lf 1153058409375531192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154436131) (lf 105563317338136) (lf 3154436131) (lf 3154436131)) (lf 141300197744817) (lf 1794205)) (node (node (lf 46730922074131) (lf 3260685) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 14631370824) (lf 3288703013) (lf 3288703013)) (lf 56630687948871) (lf 15504007331)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824099) (lf 7315529805) (lf 8855486620552901755048)) (node (node (lf 53330676293657) (lf 11275395112) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 696388) (lf 69826438291503))) (node (node (node (lf 1417349) (lf 141304358887647) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 12913153249393488019486)) (node (node (lf 117110136316053) (lf 3162395) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 139652204838996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489772093574) (lf 128108474179749)) (node (node (lf 120407194820755) (lf 3195259) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571364) (lf 7449747535) (lf 131407411765419)) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (lf 12953559221) (lf 122610110881991) (lf 140203773485231)))) (node (node (node (node (lf 1335431) (lf 132507192107185) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 12483436602) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 123709622493337)) (node (node (lf 1695903) (lf 17249018081) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 131953475846196) (lf 128105521225897) (lf 128105521225897)) (lf 46734412161093) (lf 8265145767599913156766)) (node (node (lf 963857191877664902) (lf 3309867) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8781505959783715651750) (lf 136354475212896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013061) (lf 1071984270166999238)) (node (node (lf 1302559) (lf 13422362629) (lf 1302559) (lf 1302559)) (lf 864792845361676440) (lf 62128917192783) (lf 132507057873069))) (node (node (node (lf 73735) (lf 1728691) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 15436226662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738221944865) (lf 14698569931)) (node (node (lf 10134659219) (lf 3260675) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 116561118134336) (lf 129205167038635) (lf 129205167038635)) (lf 8412634141899923931268) (lf 141302345490641)) (node (node (lf 101715094462601) (lf 3162439) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607919) (lf 139654620758136) (lf 132504104607919) (lf 132504104607919)) (lf 129207314784459) (lf 136905372803301)) (node (node (lf 12819095703) (lf 16107044869) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 8855446076609772716176) (lf 69826572574827))) (node (node (node (lf 7379454313395251101828) (lf 207816154234938) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 14630977560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557105825) (lf 1843357)) (node (node (lf 46731190542357) (lf 3211535) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 128656283091016) (lf 7315234853) (lf 7315234853)) (lf 113812943986883) (lf 1876069)) (node (node (lf 7969822190145161560200) (lf 3318163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 13758980293) (lf 1925227)) (node (node (lf 106113677910173) (lf 12483354682) (lf 106113677910173) (lf 106113677910173)) (lf 11658617006051033448476) (lf 14295916741) (lf 140203907735787))) (node (node (node (lf 1679533) (lf 140754603065566) (lf 1679533) (lf 1679533)) (node (lf 26391030824968) (lf 125355600674856) (lf 26391030824968) (lf 26391030824968)) (lf 13356277955) (lf 123710025195727)) (node (node (lf 7822230220957683957892) (lf 3178785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259887) (lf 126458199326806) (lf 4228259887) (lf 4228259887)) (lf 40136939708425) (lf 1062975421309026468)) (node (node (lf 981871590655615122) (lf 3342715) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163456660) (lf 7449731143) (lf 1071986469458493610)) (node (node (lf 11208532131) (lf 15436144742) (lf 11208532131) (lf 11208532131)) (lf 12685058205) (lf 999917878962176198) (lf 9372026984762366017710)))) (node (node (node (node (lf 1597603) (lf 141303419347177) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 13422960712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117023) (lf 136904298930377)) (node (node (lf 139273) (lf 17248821441) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 109963645616186) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926090784102505085681668) (lf 9371950412022486253726)) (node (node (lf 18143619768329) (lf 3260721) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446959) (lf 131956697071716) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906121) (lf 1071984270166769830)) (node (node (lf 6375612447) (lf 14362001413) (lf 6375612447) (lf 6375612447)) (lf 1116998273120665752) (lf 62128917192777) (lf 15906726093))) (node (node (node (lf 1122439) (lf 141303956185273) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 16107315312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738154827808) (lf 122610245001371)) (node (node (lf 10403111059) (lf 3178761) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 125357211287616) (lf 129205167022243) (lf 129205167022243)) (lf 47833655337027) (lf 141302345441441)) (node (node (lf 101715631349909) (lf 3293511) (lf 101715631349909) (lf 101715631349909)) (lf 132504104607913) (lf 129207314768067) (lf 136904835899561)) (node (node (lf 1318945) (lf 17046683653) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 14295916691) (lf 62129856897103))) (node (node (node (lf 368645) (lf 1941693) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 128653061865496) (lf 127005338427555) (lf 127005338427555)) (lf 141300197630113) (lf 1826911)) (node (node (lf 83418980732527781374738436) (lf 3326223) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992683) (lf 117661971955796) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 6778552356)) (node (node (lf 32437539397651) (lf 3342701) (lf 32437539397651) (lf 32437539397651)) (lf 32988905898004) (lf 1712333) (lf 495455339819909162)) (node (node (lf 123705863938201) (lf 13422878792) (lf 123705863938201) (lf 123705863938201)) (lf 12953559227) (lf 14295802005) (lf 132507192058063))) (node (node (node (lf 647185) (lf 140203706269886) (lf 647185) (lf 647185)) (node (lf 101716705222823) (lf 136350717116456) (lf 101716705222823) (lf 101716705222823)) (lf 13624729795) (lf 140202833862871)) (node (node (lf 2080579607) (lf 3178789) (lf 2080579607) (lf 2080579607)) (node (lf 7449468967) (lf 139652339056726) (lf 7449468967) (lf 7449468967)) (lf 360328107062231048) (lf 7382818886)) (node (node (lf 4093911069) (lf 1187845) (lf 4093911069) (lf 4093911069)) (lf 311318) (lf 14966989007) (lf 62129722712165)) (node (node (lf 11476983971) (lf 16107233392) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 999917328870719638) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 548883) (lf 62129722499121) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 10200743953) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956079) (lf 123709622509769)) (node (node (lf 1302673) (lf 141304358969585) (lf 1302673) (lf 1302673)) (node (lf 101716705222821) (lf 116560312827956) (lf 101716705222821) (lf 101716705222821)) (lf 8338874188302428700867) (lf 140202699612375)) (node (node (lf 5838725143) (lf 3162407) (lf 5838725143) (lf 5838725143)) (node (lf 16040468655) (lf 16107913328) (lf 16040468655) (lf 16040468655)) (lf 128106595147973) (lf 131407277777123)) (node (node (lf 12684861595) (lf 11275378728) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 14966972615) (lf 62129722662989))) (node (node (node (lf 303109) (lf 9445818464107210014896) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 1785873) (lf 99517413499043) (lf 99517413499043)) (lf 1144019871287689374) (lf 8265118743802991411352)) (node (node (lf 1319057) (lf 9482770504547611443392) (lf 1319057) (lf 1319057)) (node (lf 25841543503907) (lf 125356808634426) (lf 25841543503907) (lf 25841543503907)) (lf 125907840311491) (lf 53332622835744)) (node (node (lf 17593863929864) (lf 3277119) (lf 17593863929864) (lf 17593863929864)) (node (lf 91880723694654925561987088) (lf 136354877866086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262142083443769480) (lf 128108608659625)) (node (node (lf 10805829787) (lf 15033475168) (lf 10805829787) (lf 10805829787)) (lf 4228341787) (lf 132505178595529) (lf 16175177933))) (node (node (node (lf 40134926082057) (lf 140754200232120) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 92369177608216) (lf 3154452519) (lf 3154452519)) (lf 106115691389089) (lf 1794261)) (node (node (lf 7748434236364146507923) (lf 3178765) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417261) (lf 139650862661696) (lf 1417261) (lf 1417261)) (lf 47834057990211) (lf 15369789603)) (node (node (lf 119307817394313) (lf 3342667) (lf 119307817394313) (lf 119307817394313)) (lf 12550840499) (lf 5436448843) (lf 136904835670185)) (node (node (lf 35736342732825) (lf 10200743943) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026797) (lf 14698569875) (lf 61030076833871))) (node (node (node (lf 1417361) (lf 8523604031) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 102265856147496) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933327044768) (lf 69825498701855)) (node (node (lf 117110136283283) (lf 3211543) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 128657088397396) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 125909316706469)) (node (node (lf 102814874558611) (lf 3252619) (lf 102814874558611) (lf 102814874558611)) (lf 99517816152213) (lf 1695823) (lf 130307900137643)) (node (node (lf 8265006124671624773776) (lf 1785863) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12685107357) (lf 6308945942) (lf 131407411994831)))) (node (node (node (node (lf 1335429) (lf 62129789599792) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 12080021521) (lf 29140078338083) (lf 29140078338083)) (lf 8523341871) (lf 119311441666201)) (node (node (lf 1433735) (lf 141304358904001) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 125356405981236) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 3162411) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (lf 128107668906183) (lf 128108608413863)) (node (node (lf 12684861589) (lf 12483338298) (lf 12684861589) (lf 12684861589)) (lf 136902151184553) (lf 1712209) (lf 132507057873125))) (node (node (node (lf 1351813) (lf 9445818463007429755056) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 15301640209) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260913) (lf 14967070931)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 136351925076026) (lf 129204361732267) (lf 129204361732267)) (lf 125908377215173) (lf 15101321377)) (node (node (lf 119307280507029) (lf 3227973) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849709) (lf 139653681234026) (lf 132503030849709) (lf 132503030849709)) (lf 1486246156383649867) (lf 136904835915977)) (node (node (lf 10671579287) (lf 15436128358) (lf 10671579287) (lf 10671579287)) (lf 103916399648939) (lf 8265082710607389065360) (lf 8855504637150434525356))) (node (node (node (lf 110512261243017) (lf 1040491) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003266595) (lf 109961363914776) (lf 56628003266595) (lf 56628003266595)) (lf 141300197744801) (lf 15101239501)) (node (node (lf 46731190509587) (lf 3293453) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094042157) (lf 123158724870216) (lf 4094042157) (lf 4094042157)) (lf 98530627489893313900199942) (lf 15772442819)) (node (node (lf 7969822190145161576596) (lf 3211615) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824083) (lf 7315497029) (lf 9150634525732254580904)) (node (node (lf 87045020344130017658339344) (lf 12080021511) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738221977645) (lf 696340) (lf 110620845065368920025317422))) (node (node (node (lf 1679493) (lf 141304358887615) (lf 1679493) (lf 1679493)) (node (lf 26391030841380) (lf 117659019165736) (lf 26391030841380) (lf 26391030841380)) (lf 5033730115) (lf 12913288357932668928030)) (node (node (lf 117110136348821) (lf 3195163) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 14631485526) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 1062977070778040516)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571348) (lf 5302214727) (lf 129207851638955)) (node (node (lf 2885984291) (lf 15301640199) (lf 2885984291) (lf 2885984291)) (lf 12953559213) (lf 122610110881943) (lf 140203773452495)))) (node (node (node (node (lf 1597575) (lf 141303419363561) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 12885426193) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 136903762026697)) (node (node (lf 1695919) (lf 17249018049) (lf 1695919) (lf 1695919)) (node (lf 128105521160329) (lf 136351522422836) (lf 128105521160329) (lf 128105521160329)) (lf 55530505183301) (lf 9371954918371161194654)) (node (node (lf 963857191810515078) (lf 3178801) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 1071984270166999206)) (node (node (lf 2214846491) (lf 13422862408) (lf 2214846491) (lf 2214846491)) (lf 1116998273120764072) (lf 53331750395977) (lf 15906726117))) (node (node (node (lf 188423) (lf 15168323762) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 15704342545) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738289143856) (lf 14698569883)) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 117660629778496) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172895966150788) (lf 141302345490593)) (node (node (lf 119307280507017) (lf 3211591) (lf 119307280507017) (lf 119307280507017)) (lf 106114751766697) (lf 120410416439491) (lf 132506789388489)) (node (node (lf 14966579351) (lf 16107217008) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 14430150867) (lf 62129856929871))) (node (node (node (lf 237585) (lf 2105581) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 123155503644696) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728433) (lf 1745101)) (node (node (lf 46732801155093) (lf 3244303) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 131954818023496) (lf 7315365933) (lf 7315365933)) (lf 118210990497987) (lf 59930162274341)) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (lf 4026966052) (lf 1679563) (lf 7449976939)) (node (node (lf 106113677910169) (lf 12885426183) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187765) (lf 14295916693) (lf 132507192090831))) (node (node (node (lf 918828892453732484) (lf 140754603065534) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 126455112319016) (lf 97318121824421) (lf 97318121824421)) (lf 13624713411) (lf 140202833862875)) (node (node (lf 7822230220957885309060) (lf 3211553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449485359) (lf 128657222615126) (lf 7449485359) (lf 7449485359)) (lf 44535120453641) (lf 1062977070777794724)) (node (node (lf 981886983818403986) (lf 1105925) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228177943) (lf 7449862223) (lf 1062978719843958954)) (node (node (lf 11476967587) (lf 15704342535) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 999917878962176150) (lf 8855513644349823500462)))) (node (node (node (node (lf 873787397950718084) (lf 132507057856689) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 14227767313) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 123709622395033)) (node (node (lf 270353) (lf 141303956250849) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 116560715481146) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926681079912863791333380) (lf 1843297)) (node (node (lf 18143619751945) (lf 3309873) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416605737) (lf 136354743648356) (lf 35737416605737) (lf 35737416605737)) (lf 8560262142083443769540) (lf 1071983720075411622)) (node (node (lf 4228112407) (lf 14362386518) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 101553310987325458780586000) (lf 15906726061))) (node (node (node (lf 1237127) (lf 141303956054201) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 16643981329) (lf 1368103) (lf 1368103)) (lf 106115691421881) (lf 999919527894007962)) (node (node (lf 12013723795) (lf 3211529) (lf 12013723795) (lf 12013723795)) (node (lf 837765199746654370) (lf 126456722931776) (lf 837765199746654370) (lf 837765199746654370)) (lf 56629748359235) (lf 9445746397715736690848)) (node (node (lf 119307817394325) (lf 3342663) (lf 119307817394325) (lf 119307817394325)) (lf 7084346957107568115856) (lf 981897982156300482) (lf 128108474212521)) (node (node (lf 53328528793629) (lf 17046741118) (lf 53328528793629) (lf 53328528793629)) (lf 846779546229620890) (lf 14698602707) (lf 62129856897071))) (node (node (node (lf 368669) (lf 17181802684) (lf 368669) (lf 368669)) (node (lf 783718705347707014) (lf 131951596797976) (lf 783718705347707014) (lf 783718705347707014)) (lf 7121298999747529801888) (lf 53332690001999)) (node (node (lf 86321931657363) (lf 3178773) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 14631469140) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 59380406452260)) (node (node (lf 1270031589472165906) (lf 3211631) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103916265447603) (lf 15906513101) (lf 131407546245347)) (node (node (lf 123708011454621) (lf 14227767303) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665325) (lf 972894631594852500) (lf 132507192058031))) (node (node (node (lf 385055) (lf 17249067257) (lf 385055) (lf 385055)) (node (lf 128104984289447) (lf 139649252048936) (lf 128104984289447) (lf 128104984289447)) (lf 14161600707) (lf 123710025162911)) (node (node (lf 5838675991) (lf 3195173) (lf 5838675991) (lf 5838675991)) (node (lf 7449600047) (lf 15034171488) (lf 7449600047) (lf 7449600047)) (lf 40136872591368) (lf 7382818854)) (node (node (lf 4093878293) (lf 1089553) (lf 4093878293) (lf 4093878293)) (lf 4161060886) (lf 16040730831) (lf 62129722712141)) (node (node (lf 12013854883) (lf 16643981319) (lf 12013854883) (lf 12013854883)) (lf 69823350956091) (lf 123709622509781) (lf 1974385))))) (node (node (node (node (node (lf 548899) (lf 62129789829200) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 10201735192) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 136904298930391)) (node (node (lf 1433745) (lf 141304358969569) (lf 1433745) (lf 1433745)) (node (lf 97318121808009) (lf 117659824472116) (lf 97318121808009) (lf 97318121808009)) (lf 1613893) (lf 122610245099679)) (node (node (lf 84023517438318590189256710) (lf 3211559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 16644784248) (lf 11745452199) (lf 11745452199)) (lf 110514274869385) (lf 128108608643271)) (node (node (lf 1286299) (lf 12080021509) (lf 1286299) (lf 1286299)) (lf 136901614280873) (lf 16040714439) (lf 62129722662957))) (node (node (node (lf 565253) (lf 8892402629997261095088) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 1786001) (lf 125905692565667) (lf 125905692565667)) (lf 1144019871287591070) (lf 9150593986187843240088)) (node (node (lf 1450129) (lf 3162371) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 126456320278586) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 53332622835744)) (node (node (lf 88520954929301) (lf 3350935) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494582086001678942224) (lf 139653412798566) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443753096) (lf 136905372803303)) (node (node (lf 10805829783) (lf 15301640197) (lf 10805829783) (lf 10805829783)) (lf 279256166205571098) (lf 132506252353743) (lf 16175177901))) (node (node (node (lf 79790579942186610048679940) (lf 136904768684216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 98966247473176) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744825) (lf 14698586269)) (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 116561655005256) (lf 3288703019) (lf 3288703019)) (lf 56630151012419) (lf 15772475619)) (node (node (lf 119309428007049) (lf 3178833) (lf 119309428007049) (lf 119309428007049)) (lf 12148170915) (lf 5167996997) (lf 9150666052579048063176)) (node (node (lf 53328528777241) (lf 10201653272) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026781) (lf 8043744303020015894674) (lf 61030076833839))) (node (node (node (lf 1679505) (lf 69826438225983) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 105564391079976) (lf 22542605918217) (lf 22542605918217)) (lf 9445602263833815416992) (lf 69825364418639)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 131955623329876) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 130307766132933)) (node (node (lf 120409073885339) (lf 3162491) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447573) (lf 5436465223) (lf 131407411962059)) (node (node (lf 8265006124671490523280) (lf 1785991) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557138605) (lf 5839044630) (lf 131407411994799)))) (node (node (node (node (lf 1597573) (lf 62129655382064) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 12080783412) (lf 55528357404707) (lf 55528357404707)) (lf 8523341855) (lf 136903762043033)) (node (node (lf 1695879) (lf 141304358772929) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 126455917625396) (lf 128104447385737) (lf 128104447385737)) (lf 55530505150531) (lf 140202699579551)) (node (node (lf 118208171532435) (lf 3195179) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 128657893703776) (lf 16040452263) (lf 16040452263)) (lf 119310502125705) (lf 131407143526599)) (node (node (lf 1286293) (lf 12885426181) (lf 1286293) (lf 1286293)) (lf 136902151184537) (lf 53331750412361) (lf 16175177963))) (node (node (node (lf 1613957) (lf 1859795) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 15302008932) (lf 125906229469349) (lf 125906229469349)) (lf 35738356260897) (lf 14967070923)) (node (node (lf 1812111379) (lf 3227907) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 141302345490649)) (node (node (lf 88520954929289) (lf 3293509) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783081) (lf 136355548954736) (lf 106114751783081) (lf 106114751783081)) (lf 113813212455107) (lf 136904835915945)) (node (node (lf 12819095707) (lf 15704342533) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 8855378520966094717072) (lf 1957999))) (node (node (node (lf 6198790635083801870468) (lf 1040443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912532515) (lf 116558433779736) (lf 6912532515) (lf 6912532515)) (lf 106115557171377) (lf 1843413)) (node (node (lf 46732801122323) (lf 3326221) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 125357748158536) (lf 7315267629) (lf 7315267629)) (lf 98531217785703672605851654) (lf 15772442787)) (node (node (lf 7969822186296669536392) (lf 3244383) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 837768498751226002) (lf 486432745389113412) (lf 9150666052579047833768)) (node (node (lf 87046200935750735069642768) (lf 12080701492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738221977629) (lf 5704810516) (lf 110621361574202983892762670))) (node (node (node (lf 1417373) (lf 141304358756543) (lf 1417373) (lf 1417373)) (node (lf 22542538801160) (lf 14631108648) (lf 22542538801160) (lf 22542538801160)) (lf 5033746499) (lf 12913288357382309134366)) (node (node (lf 6641530511650192507012) (lf 3244315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719403) (lf 123159664394326) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 1062977070778040484)) (node (node (lf 120409073868947) (lf 3277179) (lf 120409073868947) (lf 120409073868947)) (lf 828761849185206420) (lf 6375989323) (lf 1071986469458690250)) (node (node (lf 2886000675) (lf 15301927012) (lf 2886000675) (lf 2886000675)) (lf 12953559197) (lf 118211661586583) (lf 140203773452463)))) (node (node (node (node (lf 1335443) (lf 132507192074449) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 12886089792) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117051) (lf 119311307448473)) (node (node (lf 927837191354318982) (lf 17248952545) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 139650057355316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042054213) (lf 9371954918371161129118)) (node (node (lf 1253401) (lf 3211569) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 126459138850916) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906181) (lf 8781695141208057757862)) (node (node (lf 2214846487) (lf 14227767301) (lf 2214846487) (lf 2214846487)) (lf 1116998273120764056) (lf 62127843418185) (lf 130307900350669))) (node (node (node (lf 319495) (lf 2039929) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 15704662122) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738289143840) (lf 14698504347)) (node (node (lf 12013707411) (lf 3326211) (lf 12013707411) (lf 12013707411)) (node (lf 129204361715875) (lf 14631305280) (lf 129204361715875) (lf 129204361715875)) (lf 8412670172896167501956) (lf 15101272273)) (node (node (lf 119309428007063) (lf 3227975) (lf 119309428007063) (lf 119309428007063)) (lf 132503030833321) (lf 129206509461699) (lf 132506789388457)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 14698586323) (lf 62129856929839))) (node (node (node (lf 368657) (lf 17248919741) (lf 368657) (lf 368657)) (node (lf 127004935774371) (lf 125354526933016) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728417) (lf 1745053)) (node (node (lf 46732801187861) (lf 3260687) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 136352864600136) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 7248584772)) (node (node (lf 17044376608787) (lf 3178861) (lf 17044376608787) (lf 17044376608787)) (lf 4026966036) (lf 15906480331) (lf 7449960523)) (node (node (lf 123708011454623) (lf 12886007872) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187757) (lf 14564368581) (lf 132507192090799))) (node (node (node (lf 253969) (lf 140754602934462) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 128654135607336) (lf 101716168335525) (lf 101716168335525)) (lf 14161584323) (lf 123710025195679)) (node (node (lf 1237015) (lf 3244321) (lf 1237015) (lf 1237015)) (node (lf 3154468903) (lf 131955757547606) (lf 3154468903) (lf 3154468903)) (lf 44535120437257) (lf 1892455)) (node (node (lf 1286173) (lf 1089543) (lf 1286173) (lf 1286173)) (lf 507942) (lf 14027448523) (lf 1071985919098699946)) (node (node (lf 12013838499) (lf 15704580202) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 972895731106496662) (lf 9372026984762365821102)))) (node (node (node (node (lf 1089541) (lf 141303419314385) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 14228267092) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 136904298930329)) (node (node (lf 401425) (lf 141303956250817) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 117660227125306) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 112713432342723) (lf 53332689952801)) (node (node (lf 17593863946260) (lf 3195197) (lf 17593863946260) (lf 17593863946260)) (node (lf 62125695672361) (lf 139653278580836) (lf 62125695672361) (lf 62125695672361)) (lf 7969930299079227113608) (lf 132506789404901)) (node (node (lf 6375596055) (lf 1785861) (lf 6375596055) (lf 6375596055)) (lf 4228358203) (lf 101553901283135817486237712) (lf 16175177957))) (node (node (node (lf 1368199) (lf 136904835801273) (lf 1368199) (lf 1368199)) (node (lf 25841275035683) (lf 16644186232) (lf 25841275035683) (lf 25841275035683)) (lf 106115691421873) (lf 15101288661)) (node (node (lf 14161207443) (lf 3227913) (lf 14161207443) (lf 14161207443)) (node (lf 1053937981860438178) (lf 128655746220096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 15504023779)) (node (node (lf 101715094446217) (lf 3162443) (lf 101715094446217) (lf 101715094446217)) (lf 8855234388183685070992) (lf 1053955576194228418) (lf 136905372803273)) (node (node (lf 35736342749209) (lf 1187847) (lf 35736342749209) (lf 35736342749209)) (lf 855786745484361882) (lf 14430134467) (lf 69826572574799))) (node (node (node (lf 630829) (lf 2089087) (lf 630829) (lf 630829)) (node (lf 1035920284480454790) (lf 136349643374616) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9445602264933595545776) (lf 69825498701911)) (node (node (lf 99516071190675) (lf 3195157) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 123159530176596) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 130307766132963)) (node (node (lf 1270046982769180699) (lf 3285391) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 101716973740197) (lf 1679557) (lf 131407546245323)) (node (node (lf 123708011454617) (lf 14228185172) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665309) (lf 1761367) (lf 140203907735759))) (node (node (node (lf 647199) (lf 17249067249) (lf 647199) (lf 647199)) (node (lf 101716168335497) (lf 102266661453876) (lf 101716168335497) (lf 101716168335497)) (lf 15235342531) (lf 140202833862863)) (node (node (lf 2080563219) (lf 3227941) (lf 2080563219) (lf 2080563219)) (node (lf 11879702699) (lf 15302606948) (lf 11879702699) (lf 11879702699)) (lf 43985364631560) (lf 60480052314150)) (node (node (lf 270233571774644244) (lf 1187973) (lf 270233571774644244) (lf 270233571774644244)) (lf 106115288703145) (lf 13893198023) (lf 62129722712109)) (node (node (lf 15235080355) (lf 16644104312) (lf 15235080355) (lf 15235080355)) (lf 4362592303) (lf 119311441764553) (lf 62129856946257))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 62129789829168) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 11274616849) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 123709622509721)) (node (node (lf 1695889) (lf 141304358969537) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 14631206964) (lf 128104984289445) (lf 128104984289445)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 87421443301523) (lf 3227943) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 17047437438) (lf 12819226795) (lf 12819226795)) (lf 119311039013063) (lf 131407277777095)) (node (node (lf 10805813397) (lf 12080685108) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 16040845519) (lf 13429734148749316948012))) (node (node (node (lf 1122437) (lf 9445818464107209818288) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 15033171985) (lf 125906229436579) (lf 125906229436579)) (lf 1144019321196232862) (lf 9150593986187843141784)) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 128655343566906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747322053) (lf 6510215200)) (node (node (lf 84122774184073) (lf 3178821) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318524526761) (lf 131957099724906) (lf 97318524526761) (lf 97318524526761)) (lf 1663051) (lf 132506789404873)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 123709085556937) (lf 15906676941))) (node (node (node (lf 79791760533807327459983364) (lf 1153058409375531192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6912548903) (lf 102264782405656) (lf 6912548903) (lf 6912548903)) (lf 106115691323553) (lf 1794253)) (node (node (lf 29138736029715) (lf 3244301) (lf 29138736029715) (lf 29138736029715)) (node (lf 3020251173) (lf 117661166649416) (lf 3020251173) (lf 3020251173)) (lf 56630687883331) (lf 15504007363)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170899) (lf 5436448837) (lf 9150666052579048063144)) (node (node (lf 53330676293661) (lf 11274616839) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504365) (lf 1744981) (lf 69826438291535))) (node (node (node (lf 1286277) (lf 69826371108926) (lf 1286277) (lf 1286277)) (node (lf 26940786663433) (lf 109962437656616) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 69825364418591)) (node (node (lf 117108525703317) (lf 3277079) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 136353669906516) (lf 15906349229) (lf 15906349229)) (lf 8486430125394151096454) (lf 130307766132901)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (lf 101716973625493) (lf 6376005711) (lf 131407411962027)) (node (node (lf 1335331) (lf 15033171975) (lf 1335331) (lf 1335331)) (lf 106115557138589) (lf 51682885550102) (lf 140203773485263)))) (node (node (node (node (lf 1204359) (lf 132507192107241) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 12482723857) (lf 55528894275619) (lf 55528894275619)) (lf 96114251527134608856825886) (lf 136904298930389)) (node (node (lf 1433759) (lf 17249018097) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 128654940913716) (lf 101716705222793) (lf 101716705222793)) (lf 55531042021443) (lf 9371954918371161194702)) (node (node (lf 711652314142883974) (lf 3244331) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040583343) (lf 131956428636256) (lf 16040583343) (lf 16040583343)) (lf 128106595147913) (lf 131407143297191)) (node (node (lf 1548445) (lf 12885991488) (lf 1548445) (lf 1548445)) (lf 136901614182553) (lf 62127843434569) (lf 132507057873101))) (node (node (node (lf 1105927) (lf 1859763) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 15435874321) (lf 125906229502117) (lf 125906229502117)) (lf 35738356162593) (lf 14967070875)) (node (node (lf 14295127719955) (lf 3252619) (lf 14295127719955) (lf 14295127719955)) (node (lf 129204227498147) (lf 109964048269376) (lf 129204227498147) (lf 129204227498147)) (lf 7822338331541218279556) (lf 123710025179297)) (node (node (lf 119307817394327) (lf 3342661) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849705) (lf 139654083887216) (lf 132503030849705) (lf 132503030849705)) (lf 129206375243971) (lf 128108608430249)) (node (node (lf 14966579355) (lf 15704563818) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 8855446076609906966672) (lf 62129856929895))) (node (node (node (lf 7379382255801213173892) (lf 876603) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6912598055) (lf 117657945423896) (lf 6912598055) (lf 6912598055)) (lf 141300197728441) (lf 1843405)) (node (node (lf 29139004497941) (lf 3162383) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 126457259802696) (lf 4094009381) (lf 4094009381)) (lf 98531217821735768159698950) (lf 8634112179769926238370)) (node (node (lf 7969822190145161576584) (lf 3277151) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482805) (lf 14027432139) (lf 9150666052578913616040)) (node (node (lf 87046201075363972919820304) (lf 12482723847) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 11658630518499585654812) (lf 5704810516) (lf 132507192090855))) (node (node (node (lf 1679517) (lf 140203773386943) (lf 1679517) (lf 1679517)) (node (lf 26391030841352) (lf 123156577386536) (lf 26391030841352) (lf 26391030841352)) (lf 40686628405315) (lf 123710025195735)) (node (node (lf 7822122132367603810436) (lf 3277083) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719399) (lf 125358687682646) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 1044961022799544484)) (node (node (lf 837756402579759250) (lf 3309947) (lf 837756402579759250) (lf 837756402579759250)) (lf 846776247694688404) (lf 6375989319) (lf 1071986469458690218)) (node (node (lf 23092294615075) (lf 15435874311) (lf 23092294615075) (lf 23092294615075)) (lf 12685058221) (lf 122609976533143) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597587) (lf 132507192074417) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 13422362641) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 136903762026649)) (node (node (lf 1187857) (lf 17248952513) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123428) (lf 105565599039546) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042086981) (lf 9371954918370892693662)) (node (node (lf 18143619768341) (lf 3244337) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 128658162139236) (lf 62125695688745) (lf 62125695688745)) (lf 128106595131529) (lf 1044962122311188646)) (node (node (lf 4228128799) (lf 14228168788) (lf 4228128799) (lf 4228128799)) (lf 1116994424494424216) (lf 62128917192781) (lf 130307900350637))) (node (node (node (lf 581639) (lf 141303956185305) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 16107044881) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738289045536) (lf 122610245066907)) (node (node (lf 14161191059) (lf 3350935) (lf 14161191059) (lf 14161191059)) (node (lf 129205167055019) (lf 123158187999296) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 17248821465)) (node (node (lf 88520954912905) (lf 3260743) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607917) (lf 129207314800843) (lf 136904835899593)) (node (node (lf 8191210140627843104918) (lf 16644087928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 14295916739) (lf 69826572574823))) (node (node (node (lf 630801) (lf 2105533) (lf 630801) (lf 630801)) (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 141300197695665) (lf 1008926177527169180)) (node (node (lf 83417800140907063963435012) (lf 3293455) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611234469) (lf 139651399532616) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 7248584740)) (node (node (lf 32437673631771) (lf 3309933) (lf 32437673631771) (lf 32437673631771)) (lf 3557064724) (lf 14027432133) (lf 7449960491)) (node (node (lf 106113677893785) (lf 13422362631) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187741) (lf 14564368533) (lf 140203907735783))) (node (node (node (lf 385041) (lf 1153061708313116862) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 131952670539816) (lf 128104447402149) (lf 128104447402149)) (lf 15235326147) (lf 123710025162959)) (node (node (lf 1677910035) (lf 3277089) (lf 1677910035) (lf 1677910035)) (node (lf 4228243495) (lf 136353804124246) (lf 4228243495) (lf 4228243495)) (lf 43985364631620) (lf 61029808136231)) (node (node (lf 2214830101) (lf 1106053) (lf 2214830101) (lf 2214830101)) (lf 507926) (lf 14027448519) (lf 1941613)) (node (node (lf 15235063971) (lf 16107044871) (lf 15235063971) (lf 15235063971)) (lf 4362592315) (lf 999917878962077846) (lf 9372026984762097385646)))) (node (node (node (node (lf 73733) (lf 141303419314353) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 14362001425) (lf 99517145063587) (lf 99517145063587)) (lf 864796144299262110) (lf 136903761928345)) (node (node (lf 663569) (lf 141303956119745) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 14631256122) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111478853827) (lf 6510329936)) (node (node (lf 13745371906056) (lf 3277117) (lf 13745371906056) (lf 13745371906056)) (node (lf 62126769446957) (lf 128658296356966) (lf 62126769446957) (lf 62126769446957)) (lf 8560226109437932765320) (lf 136904835916005)) (node (node (lf 6375858207) (lf 1785989) (lf 6375858207) (lf 6375858207)) (lf 4094124075) (lf 114912858317001) (lf 132507057823949))) (node (node (node (lf 1630343) (lf 140754200363224) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 17046683665) (lf 2751782947) (lf 2751782947)) (lf 106115691421857) (lf 1843419)) (node (node (lf 12013756563) (lf 3260681) (lf 12013756563) (lf 12013756563)) (node (lf 1053944579064430763) (lf 131954281152576) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630151028807) (lf 15772459235)) (node (node (lf 119307280490633) (lf 3195211) (lf 119307280490633) (lf 119307280490633)) (lf 8855301943827497320592) (lf 1053962173398221003) (lf 136905372803241)) (node (node (lf 53328528793625) (lf 1105937) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 14430134419) (lf 69826572574767))) (node (node (node (lf 9887797121271134814212) (lf 8523735135) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583015338118) (lf 139648178307096) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602264933595545760) (lf 53332690001951)) (node (node (lf 117108257235091) (lf 3227925) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 125358553464916) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 128108474425541)) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (lf 101716973740181) (lf 15906480325) (lf 131407546245291)) (node (node (lf 7084274890716363292816) (lf 14362001415) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12685107381) (lf 52232641372183) (lf 140203907735727))) (node (node (node (lf 647215) (lf 17249067233) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 105565196386356) (lf 128105521160359) (lf 128105521160359)) (lf 14161633475) (lf 140202833862815)) (node (node (lf 47830836371475) (lf 3309861) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702695) (lf 15436824678) (lf 11879702695) (lf 11879702695)) (lf 43985364615176) (lf 6912786470)) (node (node (lf 10805813403) (lf 10201636888) (lf 10805813403) (lf 10805813403)) (lf 106115288703129) (lf 14966972619) (lf 59930565189709)) (node (node (lf 12013887651) (lf 17046683655) (lf 12013887651) (lf 12013887651)) (lf 4362592287) (lf 136903762043093) (lf 62129856946225))))))
set_option maxRecDepth 524288 in
private def p2167777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ec3894c6596ce216a631c387108531861c3884098bf1b143884c5d981e265262dc7d11755248e46a895d124524764b5891c98a30fc41f78c5098b3130437c4c578d7e20ca62ac16d0185314e0128021133a1734321899497ef0df45fb4c518f4601ca620c025003e310246cc34307a60da245bc081116e2362459c8d51166253c3344c4f90021a92626c5990d49312e417876e989305b431d4c218b763082623c6590d4131165f289a4988711c42734c418b3213fa61fc599187b19643524c3b82da0ef261cc309076930de3308866986b12ac3754c1f8f46307a619c7b70df130c63db86fa985f1a2c616c7eb10e130ae26d871097e321cc5f8887498530c2c04a4c278e4a20fa612c4b70df1308e1c08842984319bc2f94c1f8f4a01ca60ec67910e9306e39e883e91d3259c4744c198e862faa60bc1b5084930561a183b691d725ac4754c138672118a608c3df076d303e01280210b99303634085370c75302e3d4807298131cb4603c38b108130163eb887298071814600c89f107d2ffe2ff88428a13181444286790d7617cc2fb85bd0aee20fc28484e697fb0e044204bfb8cb217ca5fcc6850bf12fde19c846497eb1eb43894bf38a7218ea5f8c68d0fbe02525f7c3eb00e52fb6449884297d70e144224be990fe216a5f3c37d045a0a5a5f2c02500461b625f1c6830bf12f8625f86f897bf258c4834bdd8102158c04a4bdb804600841ab4bd989b62f1a5ebc4ab0a492f5638f883e97a71e4c42d4bd18c2620fa5e7c4c90bc215cc37c4bcd89b61c5a5e5c8d31793258c49a4bc78b6617f42fa4bc58fae20a25e1c3e908c9226e44d883e97830fa442d4bbf8aba01ca5dec4950db12eee442861d10852ee62d985ff0be52ede37786ed0abe1e840394bb58dde1bb42af84ae975b16145d64bb38fda161404a4bb185721dd25d7c2550e5a1c5a5d6c30f01292eae4418870975312045d3c6c900352d963608b64974b0acc1de4b8f848e1bea5b2c6c30035150e5b28b0d10962c4c57d8a2913d2268c323864900e60f845c78b97174a21d42a18878974b2ddc3178b9b85520ee25cbc41d083602522a1cb65161a2bec2a1884b162620c443e8b0f10a60d2c4f489a30692006c41786471452192403983e10f5a21ac4348b97077218ec15082d70a4e11cc3ac86f10ef22c225cbc7ad16ca2c3457d854310962c4c4188853171e0d2c4f489a30692006c41786471452192403983e1076618d40b5809506061fb41748b0b040a1be437d84b7048e120c537848504561b645844b8f8a860d2c4f489a30692006c418882f16ca2c3457d864315ba212c58986870a6618ec1d788790b0a120c5a5c4850b91150e5b28b0d15f6191c51489a30c9201cc1f0864315ba212c58989e9144e2e3c1da83b705420b6c15482ad0c6605ac0b6862f00360254233856310b621f4587887910661eb43608b090ef21d6436a88050a8614a424a8b4a9723172425b848509052e3e5c78b65161a2bec3238a291346192403983e110962c4c4f4841d083602545bb8b91077618cc0b683f513d2268c5cb801b17362c2c5d1c6c910652e6e5d18b9b16112e8e36188329737212c5898ba1161e1de45cd4ba18fba21f44384b9b95f6191c51489a30c9201cc4258b131736214c43e8b0f10661ebc0fb82e90626201a5cdc56315f6191c51489a30c9201cc3218add10962c4c43887ad0b0a1f745cd4b978ac60fd457d86471452268c32480730c862b744258b13172e21c43d687eb0b0a1f745858b9b961e216c3bb87a917362c225cfc10302022e76126824f16772cec0034b9b8df61b541278495092e289c4f38377100a03d42cd85f9128a2bb445381031733233c0404b9790d621f4587883308fa1b04363858916122c2c2c58b958ef22e4e3d7880497230ab41d88b690c752e3e5b28b0d15f6191c51489a30c9201cc1f0864315ba212c58989e90c6218d41dd83b705520ab41fa841d012a14cc00d8b8d86ee03d45c5c0c3171303142e54b8786a62e1610286f0970702ec4194b81818a0d5a5bfc0fb06ed2df624a85c896f7091c1ba4b6596ca0ac45bd8afa8ebf1d7c434885a96f728a44d18b798c8e19240394b778d121a1c04a4b758d8a20ca5b9c8a9000d2dbe37886eb0e7208c25a9c007042e2d4a5b4c5c30b82006a5b2ca2913462d945b4882f07762bec1f183e10c8e01ca5b4cb65145227a44d18afb16de14e45b483bb16e30d241a5801a96d30f8c5b44b6f8ee62d9e3248b4696cb28a44d18b6503062da45a38b6696db1dbc3ba82e70aaa01ca5b2cb65134627a45b6834900362bec51489a302ca2d1c5ac4b6d934627a45ab8a29076a06b45b6876f0eea15545b7801b15f6059429b8073012a0b94185820296df14e457d4b6d835a28a44f489a3061e02542c08b6715f605945a34b6b90f621d25b4ca2913462bec1f0853100e52d9e4f489a30ee61b2c366801b16cb05b457d4b6391a22d8602f8b5f915623125aec7af0df52d6e452800696b31b2c29c877296af1b2c366801a96ab001c5a9c05f114a2d464b388c2969f21ec4384b499692233a5a6c87b10e52d2e2cd893d1693259c4a24b478f361e640394b4586860f4c1db4b4389b617c25a0c49515952cfe2688b3d8a66120a59dc081115225ac4684b3991a2020259bc47708e61db259ac5bd0b7e006a599c2550e2d) (q (ReplayFast.packedGroup 6 0x91c37f4d118c16180450c8d0d99622872680c1a11412085450682051a02281430586011432287424a8d0d1a1f03142e64d0d814602840a3837101ea0fa41ef8a15142234161fb83769a0306845048215141a081451a8d010bf628a468283bf07d20f7c50a8a1103920fdc21a4d05946a33ac1b44269877e0fa41348a149a03045410a8a0d0412084c1028a1d1a020efc1f48a151a1234144e0897d018a33f41b684671a170d141a3801a9a131dfc683c4970da934161348a290c062864681c4950b9d09a60e4843904d2048a680c06112fa0da41b8834701dd33c60d08a09042a28341028cf11a0228d46708ceb0b9a03141b64d01946a20ec41e86d5196b029c05287770ef232d2678c1a1141208241098cf11432184c30f8a1d140a125c67fc48f19fa172a67cccf906dd33f64de8979012e03240688b5499f707240904cf18342282424a8a1d0c2e2814021860f14522d445108215141a081451a8ceb19e20da467cc3df187933c61c086fd03922852675c343187b213c50846fd81f604820d0c205146a029405086fd1462068451e872d05320a7c11d838f19e628e43bc86d519d62d4630485ff1432125450e442d99ce28120d0c6fd1462068451a842d09e233c451c4903912e20aa278c7790da910b639486d50ef228e20d0c6fd146a33e451c86d3090a28c413089bd12f213c451481a1085a2d4450c8cb10912166450e880d100a180448187b5140a07a412880f716e7001c48288a992d622a25a8c0a701421cbc26d851e92070b2436989bd12f2025c65884930b32287440286010f661ec43da8a0514820dd407c83f50102233c45388c300be071461e48ab8b321a7a216c4f114520de43698a3104c208144de8979014a028404b823b03d20a643978a191962124c2cc8a1d101a201430082c905e628141288903114e230c47c805f0432033c0e2811c834313c451486d3106a28c41308205137a25e405280a1012e2884216823b03d20a6414a872f1432189c24984890b320e244068805142a0b2417987b304a2240c4828907114e22ac45788c31152234c02f8007010205560e3810102aa197c1ff81a0885b288410286d306f203ec5028101020603d45148835137a25e404b837507ea2d441c18389141a2854107821708020ff4520842d19f610bc61e88050b32164450c80810c2a234450e88ab091e2dca61ec7ad100230f443c4cfb900e203421c87b30a8e33b60e38b6396c60202216c3f5085610b440387ad188e21e25a8c3f51452029405180a1053e051c39780c5143218842cc80e9101a28341aa83bf0856116c50a44f18da628c41308ced0e5e28646588493143a18442fd8a05144203ec1bc80fb137a25e404b81e90bca13bc278880d100a047c09082c905e605dc128805f16a2240a676c485040a029c05280a1053208ec6764cf98dfa28c43948cf299db33b424a8a190c36180c28f8a05144233de25b8cf581f61792679ca3519e32f146724cef859e0b2421c4ced943a18442fd8ceb940a2884673c0fb06f11bf651a86fd14721de43d786d50df6201c0f482c919cd33a62cc880499cf09844de8979012e1bec37c8805100e11a42a384ef0aca339c45588a9118a24a4003805f0932032c2e54ce785de26f404b88d1122a24cc04083230996337e1ff810306ed1bf651a8cdf0df933964258a4099bf212c66f4ce383820ffc21b4cdf90fa290237ec6fd0da6337a670ccdd1439337e6698cdd8c86289266ac0cf06a9334e2e48a1c9997034c2e646fd8daa28d410280a501421bf414a823b0df61eb43e08cdb14811bf651a8205090a334c50c8495143a1bf42448cd50f5a1f045208ccb19b721cc66cc3f506e9335e1e0843499971f0c1028ccb07ea33641c48a0519ae0dda665c7c11996290266cc08501060fd420f8cd9141a0f7c1a185d706dd33664de8979012e0d3c1ca83770c022e7c5104cd58df21bec26084f1097e28842fd86011452281466b812119aa0724506837d1429335e4de8979012e03dc07c8b9c99ab26f44bc809706ee048408f8197018e2e7237ec0a7014a02842ff873f144220a414c84c10f5a08ec37e4cd3814e0294050874110520a6428f87ad047612dc37e4cd18c7e2892667c3c106a5333605380a10dae1b645de8779090a286451c87410a3d332e3d687af10e621f451c4bc5814e029443e8bc499931de46584cc78d062892662c72f0e21330e461805e998308545de4cbf882a118265ec61f196e28125adc8a716b532ee3378a24997313042f04cb781a6172a65ac82b147132ce06983549963125436a4c0d8b763032657c83308fe18c4650493d92ce24f2656c4730aa212ca655c8971952194c5f74ca990b6195460f4ca78176043a5f7c3ed17dd32963ed82590e25328e3278c0b10b619445f74ca18aa614ea64fc87110ea10645d64c6f89c631ba64ec561193719440394c998aba12ba64bc01909c21c4438b87db04b532562ae84b299271f6c4144c91807600fc2fc89e0991f321c646c7a916f1322e35e86ee9913321c3d28b78990f216c1f58b78990b010c0914c838b7618ec2fc80b90c9205ba640c38903ba053a63fc3e906d531f626c871098f7062460f4c798672117263bc4a10ddd31d6186829c98e70ccc14f4c71843e094e129829a98df1f643884c6d84761c6a635c23b06e931a6171807298cf) (ReplayFast.packedGroup 6 0x28544178b571a9228140848b8a9adb1e3405380a51ad21eb44158897142a35ae20088669ad3029c052882910a620926b2c06500c232ec32b862d0d5216ec5148a41143a19646b24d678eee1b526b2c8ab14322134508884b146a17744de80970b921a7c24285911aca28c43db88670df61be417b840d08d2132c5e5cbcb010135964e0897d0d8a136c2418d6396e220ca6b0c4db0e5618242914d5f8c1221126abc0d306ad351e3a18d45971e282265dccbb0d51333610a8352995f1e343fc48af8d8a1db2354c087010622bc3548696972305dc35048af8106021c35486910c5a28745108a291a8e351432c89c112fa32bc4178ccd0c4218946ab88af068e2e4400d48af822a20bc32c80a3014227044be8b9116e2006c45780bb016a051a5c8cb910bc122be32c808500c6284415d88af109e28d43ba87ad0fc228c46adc24d0df5355e3548d470c4a045450e8621010628845148659014602844e0806112fa00540f38349068a03c45088113028e22be50689bd12f2029c05080970bc617842e485cb0156040c25b8469090a0354003851f114a22b445388af11e223b4487815b1aae10a40e586a09aaf283450a839307ee0f043a0872f06ea10cc1d28a391462093c427831f054d333650e80a30142020c4e0806112fa21ec67c8ccd002a0d140788a0d0226051c6a6ccbd0c45333643d8841105e28844e0897d1a9a28b469b8d570fc228c465c8a190a1614542418ccd0035355e417808500c621cc3ba83ad05753536510871f0e6e35645184cf9905e287441e8cf90c3e31841c78a191a5e2df45168b4b0ddd34be031897d03ea08c267ccd4d144133361a38cbd141932be6a288330106021c35486910c5e351c32c80a5014627044be8ccd1102355c65786c10d861afc00d8a351a5e189467c8141026a030a697c083138201844be8d2f071a0e0408880f3018534be44080a5014633e66ad8462995f28c44408a211a8e196405280a3145a32e450c8cf91a5e28f469b883d195d34be32c8a210d5228c465c8a1919f222046a380a5014620d43128d2f1a7e1d1c1c48caf88c61194437841510b232ba697ca2d1462028c0508a351a5e06846ae8d5f028e0e2450482470df61d4c36b4d5f810627040894d5d802a005c3674d57910220cc5ba86bd146a355c38188731ab7105461e4d57946a22040328063178a1eac42d83d9187933364198083138228546668a3d10f6355c5ba86bd174e28b469780c31a6e210409a81109aaf355c5144d59997228626abca31144232e450c861f1a92281267cc0a7014233e46aac47d08ee147a67cc0a70142021c4e0806512fa13ac259851e999b28745108a29106a189450a8835014602844e0806312fa178c2f085cb0b921a7c35080f5015612dc06284690a8e071c061814716ae28d46aa801b0d8228b40d08ccd046633e41c94d55946a26f44bc809703ce1b0c0038a2d114a068445386d711861e0402f4ba7938225f43638ba68d531aa46a3ca1d1442351c32c8d4d014602846a54d53945a354610a83569a9f085436c4d4d9a6a28126a5cb89029135260e486a09a8f196407a85e3144135163158a249a87020c03080c102e1350605180a1010627040a480bd022532be043808500c6350415d81ff040232bc3b64d41810e01943b8876f0c5a120429d4d3f814e02943e8878d104d34e619088069a6f068451a86d70ef228e439e8d37143132d60d08a351a7232d439e8a391a7b1de436b4cb59a4a21ec0d08a35196a1b5a69dc4b70a3d34e650c81a11a6f2ef46704d3581f6178a699c4c11106178437c86591a631eb44384d2f8bae0314696c5cb143934ae1c288409a5319745204d27833a1a92692cce51469348e29e863a9a431ddc42d4d1f90fa216a68ec7c10df1346e1ef836e9a2f03ec5024d15904e33fe3d68b8e99e316644064ceb87ea102423083d9142109a63e086fa834306845048215141a09a467583e9142933ae51a81a1141233c467f826919d610a41cc4ceb842a28341ad820519f109a60d08a0919d608545068205146a09a450280e91a2d09a60d08a09042a28341028a351a2e09a40d08d151411346624986d49a23122425c84fa99ff33ac13485dd0342282410a8a0d040a33fc5028d1106e2345606280fb06f2099408f4d1199d609a40d08a09040a085450685dd19fe28141f483df142a2844680c0fb1a0933fe05180a101062704074836d028e0d1c0894ceb8342282410a8a0d040a28d450e8ceb19fe2e241b64cff946a06845048213041208545068a1d19d6081467c8a051a1233fc2e44cf9828233e2134ca2104d218046888a1d188f1b4c2e44269840a06845048215042608246788a211a02346450e8a05146a021c032806112fa09a40778017015202dc059853d188e34545144c479a1226f44bc80970b92123c00388a5114e230c02f81c5144a311c31d426999e206845048205042a28846808d19143a34545148d1b169609a268dc5bb144934563018cfd96fa2862134ccf10342282410282151442340468c81a1141208545068cf11a021a6c51a8a1d1a1228141048213040a021c04189c100ca018432b8d150b9218b429e8479091e33f4134836f194e17e268cca0d07320fa42eb8a351a2f33ac1b74d15941234541b783e9073134564e0897d105e0d141a3801b090612dc2708a311a27))) (q (q (ReplayFast.packedGroup 6 0x2704043806511262f0c4218a0d071a0e2c502810f194e28240698c5510661afc6a9475b871a10ec0878ca710b631543ad88329b67221c4214d9d8ed618ea6cdc5fd1b35361e1fa8d949ad31f045c74ceb9482289431f8a290c86287451889bd012e25e444b8ceb1b7a0ddc43386630cc21be437d85cb0b9211a40558b9c990728846418a41144a16ec3548d690be217e407a8d9d06ed35a65128c8316ca28e42dd8d2f148235a43d68c25146135a651884b7144a35a46c388531b7a1be26c3ca31096e0214031897d1382021c4258a351ac61b2c37f84e7048e361a6b1c8330eda1dbc29c81ff1b6934be51285bb0d520214031897d1382021c03284e11a5e20cc5b88de90c7614f43c687cf0ede07fc15d4d2f8e0a1c346b44c8396ca28e451285bb0d5221f46e2887510e228c41fa87ad0df212dc6ca85f898ab005c05c8d2296cb28943218a251ac61fec2dd86a9010a020c04380651a5e36cc62a8a35109629045b280171b3214f420f8c83110221c438687f296cb25f44e08b6498ab36cc6b18a251a5e20bc2dd86a9010a020c4be89c116ae3154213842502da0f6431d876b0775315636689c1010a1b1412f8a310d9625f45ab882f106a28942dd86a9014a028404180871ba617e425b84e70dfe1be4305850b048e1eb45048871053a0a64440839506ce315420f4dd392fa27045ab882f144a1aa4042808301ea02e46e9863b083e1d943b5887110ae0eea6d9cd63144a34bc3fd85bb0d52020c6f68a4110f237843d68db3145a36343628765146230946414ded905e25f44e0884d1096284451a8b5702da18ec6f5c76b077937764178a25010a018c4be89c107ea377452084090802284450a83d9076e0ed40b6820116ae0af26eec3f50d5221d46f0888114220fdc50a4d9d87ea029405184090802284450a83d908b604d46ee4d2f944a16ec69788330d5228942dd85f901ea358c05280a30106270465381351b3a0ddc1fa8de11482100450a83d908b537863548d4310e936762dd85f901ea27040418ca7026a28441bb8d85881236741fb8a4111022852697ca250c7e28a450e85bb0d5225f44e0808700ca12dc6c284e109b612bc50c859910662dc427b8495145a37846f4863b0a7a1e4c37586f10e4634ba6f4c08300c2379e05f816e9b0b12dc512863f145228746b185bb0d52020c0308a311066379c00b847909a618ec50c816f0b3213dc24a8a2d1b0a1e4c6c94de7946212dc41a89c1010e139c305850b014a028437f86f90476091c3d687b71412290414e829910e222041ae839496cb36345b24de5878233326f1c7e110e137864be89c11a1620ca6efcca71065375e1c4845a9ac728942dd86a90be6375c52086a9144a16ec2f880f506ee03d451285bb014a028c1fa84090802284450a83d908b637746b183789bbb020c4e08ddb821e329c6ecc0b9076d358e4be89c102120e245048247146213845d38d629baf1aa451285bb0be603d46e98a1506ee0fd41fb88751bab350c5084dd39102374643a8dcf87ea0dda6e6c3f5086d372e3d78a349b9316646e3c1c90d4d371643e87d710e1370e05380a11382021c2918525093e13aa6e0c4e7002e006423e8dbf869a20ca6dec0a7014a1eb43e088270f1a28d2657c0a7014a02140438d69195e20aa675c0a5014633aa6ddc3210ef233c26dcc149140936de12a871297af029c0508bd69b6b2dc415d4db3810a021c35f86bd0fe536c61a388329b5f1e7405380a5111e1cc44154dad8b6617c26d5c6bd045a1c8c3774bc3814a028c1c08bc28b8b005400c85c49b530efc42d4d8d9b1a28d26d3c7230dd536961bb8b9f06e9368e46980809b431c743754d9f8f3a347a6cec0a501460fd41fb84631429366e2d98b429b33005c0b68d2296cb2d945164d978a3a28626a1c87b1a8536466c98b709a8721f46a14d8d834234f26bbc6ff173e17926a1c8570d520214041806300c221e46bb83b5076e363c0b88d43002a36344194d8f8c6605b46c788329aef21fc1a18a0d06960d244e0897d16e220c441786a910f21eb451c8857010e0214041806500c60184514888110a628546c8865702e20ee415e87690fc2097c6cb84a509061bc4375820504620d5c39d80c5143213a42ed85990c0235dc3534d9794620294050806312fa08dc37d86f9048e12dc50484830532127c3a24d91869227044be8b71106220bc51c86a9010e02140318643143a364c51a87f3057a0ee431a8d91145a13c424284950906135450c4d91969636426cac0f506ed364e418853916b20ecc31d4d918dd61c1c2414d8f810e02144e0897d174e2d5c3f94d8d8ece0af26c5cd1706ed362632c8d349b0f1d045044cc7848e0de2354ccc70d52021c04186430c9a1a42663ccc70d52021c04186430c9a1a526c2ca3517331ebc37c48a7914e093c5cc4d81848e36026b9c0c51ae5360e1fa8d7f100d36061ba86fb07ea35fe3d688729afb038c1b74d7b87320db26bcc39301d20e626bbc1c9140935ce24285da9adb35744194d65842a1b5a65dc4850a391aa603280610d5232ec33c86830cad32ee3548a1d0cb201940308a41197628a432b85bb0c5a18bc6b28a391a4a1e3405380a51ada209c3d68d731aeb285405280a319d6219a6b9c0a5014e1e344138d718f5a35aa6b7c60d18c535b66b6878d138225f440988970eda) (ReplayFast.packedGroup 6 0x1cfc420883f071618243028d6310b220ac0c782df07e510f66ac888310e221cc33c868b0d1a10f46bb883f0c12107c1808d8d904620a43d185aa9aef220c6ac887310e21a2c346843d0cf21a0c398873d0e7e358c20f8301104e1ddc6bacafd1aca29b26b1c5590b5510f620b83eb07da10f404a8977183e01cc2ac88269ab317743ad4d53812a2e5c6a3c68d10e934fe4278af29a6727f404a4d2f836217e268ac84f153533de6e085f899d7005c00c8dbe997b2c04628c84f153d24d64b388ce91eb11cc29e48d1960a184c56448c5909e2a8a151c9a718a22a2a0d0ca2d03422d44512863f0eb6190c50e85dd014e02842e482a3090a12545028625143233dc28e42a394621d6c5128643143a18fc51480a7014602842e48485092e12542478a190b960314462865d14820a8c28e8149096e34ca462ca19022a28c44de80a70142025c4bc85e10bc61a7c35084b7015615940ca81770a3e13343978933126a28244b58963118a237447a805f01ae072c461c211114b0f2c1a942a3944a1aa4042806312fa27046e28a391b1a1b143f0887110a61db43188d6283431d6c5128643143a28b44de809712f206842e4848f197906863ad84b7144a190c5a885dd0c7e28a469786210c4a28b450e80a7014a02846758a150b92121424b851f0b960a8c52088a510fa34fc3a081a114121b5c3bb8d14914b1d6c5a88a250c7e28a432185dd143a34bc3128621096e33ac50a8a2d0b92125c05080a7090a147c2e582a31482131c26486f514721d1c45285e30cbe234437d8d47118626f404b8979070628340668b9c918708ec4de80a50142025c4bc8295040a1b5c3c288a780be229c4614d47937a025c4bc80cb173923464de809712f21eec04088d112d623146a386a70ffa200436b8cef00be05ec21c4d47812e25e434e81c700be1e1418f880c914b289431f8a290eb6131c26486a9137a025c4bc85df01561a840e08b9d0df60dd43d683f507ee375443b42a3945a131c2648115137a025c4bc865d0bc61a7c35080ab0382071c1518a390f6e2e7c37d42a389da26f404b89790ff61d042ce8a09128a251c4b3896b114a233c46288dd000e020402f80d70482083c15181ee99d728943218b510eb6177431f8a291a5e188431286f5143a029c05180a11a8e290432e85c90bc6121407a851f0b9603140a3838919d61d1a6a3ca2d0dea029c05280a3014222042e58d470b920314242851f0e8e0e242318d87028d351e4408d3f03421b5c3bb8d1f077e0fa41a98a0c9a5f28b46978a1c9a6703d42f24d2f937a025c4bc85c9090a123c6728cbd979e35da65ac14f02a202c40894ba7848e1c025a8cba71472289465a887b0d522d445188cbd0eb6190c50e80a701421be42e484b70982121450c8d470a3d34a63c286d6996b290465a8893142a2d445188ba714721edc512863f14521d6c67ec65d1ad532d65a88a31174e28e452087b7144a18fc514875b0cba35d43ad8b51146228945208ba70c7e28a432e8a39195f1edc6b54ba79b5e223c5168caf1a7e32d45d34caf944a223c3ad863f14522d445188a41195e197439e8d58974f28d43ad8b5114622e9c39e8d33143133e6441883e99e70c844064ce5814e028425b84c11b2d32f63d687b710e229025b4c63110652d465a886a919ca2d4451286c5197a20c44be89c116d218c43198cf31aa62842679c2b90ee621641dd4cbd944a190c6978cd1145233cc5a886c50eb617743548833197a14e431d8de91b260ebc4298de1107e21046948cf8997b28b450e897d00ca12cc6858a0d19fa029c0508cbd0a49342e4be89c11a1534be5a88cf31a1b1b1451286430f26320c50e4cf38e56286438f8a2d144a190c5be8a1c99cb21ec6f14c3d8cba22aa5a8ca25146a2d4438f87250e5628b451c8a190ef2190c6864b5196a228d45d3cce5107d2d4651a8065010e1aa45128b51105a2e9c6cc8c3c96a32d446798a351a5e339643d8ce49a5f28945a88cb5145a21044be89c11a5e363c377835d044e2da44194d8f944a190c6a6cb4b143934be3ad8a250c7e28a43218a1d16a232d45168841147217745068d2f10b61ddc6a6861f071a0e3c50c8a15141234de1908cf09a5f28943218a1d10b2320e5a586ea96a31c7c69b8a2c8eb728943548083138228842dd8c83147a1d6c3068b510bf2377c3548a25144216ec5a885f901ea37741bb4d25839210d25a8ca21190628f43ad86091432289431f8a291382021c25b8d2508fa139c69786bd147228b42cc8b509a4b289451085bb0d5202144be89c1010e20cc6c7863b1bd20ebc1d98b711bc21384692877516b21e343fb4d8f944a28842dd8c83147a20cc25b875b0c12286431f8a29010a018c4be89c1010e019423c853d09ce2dc46978a11147216646c78d630f2628b45a8cb5109ed363e30489c1010e11e427380650a7a1f846a9c84d14811d6e6418a3d144a28842dd86a9010a020c4be89c1010e01942f985f11aa621ec43a887110861d6c20f8d8f10660ebc6f68b709b1f02146418a3d1aa621ec5128a210d5221d42dd85f31086020c0328087138221c43ad841f0be220fc383882f08fa139c39e8d8f0fe61d9431d4d539aa629026f6c4790c75374e4258a349aa71aa45128a210b76320c51e8643143a17cc6a98a15080236526dec5991b6b125427b4d538106)) (q (ReplayFast.packedGroup 6 0xf6422e83131a42201a720ce1b076d38de43988750b0e1a3433c8d53065a117423183d703c1388648b812d15b238844408ae91c6e38ba5a4c59d1692020271bca1d132e30c411d8e3f15be28744cb8297040a1b5c3bc8ae307b22264712845b06860d2470d823705620ee2710ca1d132e1d04572888115d21edc6188c33047612dc71086030a320f6471b8e3f866638f65bc8ada9c27277450e8e13012a1a1456d4e3b90622cd471cc2b9076938de14a845b1c4a386c1a1834907720b5c11b4e218e822b9456f89dd143a265c1ec88991c4238941da8313100e1de457182b9166a17d2716c587012938961db8e1b08b538864188b7116af134c2fa491795be04b456c860b0096053c0e98e250c16012c0a78459122e1d0414e829f047608145ab4b8186860ed25abc6ff096e38b248bc60b0096053c22c842914362654572888115d21edc27682611c421e0c3c28c31186608ec12784b7052a081436c848508d2126428e892b0b16258c4058917064504b656c89dd143a265c07a8b57025a0de411d8b811c5538161df8ddb840a0d4a5c0c73b0216182c0258109053a0a6c1968221012a006c26b8e04825b1cec0968ae91c622a0c07a8b81149a0de411d8ddb1c6e2b9419c829d08b601040dc81209c6f27744cb87b708aa376422d810f062606ac40383b70eee20bc71a4b819c622a0c39d860b00960de411d829d053611641028b8102a104b639d89dd143a220443988750d1a19e43458d53065a0c3422e8463053a0f5c09681e09c6b2dc4719c4a10dd5376e1df84531bb538c611688d89c570f6422f8dd9034a043a712c04b0c16277450e899707b2117422f832d0666075c04a807309ae167c28e849d19292d5e7128b571c5538be44b8ae49bb70d4c102829688ab069422a8dda9c572ba41ec8e2b1bb30d2c6ec4e2b93ba043c0d58e2b07712d5e56f8ad913ba265c305804b02122d5c57283390e820a7c14e820503e2006c2698e2d8a42121436c4e2b943a265c4258ae315b638a61588b7896af38945748ad90212012c305810b16ae2b7a713c4d30be12d5e3db89dd143a265c4258ae315b62d5c2dd883316e2134c2f886811c4202543bb82b716b1389656c88811bf737ec43a4e218dae201c37d82051c41388e34188789c430c4c70fc23b052938762dd88329c37068c0bf81e09c33012c0ee861b029d385e403820506260a5270ac7391081384e3408ada9abf1d0c6af4e118e862112707c3d307ae03c2706c5350905382e43988750b0e06cc04a4e09914216a44144e078cba178a702c4a10a41380e25486ea9c030ef41da818316d937fe17f830508b60f5c5b64dfd87a6116a6fdc68315b537e63bb880c9bef1ddc3b74d6d818235b26fac323010224d44894df391022ac26f7c4cb1bdb244c498c9671261375613186d69b2f01bc03687aa884706c40da8bb88843108c04784209b1b195432980729937193c64d428985160a242924d818cb61a946b1c5650bc133de1b68369031603ba5dacbb5192300b43774bf18ab616aa21ecc9113ca10f25cbc3f706e9142639f8d2a887b37b46ac888317e237b444185d51ab210f43ef830110e219e46c6873f1922365c57f8c9114da091c66c44ef89de1a7a21ecd591bda0fd421e8d971106175404a868d0832069c0d885091ac633dc2de84e70bee18345cb8def1b021cc458a8b7b14e136066cb8883087a37bc6ac8841072237543ce8b151b0229c26f7c82d0e7e21041c2898715162cd43ce8d7784421bb25cbc883192210f45cb873f10820e145434b979bda356404a868d1b2e06c45dc8b9707ea35dc5708de996f629a26bbcd59110617546f680950d1a316c6bb4dd59a3e20ac1f7833a9aef172424a8ad11aeb213c54c4cf791061a3443887ad03622ee46ac8ded172e32446cb85d519ee17e425b84e708fa20cc6ba8d1f06b6210439f8aff174e29b26bac7ad0eee1e744078841070a35d45368ba715c232c45674d75962a2e9c5384c919bda356444185dd0d0616ec43a887118b632443ef8095035a06c431d85f90c8e35da21ecd971bda220c2ea8d590bba0d3c21e86830b7621d44388c91172e1f7c04a81b119ed10f61a788830baa35d46ea8011002625dc4f687310f3a210441f8d1f0bfe18140c78c99087a0f8432b8daf0ab208c4141882a9bab37b46ac888317e235d46f688830baa35645cb843d1a3e1e7457e4d979bda356444187d71b8a309c39288730d1a17a438c8c29807a30a26bacded110635646f485ff107e365c6ba873f077e37c46ea8d529bd337b444185d51ab237a43bb8d1f087a37bc6f8c7df083621ca6f7c9e51aa537a644185d51bd137b63458ba09bd32b6c36a8ddf892a2b226eec32f0fbe20a26bac8830baa10f468f879d0eee20fc39f880f10e21a0c6ba4d978b6632a460dc029005a176a2eac609183510f621e87df0fba1f446ac88830bba175434185bb0c8e21d46488095035a06c431d85f91aef11e429e45d590b2063c6bb88831ab210f43ee87df0fae0efc6cb807100d20b8c6ee80131baa27b43988daf107e175464c4ddd812a1a3443a81a7036214245dc86569bab33344e44d97831e35dc21e87df0fba0d3c6ac83f31b2e1a346e0c9e5012936be39886f29b2f220c6ac87dd0fbe0efc43a843b0832210404a8731139233344f64d779106356421e87dd069e) (ReplayFast.packedGroup 6 0x312a673c32d066609e438b882f0d8a1b2471e4763943a11846738e1b105e0ee43888717061208ec3b14b7783aa2ddc5728bdd95b628744cb8c8896ef2b645ee826109da04b41c48a4d06fa2a0c0ea8c3915d20f645bb86031b121be25bbc429149a30e45748add15b628744cb8b77191e2b7a5bbca1b13b62dda6c4c4b7189727744cb884b15c62b6c71d866f0be12f760968389149a075461c8ae9143a1eb46258ae109b61cbc38c871117ba09e44178ae51c120f646734c4b8f5a1f043db8ae315ca0ce43a0878d104530e66258c38915322a40034ce79c821182496c9511259312e6c48874987337ec56c41d5825a0e245268e2b03aa2b7c39d888115d22b6456f89dd132e2b6c2dd8e4d0d7e1e4c71a8c5696ef317c5bb41d5825a0e245268e2b03a92d7e191805f16be24520eac1d51c5d2ea662583b49257258c49541d595b20754096837d1506113c1c484ed085209844ee8a1b13b6265c4408ae917ba226456e8adb0b76317c61c8e1316ee2b8426d87630bf208ec6ec8717021e2ea40d5863a96ef30c41278b7698732b645ee84ed04c2286c4ed82eb16ee2b8426d82570e2e1c644178c3896ef2ddc6194c5f95b6277450e89970eee1de45718e29076a2d645b84bdd8f5a1edc3d88ae115c6136c62f491785e20bbc1ba41d5825a0e245268e2b0e822b943978ae1025a0a2c1be8a83089e115c1c484ed085209844ee8a1b13b6265c56c889915ba07545748c3118661edc12784b715b616ec5bb87770ef22b8c48b8e130bf2376408781ab1b220eda5bbc6d70daa201c402821708d20c8c2c88dee922f28744cb87770ef22b8c5bc82b705d107562148df2825b245c09681d51c9206e41ec845e88ab1eb440341d589da098450d89db132a382c526812d16ee245c7188a8301f61cec1bc823b053608141a983bf08be06e409080491172259c467837705ee339c19c8ae506660cb4189842913ba28747078ae908aa10340ea8bdc9c1f38542ee88751ca61abc3124ce796ee38c4541812d0e76245c22e8463077e06e47248ce69c17265c48b8e0f15ba012c5bb8e3115061cec09689dd143a386419683331c16390c0eb81d300e60254254859f0a3e12dc2c2887315d2392e32e85e09c87117c72d83bf018a0d5270cc45d1c0a0a7a494c96b1251383e0258e0f1c3138b63bb8e1f87b2216a5bbcadf122e04b450e89971c96293407d8e1f06260ce4196833315ca2ddc5708e6115d2326c22a4b7793ba28745bb8e4315d221cc43a867f1c59387e0968e4b149a03ec48b845d08c60efc1e981b915060d4c1bc8e49040a387a727c7431081392e56f8917025a265c725831306720cb45728e0b1c322ddc570872f1cc22ba4727884b08be396c57183d307ae1b14078834b016e20ca730c8730f5a1f84403877915c52dde50d899513b62ddc5748c31186613242638b9f08a92dde4ee8a1d16ee21d2705c917009604b44ee8a1d132e03d47058ae908aa383e30d81dd02a2383c22f48478e86187c4234e4b8096245c09684290736286c4ed845d077e0f4c5418353040a0a7c14a872f0e8208ec5708ae506f230c41ba81031c95397e059818101e139760f982369cb7012c0a34e598372116a72bc1b90d41394e11d885d1ca61cec1cd89dd1436276c4cb829b0442395c57087170e2613543f08b711c79395e72b880b0df2162c25b85229caf248c37b819f0bcd39560fd81f90769394e41786bf0d8638f615e83b49c5703ec7154917922e0ccc50e89971c793946025861f029d2dde5bb8ada99cf376c14f491787b2245c096845b0372392414e888115d238bc11d8c3115c2095c7278ce71499393e4ee8a1d03a6025426c884b15c61b143f18710922f04b43a08ae50e5e2b8450d899513b622045748c33186213242638b9f122d3926020804b0dfa2932707c0b11c1d38fe30f88449c6f1f8443c4e2b922e38964408ae8922f226422ace0715b904b64ee899715b204b457084db0e5e2cd422a86bd0e2e08ec12b876386f203d471b4455932e277456c812d15c2136c3978b35143a11543b185f50bf2182c3018917065a384a48bc45d08c60f5c0d481e08ec72b6422a8a1d13ba04b4570872f09b6265c3b1832d122e38aa710c7ad0f6238923b1c4db0e5e2cd422e84630ec60f4c1eb83d5034a043c0f080150c0608dc2f882970cee095c04a4455932e277456c812d15c2136c3978b3508aa0cb47108e379c2617e2712cc5f15c52cd64168b331669388622a8453065a2b640968ae10e5e136c4ee80f5122e376408781ab076e20bc38b8c7584760de248bc9dd143a265c305804b0216148c29080950aae15e425985bd0be1115656c812d15c21cbc26d89dd143a265c3b18455143a0f6444c8e25105e20c438b85f904ae384a22ac997143a277456c812d15c21d8c1ec845508b51d8e39784db0c16012c14f829d0a4607c412b8b350bea17c40858579012904b656c89dd143a04b448b873b0ec6392443988751c6e1a2c0258d53065a31d23b1ca1d132e38fc39d8e31150638844408ae913ba28744cb83d91132389422d882f10622dc470d84a109a6120c1dc86eb0ec639364258ae29c971bec491c7b90f76103e0408923081d3886305804b029a053c062845906ae081414f491795b2277450e89171c4238dc724cae91c86391e57283391c8b0f6422e4e438f6e)))) (q (q (q (ReplayFast.packedGroup 6 0x8c10c421b8046086a128c03504a1132e01b84ca899f00dc26744cd806e133224dc0250935126601284988b37027c2cd4baf8d922eba023c01f008d011600f80448b3b027c2ce4049803e012206bc02101ad37fe16b8e5c9bf7224c70f4df5870223625eec0a517b937ce1be8e309787224c5e14bf1814e2fc2621c03f188532660168c98992b00b464a4ca78076329a275c03f09d5139601f84e489d300fc27444e7807e139a028c03900a116c605385b08b57029c2d545af814e16ba2d6c0a70b5903b601480ec81df00a407740f1805203c219ec0a506790cee052833a868302941a041df8146077a026c0390099079605181e4809f00e402741e1814607825d6c03f1759043e01d810e822300ec088425b807a096a089c03b022512be01684ae81e700a4079433f814a0cfa11cc02b0471078e05181e284bb00f412e425f807a097a259c02d096512c601684b0896b00b425a4237805608da119c02b046508d60158234846300ac1184def8146386a6edc0291cbd23d62a888f4995b00b46564d7f8e7221126a9c21f04520af25eec2d5067d2d9e025814e887714dc3b9428189c61c6a067c281019e105457489dd143a10442098095143a265c4258ae315b61b143f1853716ce1db2140c43b05022f7265ac78d10b531ee2c3857910513196411857b105510ee067841515d20a0450e899718f610ec56d884b18ca2b8a63dcae115ca033c20a8ae90f6e0a041ec8e2d10b628744cb880710960c4c571846503122d1a140c8971afe2b940678c7b082a2ba44ee8a1d0822104c04a83f51aa62b142cc8cb51bb60a047104ddb900a212c56d877715c6364629b86c50fc61db2140c0cf13ba28742088413012a10545748c7b112632d422584450f5a1ec41408ae31b131b1438d4cb5896e138c7258ad88503033c20a8ae90f622b8c362869b13ba28742088413012a0a046c48ad90c42197465a8d35149936263d88ae30f5a2b6c606853707621dd26a9c4d90e5e3884433884b0cba2b8c56c86c50fc630aa63dc89715c2033c20a8ae913ba28742088413012a158c1fa842904c2286c4ed8ae518f62b146a98d7f91322b726a9c7b70b32202c4028c3110ce0b341278ce78cc637d263dcae1019e10545748ae50f6e277450e8411082602541fa889915ba212c4338c7b15c6196432e8adb15b216ec30584d7181a17e405c810e98f7219c32c865d15b62b6426b8c758b7617c2625c04b02a130e611586ec968b1e543b685510dd5115e0d783b6819f033c572833908ae28744cb83d908c2103e63d885a84f31e3c3c88072819f033c562840f08ae28744cb827907b22d1456e884b15c6194459acb4710b5179e15883b484f3033c56285e7081e115c3d687b70f622b8457186c5166a0a4413c8712966b0f6450e899708c22cd40ed8b470ede0ac464d4b3588c206e456e89358b321a9a2f3c5e715ba28744cb893508ae391249ac3331935179e22b85e71c8d233e49a80808bcf033c56284570b32179c40583131c89179e0678ac50b321a6c2078457143a265c3d687b70f622b8457186c50bce0c4c199880d0eee1db41ec845f0312154c5bc86568bcf30e423144f385b60af2207cae908ae103c56e8adb0ce621d2207c0cf158a2ba459a8389149a0df454184571afe277450e8997009e10a41cd8a1b13b62d14572833918962b6407d837706f20bdc11d840f09e60efc1a9820505321ca446744f388c206e443a81210cb213cc2f34c4b90ea37c43458d52968b16647168804966b115c0678b4515062cd456e8c1d15b2312c1998a1d132e326a62fc55d0de1312e4ee8a1d132e117423183bf03ba0d4c526804f040a03ec63a8294966b115c0678ac507b22cd25bbc58b0d492cd622e845f06260ce40dc8b3515c92d1622b80cf158a277450e83d3168a117422f81a306260ce419681b915ca025459a8add0cfa21d259ac59910161a943d6865910ed115e22b8e2e920f1bdc1ba48d385f60be41ba44579c4a033c5628b35071229341be8a83089e115c44c8a1d132e2b742cc88d3100a2b6c3bb8c5f15be2de411582e905623932469c5991436276c3d687bf0f6e1ef43d88ae115c61b1435381bf0102234c4b1890716ee1c4c388823b096e0de408c84fc96ef2b8413089db04fe1c8c38d8adf096e13f408c811b06f20d5c1078250881f2ddc32f865b081d2dde35285e7037e12f42074b3591322cd25b8cddb0de52cd64408ae9019e2b1459a8ad9187a2b7259ac88115d22ddc0678ac507b2226456e85991896277450e89970f5a1edc3d88ae115c61b1438886a70e26138c27081b91caa37fc04a8b71166922ce459808096ef033c562888115d20f6444c8add0b322ddc625c80b0626116c61cc1b90d4d2dde0678ac507b22ddc61e8ad896ef1edc57087b115c61b143d680cf158a16644ee8a1d132e1a9c0dc845b06260cb413d880d0e361ddc27184e1175202545b88b76966b2cd41db48cb80be25444654b77876e0ae459ac1670035233e62c8ae08ec706a423141d58c1a210a0e7c23b025b03d41bc40cf825a0e24526837d15060754130842909da30e4574876301f60ddc4ed89951436102c20685e30cba199404088d5119e25744b388f71172012408f8121019e073a3b1c12d071229340ea8c3915d20f644cb89dd15b22ddc570872f09b62cd467387630c06) (ReplayFast.packedGroup 6 0x3cc60e48a449e5f233c59c85cb0b92125c2478cc3019622a2796c72718553cae26d85f89e5321345894f27833a0dda792cb0f0f622c32791c6bf0dd93c864678da3115a122c6614f1b83f20aea5fdc0f517f53b9e7738f1b1d1d3c7e6f28b1c9e3b011c1364f1b909a213c5958a7b1e362b0c6f28ccf163a08143c986bf16961bc278dc84d14f608447758a41147e27fc4dc89bb191e2c7410a8ccd0db20d5c1cf8497091e0334763ccc31d8e2d6a78cc3c11a493c5e38f89e916493bee30f8efa9e2b182c26d85f49e27026404e82709e230bcc17c826a9e1f233c66184970b9d3c364678da31986122c4568f0b819a172a245c48b0b913a361bb88d31d1a0412784c4850de13c1e06685cc9e0b1b143b74f038c123a6a780c7b715753bfe4d387930f3a26bc3d889b29dfb2c643d88b169df71cdc41f4ef9933625fc0eac38d03a93bde30f8e9a9deb18242924ef3900e201418b8e749de31b34157876e9ddf0f04776c1c108693bae1e48ee981aa0d52773ce8f109a3b963218ae89dc706a42304ee18026003c01e4eb98e261bbc37581f11d713b7e35f87970de13b7602184fe9db71af438e86ec9db31e0c2cb88049daf1e4c6e94ed5842a1b6a74ac6470c923a52702c79317a638143784ed38f9e1c42768c8ab14cd3b3e3bb8cf092b31e1c02f89589d9b16643d888049d9717fc41f4ec9945e27bc5b14ec7847e07ba6b9c6d91ae60d5a762c1cb0d4d3b0e122824116753b061e083549d7f08146674ebd8b261a7a75dc6ef0dd63ae617282309d6f1e744104211878e08441a94eb5864227c2650cca11b193ace190880a9d632c9c2cc8ad099431ea435f885b05c60b64378876f0ee612942c08ca09d5f1afc3c9885b0dd61574756c18f0cad3aae39886ec9d530c842194ea78b0a1392752c7930dd53a8e35e871f0e213a863be8b609d3f0c5c4054e918c2e3a4274ec59909f93a6e395883e9d33027c04d86a49d2f19543298e95968e2fbc42d4dc1944a3702749c49b000e24ba748c38d1085377e6ef85c89d1f21345834e8d91ca368a745c5530aba120a744c1cb1d0f22d447b4e85892e1722741cb071d03213454f4e7f960e2bec32e8aea9cfb0aac3b84e7b8bb611c42fa4e798af2160c2914e779cbe11f42fa4e018572380273ac5970b222d8a739c5e301f62962738c0eb07ce0daa737c1af02e139b60d481e09cd712b43784e6984b21c6a13cc2b904f21dba733c2790ed93996049857f1cc71dd44fa82ba9cc3160c2bf84829cbf00fc01d85f49cbb023c34a4c9180563242729c599008613f2728ca7b1a262c92725c68f0b0e1a5404781b30fee1c1c2fa4e49811e1a5a723c6cd0d270d14419468f8d2602443474e45811a022434b4e43902620643b64e418b6e1b2c4194e3d8366044a71dc6c70e2138d61a2883303ee0da2718c36b06e20d14119405181420142717c00900160d32715c0fb14a138a600c81ff0a761dd2712c6cb0d9a006a710c18d0bb5386e16a876e994700541a38ca29c331c4c38d850b0e9d384e015802906e1383e01f803d0e3537fe3b786f113db07cc4f64ca381c6325e1b6836b05c608ca5eec72b108928061fb843293fb14e424149f98e6e21124fac76d05b61dd24f8c1c9087127b616b823093d30fdc5bd49e584261b5a4f0c6c7192d277644c8ca2803726cc00d49d5933627524e8c99713a127364c789cc9393268c4e449c5936e27124e0c9bb138126fe4d789be92e7264c4b94971930e25c24b7c97f12dd25b64d5896c92d7269c4b54969930625a24b3c98b12cd258e4cf8962812b25f404a495d92fa25724a8c97b12a100e60138038805f25d40174925803a24924ecc02b1bfd25de17e8bdc80a3009c028404d804e0132027c027009d011e04c8046808b0264022404981320122023c031008d01160188044809300c4024409592ee0252009c013012900460088094801f003c04a401b93f2006a4eac9e1003527464ee801a939b275400d49c993d2006a4e2c9fd00352706500801a937f27d400d497393b2006a4b8c9cd003525be4e2801a92db27c400d496b93da006a4b4c9c90035259e4e8801a92c7279400d495d9382006a4a8c9bf0035022e045801a8113022400d403f807e006a01ec03d003500e601c801a805f00bc00d492592e6006a046c08d003500ee01d801a80bf249402f4007924a001a480c9251201230649288c081032544040494192a2250249cc951127123264ae88c8916b257445a48b192ba22c249bc95d126d24664ae8918917f257445f48ad92c622b247ec96311f923964b188e491bf258c46f48bd92c622f24b2c96b12c924fe4b5893e921b25ac48648fb92d623ea46ec96b11b9235e4b388d69217259c485485192da21424b2c96910a1235e4b2885091ab25c442848cd92de2142040c8d70101232646a808080bf233402f48c7918e017a45ac8c900bd001e45a8006916322c400348ad915a001a5d8c6cd1761248e3db8922992f004c64b4b9f80662e7a5cec0351739103e051840e9adb02fc6b64c558b8631526ccc5c31b31327e01f8c9e9913225c6444b458d7e2d12151c79d0545382e3d78c58908f0e3c4234c078e72301a704c38f1ca130461a18c10994b1b246524bb3807e2eca082c03302090c9604e83248397026c0e541cd8136073206cc02101b10c8e04e83228433)) (q (ReplayFast.packedGroup 6 0x106c807887302921fb430f896d1972264a826c00900160034824504b9336402c004800b001a40b471e887b2092002c004800d068625c40338029004e01ac4cb8657196e1a1c344862f12fe02540a3841b03c621cc1ec8309077141263218962a0170024005800d133640b480590478d12258a820c24712d1402e4cd902d10f641044398587134640e4348887b00d2003400580091c5e402c822cd3512dd41064cd800900160034816887b00d20fd40da90410d2238bc805904396fe25ba820c00d0016002481fc68712c540f639584e4a05b21ec4178069005a01ac0158b4f207a40b43f087d7202a216c3d5871f0ddd40b681e800d001600248168962a07b21ec43a8b4f061e1eb44178069005a0034005806b001200ac20e83a7012a216c3f587dd0fce25b43d586ef0e6e1ce44c98969207713045d350399062003400580090cb219744dd896310f62d3c43a9039061e40b420e83af012a160431d502d90f621d48168b4f061e40ec418841f202a02440d6885b0fe61d7431d502d882a38bc80a902ca077220c81d50399062003403586590cba26ec43888750fc21fac3f69038a07720c4006806b1756316c43a87df0fba40e629e8095206f06b431d50359e16085c107903381aa40c624b848f16a940be37889a6a05b0e04709502b868640a6426898aa04f00340058009134e1c7c812ccb912d9408e3f18e62a02b4074033800d00160024717835b201a40544b75021835a107a80fc9870686259a80ec00b00120fa41ec834ca03720c42ff8c1aa0331a0c4b150159c5e384c1f4898f13160fdc1df887b1086405480bcd2513454056302901396fe266a808c1a710e9403643d88430052009c0048bbb201a183471e8147201f06a40f1500b870e402c1f883e907be191c5a8863f00e6002401380291316210c306884d1376403471e868903c6051a806cb4f10ea0c3c20f81b1034e051a805ce1316a22de2804c2170dad401e3cb879500e54016074836aa0070efc1b75001898233d27ffc4c709922cea7fec3ef07e201ca5dfc85b07de0fc45df4c6990b61bb40c78c689ff719642f04ff988e213aa7fbc18507753fd665b8ae89fe72b0c1fb8aac85eb0edc16c83bc83db0bd40f682a49fe330541dd830709e53fbe11686ec9fdb0ddc7ec83ff119d3fae2a18aa09fd328a4008800f13912d4e1078b529da71b147694fe7806e2d847ee4fe586fe23627f1c68b0fd621e27f0c1ab021d3f7e36386c9137d3f762b78fdb833e2ce27ecc37705ee0de27ebc4b90bc9398e4178e629fab0044009803a9fa707740a84fd18f9e1c4a7e7c5f50b06310a7e6c4ad1b41267e31f8a25133d3d0604f80991e81267e4cf8c9a858f07ac16382a69f9703344564fc98bb6192c7e3c50308e212c27e2cfb31f8718fc4cf4fc188f215f42724fbf842a34f24a2c9450b353ece3288fb29f7b19ec33b8ee09f7712146874fb9842a09b27c7c09f1f1d302e3d38c0a9f6f3c4c10a8a2a9f6b124427b43ed87da1afc3c9802b005a1bc27d8c6a91f613ece59a83eb19353ec605180a70d753ebe01b80330bc93eae02f89489dab125c3c18ed487db2f4c1f689dc9687180c5a14f7b863a203211ec23d1e7122ee45d8047048609ba7aac1c9086d3c7e3c288069e2f090437d4ef38d8a1e4c3908f7b0edd3b163908f54847b213453d8ee7047a224c5618f1f14f6224c56183c106a608144278b2b0f261afc78b86ec91ef22f4463423d909a29ec51f89ff13722c4c7738f9f15d208447758ef3163a08546668de506ae0e7c56180d3019a2ef436b86d9112e152c2478b2f118e22d445e88ad11ee011c0f78271047a200c7628fa98d3e06643534ef3909a3e7c7738fab1de53e9e0a9863a98bf1afc62f8fa89de721347cf8fa70da22c4c53d8ae91dd608445208a3f13fe26e44dd8ee7165e214c4278e8f0b922cac5bc84850d7e3b7c10289ed06a61dbc1ce87ad1f5a232c4ab87891e4e3bca7d6c5970a9620127d3c84d1dce3e9c7d5c8970f3a2b0c6678205109e3a3c59586471f531afc37886ed10261ccc59b84ae9f4f2c4c53d8ae9196e3bac10888a3165e10a451f89b91d0e1a8434f8597116a23dc0e5819706ed3e964278b2a9f4712e42f04fa1838e1a827cfc84d1f3b190c5834f9b815604127ccc6bd0e993e5e30f89f89f2b16645334f938dda1bc439b84ae9f2316cc2da8e7e9f1f02744054f8d813e39d27c5c60d10892f7630f8bdc9f1316644054f878c122d0a7c2c3c11d513e0e2bb85ae9f031e2c3754f7f8de23df64f687729ef727b43764f7981aa172a7bbc5970d3d3dd60ca83769ee71c7435e879d0dd93c263bb8f089d0f1a8434f81950396165c7434f7187f63c627b7c5950ef620127b6c6cd10653dae02184fa9ed306bc0614f678396232447b4f65830202cc0764f63806e00c474e89d69ec312dc27e4f5f896e13f450b4f5d8f261bc266ac3c919a93d6e2f985f909a618a2762ce751d893d663df8e9e941b28340078013002225c27abcec30df53d5635e8c349ea716cc2ed4f5195c21edc5724f4f8b1a12f427e4f4d833e196c59c4f4b802225a27a4c0ab0bc53d1e2c686a49e8b23dc0e54f4389561bca7a0c4ff142d3cfe36287129e7b072c6c04f3b8ae21782773cee71e73213454a4f3795221edc5464f35951e1ec45484f338b161a7a646cc8d10b5) (ReplayFast.packedGroup 6 0x2421f85eba092274221fc43f0bd632144dd8c9120de21cc43a87df0fba20443b18094a0df10547174c918bd632144dd901d1a3d32160058009001a17ac417802700563244642873506721d0439489a7052a264c4b6823b092a09a437d86d5137e1eb43bb876f060a097a642c00b0012003421f8971105e00b40158969190a0efc1a9821520db269c378878b1dcf212c4d74c8580160024006843f12e217ac648896920da11940dc8ee712de034c642835712e6085439989a69dcf17ac0058009001a10fc4b88bfb192225a4836845d08ca069c1fa885d0b8e20bc014802703ba3b9c4b3841104b602541ba824706ee26ac07a87270fb2053438d84e30c4141b6417802d0056206c37889a7042a40466d483529923002c004800d087e25c42f5882f1922269c5d38969042a0d4c1ab83bf01a625fc808831304d608ec006800b001225a4417824713561c4c408885aa02300340058009174e25a442e843f105e117423283f503a63b9c4b38411012a096c1ba824713561f643894ba7804e00ac5d345eb8b8e00340058009087e25c44c785eb077e0f044b3885b0f1a26bc808884b1375416e26d89aaa03706d480d501190b61e34034800b1be20af48088095083a21d480dc1af07714046033806b1742402c3438656a01719f45d046af8362051a2f5c00b0012003421f89710bd632cc4b745eb80160024006843f12e2263c82d89bb00ce00a4013900b0d5e275430385eb028e3746807901103c517ae2f5810b203621c2357d00b131e019c01480270d5e051c07a85e30cb23742357c1b9086a0fd443a86af201d402e4c7800900ce00a40138151029a06940f18113183a0fd4805505b996625fc014802708020ddc21a902981ea06e40a3500b8052009c0a881b9086910fe21f902b13752e9e19c829e887f402c70983bf00ce00a4013843f174e1a2c33c868d134602543ef8873082e263c8078d2512fe051c2f5905a974f10fc006800b001220c4013802b10ea21c43d687d70fbe1f744b6825f012a06c42f985f9096e139c285829b174e25a221fc00d00160024418806b087e21d443887df0fba1f4404a853d035a18ec4b1443f9336402c70980670052009c0048e3d202a2dfc4bf814d028e1abc807843f10e6406e3ef87dd01294056006800b0012411a805c34313160034005800907ea10244dd887310ea1f7c3ee9047012931be3028c23913e308a5fdcbfb130e31bc7098343202a3e0e81489ba98df2fec4c383431316402c006800b00120e1c1c2838112de25a44c783f7203618144d18f832016406c304882f107a0034005800917f6261c1c289690c0a20ec1a1898b0702263c1fb806900d62dec4d58c6f0b5641b4414871305fe0cea836c7d7209541ae38887170fb6096a80dcbfb130e0d0c4c58381131e0fdc006800b00120e144b4901b20d626cc3928b7b12d941ae006800900162fec4c3838712de3f0c4d18381131e07241a1898b07ee0e144b48321086d406e41f8891107e2fec4c3834313160e044c783f7001a002c004838512d20e1c4b7888f1346003400580091f07006c660c3211ea92fee8058cc1111e224c4488bfb12fe183482d88391f06406c4c9505b80ce00a40138151029a042c0f1501ba016406c4cb8009001600342768bfb12fe18344178c91108a269c1c7905b12d12fee660900b2036265c417906d17f6182441b8993192212544d34bfb8012002c0068cc11122223c5fd89731f06402c80d899701a60024005800d20d52fee004800b001a330444889a32016406c4cb8893131e0724069888f003616645fd506da016406c665899697f720c408e8bfb0d4941ae39b8743134e35444b44cc1a016330441f800d0012002c306896f2036265c4178c91134e18240698d0313253306805800d0016002466089a70e7225a4398801b0e3e25b4417802b00d6406c7c98793135e41a63d78b8ea0c3353c4b44cc1a0c2264c805901b132e1254004800b001a33048338ccb12dd419e3069065871e210a660d0611326402c80d89970012002c0068cc112d14186004800b001a1cdc3a1872b0e7a269c4b4896d003608548305063864209aa830d00b2036265c2ee835701a63be44c7832120bb091c135505b9982264a82ac3211401413e43a89baa09721344dd500b9f86402a81cc63f12c5402e4188067005a00a4013800d00160024827900b1086176c4498857132e384c4b88cb712fe05440a681a503c5402e827899b201626ec4d180090016003481c904d132e412c00d905513564174006800b00122f74395896f1082215c7099056a0ab268c006800b0012265c81c8cb912e6187c4b7905b2051412e4cb9039111e210482a873d2095417e3c6876ca09f266c80589bb0012002c0069049134640e4006800b0012413c447883b1072006c7c1905d9156264a7c1c02d004e01ac2908f830a49413e4d19039001a002c004904f2089416e006800b001241661a19057996e25c282ac6d10e6e409c4c9504f932e20bc006800b00d60024015838f12d2212c4df904f107e41544d387931f254156006800b0012172424a89730e7a1cac00d905392da41463db8b8ea09f20bc41e861f1922412e4c9902d96fa269a805c99b13460024005800d2072019c014802700d621ec816900b068625c471e904b209a265c32b8cb70d0e1a244bf8095071a))) (q (q (ReplayFast.packedGroup 6 0x6c6b8c80b085e1a9a134c00d00160024820872104d225b2610c00d001600242048967068625c4200840d0816218c4b1800d0016002421f801b12f625d431f86431346265c34f86a10b9632dc2c880d51ecd1ab6006800b001210fc00d882f12f625d432c8e2f1376212c4df8d710d5a273444c89a310a6404c34f88ab0eda1dcc2c887ad0b0e0c2443387f7012a102c20689630dea1a146d1864313362f244cb85e10b9211a426646b38b223cba356cd711c5e26ec32c800d001600245fd843f0052009c214840111460ddc35986ad12c603d483e8151184225bc69a899a9f8b123c59d4d71801a002c0048659087e006c71789bb109626fc6b88793134e1ddc4bd8975003a3f144c78401210e21341bb837510ce1b5c4b389630f7a07a41a1863f21113f166b88859001a002c0048659087e006c71789bb109626fc3c989a70eee25f44bd8975003a42041bb837510ce21343df87bd0dae259c4b18fc503d20d0c844c643134625c44cb86a1042e065479750819c5e26ec430800b0012003471789bb0812259c1a1897107ea10fc00d884b137e35c43c989a70eee25f40338807062635947e2845d211a260c1c48e6c9ae3003400580090cb238bc4dd884b137e20bc42d901d2026263c6b8876ca0571eb44334e2f801a002c004843f003620bc034802d005638bc3bb86f1134e1de44df902b20261db43b987e907560aea809c00d00d6404a815c82f001a01ac42d88690eda404e2bf862d0a7538be006800b001210fc00d897b12ea0074840902b07ea21bc1bb9013131e38bc8438807101a10dc2198569032a05e484588cf1f1a23c484781cc9c5f21bc809898f004e00ac006800b00120fd41ba823b062610fc00d832113060a5418f891706ee06d432c908f12fe0e0c717841b012a19f44d186a10d3e071c844508f8cb20034005800901f635244ea86791345404e837901d2026384a815d081001a002c0048659087e006c43987ad100e2014189902b1346423c84889cd1cae4232848c00d0016002448b843f00360c7c844508f801a002c00486a10372071c4e6908da03a1182840c659110221fc4c789a31f4200340058009087e006c440898f210e21fc4d18067201e420418f8cf1101a16448458963001a0024005897300ba1964827897b12ea00a4013801d0d121a0c4cd81131a6a178c2f0897f0206052459c8da30c2a237449489970b96172406b846906a622b4106849aa1170034005800907860f2c80f5081801a002c004908112c54226006800b001210fc00d897b12ea00742c885971f1a330c7f6810320322752843c31911a6201a840c87f1346003400580090cb210fc00d897b12ea007434486870d0602544cd82eb0bc6040c73a869ea0ff1fb404a5077926a264a827c831001a002c004904f020203dc4ea897f20ee27443008c1aa0ef413c05585caa09f413c4d1907f001a002c004837707ea413c4d18763132e41dc4dd840912ce0d0c7858970a0ef21d460e865921011d8e006800b00121d8a827c00d00160024418908706ee0fd4844897320ee274460d85fd1336178c32c865d209d41de006800b00120ddc78585cb130e0d0c4c583f7139a407483b5089801a002c004843f003616641fa869f0cb221d443189baa083003400580090e421cec820896ca0ff41fc43f89baa10f41341bb899720fe26ec7858881130e263c1a183f7131541fe83f89a3210e263c2008377106200a4013800d0016002407a810101ee27544bf86070be61acc0a45087a0fe22644d1508593aa25fc841c6070be541fe006800b001241fc2f550818bc6266a83fcbfb10ba10fc34d88a3203a172c83bc0cd019241b64c3897f20970dfc709443fa09a265c006800b001210fc44b898f105e25ec4ba802d003a00ac42986f1134e412c4b3834312e23c2c2e585c901aa125c247906d115a231c83ac217114941b60068009001620bc016802b087e214c37889a7209a265c44b898f0b9212544b9906d1376212c4df840106ea08ec11f824d130626ac3a08fd0a097412c836c87d087d405615b876e887f405421f89bb10e2196483a898f1062019c035906d0cf21a0c4d186571a92306c300897ea0db405421f89bb10e60fd41ba823b06ee21c432c800d00160024417897b12ea00744cd81010206178425b871b12da093c1268ffea057003400580090ce6258a21fc82f005a00ac8369075131e41fc20083752056405483a898f087e0034005800917f60e4c82682910e821ca44cb899312da125436a8777104e162c27b86f720ed41fe0068009001640544179075131e41ec389896d004e00ac200884b06ea26fc123898305320c4c21983bf196941f607a8bfb0052009c0a4902b072941ee11d907988020dd280ad075131e40544dd87ad20ee3b9c3d6800d001600243e786f912d941de25b800d00160024418840106ee219c07a86590bbe17e44ea50158f5a00340058009106225ec4ba801d0fae1f7c3ee896d012a064437d86f9096e405443a83f5036217e46ad824f06ee266c0808ffea0eb10fc006800b001241d44dd90130fbe1f7404a8419208f411c43a5013801a002c004887110e606d41fa906f082e0dfc04a896f0d16404a83ac00d00160024425884d137e259c3c68e1ea0e71f3c796507186ae324636985ce990b071435347638c7a258a21fc00b001a) (ReplayFast.packedGroup 6 0xa540d582fd0672044c15e80950036407c0dc812f0d4e162c2cc897309ae147280fc00900ce0f641ad83b7035605c42dd8029004e05443058c5710661b143a24fd39f060f640148027001222640ee8fd308be051c30384130225306e2d98c1aa03b210432e8b7d204d404e014802700120e340ea8151029a074c0894fd38052009c7e94f838c4e3e0a235c46b0a51189e809862700160024006888110e6105c20c903f0129404e3138eef910221c2709c4c90df1199608185e28c4f1994313800d0016002420c9047130e0d6c014802b06da113c1b74627801a002c00486650832189c4ea868d1a4d189e3328eef0832019c03586271102195c34488749a4f220443a4627801a002c0048e130322023c31385b512c5189e00587ad00d2306c31389ab0fc2349a313cd5b0c4e25fc30a8c591325189e2ee89a312f625d400e811501f634d43138fd906f2179432d84ed048e3ffc46780c71172012408f4eef8cca3a7620c888d0cfe21d2717c16b12c5384e20c800d0016002444390468ccb384c18487e90cc9384e034800b012a1f9c693c2bd0ccb26bc1ad8665082a30861ec83b48ec70fa41b746ad87a60ed2332c84f1315121e181833c887f0fe4777435b9f860034005800918420ddc4be86ad06b6273407a8831090e27542fc8bfb13761d8c0ca84b71c260dd421f801b134630dc3328115023238bc3db89ab09b63a744c94bfb9102327a3b1c6ad001a002c0048c2106ee03d4418848713aa17cc21f801b17f625fc840860b1346264c61b85991a4e1d8a61bc7bd186d2fee006800b0012045481c86ad001a002c0048bfb18420ddc07a8831090e27542f985f9087e006c71787b71356136c82686289c5f0034005800917f630841bb80f50d5a20c424389d50bf212dc2f9904d0df2416c31447638d5a0034005800918420ddc07a8831090e27542f9904f087e006c4bd897512fe041474690810c16239c4d189931192166448b880a890f384c005800d00120d6c4e6901d18420ddc07a83750d5a10fc00d810301f625fc8258e2f1376163c243866592fe002c0068009139a25ec4ba8029004e06e47b3814704860e244c1458f8f7a199443344878d5a002c006800906b6273480e8c2106ee03ec4bf904b1c5e26ec07a8763132e172424389730b1e268c32e86a09c5f220483788748b1f00a401381dd0c360522243c00d0016002461083770206384c1ba904f087e006c417897b12ea00b400e802b0922125424389a70dde1bc43c989af1c1626ac3918969048608fc5ad88ad1986368c18e858f0f66202a3b1c00d0016002421f801b1062306c3b186152025384e709817b209a38ba809d077134538be2e589969c27002c006800906b6273480e8c2106ee03d41ba86ad106238bc826899720260d544c38e1306fa0dfc4b4896f048e26ac07d89d50bf2048c26d80431325404e06a80d120d938be006800b001205dc27ac5cb0bd50d6e610901313461d8c4cb84f521120d6a5f4c43702f210ca27ac00d0016002421f801b09ea308480989a30ec6265c1ba823b105e00b4013802b17d2201440683130642260c14c8e2f134e1bc4391879312da1ebc4d74e2f9a0e2fa6006800b001210fc00d882f005a00ac3bb8783205d0d6e006800b001210fc00d84f5205a1ab461083772026268c80f8e2f06ea08ec4bd8975004e007401588b51986239c4678be906260c844c18295211e20143bb9059137621fc43a885b074e0d6c1a650598d5a268c847800d001600246108377203e1d8c4cb904f10ce2134332896720b20412847c00d0016002421f801b0f5a1ef44dd908d90fe21c25f4c4f52026268c610800d0016002421f801b1016203421987bd0eee0efc5f489baa05b0c64469880a89eb003400580092026268c3b18997085230841ba843f003620bc016802b09ea421c820877713261bc481644f58d5a0034005800918420ddc80989a3203e1d8c4cb8e2f01ea10fc00d883112f625d400e908d13aa17cc840860312de264c2ca858f16722d840e180d1024613d42e7508d8d5a30841bb90131346407c3b189971c5e25ec4ba801d2112422c66188cf0ace358a845c5470b9142268418435210b05dc2e5508382f6172a840c8312105407e07a8831001a002c004810301f24212809ce2f08520034005800918420ddc07a83750d5a10fc00d883112ea0074809859912e6410480f8f8d020603e44ea897f20fb182c2f9501f984200340058009038e10d41e283cd203d410611d8069004e00ac1758243049e0cfc4c189ab0e5e0a62809c00d0016002482689971c5e30841bb80f506ea413c21f801b105e25ec4ba802d0052009c00e802b0d4e1a7c0dc81990392071c4bf81472082245c190843113060e0c4b8835303d23c842b9865b100a04143bb901311c54106006800b001210fc00d882f12f625d4016801d0056202c40688d30ae61ddc59c90138de22d843c189a69c5f3084006800b001210fc00d831f211610ca610ce2f001a002c00485eb184226ec35683f510ea22044c783fd12f625d41ff800d0016002421f801b10fe268c1fb8967068625c443c87ad105e00b400e802b2026201c3bb86f1134e1e147bc8e74a02700340058009087e006c4bd8975003a0c7c2158ee91ce938be61089bb0d5a0fd443a887f134622044c788790f5a00340058009087e)) (q (ReplayFast.packedGroup 6 0x1c627e9c8791b8a1fac2d74f5387ea0d6c034800d0016002432c85df12c61bfc4d58879209e1fb43f0816b057a0ef2717c269131e13e44cd8fc313463ba466f897b12ea00741bc85e30bca3d3432d88eb1b4605745e4898b0b9211a45ce84cc93170334057493580b60f3421c8935064924de0dc81e3034e22fe0d18f528c4f0f340e3843484cb13e44cd8fc313462e9c4bf8269131e25ec4ba800d001600241fb83c104ca27443138615132610d40e381c106a60d541ba8377086602ac131891701b2236c47088cf117e01147a7426584ca189e134834f00d2019c1cd83f3131e0f041fb84f913362e9c4bf8029004e10d40dc8fd702910996134898f07ee13e44cd8ba712fe337c1ba86270c3e264c134898f07820d4c0f48355019a3ba47e189a309f2266c033839b174e25fc4bd8975001a002c00e8009201a0e3c4b48211048609947a78f208c4f09a44c783c106a613e44cd83f706ea07a411d8cdf1dd23f0c4d185c712f625d4013800d00160074004802b0c4210cc18982c9122e098c78689830cb60a642f0872f099225b227cc269131e13e44c583f70782406466b44f9801a002c00489371c5e09a44c78ba712fe3f0c49b810b1836265c313860d13463ba43058993032217741a78029004e3f4c1fa81a706ee0dd40a3839304c23c2c82c83cb09f13f4e49b808f04d2263c1ad806900160ef41db82bd077e407c20089bb0d1a3f4c43a501f9ea640661bb81b920b13f4e1348ba712fe3f0c49b810b1836265c4c7800d0016002431389a31dd2182c4c981910d1a21e443e81b70f5a1f8400d81b912da16647a984391ab640b48374f5384d2263c1ad800d0016002421a8cd7077e3f4a313c269174e25fc7e1893702160024006800b00ce009c0148149201e189a4dbc6011ea524de5d3897f001a002c00489371836274249bc269131e26dc4dd84011f86019c0f18ba712fe00a401389370c1a36540a4493784d2263c4db89bb08023f0c4d1806703c617745d3897f069e00a4013800d001600244e28f0b0b9603541bb837520b203d41e58149028e24dc30583930862264c13086a10cc613e24dbc00d0016002480c8ba712fe306c1348fc300ce078c4be806b20b60efc80f9077136e183443d8b4f10ea2eb463a8656a0ef09a44c783cd07962e9c4bf8c1b132e3f0c4d1834f0052009c006800b001200ac41a8937062610c41bb837501ea08ec0a481470c160e4c14c89630b7641da47bc8f7008941de07a891706b625ec4ba800d0016007400488330bf21c1425b84e712da158c5d0824d0df23c3400d819d189d306e3008c1a926f20d42ee8fc313462e9c4bf8269131e0d3c014802706ee0dd421b80f5038205240a3860b0726264c1308f0b09f325ec4ba801d020a238c4738b61117e24dc2c98ebd0922122c02288a909f209342b784cea0b709a47e1806703c6416c1fa901f10ae21d2837c97b12ea0074217831f1cea3c34352906d8ade1be282dc37720b33f0c4d18269131e10d40e084330bba2e9c4bf834f0052009c07a8149028e183430586010726264c4cb82611e160414471835306ea23ec16481e916fa086a827c7eb20fd407e134898f06b601a4006800b00120fd41fb8967076a407c43c504b861e1092823c2b708360ef2774c3cd1dd13bfe4ba801d06e607a477f503f897a1782817c1b90291335e1fb8cd6a03f0c2404a87e70579404e31f81709faf1774134898f06b60034005800901ea044c0d5837703620fdc7e9c3b712cd06960d281129f071cb44224eff9fae22a2313c6270be53be60e4811c987f0724069811c935f0f2c7f346278b76258a134c00d0016002481c8f830012002c0068269136e224c0158df512e2189c4dd89af202630fa4d7c9a3112637ec0058009001a00ac6fa897106b6019c03589af13aa3be42ff8609132e195c4c985bb10663f4c420838b12d240744d38eff0d7a2e3c4b6501d81a635427e9c7770dba32c44d349af9126002c004800d005637d44b88ba712fe0e3430b861f132e40744c9489d913a1cf442442699f060d6c014802b04d2261c1e9836e888f096c38d42699f06189c4dd8447001a002c00489691fa620d44d383d9203e26bc44b8268935f269c3c98ee684d300b401586f30de21afc35e89af04d21d3280fc9a717a63b9a7e9c39b07b208541ab83531aca05ec214897b003a1ddc16983cf1242232c3c189b31d9f225c42d4c79805a00ac39a86f2888f00340058009088e30fe4b78ba78012002c0068cb70bd5247e1e78459916a247a223c00d001600241c48ba70036189c4dd8fd313463e0c1ec883506b625ec03480670052009c00e802b203e051c0a681b903a630fc1898447065a11641db83b5057a02545e981710ac614dc63c829b1d9e25b43a287b718621be4305899b0cba131c813cb9f0bc53b3e39786c50fc6264c767876c98f30c4c0168027001a002c004827b04be1b143f1876d0eee20342c5859912e6136428f4c3f801a002c0048ba70036268c7c183d906b601a4033802700d600ac14a829f04760dd41fa83b7076a05c418282bd012a097c29b872f0fc61c2c4c985b1187e16225d3cf8307b2009c005802b06722e9c63c82950e52104412f4c79912e31e280fc3891fa6268c7c183d9106a0d6c034802d004e00340058009005603d41bb837907ea08ec1db83b50536) (ReplayFast.packedGroup 6 0x152434f4d19801a002c0048269131e02544d5843504ce10cc166811912e626ec5d3899b12d20c540358997135e306c0338975003a22f446f804701ae1734369848f04da08fc4564c1b812a09a44c7897b12ea007407d81bd1a6a0dec2f2856f047e3c825d3c06904d2263c006800b0012182c301896f0392268a4ddc095001a002c004806906ee03dc080897f0c1627524d7c09504d242244c74267801a0024005811912e609a44c78095135610cc18988bf136626bc11d81c31baa25a2035c06b00d2019c4c3826906b600a401586151af5070e013802b0e820a6208cc11904ce34640e1426793560464134898f012a10cc16486d6823309a44c78095001a002c00489ab08660b3421a8067130e0d6c014802b135e070c249854909fe099c4c1836d070625bc08c8376838700340058009135626bc134898f012a10d42198b7d038627424d7c09506e9070e4bd801d03862d8448a835b005200ac033898706da22fc035806904d2263c177832504c20e6430889af0382268a0e1c06904d2263c0e381c3134618444bf49af86b600a40158067130e0db445f806b04d225ec4ba801d19862d8446788f3122a0c9413082670732045460d81cd1e9e266a4d5c067130e0d6c014802b2005264e35385670b3924de0558b54917f01a4006800b001209a44c788bf1346019c4c3809506ee0d6c014802b06da0dbc1df84330642260c1c1896f01f627542fd8997086a045c2e548bf84d2263c04a8067130e00a4013802b117e0efc219843506260c840dc81c9130625fc1c18147052a03d411d837a812b0024005800d012901ae033898704d2263c006800b001224dc1fb806b12cd24de006800b0012019c4c3835b005200ac1b6838712de0dbc1df806904d2263c49b89d50c0a405a49bc00d00160024033898706b600a4015836d070e410a45fc067130e0d6c014802b06dd13e64b780fb06f501a6006800b001201a404ac269131e0fdc4b38067130e01ae1ad80290056346a034c37701ea019c4c38269131e0d6c0148027001a002c004802b06de0efc21a81b9029225bc0e48fc31345019e0338269131e02544dd8401126d019e035806904d2263c04a89bb08023f0c5d3897f00ce00a4013837701ea051c0dc88bf03c501ae27c899b1f86268c04a89bb0cba09a44c78401069e0034005800900d6264c1c9886706ea212c3d685e1135e26fc25b86f71ba226ac1488e2e932701ac27c899b1f86268c04a89bb0cba09a44c78401174e25fc006800b00120e3c41e896906ea091c4d5902b0e261b14773406b812a26ec134907b131d01a6134898f012a26ec2008c6b1326069c5d3897f004e00a40d88147011e09a44c78fc309f2266c04a89bb0802268c32e8069001a002c004806b06760a4443383750bc2212c3d686f7096e26fc4d58e2f8d8a1c52035c993034e2e9c4bf8027005206c40a48147012209a44c78fc309f2266c04a89bb0802268c32e8dd1135e20ec815806a932709a47e184f9012a2e9c4bf80670052009c00481e3022610948258149028e024c180830b1ba226bc41d806b9ba201ac4c949af89f23f0c4d74dd189f2266c7e189a3012a26ec32e8269131e10045d3897f069e009c006800b001200ac30f839305321cbc4b688d590ce0dd437b85e080d713e47e18ba712fe003403584ed09ca16ac46a8983071e26be826862091ab09a404a89bb09f2266c1a7800d001600241308393107a1c64414896d0036130412387b70e0109961908f88812b09a47e18009001a002c132896711aa26bc27c899b174e25fc01480271ba205240a386170c3e20ec1c7899312d2019c0358e2f07ea106c20e865706ea0254343824710e21fac4d54e2f801a002c004887310ea1964717904f204938be033806b0d12195a6e8c8d5001213e40898e3d03622daa4d7c06710f6374246ac009001a002c2f5826504d2263c7e189a309f2266c46a89371fa625ec4ba801d1dd2395c1bc85e30bca38bc7a685cb019a172477f8491135e0d4a72bc4f913360024006800b04ca259c7e189a311aa24dc5d3897f0052009c07a837302923d4c72b49379f862e9c4bf826900ce00a4013837701ea24dc0a44fd3974e25fc134898f0052009c1fe89171fb210dc07a902e91ab13e44cd8fc3134609a44c78ba712fe0d3c826899711aa09841c98fd3203e0ff41218374a03f09a44c784f913363f0c4d188c31dd2337c004800d001609944b3897b12ea007459c8f0d16c208fc845837506f23d4c34f4fd38052009c32d8d812052178a46ac4f91f864134310899b001a002c0048269131e09944b3898311aa0ff41ba823b049e41044d58fd30cb2371246ac98304d2263c27c899b1f86268c006800b001241344cb8ee90c42337c132896706b601a4013802b11aa0ddc1ba81010476406480f81e9049a0d4c4d583bf0e5e0a647e986591b8a25dc19f841b07693f4e39785e1096e3f4c38c841d209d407e4bd8975003a3c3432d85e11ffe2dce2618b7304a140661e58353201b0b2421948d589f23f0c826862109da09a44c7899b001a002c004899719be09944b3897b12ea00741fa8e2f02020dcc7a985e1096e3f4c4b68fff099222dc46a88730f5a356a46ac85d001a002c004887d00361bec3d788d49fa700b4013800d001601ac004872f0a3e258c7e986890d0e413c04a8fd784ae))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc50681cf1412353452089bd014a028c050809712f22f144408a391f6228a405e83bf08c20fd420a837506ee284411d824301ea040c1e383c9029239d40628357042a098c516880b0d7a2fd205ec0a30142020c1a98355042a031451681490d7a044c05e8b828857073c5048d4d14822f1451c8321085610cc50083f51bc22842215c1cf077e28246968a11085635345208bc51472216c35483210eee11544384d2d8bba370c41a81cf0852028c05083f706ee03d40a480c51af234b2215c5dd1b8620d421483930686068435e883310a635041b386ec839f353452081cf145221fc7d841cf9a9a29040438085010617746e18383141a0e2450a81cf078228441e683cb077e337c84e81a1178a28e435e842b0eee1bb413a8d4310d61c4a215c9bd12f2421c7c68805101a1eb421590a198d61c4a84ecbc5147226f44bc885b0d521ddc43890870f5a3e3440241cf814a028c050835306aa08140628299039e05226e1c0a30142020c7ab4d4d9a2e370c51881a1213a03d405080a301f628140a480c50e3a28e46a68a19213634b284fc40b0f7e219a68bcdc31462345c3628dd29a2f345c0d04ed7890a1baa68bced71a2e42726dcc0a30142173406280d31b71345e375848501ea028c0508cdd143a173406281491a2d42760428083010e381c6e0863f1451426e512863d187a28a26a6cd4d03413d5e0a781510162044a6a6cdc31462029c050872117ae35342924dc3937a029c050809712f2426c0d08cb91432370c50e85e30bc212dc26384c919ca148c242873b0e6617345048a391e921edc433819b1ead370e37a85dd1b861ccc2558a3919ca30ca84dc65d19a228a284cc63f1b81425e2918ff90a494256275847d08f21db26fec0a5014637f2849c339104542461ef8b809e3b0de408080fb06ea066c37d84c111a63ffc467820911723c72847caad210335a4553507f831a326483dc01701dd41de15c8772a0df0d0c1b483dd87b60f74039505b868a1b0c1b683690dda1bbc0c5855f05ce01ca82cc8b712c1413e15b83b5061e1dba826c385070e0132821c6c30de141062b0818f00e540e61a19004a06b05fc0b8502f8ca2326c60f902d87c2216a815c2570e2540a620c8874a04b220480fc7ed082e21ca80bcd9b17b206cc0875007912e0ce441546db804a008c36d4c6d86ea1eb46365003940a0044009800f12dd3ff62cb899a9fb71ebc5474fd59f860dd41bb824701f6295a7e9ca61151a29fc4f48a7c9f872dec5784fbd853220f414a4fb3863e2d8a5dfc4690bc100260048bbe9ebb00247fe4f5380123ef27a7c0091fa9302e0048c0a9dff00248034b3580122cd274bc0091d2d31a60048c68991b00246464e9580123a52643c009190d3b860048ee0994300246504279801209e2700c0091c01022e004808a9c8b00247224e678012399a044c009011100ee004803a811b0024046403d801200f272fc0091cbd00fe004803e9c1f00247074e77801239da207c009081d36360048d8c9937002464d4cf7801233da654c009195132760048c9c983f002460f4cab801232aa647c009191d277600489dc97df00245f74c89801232225bcc00916f12ede0048bb696df00245b74073801201ca5b6c00916d92d1e0048b469dcf0ff41fb8e5781022332717c18f030a0ee26ead0350b95374630a81489af7154429d4d1985be0cfa5d3c2c105d12d560c686570bb2175c28e4b5385ae0aea4d9c00916a513d64d98881138226ac5aa83e906860dac06284f496ab26cc44089c107d20dfc222884d12ce00241a18c11011225745aa818502e20ed45bc82d706dd2d560c6904901dd26ce0048ba707d2022c5aa89b306fa0cf4170885a936700245aa8ba707d2022c4ae885b13660b842b0833d00e61eac0c6822d06e12d5600483e912ba35ec59a89bf1a32216c5aa89c1082a213c4b34d1987d21174230837f1a3235ee32489629a330024044903903c131e60c481e0983706140b84ba780122574644896296ef159c7ed4b559366269a5a9c7ad0f6e383c4b649b3801225743cd89b293770dac1b78385046526ce5bc8962935f197469a497f801225fa4d5c84d12cd269e42589be9347199c20288669337197434f4997892e123c5a947158d8a1f3c38a4987979e131c295846e92f725f44bd8983130d263e2f2856f0bc525ee36b89e512f5261e7618b3904d60b345b04983848a3c4437d497f91323eca4bec21312f708245aa497581f60472151c73d054522fe30c8e9a89f71b143f2901489f31f84439435b90fa21ca151c619107d09a634285f284cf139c2fc41c396ee147208cc3f510e902561fa887880d72d6c02284bb09f501a618c8f8c80cf21f443a402d91262102015c5870ed900a63f3868710f1009e43c881310e9003617b800c803b07a41a9400d85de10ca005c6bf1eb900261ad897d005200ac0338987117e26cc00e89a706de00244c182a318f1002600680090016009c4b6809516f5009e00e89a7117e26cc016802b0e3a322a00ec00d0016002445f89b3012a019c4c38269131e009c01589ab086610d4189811912e62e9c4cd801d0e82070c14f823b070613e200ec269131e0254006800b001201a44d58435023225cc5d3899b137610cc13382cd12f625d400e896900d60c544cb89af183625fc30d89a3038234646d188c70cb6) (q (ReplayFast.packedGroup 6 0xafc50a8cd11452028c0508d4d0c4a0dfc06e9109028d372e20483749a6303141b542bf8eb633846e581a1145a019450c86dd014e028415f86eb0dde147c3bb8e051a7608b425b8a39146a28242f0884b06421964520880710a634c215fcdcb034228b40328a190dba02140418063010e121425085cd1a1603146e088332196089c376836f1a760f7c50882bf07ee31ac1014dcb834228b40328a190dba334e39d87330e42282451c8a310642091c1358dcb040a334c3784dcb8eee34ec6e588069b17068451686dd0dde3eec1b64cf7802a089c67b4d85898213da68bc349106533b60e08cec944b34ec6e946e78b6620ca032ccdd143a2d2c3ad8b5119a228a436e81a1145a01943758e05147216643738a3109da33746688e0514721ddc2ee86dd0c42345c52088050f5a1c4425b85e10cb2214c43846e780ca068451686dd0dd6381469d8a391c1628d2032c0650d532d4451e447f86c620ca032ccd11ab2288427681a1145a20d451287230e3a28e435486e71b0a28d40328a411a9a426c3104065834228b436e808500c6021c03287e10ede1db44f681f305760d0c23f8c569b0b08145048cd11452166427686dd010a020c03180871b0a2834118801903e213944258a410e361eb47598a15110240426c2ca21034228b436e80a3014202140418087044e3704865883306860d1c1b1835d1422044c0a38d851b151aa651281a1145a1c8c504871d14721b7437887771a7628d46688a290b3220146798ecd0f5a285452088810d5221c2512cd591442068451686dd1462443451c8a251c1628d43788d3b83421e4c5164a2599a228a46ac8a21146213048868a390b320684516883509da1d3411684fd0dce081404380850106283441a835719a228a451286430d4e34ec08d8a04a21b35645108a310982068451687351a262822876c24704d93ae600a80ec9c0b06843ce8a2c99cb005c0b7442b810e02140418a0d1e16171c41a81a1145a1b742ee8cb70b9228142428ce5147244345208e05085628548888793146a3ae488786ef044243b275cc1a1145a334451486dd14120c84678880714321eb43d78a310e423ae2888ccd1145234ec504832119e2201c8888a18a21b12142ee85c7034228b46688a290dba26f4031897913363ff432e859910962efc51a849b0f26249c3788d3b16b6079c118442b810e02140418a0d196e28146728a390b9212147028a15221a284421581a1145a334451486dd010a28241908cf1100e28643d691110f2628d43d78a3110661c848818712a2231eb40d08a2d0dba1bac378872113da28c43b78dca99cb33442e484850bba171c41a81a1145a1b743ce86eb0e3a1ccc518862119c910ae2e48485010e02140418a0d196e28142ee85c7106a06845168d3b0f261e7451a842b147134ee0d08a2d19a21b7437586f10e760a2c31090bc885733442e484850bba171c41a81a1145a1b7405380a1221e1bbc1108d3b146220cc1a5895d0856188426a851e9a7733442e484850bba171c41a80a7014233945cc8d3b0c41443e0d08a2d0e761c8c50c8e0b1461443624281a1145a1b7466782050de21e4c885c84f146938162e4848511020f2450881a1145a1b744278e0514690f2644083d90791442607a8e06a1930a74864825ea20f068451680a5014208840fd8298a20b08b41be8368a20707ec12d510184b643fe0fd8832a1fb07c412d4bf584762fd287dc1f30465116622c83d0984b309428e50f9898a1be287bcf8d101937f620a8dfca1eb03141b850f385721dba878c0f517c716ec5f150ef91962332876d0cb1b8143ae1c1861501d2312a874c43508720bc419250e78032096a872c881083d438e67786d6a1c307a436b5059a0b21f3286fc779100d43762c887bd1009436e2a5891e925b24b448d50d98392313286bc2cd05a610e286ac5490d4d434e1658324a1a310bc1354f478cc23d1a867c1f1046543363c28cc2a197170c2e0895ca1930294050829f03e20a72863c29f053a07c411b50c588f2139a0d0c6d10341430e3df880aa1830d0c41950bf8fee1dba85ec0a3014201840a8814f016203c27d9c3191f6542ee06b81cd03323d22672c0a3014233942e585e5018a03d40a450b98dd61bc4145874ca16f1c7c42050b5884a07e41de50b38b8220ca335c8b712a619aa79dc5731e7542c6113836ea15f017c4a950ad81de0dba855c5670ae620126c1cd83086542a61908438a14f11d441950a58e361c4413f874e88ff11fc29d85c312b9428e0698a04a13b06fc3504fb188fa139a7d5c2cd0865261e4638cc3115a24f44c346dd8dba068273ac23b053137861fa8d249af317843fcc4c70992409c37d46dd8eb61af436080870bba13ac35f86dd0ff228e45188a35014e02847058a190a3e334e24284ab19a51fe605380a5010a021c3ce8825105621f43fc46dd8d7a28c435f8a35014e029436e8d7914721ccc50c875b09821be468e87ad148221f44134d798d7a28c436186c112ba02a435f8a350da226f44bc87af0df21d6c512863f1c16131c3218a29143228742e4873b1f5a126c50489271e2e2d6a6a1c16d0775350612f82949a5b05dc7d5859c997f251c2ce4bc58d2a17ca5c1c4770965280612f829888ab11dc25843c9814a028c65f43c7884a0ed20e7ce5504b502f60438085010617746e1842b142a) (ReplayFast.packedGroup 6 0x24de49b8ec3153d2e2e03089371d86216c1f78f5d07be36342a98e8115362ab45c58c9b1e3e1b2c43a887312ce161c3f4800f171239ea78fc7730eda0c2415d4c9b80c22e2c49b885b07be3b0c7408aad1eba154c1f78d8d0d9a1dcc3b683090fce278c43a8e470d1a17125c5c061126e216c1ef8ec31d022ab41f78c9b1542363454d8f5d0aa60fa454b83bf07ea3d3c3d6830f0fce1f8455289e3036206b45c586cd068a1dcc05e85cb018a0db46928a4707062e3c5314ec9863e3c7a5c5cf1b0ee620b441786cb1716259a4f1c0610022003c0098966926f0184761839b1d1e288c4ce89e31d920efc1f483ef1eba063c42c8ab51b1a326c2a0855315b62bec7b483f51ece2c0c7a787ad0fc22bfc2e485cb086a10cc37c8d5b06ee071c18f8469126d3d3e3b68f4f0ee13da674788731d1e13e457f87ad0fa21fa43f38b031b8217242e586fb0df211a47b488749f9b2f3c7ddc3f71b493da60c8899d14461964346869f15d616447a48b9c9ecf01843e88e670ee221cc7a7c6cd1e370c1c15d4ec980c23b0c59a865115f6195456d885b0f1a2c0c0c6817517a62bf43bb8ec89dc30fdc6604ec993c6267451186d70b920814247849706e2172c7648a6d06fa0e0c55a8a5107ee421c6a481c901920dd41bb90ab19de43840ce8f209d93278c5118e8f12fa02ac064837706f229441fa83f7048e0dfc27c8aba9d87018432386491eba2cd2743c06111263a5273dc82f105a06cc7b44e778dd61bcc29286c3009608c20acc57d08f214ea057cb611152032c0ac80ae979b1cbc5e64e698fda21e2614c1ab1851399638e87129c531c843894e0582ca0eea6ffc4d70be137f65e78da49ba716444024dd1848e093410c45958b2a124c27b4dc39986421c4674db9809618926c7c7dd10e1362e3a0882a86570cac4134d598832105c5064d4d866e11926a2c10d01110a3e030828f009934ee07d8a449a1b08f453e4d0b83823e3267bc2550535338630285f099bb11c464a4cd38aa614f2668caa3042a298a63ec1b1083d317e31d818502dd30a605c816e97af36f45674bc380c2003c7a74b7795223f6c5464b658aea153c2d74b538d162d463f3887094831fa44394a3d861e1fca51cc4eb146b14842918557096528c6180829c945b012c14f4a29861a0196030806494431e0480447f180c2060403947ef8fde024c3f84a1d9d323a1a4bec02312f9265e0118996943300dc7ff4a158f16317a508c0351d85282604d8f66940b20bc7144a018b6e39ea4dec9a91d911e7e3cf8fcc92f3161c732495d905a39da481c09f16ed1d6e01b8fdc8dbb1b2473446a98d9a41da215c7e11b110f261828f1a834315f486240bd83e62d4a053c0b91fc102963628fde81470184008800f002625b204bc0610022003c00989cc810f31f4042c061001e004c0088e0e81070184614406580223b82030c09700ca28640d08a2d0dba334c030406384621bc2030ccdd143a2d2c0318b51147a01840328a1919ba2874041860b1442068451686dd0dd61ddc215408380c628140438085010628340d08a2d0dba034c6ab82050dde028624285ce80c32d4451e8087010a020c0318a0d00ca28640d08a2d014e0284292852317ae121450e806109b6288405e81111b7101865a881a1145a019450c8bd7014e028429284850d52025c04380850106018c50684a10a4610a405280a300c23fe41e483950eb6052406280f106ae00541028a008eb71b7408485ed12ba441c41946a9812e021c042808300c6283450e84290726173c85e90a2812f025c35442bf9126302204bcce1142a025c50481a1145a019450c873b010e02140418063141a1b7405280a1057e081414f86ef071212146658a04857f021c042808300c628340328a19014a028c15f835706a6281406283bf0712396c6c3845a885b121437943c9834228b40328a190e760294050808521910afe04380850106018c6ab8a0c812f025c50a83c914720afc508842d1a76442a216c1a1145a1b746c786ea8793029c0528e0512050afe50a83c91482025c15f8dd3034234345164097810e021413080651432068451687330e42025c52087f70eb6068451680651432018c36e884b1a9a28d428a8d3b1bfd025e21681a1145a019450c8087010a020c0318a0d0e4228c46688a2904c220d450a89bd014a028c050809712f20e5c123837906ea03d41fa819b11020f242308a11077e0844203835306aa081c06280ab029237443058a1d144203547868fff144b196c2f0442d942a10b40d08a2d00ca28643908a31014a028c123837507ea2204231442d834228b40328a190e6628e439082bf9a1628c2031c2bf142a2f0c0d08a2d00ca286451e8a250e6628e45b28cdd144235143d682bf142a28940d08a2d00ca28643998a391ab21c8451887af146a1b7469d876f0e762824123806306fe10b2031c1a1145a019450c86dd010a018c6fe82bb03fe089c67b86f10a2a370a6a2ca25034228b40328a190e4228c439d8d449ab30684516806514321c84399873b141228c451c8d0ba0a22902512c2bf142a019450c81a1145a33446ac8a21202229046a68a250956128450e8fbb0c4a342c4ae837f044e362a512c1a1145a1b7451286eaa023356415f8a1500ca286466880a7014a028c0508d8f0a4a0fa466e88810c4a0dfc2324fbb9442))) (q (q (ReplayFast.packedGroup 6 0x2c7290cc47109c9485e1c1836aa42b144c2ab85aaa427212c8f1cad123c62c7a908c72d088d483e007801aa41b3ba44ac520b8b82170c0465207a40e4826426884b154d481e7d28aaca3e302cc8f852058b82170c04552038a26155c25a52018db2471a8ffc321157147f620d841d002147ee58e8b2b09e22cba8fcc84b164d47de5718ae515c229a43d88b8ea3eb0c3c183876ea3e729ec5bd8b24a3e306040b751ef951a2a145478e0b150143fe87f871aa3db29cc5528abb1f0a2a328f5c14d029e061c07851e996162a9455d8a8d1e32295a8f3caa9157e2a445878f1914b5479628a85030be1478e65c8af2a3c3024c0488424a3bf2c5c5778b15159a130468e51dd842a29d2802c37f200947668ec8a94a3b71b6458e51d994f6475e6a78b1ca25f0e1489751d5870a0da28e0d1c115dd474e585865d15e147465978af50cba2c3a8e4d1c915f1473e59291cd90962c7a8e5cb2109822b4a8e4cad719722c928e3c84b162d471653b8b191aca2a428e1c33305d1470632e8b08a37f0da41b7838301dd46f67268ae8a3773efc53451b995de2bd42788af2a36f2a4454784f1151546d62888557095d26ce4d987b70f6202944b651b3973a0dd2733c0730a62399a702c3dd1c0946c61858424a35f06ac05c8112a35b16d458351ab82a235fc02851a98e6630d28d3d1690d0a36628d2c22d06fa0dc24eec65113b9468e41686bd0bea17cc2c18fb0a34309148cfc7c50df545a60089168a33b0ce4394829c9e3b0fbc3d2885a9a370d0c68d4bcb848e1bec2b88f1d06f20dd446984cb03362f2a8cdd14d06dd466624e851f0a9e120a40fc073228e207a67bc21f19ed465e2ae9146a32b20cc1a28347007d464e35e87110e361c8c12d51918b7e04342fc518f8d8a1f84615518d8d7a1c8c1108bb4a317460c074855d1b1a3d748c4c22906e1461e2f885f309c6042c5e15185916e254c33648f7838e072447b518381d226da685cd0b086d460638d87190d7a1d3a8bfc6bd0e461c4a8a8c4db22a145f6185825aa2f732b428f51778d1a45da8bcc87d225945de3458064a2371af488d517582d6028a8b9c3cd08710d6e3ef835a9bff17f46ff50e9923643a2076c5db1c4203b2883c72f220d45c633e908ca20f1fac883516f89c200fa8b6cbc9118d45ae270871aa2d3003c00989c08637403418d8270a2cf03244be51658fca1f8c5e151638fb21f6c5e1516191fa231a8afc5391e3d457627084e3001e00fa8adc013001e00444ea4049917201228acc18d01dd455e14e829b05ba0cfa8aac6c90d8e00ea8a9c043023d09b6021826ca2a31cbc38c514f80a218840a646b9829a051c0bf81e30d7221c20fdc1fb03ea0a628a6c347068a2702809c56111264534230845d03120e3403982db07720ed46f781a30696404a8a6c56105c201cc0c28e2f076e0bf41a4833d0f1a0af28a5c38b08ba117c199818900e50aee3b8876d04020aea7dad08b1f69452620c8872903f03941b54819903e2064174514787ce0f94039514587c220c442d82db183603041dd51438b82170c4b6514198c2318c30f8748a27f17fc6d645e787c2179a89ec87f183944b6654912d2277216c3298f5ca2730b9489bc5610f5544d6395802ca2670884377513191263a5a897c21f06d144b63d18f5c9d4f1c4c7538716a2571ddc6745129809a147215ac2b50021449e4188223224b0fbc1b751238e361c4c39084e4a2431fb44394e6ba2420fbc1f88e6aa24320c42e9836ea23f16cc2da8aeaa23b0eec0d6817087af0f5c1ea8072a2371c84043511987c60f84039511787c6302a735c82d00e6302c735511587c23632889c0fd1fd940be44a902e9f570b4c7d5500d859e4032888c17100e606b41f082ad0769443e547884b152944361d88f1aa083410436586cd12d141063b6877306121f4c7a5406180c24102826c061209941be030906ea05f0184817505b80c2416a5fdc06117f525fe030897e801301840044f5d80c23d727a9c0611ea5302e0308c0a9dff018477f4b3580c22cd274bc0611d2d0fb603083ec98d301846344c8d80c2323274ac0611d29321e0308c8699430184650427980c209e2700c0611c01399e0308e6680230184008400f80c2003a009c061002532a60308ca8993b018464e4c1f80c2307a655c0611955323e0308c8e93bb01844ee4c9f80c2327a5f7c06117dd32260308c88976701845d94bb780c22eda026c0610099013e030804e975b01845d6407380c201ca5b6c06116d92d1e0308b4698370eec1da81ad1835442e1a983570db205ec2a588c6a213085c36b82d306a5441e26c8718a1970184032800f0026004401f87188c8b1e343b8464180c21914320807286db20c42db85b906da087c01d4157918e055c6d150c980c23d7442d90c585ca0dba699c0610d0e1a246994d8d80c2363285ecb2f08022afa2d6c6bb0ab216b2851c0610cf23074438841d175a17c42fb909b8b7e043a1eec06107b941de17382e506e14046072837f1c613ffe030872b0a3e146c30f804c9fc301845a3876e9fbf17c42fc860b021d2de60308b789fbb01841f08b789e9701840098f4a9fb716047b4c5bb0c762f8c7b3c185185139ee058810e88af06d422b4c9b905e1c5c71d8b8b861a096a49bc0611d862e2c3bb879310b22d1c0c6893706860dbc10286d715f9) (ReplayFast.packedGroup 6 0x400452f533790962a3a830c97120c225aa13bc27706214cd6045808d011248ca999c2b907790f4e1a183d320094cc61b7814106d142b61a183d31fca42b2997c76d257e1fda996caa31a9e298a724c0931c914cae5568b2514f627a45615329957a2c7c993c9e914e94c9658a8a731576379454653238c5a21e447a87e90ed20d04174532187ee2aea98fc36f06d20e1c077531da63a190c945531da48a190c64c873b0e42121492e864324d61724570931b94d24b245bd53198b922ac298bca63171e2a9298ad2b9109a298c54b84011d51423e11e908ea6272134550531195320fec557530f8b06139a986cb2f26172cac592906914f54c2605c803a97f316ec5fc5307954a0fec55d52f5954e2a6455292f515514c164268a9a9bcf05fc6f3530385564c0619482e8805714dc01552ff9542197454e4f019e022afa97ec9e325f721348b452f995524bde4278b26a5eb382c54e52f389762e72978caf11a6a295a977ce7315e54bb655092eb909e2c3296bcaa125ae2ada974c80b059a2012973cadd1512332c52950a9957642a453952e597b62612971c27b08b54b861c98146a5bf2a7455983f71f854b765708ad919722b1296dcae1198e29a296cce99144d4b5e1fb83a4a5ab49ac1d285c925914b4e36c86d50f0a45868b08218a5a30fdc55f51ffa3fe29c2967c0850dba383a966cd3514bd34ee69d8a84a59702c401d52c987ee2ac2963c3f7258b2acc961cd3514914b064278a58a57f1db41848772a57b213455152bba56e1edc95cc84d15514ade4268aa49cfb1fa473e52b5811e1fda959c7e905561dba958c16901114abe1148368a55b0dac145836e91eb160447a52ab88022a5a954c46108ba0dfc63c52a78bea02c472f42b58d9a0ad43b752a58d9a0abc3b94ca395322a7465c8aa4834b054465181a502994a7e007816ea5030fdc55c524b9bf610923e0c7c10f6e1ec458f47c196421f045934c4998920232922c55d0c8612ca900c343250118f631e855d090a49142e0847308e2492c92892010dd212842528b790c7e0f8464692a300264a942d89261253e21ac2c452a5a48a18f42e0924b24a248043748b7907c24a8c6448d1f08494a8e183830105d1480631e92452496190c900524b88ee11cc2e0877323ea2cdc1d8863b036a492a900d201090a4a862e48adf15ca13c4571529f88361a1c00952018c86491423b84730c7a2de4900929985621dca900c63d16f2480c922847108e61704242925119120f8494c8425060e0c0417482052402476a94ec5c915d14a6e2c48012a533106c20e80130d0e1f742c452458c86491294bcaf30cba2c3294ac42524a306d4928529390660d2c1a48e5ea5232c7c947cb7b14e94a061a48234a4b720bc366925a98eb1a0c63a523f868648fa922c63d192a326436f87210e664914940528da3ea0ac43b787730a6e1fda940cc95090a4a0441885c30c662de41f083bb055a4a12940d26123ea4a2494085370ee60ec431d5281a3ea1fdc3b783ad18ad49b60d88bc2a4c317248de525596f20f846465245992a3264399873b0e421ba431e9261083610541a08b791fba0ac417443a7875a0e9c174463da48a1b7c92a91f50c7a00649298979036a004a31ed28124aa491436f91f50c7a16d43188c990eda1c84399924f0fed18f6946863d24d94a36940928b890a172493352898c5a1db42c387f6a4db4a0492a92450dbe47d432186df090a326439d842724fa49b2940d255248a1b7c94392809fab3f5453152878c5a21bc3b6528386d20dc41a380eea503495492986432501494e2e09252a503495492286df0dd2157464c87210e761ccc9409282a50b17244e85283a4ba0fd424285c9153629a45728ab11f0a2a0a940c3f5250220c431892730eda1dcc039886b05b22f4a940c8331c8e0d1c93fc96d16f625a293ec8331c8e0d1c0445253802e14e4929527b9126323a92ad255240d49be0da86810106004c187871aa4ab49149378019002e495431586df10da20cc004834ca4f31a040085277868a0d1c72f5255a4de005c2e09254a4eb212c5745273831a063c1b7524f8122493a8f7d1ef152149c61878870a4df190c9228c990e421cec3999260a4db08f4935c5c9153549a622184450d75499e54d9265909a2ba2930c48524c1498e4278b28a4c3172492fcae315ca2b848348a68a4bb2204647524b8b0e004a922d24b248a18b491e81b50c86157464a8b83003225e4009443b855e0044366843aa48b190c922525b8186022292cd14706d5492e321924aa4af05241c8525588e6494e920863aa4a302440d688f50c75492e2ae8cad192a2e0c00b85c12482492c31d524f8126109a926c89303a9492e90385c10032005c436885b24933d746df52478b922b7a922ccad192a005c92092438b8218ea920c185035a05ba91fc3dd06dd48f61878e7d1e9d48ee4d389c0a4732cac56b8b2f164a382c57c4d7d868e35f27b5cad714f62c9457c8f6b14bd48de5688a75163e2bcc7b58a58a46b17e42f8860d014d423e552908f14c548ce3fa80849e6b3cd454a45518aa211cc2575231955648be4268b309f873f0c535522da28e0dba915c84d15393dae2608f6aa4532a7469a8a46a44f2acc5578abb1c162afa912c23d1559488e4258abca443024c20f521f91ea11cc046521d99a229f290dcaa3109a)) (q (ReplayFast.packedGroup 6 0x157424286df195a2e0c25a92990e4e4a8236fcb790c86140c24286df0e42154494c92608a2f08fc7864503805618f428b8b6b0a2e00ac321855d0a0612cc2e091c9195a18ec32480171706480c40c5247a38e2c72901c6430aba140c25a84b30b82145c8e48743195a2de45c18485253220cc1a193648a2f190c2818cad0aba12cc2e0802b0c76054c5bc82c30c7e192400b84b50a2e14545c1848524064a6c614816f03464c743a392a1166e2d6415082d910b622043d6826126ea4b9c1a7924726ea1eb4935931926462f9436a86fb0db21e0c0f48f8f25a60f1496a52e7a48e03c40a4926b26324b9c7c78ed926462f9437c86fb0b922a0c52683c11a92349466a800d1fcd4c8e2e48ae0a63b12d4242887d0e82002498e529b87c24a6468f92a0a407190c2818cad0aba12cc2e0802b0c76192400b8b83090a480c0b7809125364cbc950529b8c86140c656855d0966480c5bc8b83240e2d6416c9368a407190c2818cad0aba12cc2e0802b0c762de49018b831f8e18f41f0929902d64a6c3a387ef0b12004c1938276a537190c2818cad0aba12cc2e0802b0c7605ac5bc83e1096a480c7e3863d0e824a6c42d531da48e17249ac86d8a537204c94d9350903305bc04893228a07140c98e84a108e211cc2e080170c8600ac31e84850c9218fc31d815302de024404788191ed249749aa88790f5a1fcc9ba8b59054249ac98c83f7074a4dcc2e4843115ba4c0435353558942121439a887d10ee1eb485f85c926aa2b8240cc503263a005c32484730b8200ac31d816f01221b7c99186430a064c74374801908e62de400b86490b8200ac31d816f011e206450a8b5905b2216a40cc6e90dbe0b042ae8dbf249220640045323a65e481a204c4091fe54b8602892e0a17f29ac5c78af08a07140c9b886e90dbe18f45bc925d07c24ddc39d90bf26464a6285fc63d16f24dec01592370c6a42fa9bdc8310c660bd285fc50326ee12849b8802b0c7a18ec0b690bf069221e4046937981161fca9bbcb7907c2140c31f93710dd21b7c321802b0aba18f42428551095e170431d8833076621e417487ad06264dcc9bac5c915c94dce2e4880b26032b742cc8ac48a074dc437486df0c8600ac2ae85030e721cdc7c980510aa21704238863b030a05ac03992990c7e4dbc1f081e3191a20dc41c92351eae4d3c99c451387ba0d0c98f4503a6e21ba436f86430056157431e8b790c9218fc1f08c8d11464c049bb85030a2612841d587ef26ea12842428d9926e54dde2a884af0b624a642e084710fde18ec2c4816b00254dd62c486310c6a48da9b9d28502d64d8c044528580224a129b8c6e90c8600ac2ae87330aa212bc2e084710c7606140b5807307c2323440e8813253620629b6c24714d14d5662c85c915894d4e91f834305ae4d4a1d5d299056218d429b936305ea0eac1dc529b85524a6a9a4c03f007617da91bc63b26c60bd41a5921ea3931cc439e84b48c570b643b9402b805618bc316862b0aba18f49a491c90d061a04342864326aa145428187370e5617d45c1923717854d5632191c90d0a1a04341802b269218bc316855d0c7a12d425786df0e3e004c91bd32f246e2de2944c3d707714726015862b0aba47245bc887b10b60f8498e8017003211dc92451f794d22b8c56f8fbf150547269a4802b0c5e157431e848516f218fc32193551c9211dc8e484b50e861cac944936d26de473c8fb8ac314f627a4556536f9126321a9b6cc1126cb47648fbc5c923ed47269a4802b0e3e196439b863f16f24d5423b8e49251247249a7c84b269d4d56317863d263a4d8c17a834b1c894d26015855d0e621cf432184b486572a645338acf13d22aba015c02b06561a0c31e862f16f24d249b24f6b86120c1438d432b8c860cac015848525420cac5bc864300564d9423b84710c7a121437484a11ed61a1c344801326da1fb4890871b10ae0c149aa536d8b922b945718ac515b24dae7058ae09ed74d942508643065600ac23880190c7a1214903863f16f218bc1f08b9b191a4d7c45191930e9a1724067432b80560cac31e862f16f24d947b59349a6c248de5cd9206a42b070459c4b9b87c22e6a7b5c32b0c7e19245bc864300564d94317855d0c7a3daa195c63f16f24d94343868910fa485400987df06553dae2428f6b096a1d0490383e1182a4d248ec4f6b802e121425087350e3a3224310900f240e01441f08c1501e20e4c0a88f6b109648da015d36508ee18b45ac802b257e004c344864326ce4a2a9b4ce4310b54d9e1588b78a6cb18bc315863d090a4c749228b790c8642fc9b1834b25094d8e1a482ad07794d86340868500254d7e2c387f4a44f489c55e535d94ea2a3c571935ba03a2962980c3d7260201ca198c33108c14a069408aa29d9b1de47665359950608545345357951e2b8c55e8b0d187e29629a8d35110314d5617f82e8a6a70f741da5351a4020ed21eac3d526030aa4980425d802609741884277855209dc17451dfa3be2c729a7cb1f16562b4457987c118b14d365c78a70a17f1b7c4194deb910637c231cc82f0c7237aa71cc3491c710eae1a583ab011642fa999c34926654d2e4b68b8f12d14d264258b17151e353c53a534788022af29a2c16b07794d0e1a58832a6832c5c547933f999a29d299ec5830b0e1c6a99dc34926694ce65928ad715f2) (ReplayFast.packedGroup 6 0x13b43fd854b134a28ac56f863f16124df62e4869f0a8e4df46965381847a2a8a2a5c6470c7e152c5348a6f109a3a14531917514c24e046448a649e97003c7a55381940e271c4c087510ff63e8488488cb12ae1e1c9bfc6d521ab1b5c78589968a9718fc323875109da1fec426937f1436265454d917515064d6486a8d6506a6230c36c83cd0a9625628bacf5d068624dc5bc8813056245d4322537f9fd61fec5f28e8525b234b434f937d8f8e49862b286f89a5b2de42e586a10d3e0b0c69651758c6a0eea166c25d13e21d2c93082cd256e1e345bc82b107c22d646a1896d0d9a0d24945904f22ea0eea166c2cd26fa2134531537d8f1a2de415883e116b2350c4b486cd06924a2c82783bb02d63d2a166c2cd1ace43566448ab09acf10045bd481d8392435435385470da90b3631f82cd013e026c1fdc6a7144d0b3612292f30c7e13b43fd8d6704261b6424782cd26fa197433086631b462f24265885f0df10b364f292f317ca1d4440e8fab059a0fec5444d678c7e359a9becc89156d359e2768d671fd721347f543fb87ea0fec55083430bce2de29bbc59d0d4d27f636589fc9acf09149798be50cba1984331920d1ace368a122c2450f921bea9bac09d01324dce123826ea6e30ac403952f3806e00d437f526184ba27c458a8a711e2e2a8c6448fcb93d22ae278bc78d16f20ac41f08b591a8625ac36683491c724a2c80a83bb035a00426b3cbc9048127c612e8fcb10963c5c32189f08a0712146b3850293e329d458f8b17135a27cc519834f15c618fc6448b0d157a21347d0934710ce1f1c3e4926113e24b9a930c49724c14b9e5b084591dda2ce287dc2d721f53c5e4258a75163e097458b89ad13e628cc3a584ed0c7e32245868abd0cc2198c3218ae3059a217c37d8f17048a3cbc4f8cfab13c90b36331866110ca100c78b920d1b46279410982cd05a622f413889f1008d48363318f2e8483001412084cb0dfd442e0e386a68adb15b4235446d88da14a27e5c25d0ff6212c51989ad162e2a3c53a8d65042a1b64321854b15c634741618b789a3b1e1c4ab88cb12ab03541ab481d842a1b646b2854b130620743e38955080a3eac9064955919e25548848786903b085436c848f1aca3c5c461910b1f960d5a1acc0d5079a0d6212ecd1d23e64b9c647889925e61afc3c9825d0de24d9440e9224a5cf34748f98ac325e61afc3c9825d0de22ab41029365199e2a52969c6471eb934768f992f30f261afc378881d23e64bcc3c986bf0de2347496992e726ca25fc3c986bf13da1dbc98ac7ad047a4c5a973d2e7077e4c529b4cb27161a3ac4402534b909a29f2979d2d3240d4b9e646863f11454b4e12e92978c92302a948ca75211f2e3c58f4d1da3e61e7468e908f0d7e4d94378508f8f3a09749034d1d8c7e1e7412e873523e6423c3ce86bf0de2347464682e316f148e60728370a42717e428585f2970b1ddc5c25143a28636c44b651f38dca140a8e4c6871b1d469e1d785330c750976015825d0d7e1bc49b292551a3a4d541d5cb790d7e4a341d54d1d8d7e1cd440986df93da1dba12ec6df04ba472441786c10d861b844e08d1d0e762b5c0b680a916562c9459787af137228fc3238b790c7e0f8417a8b1324720fd495191a71156158c1bb8b5d0df2067497951c980561bc440e8d1d84ba1b7c986425d84ba1b0c36086df0f82347431f8b790c860f8464688a3019e47241fa884b10ce28cc4d68b1f161a26fc33086630b921be437d80a908d22e728e4c82f076e05b436186c1134d347612e86df16f20f843e08d1d105e4724973425d80561bc412e881d84562de212ec02b0de21b7c3a692130de24d944f687c10fde08c41718c8d1a8618fc451934b13da08c41718d430b822cfc12e84130822004a36fc7350e66322436f882f0d821b0c370881d23e6346c32180c524d7172c57451f395ae27040b692d3152a29ec5958b25234227040548ac313fe26e451f83bd054249ac8f982471a260ffc37d857109762cea40ecc890e6a212c9a392908dbf00ac37886df242640bc39a802b0de24d9454a873315ae2c4c53d8b2513da08c41718c8d1a86190c40e881313822ba42e08f0b26d2398494b536993da08c41718d4313824b4c12e529788ce26e451f85630a66162425b84dd0dfe2be4508865f19711b7e01586f10dbe484e1128b7896d7484c42592968dbf1cd401586f126ca27b411882e31a862dac3178d1d0dbd350e1a58d42a6cb08bc5bc4b6b80561bc4644873504620b8c646881d1026269c5b5825d1a3b0fd4425929084bb08c416e89ed0dbe05ac12e4b6b8a66162425b91cd1a3a4d1c5b553558b8214e4241876d0b0a4cba9a8c30d0fed2e9e1a1816d174d4c762698482a5cf1b0c360934a967f2cfc04652d580561bc2969c3f523e51b7e4f686df0461207e1bf881ea02b1f5480a529b834217e2133c0131786099a945c5370fa61db2198c411066149ae103824103dd480e2998012a39305b41db426d84da2c925d3c63b0aa60f745c1cc1507760c1c15e426d94f62b5c52f824704d92dae425928e8dbf0b8c1dc463d8fea4842015c503005618f424286df1c6e009c32192a10dbe00ac31e850310ea220442b864316f238dc43c88f50fd6009c73486e90e421c8c64c834100322e9c40cc5c1002605ac31d46df8c864a2c3218b790a06)))) (q (q (q (ReplayFast.packedGroup 6 0x25b40848b89029905465a481510f6e097403587470e8a169c31f8389009630945f28f8f186230cc11d8e170ef22c345798e071c26339e2638b9e984b18fc025860b241a1edc21482610c8e2de41618f8f25e630c4612858b0b5e202c34f856305de339a906cb0d0ef24aea5a4c15104ba01ac3a387450b4e18fc0258e27241a18543058b49186208ec5f2937c9c2f1edc70b86d6a6fb0e24214811516f20b0c3cd8333043a0a544ec8b5927764df49dec0cf26094df69da937ca77727546a1922aa76b197470385cb0d4205dc50e537d9392350c989520d82a2097403587470e8a169c31f83890096389c3238b790f360ccc6188c2504762d942d782950af627643b8415184ba01ac3a387450b4e389c0a891f89693191c5f74151936228dc31f8b4902a2182c8e88d7915e905465a4863f161e0e24025920d0f322d1c0eb8151029e060407a85030df2381c25b8af50a3a30342d7520d8056191c5bc83330df61be411d84b7052a14744ec8b650b5e15ec3b84b498c7e2c3c4d88a3709da2d2430a860b15ca47449be4b498f921f1c3d6863f161e0e2402589f7146e13b43218b7915ca1e6c778802b169203d47038af50b7645d4084801a969305340a780c50372173c35086a7092e198c5a445a7a41a473403585a7277a09743a387451c4e483402587c123f2213432393bb22321de455345a7a41a473412e806b0e8a186c9de8747241a47e402593b50ef2309442685a722322a9a9ded20d239a01ac12e87470e8a389c906863f1146216c3bb91f90f82012c9ddc64316f20b0c99b93bb13a6284c4c68ab1157a4ef469e53bba5761bec36b860b006a008c9dd53bd9baa17229ddc84b161a2bcc32e899b13463e8443384031f194ee63248b46a76f0b8c16f8294a76b097403587450c361d1c02592bb8f6e20142c58c258f6e140c612520d9c4e01ac3218b790c7e0b0c9da83e125724b9495d920ca76b01ac31f88a30c922cd2906cf8f109a273c5528aa1152e2a6c37d84011ab635ac127920ca7671e6c4bb83271fc21dcc9c5c5810fed483661b920c9c4f097403587450e8e389c9c3d27700964a0e1be83e916f208a419993a906d20d1412f830b060a117442982e8a02b097403587470e8a405493bc37d07d2190c5bc8649232f08a4941501580963b0c1f48b7910a608a4199938a83b3186c1c180e503b2312a713c63f0c8601ac4518ec3240e212c1a18ae30c8e2de42e580c521911d2e114807286b3182c8c18359093e49da1acd183232e4012166ce2724ed09064268a4682fb05948df406b9912190c1668ac306b21d0456b82610482196412e8b1d164a27fc4dc8a3f15d2125431f8b13177a32c47d08ebd05a2330c46388bd02fa2a5410785cd019a034c035417d84ba0b3458e83590e822b5c57482410c7e2c4c65887fb0cb23af45de82d1137228fc5618fa11196255c3c3875102fa481a1accc890c860d64166825d0e962ba4276817d202a2a520bec24107be2de4316862f02fa1e949c442419912090280acb1d14f6085459286d9091e27fc4dc8a3f17963942702c23303ee07cc7024241859a097458e8241270e190c3238f5d20294e1e7ee824184820d66166825d0c860d629bbccc316c2233c4a381c126ed40565748aad15862a541e093b286b32ba45568ac3163a2c941ac897b96fa2b5a1acc74113d229ea120c2cd202a05f61668b2b1586097458e8b2513fe26e451f87fb0c86191c5bc86490c7e2ba41618b131a1205f454a8f0b16fa2b5c3a08a7b23b208548d0848f270e0d646618b6112f624c45ad89470b3a197c120417d859a2ba41a1817d07760b5c9c8cb89247d05f61668b2504ba2c741cd8ae9058634241a793b50686054c0b6817d27221d2a0bec34f05860e6c4ff89b9147e1fec276874114f646849c393b7038e05f421a80c507ea4d4a9dbccc316c24b9c4678947033e16729c3c7c30df215bc9c353b5937228fc8418458a02b1e345bc90151026216a9d9ca9516fa0d4c56b82150e8229ea9d8c3490775405615890151de2350c4e04ee3836a3b8a9d7c307076d4eb615483b49fd3004c7f453ab802a03ba9d4c37d04520a5278bcd5d26850b3612e82cd0e823c5c32191c7274e212c5be8ae2a74f212c568539d891e172278bc2cd04ba3c5c9ce92bd274b1e349d1cb790c5a18bc9c4539d8e821e345bc86430c5a18bc9ce938987c20ac494c882f07753c5e166825d1e2e190c3a093889e2f3c5c95e53a1878210ca9cfcac70cba2b2a9c4d389273b21349cdca9916fa2a6a9ccc09f01361a9a9c4c78d202a2de41f08335056208749c48d4313a14e5e04f8099143e130427e45698ae215a46da5395849e1bea9c9c3db04520d0c1b45391845246fa9c7c08d0a7943d610290f4a2bf0064365915ea71b1254558538b843a4c0c1be8d40843b087415782e8a5170e240ee84649c0b38142988772a02b1b2c29c928b202a2062702c3431c0a01ca9c4c2e91a86081410e8bbd12e54e1e7d0869f16c215944a3859ca70b034408e53838d0a0adc0074e018d9a0d247004e138f8e384a2cecb390b3a4c760e086a2a2eb1b2c29c931c859b190c1664d1d94fa359453149f1808e09c22a5c09b013a10da166c9f10ea209743fd82cd145e26a45398b1515c2191c4268e85154a45d454682151aca0d4c1698d1c859b0b3412e89f10e96) (ReplayFast.packedGroup 6 0x36458a8e8515c1036697980d9091622c4126837481b32b7c56e881d01b1502e972940aa79f4b942a58dfd201a50345458a8d13962a0c5428e85179e42249e78376a81b40342a593a1078210d41aa83a502ee07ac1538911121e242c46588fd1226086c19287830daa125c2468ae113b63f3456c540b87ea2de44298857254608146fe940995722aec4e98a13156229fc98ccab326324f9e5e793e69bfb152c6678a8b151a272c5418a851bfa1b62a03d2131b0e388aa02cdd513a1500e5518989141e2a6c53e8a9710a23a148848ee9116950065938a751d662af29ffc5850b02120c04653fd8122023c3f9522181224882958c63b254a4ac27edc5851fb54fee2698fdea7f302e49f08c54a7ef1b047d8853d1ed144a63129128a0bb417453153f585ae2d629f9c22b1dbd31d626b8c74a7e34c5c5528aa90f5e2a9a370c82f0dc20da29edc6bf27b54fbe29b89f485833b7c37882c105d102be0578b38a7db4fb443a4ce78992339a9f6c30f0b764ed49098bad1fb62f0a9f5cf57029f069c0d8814e815f02bc3c286d70592201a9f4c37d043e0dc292cc37d24b14f9e2478dd506a60e746d24d23a42631d461484d31a45335666a8f8ca7930ccc22d503793d22c8a31cc63900d640dc94fc87d24a940de31c873300d640dc34386890d0619cc3ce887d1a3e2de432382df0b564f2441350378c721ccc8f9806b0f3a18fc43e93d524ba347c9e28b790c8e192416f82e30b561bc4413882d0d821f7c01393c10a7a40da0bfc1a302fe4a7a9f2c9e914c119ae0ce866aa7c7069c20f53e18aa618ea9efcccf042210fc77582071e190b0636182c0a7bb1afc8fa93db8ede02f437853d996f21e9481653d7860e18b432253d590fa1f44438415791fa055a9e9c3f510ed4f465179397142d4f3e0818b62a79b177c37f53cb8022004c4b5463980d618e49decb790f4a0f8468f526d8d0649b49de49e58f0227929dfd3cb15994eee26b8f171fbd410655c8b0915de25d452a4d1da7762bca31cd3bf0e8201ac820863916f21e9478e8d1f077e4d044278aa51a3a298c3a98b8ea4db16ec9a592132392009c3ef926c9947328c8f153cb962a32e45774ca3909e328a9e4c7ad0fbe028c008800f0026456c62c8972a77f190c31c93bea78f2b8456c8c5915894f1604880930fba107c43b53c3802e00642408dbea7834a7c0098d22a77f4e6c4278b1715c62df4568539ba7362a8a9dec5bb0d064d2c8e480270fbe099c9dac683036206b49da863a9f972c547e58a70a7772af45868a5912eb07244ba53b5a4264a6a31cc78d0c7149fe1c48462a21b106c700808a9a3b347455146398c721d0403587d1208218fc8e48b790c8e0cd42d58826a08321f40354d9d905a05b46ce8d428c733224886863916f12da6366876f0eda07fc5b4463980d61f44778863910fa472443888730d1218b491e8a0d0026025c00789e3208237944b5463980d61f4477882b116b21dbc3b885370c720fd420d841d001e49fa31cc639004d4d2e3418870a3b71064344887693fb17044fe4dfd891e37f2886c06b10fa3b0a80ac41d23fa004c1cfc00f13a10976084803a82ab189428e415190da443431d406b80d6054412e8b250e8e09840aa8429073e3b945978b2b0f5e2c743bc89ff137234f47d491fb100e2d7424782c9064607a4489891516b623ec7858218873f4ee41cf4fa98f761bec1778806873f190c80a815504ba05440358747165e2c943238b7917de0b0c199821d241a0e7c5564a1d943a178a623c7bb0ffa3ea459c439f952a2ba47858b1d13fe26e451f8eeb04821e0c6618c47152a2ba458e89ff1372476c1a9848f073e2d6c12681eea41b0ac46128b591381405680a815582a218fc589825d163a2c940358b2f0e8a13b43a382611586228c9068b2b0ef21ebc0aa8a9509e21b5c4028485041e085c2c58591100e2e6418c84b726963b929beccdf119d4d2e4ff89b9147e3cbc65b8a5f009614743058cdf15f105565978b2b0f5e2c743bc89ff137228fc1a7864315d234f48fd8d09100e20145cc8b5d091e0c6418f859103d2086447c88ff12622d6c46788cb02aa132a906cac32772483295dc0cd132d48367728b1d1d862a544ff8a3f16923c2c5568eeb199e389e4cb85c8832b06540e6415184ba05448e3815104ba01ac3a3863f1c4e483452a8a8b0c8632dc56f520d9d8649dc4514e2782a2097403587470e8a18fc5848b191c4e10a408a89a50c86191c5bc8adf17de0b0c3cd8333043a00ac9da8aef0b7645d44b58c252579389e451884d154625be9dc8b4884831b5c4cb86d482a3389c0a882410c862de43cd896e848309040a88e270c8625be99b896f196e39324b7c84b14b109060a88e2704ba01ac3a386430c8e2de41208bef277a25bc42691cd94fa415e65b8a4692df0ac45ac896e848318fc32188a3169209049a58cb715ba2ac47b88a9a9c2f2d942d7857b0ed925be199821d019e309482b896e984b0ac46a14b498c8e446442d45a796f2214c199845c83870c140fc825e82a3097403587470e8a169c0a891cd0c7e2c2c5908429022a070c3058c2515e1140e0808996838718fc585838900962d248e98af10a06178c07a85e1029e12dc0dc81c2984b26a43218b7915c20b0c9da4b49a77216ec025802b22ea0e24321864716f22b845f78333043a)) (q (ReplayFast.packedGroup 6 0x4bd41fb92f523de489c1e08ccf274240341d2884f03d60bb410d82a7121623e2148c63901b201ac31f843b0b6a49748f98b790f520a4416083ef045e1bc441786c10d861b8443c836f0732502c06e8088858301ac31c80d90c7e10ec2da82910c861924323925d07261d348f9806b10f248842d782c1248218ec29e851980321b046df42c180d621e400b93f90a7a13ac31d91291bb606b435c81e30a32052a148cb790f5249748f9873b04561bc4438887910ae0fd495182c106260a4437092f523de4e8491345b580d64a14711925d0c8e19242da874d244231522dac87110ae2de492e822b139910ee31c87450e8e036403586b3114e170c2da88310875321e2e185c124164de221dcb790c9210ec11483ef237d1ace31c87450e8e036403586b3114f22043218b7925420fac9c388a71a42321a359c63901b21acc9fe874500d6190c5bc86470c920b0c82e8dd488774a8421d88a6a0bb3f6c62a4fcd94aa30fc55c4f31961e2b9455f8a91187e296a777caa31a7a2aa2359c06b1dde1aca797caf10f5e2bd2359c6b30c721d1c5bc83ef04520b0c32180d900d627346ead2a11baa213c0128b17163e28cc4f98ae3157a2bcc2478fcc9bab009455189cf154a2aa45078aa115362a9c54e8779091e1ebc6ad8fa916ba2f3c7978b9f0cbe178a4e6cb7910e2388c9428853281510ee7d392a1139a0fdc21d46b381b218e432186b30eee4a844538c879f4e213c6434d2395c2276c50d8da515b1321e0128b17146627cc5718dd50dad27369508fa7139a10ee012843a939b0f044e646b380d61acc4408c868d6719243238b790c8618e406c874500d63cc4049808f25ca437c62a92a11f4e1acc21dcabf1572274c5098ab108762af2359d0df1f4e1acc1e0885727a6273621a854b199e27341aa4c55a426348c3058c55021d3cc632486470c8618e43a3826101b201ac84a93c125ca4a14950905d0c86437c5bc86b3077e215c43b8f311f4f213c5474f31909e333c58b820f1f4d1ace3598f31151e2a345488a8509922e62942d3b51c45437e55189cf1552283c54d8aa714fa2a5c3bc8f0b1dd2090284acb790c8618e406c806b0122158c20f88771c46215c95080251e62417655f8ab913a6284c5588abd087629fa798c8a7004a1acc5458a8d1416272c5418a85091e3eea359c8a707820d5479892c907f21aca798cccf0782152c21a89cd909e05dc58b89f325762b8a453c0251546273c5548a0f15362a9c53e843b9baa34f21d1c091002e14cc0b7863a87432a2c5bb90df15210e769d084371e622a2206cc63901b21d1c035925d0d7e1e4c8f986f1040a4d944f6876f0f5a055c1ce8abb171e29921cecccf27ca2a320abcaa51552298c54b832120b905565068097199e278a06cc0d923e64fcc5bc40d98c7e01ac6fe806b02aa1fa43f380d90b6a170c2e08831105a2de432486310f361dcc95280bd05b2259c04489cd124a46fc50683a3199d036603581550fd21f9c31c864316f20b0c3cd80d902ae18e43a2806b0fce1fa40158e47073a097c11487ad074210ec4fe8b59096e143c4bb86f9052a2bc41c18a571a022aea21dd27d0eca4ac21d0c00f0026028c149928522b625ac4e88951124a1bec1bb848f179e2e7a1ced213074204345e141578f5a2a8c4c489cf154a2aa45078aa11536278c0c886fb049a093c37c8f2f0b2215bc34f40d996f21e6c324864300d605543f487e70f5a18e43a282610ea221741ce93ed166a0efc16c8b5928064b9416187510876064406c8a8b151a282c4e58a83150a1bec5e78d5b02ad03669729409199e229c1fb8355086a03649e7443b88764f9a7d3c35507ea107c21a93cf032203660bb80d8914f007410786fb16290e868ba803b24250e7642b8b790f36190c03581550fd21f9c3a8863910ba0e74a0192e528120fdc1d046b39e164c621d0d2e505861eb41d0854b15162a3454889cb15122a0c5428a0d0df63b645e790890322229a1d1c013250a25ac4a8802f28090e869d083c1199e0c4c10282e905421da47d383a4873b215c0aa806b16f21e6c01582c30c861fa43f387ad0c721d143a8885d22ea484c07a8bc30322043401d81e7043a0c4ca0192e506ee101c1bc92c925a20e741d183a1250200d47c7880b0d664b5a0aac06b02aa37f64408e9482ab1d840aa4157849e3cba06cd2e51bfa152c219900d01b22a2c5468a9113962a0c542821906323a145e7815681b340342a58355015a056c47688ef11be23f445a821b01b227bc57092bb26451d864168b790c6227d2149c3f7012d055603586430c721d14a0387611d8601ac5bc864710a6215c114802b1de2503404885af212a27f4044834706de0da406e829302a95036114887928174a8c20f47619d8647948ba92131c46391c63e803b068e02e470e863b0ec22de442b82292545501e03586430c721d14a03940aa79f0f049d093cf05da0e9298cd319281a29fa98cd2e5263250361fb940ca6332ae455d89d314264c6455853e7801e028c506915b12d6254401789d127ce4a12a05d2e510ba1d44a01887110f20fd4a05841f03222de44298b6924a6215c04480a92812503616192e50a9637f4102940d15162a3454889cb15062a142e48e85179e42243698dc2a81b152c16193a107820c4c21a835505d205dc15083a502b623b447788df116a) (ReplayFast.packedGroup 6 0xfdc524543183ea1bb2983c38f1f2d146631d85530a7a4c1c28c529b910a20fa133c5bb0c12099c0d681b1253618eaa16c0b3030203baa0ac38f10894fb65618ff314be3c6454a53c7a6362a6a993cb131fab212c5864d0d8ac2156441541438c86036606c81430e62343443d8c8d24ba47cc5bc82e31dbe4de21d1ca9d15da2acc78c8a4e828718fc06c8d0d169e21ec43a830f07ea1eb41d187430e7e4c9c0a19379083e06443248b351faa2b8458a8b7d159d3f567ea93c7159a316457753c7877e4f1ca0a908124ae2df45635257a83e264450b942ca1032abca0f8ab29fab2bd462c8ad2828703641d1873f1a1a1d0c993887b169e1eb49b7838b1d2a210c3118b7910b20ccc172846502860a5411d86fb1fa72a947dcc84f163d0e8e84080d91a1a2d3c43d887507ea495c3a493ed07464de43598649166a0efc7dc8fd30c3e3f54a188ea914de3c645215431956250be65b8a489f730364686887b2102495c1d18b4f0e924fb43598875061e107c0c8922126f20fd43d686470c92494c2d78b3509d649141df851d00823ee45318ea9152d3ee67e986b323da3ee44f48981140e29aca16c1531b7f36fc6ad8a190df150ae958882d0ee53ee655c8a65048e3ee2359c6b315514ed69da8a90a8532a8c5318a7d1f7e2a9aa13caef150a29ac7df8af2a84b2a2c3bc8a8ea84735b498346b98d7229821d1d2570e92343406c887b10ea2d3c9b78c9f0c923a5420c8a3d0af62de442c82e1276e20f41c6804d0a3a32542e083a2a76f210c232861f03c1495e84080d91a1a2d3c43d8875061e1cf421e93d5191201443238649083e31f40d381ad260e03c49c0883d24ad4e0642181470c454c1e00b85c311f218ea840cd0d01b221eca028ec3210204fc9bc508181b2343443d94051d8650449bc503b8c8e2de47ae82e510b5343631f80d91a1a49ec39c873723e636c486f8837191a476c5bc82e31dbe4e04995823d2102298a6d8c7310e721cdc6d893e5270248943db823d207536c639891f3240e1e4c6d8522ba3b6315442b86e0a3b74b4c646519781ca302a686c63f232e03648ed8d0d0e861cfc86f8b79107a20dc306804f284650947b893b7260e4edc9159312a84b42f48f3542396f2191c9b78bef06660b942d3829508ca493c0d380829a1b03648cb8d0d0e7a4894a10c23d14c64e0482893e49a1b03648ed919721be1834686540d952a29ec80e8a5ea3b703648ed87430e7e4b5c941d42127c9476e8cb80d923b61cf49419381240e3a1ca065283a5062c828edd1db25ad3dc655c8aa315162c745848f7114a94c1e5528a8d1616295c55d93071e314ede54a8ad715d2297c988c495199548ae027922b15322a049888a4b1e322aba915c7b719d21ddc42d93b7047630c26c2c7b7278e505494284950b323614915541d91263a549035415959631645765381847a2a92686d381047a343454d8a63203a291a941c0d923b61cf49f251db8c7e465c912823d153a2a648ed8aa0a32f036431f9283282a1d0c8cb92d723bf508c8ef5415a82a4b5aa0dc84d16494a0ea0d80d8a3bf50748ef413f870a4dbc449927725062de4631813f20ed508ea0d8ec31122508690d941da83a2be456b8ae91626507e2608dbca83b1edc4268a9d18b22a62a0dd40528362aa28cbc0d9070a1d0c86f86470c922de43068f5d232d506ea029406a8332b5c6748b12a82f1edc5578c591565505606c940527ca5044a0654138c8e14f2a08d40526de224c1c0864907d22de48a093f785ca41dc9fb8368a81f2bcc7038b0ca81b5024556905114c5502e589905114dd5026a049051265550264268a7aa80f21345975405911e500e78e8b78a7ef02d407753278b764c9c06c53f1801e25aa9f3c49515a54f9695c8b2ea7a72b949e7cb1919622b4a4fac30b04bd05be58c87b7163902fe31d89f5017e05bc95ac09125694f2e57493c1996e297a9dacae5196e296a9c3c38126f107f61a28e35106607f49db537990ea21c49108a3ca6ab1f043d78b2aa0772a74531903b1531483e008920e9b631afc3789355045e089c78f853726f248146d8808aa6f31fdc9ed5327a1be20dc43a8f6710e24ed45a9830f04cd4c8e24a8ad6a633003c9e552d7a56e2c920d2c0e9070e185c0d25285909a2a62909ca6b199a2a128f7c1f10079437e2dd90df0be5476e32e8cb88b6b16d45535125802e043a86fc5f10342375284ac9e914d13d9e4388f6710e941769fe91da9ecf3f6c51e4dd59ece18ea318cb790c621e6c9524dbf863210ca643c5cb1203035495d443b920208620aad2211c45054e080837681b318e406c863f087647cc0a9882d02aa321c5bc8d218f520894378415582a620b4035863f087647cc438815518ab2de4429822f0de10556035815310e218fc21d925d23e6055235ccd3914fd05562e185c1105a2de442986f1040a08949059205011205520a9c63902a601ac06c863f0876497435c93f0939b2a3c6678abc914f213c53a439d956229fc6ab8a4885230c841ce421b95422a6c53e8a97187e291a0a9c06b0c72036431f843b0e7609848f9829127fa49743688b790c8e1ea411586f1105e1b0445388f90c76054c8f89125043523e62c0853c914f3f6c9fb46b9909e4ca2359cb21157e27a453b45b5a64e2af2176caf305832dfc52c42a7961a072452c421ba44e))) (q (q (ReplayFast.packedGroup 6 0x492688c9248a35721749a7511196b250aa0b9d11102e534ee31f8d3a8b4f01842d350ff905e4cea5c1c343170523de00f88f6a0271b2487f4f979f2e46aa42cc8592025432603890c8a02301b48084ff186863fc262acc5523b54d4e43e93c4967f482c59f526f80e24d4a92dc6c724dd4636416925aa2eb00648c64c9b8032326a7b4c6831ed13abe6508eae859b20c416643598b660d62886c7e9221944be19993a8a0ff1bd49aa50358b8245d2714c345225d37fe2d98dfe9a431af471442798d9a09e2204c39b081115b63618d208a8b15142b6446b8a8a11aa6f3c5d920fd1e7e35e879e87db22641f641a38346379a6bdc1a320690b9e2398d7a80c30b9c0305469909e2ca44268dfd1661519e5b08cc31672092c5ad54658cbe1992a31c389145951867d6849aa8bb202c34e843699df0b241688cef0d3a2032776cf0f1b46083445643f987f23bb2a2ccccf040a10fc1e0835501aa03344ef8a1f1332508487c8aef1a6234fa87cd1090482083c3c18f0d19861ee487c8b5aa577026c04e84389e474a5c3794d318f263c8a647cd31017e050c5738b1115262b046478f79257550ee32f81c10d41092e3dd824b0df54aee3a88ae713f61afc3c98c8293f72cb41e08ae715ee2c8c51d89fb136a2c6c95d80cd06a950863dd800d0df54aee1e0835506a6085c10792bb25061e0c1205283998624f45ad84c70a5546d63dc8b388a5711bc2f0865b0a553dc680c8f0c930f03347429109041e4aec4c34d3182861fec69893d50f1a3dc45528a9b15422a7454b8a7d155a197470385e11f4213243e489cf141e26243a8828f15461afc641428f851e442400080ff1e191f2620187c910cd3dc669893d50f1a1fec0a192651ee245364268ac29ee33ce43a883c1199e2f6c1aa8eeb040a0334791884d13fe28fc1478b1c9a63050c6988989141e2a9454d89cf153a2a5c5538a7d10962ab443e8ee919be3bd4551879d191a2de42e482e308593bd67429109179e330c46787c58f8a4e52698c519288e3e9c1e08ccf06aa3ba40668205028634fc5ed87fb1f5e213c519828f162e1e745a586f2991f02fc9314519909e2b8a147ce8504cf44244ac8240817f050c13391b5191e18fc28c85bb051e3b0ca2f8e471dea437c41d885710a602fc7b88a9b15322a8c4b38495068e34c27b8c84d1ee134c669885ce9ee3323c1478ec3028646d431f851928be3bd486f883b04ce2ba458e8ad7092a3b0c42b88530b9e02fc062914d06d53bd62dd86090be621146ea904d16ca32b4292428f828646d4647863f0a32099c743828f21be38fc3068f711dea2a6c5238a7d26222a6205fc5bb0d9614e48af8e1d0c9202fa77ac84d04ce050c8da8c8f0c7e14641478e8721be18346c2caad27da2c4a147c5bb0c7e3a1c30485f30be2211441f8dd509a62d942988d85195a3bd40988391051e0a245bc885710a6087417493490ed602ec70e4d858d7e1e4c7c98e1d017607d41a64519a36a323c13392830a32050c71f93e5256e361495e4e3f8d7e1e4c375943b0dd914660a194211c7e1462a10d28304ce46d40a1851928b2508228cd28304ce1462941c267191e46d40a1928328be4f1c0a1928328ba38fe1c38e3ea8bf1afc3c993650dd951761338a5f191e2be4743945b958650f66808aaca507099c6478143244a5134a2c92830d7e1e4ca1e528384ce46d40a19225289a51649418b24a8b30e3c71f5457962a51565858b21163e490c56754539c162b5aa28caf514b6474469a544f95b22ac46808a4c8a33213428c544da81a2ba29e3cae9278e2cbaa11cab7157a490c557540d94be32dc54a53cb94be2a5478c8ac2a78f2c7457c8b2516264e1ea0f8ad6a6f32c645488a5b203a29da92bd40d1639490e3bc8ce8a36b099c0a19081911e18fc69d90810c3e20fa840c88f280a18fc69d85d50a323ce442693ca9b7f223c646879d28921b045bc82e305be36bc8da882a9a77191c3248b79183e216c16f8c65905631942d54c8f84ce481a28ccaa1153a2ab44d78a4684cf050c43d88410a32099c761938684cf050c43d883f0a32099c4208b4f10ea0c3c1fa87ad191e3a1c20f81910c8e19245bc863f24a62cd45a383bf05b250ac3b28c691a760e3c30f86b3278e36fc5528aa315422a7492b8a969b7f47b48408dbf248327a453550819572420455b4dbf93d229c492b8a6e9a77479c6df83a31a7629f26dfd1e7074634ec5228d0114fd34ee5ed8b7f02a6295c5248a031b7d0e8e1d18a84993f2b745588a831e322932647c14310f620fc28c8267108221d45a7863f26f228f4647936f07160e3464f857b0b02158402686230a3e508c92092432489146631f8c89280a4f5421e814310f620fc4208b4f10ea0c3c1fa841f035a146441694491a760e3c30f93c7267e512e5518a7d14c6353c24a8a98a893191c3ce8c68a67f511c7d383c1109e4cfc58b53c7a78e2b8269dcd3b153a2dfc5234d3b9a76511e4278abc9a770ddc69d92c11e322dfc5764519a3924f5431d85190c8e1924a11853d183e006424092491a3d099e4388f6710ea2d4c3f48266a88b21c443a91c90fbe099aa21d05b045a0a7c14d832d04bd51064f48a6ea0b7089c82d543f909a2be2a1ec6eb0dda154411582211e3d50ee2a892bfa57e02f43b95439871e2102a1bd22110f150d636086eaa867) (ReplayFast.packedGroup 6 0x2aac5918ae7028647cc32c8d3514ba27a453c838324552b9e555945f24c52b5614f829b05fe097a06cc673073e2a4c5738aab1b622c4457b8b1b109e2ca449b8e150cb203645608aab15aa40dc53c4ad595822aac56a83831a02297256acb2d15822aac5918d0114ba39f4025941f15a939f65bc885704520da414f829b068a0c9c12f4e158ce62bdc1cf8a931556213c5948ac1206e385453c4e4f8c5a2de44298e7c9c2b2b9c69a8a5d07062e247618b7910ae46226d8c87d2805356635f8f808ce70e7c3398d59027f49ec09f94109ab329f479c80bf14fa1a1c34488871ab2283443987e91f4d19ce1cf8673154a506c5528a8d10f63b0c7dc4673873e19cc53e8a97017e1964a028aa9281a501455480bf0cb236c4531887b1d8641a45534db1953a32e454c89b590f634ca339c39f136a50fc6d8839f0ce626d4a0494069b630e7c33989b51e7238541c280bf1c9236c4116905b04be0a5c68c833f06d20b844178fee9c2b0e7c05f8673136a3ce4a0391df24822134a2d8a5e936b19cc05f865910f626d45428aed15ea3b0c8ed8af315de1ebc66d8ac7171e29ac699c3851c9d26d64da8ec323b634cc8a094471a6a27a45214d33870a21043a18e14991f178c4fdcb9f16b926d653f89e914c234d4522884719722a02339c673280a3ce2339c0bf0d0e1a24a028a0d0b6a1f7c9eb8fa6873f323c1cf8aab136a19cc91749b5873e2aaca3489b4938b22044278e95165126d61cf8af715562c8c51d89b5191e1964560922f0d0e1a2469982eb13f6213c59487e90d7e1e4c15a92b322be271405483f72637337c1ba85e1049a28624fdc39f16222aac5608c8f245e4c6c32c8fa1109e27ea98dcd330fbe213c5949287a7ae0d6a8f6c1dd0c3a3d5a736cb1d0f262caa1cfc63f073d34fe3c98d31017a1dba5f8c82917e2208a1cfcc8f073e2a94a0d86870d12028c69f8887082e21cc3f48fd29b67213c5524d3f954a506c57886890d0e028c5528abb07822b845858d3f10f62c846d9884f163e1fa43c986bf250e21ca6d9caa5157632dc52b887b01460d3c58a884f163e1fa443983f701060c048f6838f108e2b3c2cc84950db2081498d4d3f8b6a0fd45bf8a571b7e50e458a8ccd14e50e7e647839f283a1a2434386591a7e2a744f18e6d071a36cc30f946e9cdb51d432481e09a7f1a1c344942b110e1964736947722b6105c43987e91a7d51de1c68db30c3e3a1c70a4a41882e2902736c6890d0e1924736947128eb4dbc443841710e60c0c0308460a8e332dc801542b910e2a6c82b841710e61fa428c489d871a187c44e532d882e16d282bc00f00264cb22dac8830fbe21ca1cfcc8f0cb216d41cf8aa9152e0e8c82b940d995e2ab282bcaa90cb22174343868910f6278c1758a9d141e273c65c8a99108e298c5c785e30f5e1ee44e3c1031cad0e8e82b8a9a873f323c2da839f0cb20d3c1d1823d138e4904a1f884d19722b5a920c61f00961d0c73c8697036606a470449c7869e2134a0643a3991e16d41cf86590d0e1a241d189c715ea2acc43d942b09d24902a15caef10f6456c57689e914d60e3c4238ac70b32125436c820519b62bcc3f4887301060c0498dc295008213fa66dc7af2485271e4e3809710f6336a932ccb9155d336e65c8aaf108e29944278247157a1fa466d49c7a4ca271a941c79327b9499643d8efb09d232e44f48a66a103003c009801112e5271e43d926513d229bc7d083f713d2054c5038981138e29c44279080a4cb211c9328cb91595499670a875124ca32e4566526587ee054c7d08cb91322285c4eb90819d0a0f041aa83531202083c10b92829c2b32e44278ad08747323c32c834f1c2a2acc1fb83a29c2b2f6c69a8a03286617845cac4c9098e46ca1cfcae524ca21eca15839f263613a61c78e14873f50ac43d868715be420498084e9172a0e7c571532d802227421cfc6890d0e191c324862d16f212d45a38e7d254a27f41cf50958ef22012840cab1108e42522dacc8f0cb216d454e8a9b1b7e4cb4840946f99722a62996caa30d0e1a244f1835b07ea2dfc523946b28722a6424a932ca1031cf48404cf98d7e1e2c8fa45b5869e16d411e873f210116d66df8c8f28de0d3c67c946b287216d45598aef24270f0490945b58cb21a1c3449471012e1f7c1ad93d7109e16d2a38d3bf197237945334cf98d121a1c32c8cf9012e1f7c1ad93d7288d33e6a38862319f21cfca3993bea8e31cf4a389473196e2952a39c3c1196637945215471910651c43c687d116f20cd44115471909e4bbaa37d46f24c936fe44787311b7e20faa37d46f0e6236fc67c546f95622b7ca15943928db37945345439911e1cfca1c546b8e7a187c67c542b869e327e9648c9e8ab7156c2d753c5866608aca314c8f8c7e323a66ec52319ba1492647c0bf155651a464753a99d0a4d549c4cf7916c14d563c29008a1ff1eec9ca4c8f817e2aac1a78c8e82e700540b95011869643fa47bc09b11ed216642c8dfa87cf0f9c808534b8f364e2292dc4e124b54636365918ca3170e0c8c5507f8ff641fa650c64319414cee3f0934b0d8a13e461788710d1a4cea78ec8951e3a267a9a7c7e1110a21c433986c50cfa21cc0da933b81061c6c04283070eea47d42aa8158a3670ddc08181012365370e36d8dc2a5cf152c9734935838e24d2691c9951a45)) (q (ReplayFast.packedGroup 6 0x8bc0728072848b0d0c8ed83df048a36fc42986470c922de49b2931f20de170c0b68d431072304415492950de536fe35f879326ca05be378802b0dd9046641a80d9023209140b78af9023220d406c8dbf1cda40564258af29cdb1afc3c9925510ae2de41589299251a2dbe31a83b882df046441a80d902de091455d883501b22c945b787ad1b7e1f04729c6bf0f264d9c3b74b6f961633f459243ab88d217220b7c83501b204640b787ad1b7e09145b78b2f0f821afc3c983aa96df09146df87ad0da21ebc3db907f1cda1afc1d5c3ab0eda1dbc2a882b105722dba0b7c119106a03640b78e5282a31dd490581509ca72adc6df82451586212c32e8abd24ca0eae3c986bf048a1cdc37584a1075505be0b78e529e030bd415e416f906a036408c824518b23c040b78119106a03648858cfd14f60c844ff89b915ae34e4405917314be072488690d7202945ce190880b0b1634e43bb87370c3e2d2c73bce770dd61bcc29282e305ae15b43608d4300713c0608c883501b20914780510d87fa0c6421b4f019e0233f454a510b9b7e42ce59791d1217a219a780cc591e013ee62cc8fb89e0320d406c811902de3c041228cfd260e2b5a7dccfb310153c061228cb719fa297a729c8350a860362090c4c11ca50126024812099bb131c37c4ac18d12270e20e887482df046441a80d915c205bc5608ab115ba33f44e14ac18f6e270e1228ae88a5307c412f424590f649520b7cdbf15c90466560811902de282c4e58985151a2a145448a7f15162a4454a8f370cba3e84573416f958204641228b1d162a2ae48e0816f1ad509164e18ac1023214a455d8ab315862adc4c689d314262afc780865d19ba29947fe88671aca1e147bc865d0bc213245b08fb9048a2ce27dcc19b1c0d33762948ab315762b0455f8ab702322b0c32e94171e724b0a61fc1c50d4114a656081190a52266450f89df15e22bb457c8af50f6e30fc2cc8ce90f06202c21786630cc2442c7d9442f885e1a9261fcac10a522bd4578811915f21edc4e18c3f171e29aa61fcaed158e30fc85981c70d4e162c7dc87430096187c66e50b395da2be4330866315ea2bc43db8ed913be287c4cc8fb31016201c34e87851f1a100c21b4c3f95ea2bc46578af88a53270c08c90b30a522c2c61f8a73042a2c9432e8fa113de26a47fe910d0f7e1ef436b87850ffa4c744de510d864219744d18867101634e420187851f1930fe5858b250cba3e8461f85991ffa1a940e0842f0f7e1ef44de831f0f0a33c2217c867085e202a61fcb0b159e3ce461f8a568a5320d406c85432166270c08c883501b23ebc8868c0f0a5219743db8fa125b22b9a8a0cfb7140d14a67d7839b137228fc53d85290ea2450432d865f22e61eec72b51dfa2162d828b9c3211aca202c3bb869d087210dc1df83f51c7248345bc51419f5e3e848a087bb0f72359476a93550ffa2d8490a86a4a2833e846b28ed90f0a43ba886c9c321663ebc08c910d270e19743db8fa119724b644c88ae6a21b270c8598faf02323ce4886865d0f6e3e8496c8c5315cd443652f8c3f81f630fa294cfaf20fe3e3c294865d10963e844d68ae68a5341fc7c78ed91f5e26e459587790a5142ce08c8ac1216629dc58791d11f4228dc4d88b2f109642f46b28fab12b215244cd50b3958204648e890b323961782859cac1023247445878f391a92296a4e1cac102322b645708add13862ba281bc1c722e5270e57287b70cba35ac5584119958220d406c887b16921ddc9dc89c3162e2c545778ab916321ebc7058acd023234e4538411990f6211c08c8a54938720d406c887b16924ee43bb8ac113862ddc5468a8515062a2453f9037171e298281bca8d16ee31645408a91130a272c5478847148a0e84402831f06324056a1d8f8d1bc303442e549c3906a036443d8b4927721ddc5608de113862acc55f8abd202a3efc532501595762afc55e87af18b22abc43d8847285d270e2a18de110f6270c5788af515e6336c5639427108e3ee665b8a4e9387378480a89c3163e3ee47df8a729f7321ec7dc8acf248640dc4554fb9908e295c08cc1191a69270e43d89c321663ebca1d8fb907960f3488690871f1944360128d4f130142ce67988050f5e29d27dccd83063e0c6419089811f7229d24e1c87b1385411e18c8806a06f196481b49c3a83e50ec4e188471322275c8238ad0938750ec4e14fb98f5e3ee440249c3981e32dc52c89c3208f1ebc4038805063e0c647dc501590f6405281bc7ad169d04665bf86590231405680a8d6514ed405665b93d3108e296a6f0c87b15b22b844ca89db15ba2ac45728ae30f5e47dc4038805063e0c649808847149a0724a1d86a11f1a19641e68de110e914a64038805063e0c642c88fb90cbe3e842f088cb00be131c48889430a521d640f686fa9f733de47c64e7d9cfa0d2c0b690469f4f106c8fe841d00264fc27c0c41b083a025a79cc61f0e865052764c539103139f63f482b7221a1b2c29c87749c2b0ec43b84b1b8df22bdc264937d124d2c4620d901495ef316437c8ed9098e1262573c5e109923ff43e489a3119e3b246614ac1906a0364549c88f27b1271636590b28ce724041a940d98ce62aac91780d90ce6271455540d98ce62aac06c922e94bb08b482d8ad4873f1e4c9b2945f23e61bc206cc67315820e7c54980d915ee) (ReplayFast.packedGroup 6 0x182460c923b1b0b334c6c2524995422b7455b8a53151249061e08cb2a4771d0c90fc38f1f15297639c838514b946c69f68aaca1b304fc05f865921b1442e5848b0f1596332458650d999a62c4c5978fbd91562b5a669c9f9256e32bc95c49f9909a2a5a2d8ca9904ca298a122c06522ad0806669863a827f04fc06c85bb048a3c5c1008609074e1f04a2b85b1248e49946c38b8f1f2e29dc66d8a668b6327e42d84f97964e2b441328a749df71de466d910a8b630364304860d0b763c5c323864916f225dc88c80ef096e16c24bbc7c1238e1be4a2a45b18c1a182402792350bf2043c04781b107724d8c93789d912ee097c7de45898b12191c2d84201827e03642dd82010fde1964342810f0bea12dc4b68e29964a2cbc83f86f88fdf16ec2f98e29014e043c31d809119a511de8fb8ae4878f148423b8a3484ef2c345938ad121b22962100c13f04024c343e0884b2521080609f824501b20e3c7c58743074e41943f785bb04ee20bc100847d0be24d845bc862f10ae0aa41dd4201905e1b3c0fb8201078e1a04342801116f218bc42b885325460bd26c3cabf28462ae26b4d42515210f1e2dd85f10be6139c085885701260f1a13bc0d9071e3e2c83285bb106609dc4fcc65912d90e9e5928b1d16262cbc56b8cdb165509de2dd83491cbe17c42f9847909ba042c5e1864716f24924429863b064e0ebc13b4245827e0e9c12291bc874f0e9c36186c1027e0364304923b0c8e19245bc8c992232302c6468d43106e0b5c379496984561bca122c3a70d861b04122813f01b216ec72f816d12d219646c38d69072227e48d180f512da2a5453d8ad714be010c069811e9ad31b042dd86c31cbe05b44b486810d0a003c08491a31ad23bea73bc18b01e5361e06c813f074e1b042dd86c31cbe05b44b486810d0a003c39c883f1ad32de442b82a91a8525b6931884b268d25a62dd85f10be64fe42be863a874f04fc8de80d90b7620cc1a58349048a04fc8d883a70c1a361c4b49361252e196492a883716f218bc3768b9b040a0fd473b496986960d244df8969138235a44b64d878c1216ec3239249191a20dc75d921f095e18ec2389234874f46c406c85bb10660d2c1a48245027e397c7cb865926c219245bc862f18162e6c6c383f506020e9c1028e77a4c62a546ab8a5e9b0f03648d882450b7620cc1a4834b1f2e1a043248c0b0c8e16bc72f8d870e6e128473b522b9ad22c9a6c3d1b100a203642dd883306960d2472f82451f2e4d84323864916f2492431780f1201e0aa41dc8d8702913e5e2dd8e5f0be217cc714847108f2042c75d863b0c8e19249248ddb03c6323441c8f96a3631ce4829c64916f2302c61c4e298b7617c42f98479138b029c31d413f81b216ec09f83431c8e2714714413f81b204fc5708ae515d21edc94a91b1245508e617182389cdb0c0c14e4e258abe12d209fce6d01b2490409f896f105e38940b68857181a0eec9c18d9c9c4b1b343658e2512d2414c4e0413fa52a25bc2dd883326f2495c09f834b0692414c4b4529592de18342dd91d51c3a27143668e5f021205b442b85f3181a4e0c6a1524181b249048d8528d8e8620fa8d8c96f01b239b42dd928d105e1b2c36691b10c12397c0b688571a8636741db82b70d0a10928d8c0d91cda4a3436686cb0b76013c8d8883b1cbe05b46068fb110ae17d42f88d4303660adc5e151b18d9a1b2c41785bb252a05b442b8d431b3a0edc4ec89770d0a46c414a52959cbe00f4045883722ad4a362dd88330692475441b883b0c12013c56a89d9046e01b43cd929927663f8429b9351053949061c7860d0b764194422874323aa38744e286cd1cbe04240b685f5181a139a8eac5bb06920d2c72f813f90a64e8c6c9411996de4a6206cc83501b204648ea813f15f204647439014a45f11942098c789c0b354c87d413f82323224702813f0231381608c883501b238148eac415110e0f643239173a2962162702d173264e45cc8de8119106a03649b78b7905c245cc70291d5152a4f1c917838d278148be449936f16f20b841ec864908ba104c9db51d5a45e0e2c8ea8858a45f224c1ec845d23ab0fd494651739d0e0462702d27b0231144e11691d482330464a0291731c0a20d406c81190a2646ae1a183df10f6216c6cb8b7920760b6c6a1931e8a27144c41a80d902320d0c1ef8d5d802a19245bc8223263d144e7029173106a036408c834307be49046ae86cf08fa48bc289816b02ca4c7c87d8233212201c4172885b237a109404985af2356325e5c48c96a51b197493151aba09a20ec41c852323564f1a917c83501b248bc08c5241906a036408c83432482170c4195241906a036408c83df1c0a45cc92085130c664302932cb0b28162c3a931c7c110cd144e1a18b83077601c403690fb0a25490641a80d9245f0f7c1a191f323a9381608c94051c0948ae5c78a689c0b0464702887b1d85381641a80d90232381436586cd1c51485687d823305c6350a714c34307be2de461285e7011648aa702d173106a036408c9215057200541a183df212238a41dd8165168e4c7c9468e04a42b20d406c811906860f7c90a8d1b06d20e1ca168833138a30442e19205245702242125215868647cc11982e5251a179a8f9c22916f145ce41a80d9048a0462885cd3914cd435e8348a4287bb0d0c1ee906f06d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dfc52a53ffa84e2bd2925d41515c9469e15887910edd3bf677e8b1c85832a4c1604d9982da36621d6c4c316b50b061d691a7105a02fc36486c7011a05b431d85530d8a024c04882c12232350c279924aa7e31de453b53ed8a6e1f8c5d851a7a34e0d249f0c8330c664f661a4864716f244649dcc2ad0775469e16083ad24164a7441991a7011936669f08d98a6872b0c7548a7a9d9b17042e191169b274a540418bad0e250eb605f8d930e560eb435e8ecc9b2702fc1d686bd0d8a1b243638647192a16bc6cc8039007e147c4e043ad858202fc94e83ad00320d245d18e1d0c6248dc6c9872b09ca4b3c38d816b03f23f741dd4d93858202fc1d68349174618c491b8d930e2548de18787f49b270b0431ec3f518d50eb694e83ad0b82481499a80891d0e10921d6d29d246e20cc1d7863b0c920eb499a84790c7a0c3c185871a875b0eb47438d931fc20224825529d8b864d0a91bd1170b8220cc1d786490c76364c23c936685832a4c160523583ca06da88bc03d007e1c5a160c0bf057e0b025b7cb0d28122c9a40cc4df16790afe15f88588b13004c00887ee858302fc16085bb16de191c88c881909c617c42fc86091bb238242c448198c8e16ec40c86c51b32382240ccb790c8e16ec08c8e1d1b320d24808881922de48dc9f693669c131b1c36487ee903320cc1a4916f24690b0605f8819058220bc36386c9011a05b417a8b78858302fc40c809301224ee439580870fc639549e984d90c922de488b81e326f62ebc419863b235e0d2c7048b3f090a4a744258af3268e0b029dcc81916de162605f8119012602443238b79096a4dec4198349069640449ff84df240616229b3c7170e220c343fa52018e5a095c38b481996de02fc9dc88190d8e1b243628647248a16bc6cc89c1007e3ffa40cd3b9017e2de408c937b1066404440c872b09aa326a40cc119017e2de49bd883320220d2432486471b322dbc9dc911926ce03c402884b524024fb4385870708f2206431d808f055246bc0f1831105c2216c41b814927b14fb65bc937b0232120c31a8b9b0c79480608c80bf16f24dec419901116de4ee4900864722324d9c9f68c9b103212dc154940d0e261eb418182e90eee4fc2a06c2a905fe0ba43bb93f11e4a50345728ae9282b1ec45714f259e4a2c4aa06d40d28232c645be8ad2a81b50243d8940b92f62c72a04cad11b7a2c5a9f8d3f1280f488c56153f18a86501c9f88af4a80f509c67e9418a68b1c4c12c81f9268a432aa01c71b259e07e49a253d988ee4d744259256a7732dbc05f872d27724f6436386c90d8a191c92285af1b3200fc01c851ea7b34ee405f872d16f24dec4198119202213549f6871704ae206208cc64722322de43248b47056204629dccb6f017e4ee4766c6c51382191c6cc49c18d921b1c05289c1003627244b58ecd12e54ee605f872d16de19245bc937b10660d241a593b91b264f649f6cb7908f218d43888b9b0fe94f6605f872d1032095c38987ad1b0e500c9f6924727b22b6456e8cfd15d14f669ec940596fa2b2a9ecd3d9109650629f6d3ed28072bd458793f199fa2cba9f6d2470ef22c349eccaf319fa2caa6c9cb471b254a5638b8a290e212dbe05f86bd0e3e2dbc2dd8d1710660d2c3f7916f0e2e1c4494a8c9b04ae160429c87f496df02fc38f86bd16de395404993c1222d4f4e2c0857d0e21445e3239119039d395638985850e2d36fe72a91170dd52dbe05f871f0d7a4f4c9e093d91b7e2dba9ecc71f0d7a2de4764937b094240444194b6f92de1e4c698885713da2dbc3b953d3a7a602fc38f86bd0c8e2de49bd88331d924f5e257921919354f4e05f93c78e3e4f0635e9052a773139401e871697770e1c5dd53b78c7605b41d7937910654ebe0d386ba9cef39dc9a853878d821b0c04553839876022a9bcc6c10d86023261dc34b187539563778ebb13da4de268cd15704be088472a8d19053d4d769ae8b16a6f30d241da5367868630541da816502da43ec98f5361a59a2be205fc63f017d47b61c691eca62b061c232530d8d7e0ac477f8772a4f318748328749107d49b64259340a45f22444b74ec98dde0b9437540d9811e024476440bf81b2169c34180bf110649b4a22883e9e2f105443a40bf81b2169c34180bf0d0621ec5a7896f10ea2b0451e8bad0b024a5269dc5bb18ae00a41d78c0c96af482491245a78b4e481c743813e889f113c9a849a7935a27cc5198b6292ef26944f58a2b16c51fbe01f803b0bf1169e2d3813f01b216ec4498e8724f621640ea8f17082610444bb860916ae49e43f7497781b204fc44981d50b4e216420985bb24f63a1c78b810f082225dc25b85f90d024d8400889a722d125de09f8c8924f63a1c4bb83a68b4f04fc2d380d88bab097c14e45a78716224c9b783d903aa2de42d38333245d16ae5509441156d04fe09f940501b24c3405f8681027e223c2ea86470c922de469d85ab183e1cfc42d82df262a209a9b1c73f243d345e3618d16a6a34ebc1dd530d952604fa983c82b10420c0c19d52c38d821b0c4e852a38c92307a94bca4914ca2ae480e8a7e96af397c0878b56a52b16ec91a863a9edb0d247b652658476081414c49c58b7617c42f981a11389436629185210aae16ba09fd0d9027e49949954f8b870e3e2a932c13f017e196466950d9827e02fc32c80d921b2) (q (ReplayFast.packedGroup 6 0x45068a08a0aa18b01848625487872a0a5a899c73b226552166f7845aa9070d1c1b5548184560a5aa3fc7210d7a3b22a3ec57d08f20802a3dd3fd035a21e25b3c38916cd410e1139042a75b106c9d654799b4a1ebc66e54778d7a20ca227c721191634840f8844ea1af435c52b444f8e421af4690844f223506fe0df8f8c8ad715ac23554758022278c42789bea8df151c34f54698e5e095c15f86c90e25516e26a8482a8ab4a04a0454458e8e013428f5441906650fe36386c9011550e639782969ba31ebc5ae880705923742a18c4170fd221da76fc22f1dbd50be0b4863aa8571afc76442ef8b324ba47c486fb1db21be41778cc3097e233aa13c8811d2d508e19a8229053d10b6117842ca83b1b0c11286eca8372b3c58588ab164150660e08fb2a82f03a41b85215812248527cac6c70d920222372cf95238900ae372802a888f02440d682010c7600643638479088d47263f682570e26472438c5413972e2adaa01c0e324d92066363881900254f0e1a4904882631b1c0984dd783a6375a9c9c25722fd4dbe5868ad11a6e29d29b4c32119e235945405345961a4cd64558ad0a53b2b344558b08a51b504c6ea526d868648fc1ed82d70775485643c81ad040218ec23c8e3aa3db1faca1b51c98d8e13928d5c1c71f194116363808c9e4b3c947ab4f95a6d2201440386b923fe3efc7ca8a6e9da33b44537502b9ff24362814c6870d12004a7eec00f002600e2792c18903c539b6007801300350a4e14989e29c831afc0b081691dfe50c41a64a29802e00641a68e40848b09145148e6c9463488420f808314610c9e155832706213bf606f85da9cef184c60c4e458c2e41926fac385272537ae20f886f035a18ec9e182009b77184c9464bd18e6e2f4264ac8870d1240a2560c7e520552a4e272929493832ed475d823100e212ba4b9d3d308f24a52160c5c10a72317a01ec03f007a022c88b87190d8a1fd2159c0f3056621ec56042b381e602fc1598725110637ac8e487d721950ace07980bf05661a0c34382c10e5627244e089729393006400884e50fda1b724b9c0f3056602fc160872b0e3e1a1c4b9801300ca415c98c9081003600fc21585e9999226fa160c0f305661a1c05f85e9058227060078973883625c643d91208ce30e1c5ee45e98d920d2400891fd0fda4d12160c0f305661a1c05f82c10d7a445c76692952182004c5d984710e26113e12b8eba858303cc15986870c7e02fc160887b089e106c890444f80263fa486593192102006c88b87ad24860292160c0f305661a1c05f82bf0026415c8659117007e00e43f083c70c3e46aca388970857f1fb404584d51c750ace07980bf06ca113c15982c1057e0042160c0bf0e561c7c07982c10e062d3a160c63f089e02fc07983650582004c7f480852632420400d87ad0fc2490c4df444f817e03cc1b282bf001d0d9620d8e6885670acc00882c1817e03cc15fc7eb169d0ace31f80f3017e062c36386bd014a006c4e4803f007a00e4045808d26321c643d6924312e6325428f85590b5d062e88b81311b2639a400941318fd6137c38840f3817e0b0415986c70d921b14079816b036a40f2079ca9301e5044635e882d09b618241e385f5108a04c402640f3822203cc05f82b30582062c39583650d02113c0078411057d113e35e89c086cb02fc08880f305661b1436486c705823924722936f07b213cc6a1418b81e602fc15986c50d921b1c41782c103161a0494e803f0bd245740b6883f089e21120c5c11101e602fc15986c905821a5c72485830b0e1c6412d838b0059044607980bf05661af4364882f105a0b0432c866f0ce2227c60493350e5601448f68111031605b490a800f018637d473b418b8d921b1c82289d481e702fc079872b05661af431f89c102da1b14364882f27063f749a840f3817e0acc35e86c50d921b1c417882d05824cd4a01870d0b0600fc865869702da136c2f785e926a2030c42283bf06ca062c079838f282e3c9477e926d165e2b0c5958ad71b7629eaa0bd26d16262cbc5958ad724862c72a01c0bf05661b1436486c7105e0b0494e8093011a05b49c1c4251e014cd605f82b30d8a1b2436382c10cde19c491984e5253b4a7404192370e314a7694e90cb0e32022c1828c3aa53b4d7c1849382a4671864908c891107d0ace54982b2a07b023c044834b1e0112d62ae84b485670b0481e80bf036a0afc15950b5a1f60eea81ec2b31d0e0acc16080bf057e1044317923326be4f642c19211077919d612d933c85672a4c15943bd8b06161c38842b3858202fc85a929d077a00641a48ba31c3a18dc159808f036a4ccc3fa9345207a500a1dec0bf253a0b041de85c10b764cd49178e44877b02fc85a82c1077a023c33a81b502321fd4a0c92110e3e1cac25b94172817502c5745419858242d41de86850cea02fc94e8089011e19643fa93670e2612dc26a825b20a6505c2f08af8a82f212ca06cb6f15c547562f08af4877b02fc419929d05820ef4a06922f12de1a5c41b91d4a81b02fc160929d266a48cc31f869724b62e6e3178b9b16f10ef631f940c8567004415983bd1b260c3c39584e50db950562f484e12525503634b916f25293c0678083bca2030c0c17f8712a16b0b0405f8093267a160c2c387110e5a440404980911062482c31b90b4858318fc160540995de) (ReplayFast.packedGroup 6 0x2a8c3bc8d7519a21b5a6baccb71e72291a565cd75109e27ee6648aa29253190c00382b313951bbe32180bf0d121a1c38f86bd1b2625c2108c72d2391001e34180070422190c32c89fb12522bc44cc8a1f13be2b645768af315ea3cbc5598b99145a2b1c5788af313be266436890bf1ab608b439d8acb090a51bc23486ef1d2602a49c34acb8b9a031468d92c4945b3e842cc8ebd1f1212fc9be4929842227ec3688007069e190c1758659145a2b8c4f98a33161a2af44948b1e945b27ec368800704220d3c32182eb0cb228b45728a3713ee2c3c55f8b2112532f3c2f185e119723e8426388dd9a6a040c0808b3911ba24a406b85cd28de126a516c683000e45b432c92d9181e27ec10882eb159614162f085e3181e1414276834f16162aec9788fa123c616443d98eb3101629cc189822d0e760e0c51651e38bc604040818d351f5e178459c8da311ba2f2406b84cd177e1732565cfaf0bc2178c9138acb020614148e5cfa1159e3af425e93b50efa26f28b6c0070c86196457087af0df2323e26484c71436265464749fb8d06001c321865925b227ec578899915b22bb45798af51e5e2acc57791b91a5b336c7d08b99212a3b643bc848f0b22201c265831f22d927ee3218659000e4b64108834f05d610ec60785e10bc63ebc4fd8b27161a2af458f8b171f422f3c742820d898e040c080946714321e1410686d693f7001c32186830cb208441a7843b181e18dc27692d913f62c3c5908b19179e342469649fb800e190c32c8211069e10ec2f185e1181e4b644fd8505162927ee00386430cb208441a7843b0bc6303c96c84f1091e2e9442786dd954a2f3c4fd443b95ba2b8c5588ae515c22b7c3bc8d3d09e21ebc5ae8af71a72201c870892f063e10ea31bd2d9277e506c8f18be50bc2178c5e791cb098e27ea003c2110c6e1fb43418659000e2bcc55e8aa70bc2178c25b80f50dba48141fb92ef06ea08ec38d882f287e037431780c2a7af2ef425e900d134d001e1088637201e084431b8683258a084431b80071e0f213c54b4007842218dc00386590bc212dc96c86890d0e3c1c35e9295005631529dac599097a33c49bed4190d493c3ea098aa09e0f178c2f084b71f5e303c3f682591f42213c07fc2eb15463bbc3bc8cc909e2342454c848f1fae298c4be8cf3042603fc7c64259909e2a82003c6430cb21a0c3f686890d0e2b7456c8ab11536001c56f82591e0e2b1212cc6bd1a421c8412c9295240a13548ca4f078c862b7432c88aa800f1de4278946f177e22ac24c892f0bc6276c4ca83f702020dd487080068c6f106c1a18637182205b4a204927898e13247f6824d19be249c50c94611e0d084634182110cb23c3c5878af5164e2afc5488b210bc2178c3418af5098e132432189b113ee28dc57282eb0cb22e7c10587570df5082e2648fa119be040450c8b3903de082c5b092c7a1161a7a787c683174a3c3c8d5d2c515e53c3e5d282110c86272c32c8c0f0bc23ebc96c8f0f157a2c7c55390ef8992131c7dd4f0f8cb23b062f18ce78a0a36ca4e5c5191535261e26490268ad72334a1d80808a07141455d429185d6113c97c83ad25b20a4457189ad13e62bcc55e8b17163e2a9c4e68f790782261c1aa4291a5b20a444628d3d09e2140c4ef8a9d1566240476045039f5e178c7bc8502889f4b6417583a115ca27dc4d88af5164e2afc5488b1916423de47428bcf14424df466143a1a5b2113c54789cb130a2a245bb942514fe2a345458a8507421bec76c8cdd0df23e8426485e3063e3ecc8708cc301fe2d6a227c39b25b221742278ae3135a2c5c7bc93551d0a43ba227d2d90522113c4d28aef162a17842f1850599ce2d72227c77909e2288468486db091e0afc5788aed1e5e2acc5cc90951f421644661893109950afe69e820f0ef21b6c6848a2109e20e6c7d785e10bc624047bc8997198603fc485893d1e1e0a943d9856a8523276c56e8ad915622b7c57084f10f5e2c6a108cba50fda0a4432186830d121a1c32c82110e42348435e823b04ae096494a8393240a0afc22788330a0a140405a80bb06ea053496392288423084497c500f909e2aa2108c65925b21fb48d5900f04220eb6547884f14f908461758211135a27cc5798abd162e2a9c4e68f790bc20f0410782171d0a330c5b0843f06aa2ce406683ac84230bac108872f04ae1c6425b85e1258b213c54e4211a53a26944f58aa3157229c47d0843f04224f7c7c687b31d654a7669e884f19a146ae175899513b62b745718ab115062b7c54d8a21087e1a848d5869e9faf1cbc7eb500f95da328c39782570bc212dc38c4ed1932e34f2651cb0d16122a247df8a6e85231a0c32c8ba519462e9432186830cb213bc35e86870d061a244e492050c861924323900f10660a4435e91c927ae3aea148c6430d061a2431086590e4601441c98f57276a48a496283f705223b42277d2a122164b6434f8eb1292e13bc94e949889df2b4c27791d4a53b1de494e5499a79e22aca4c8a80a93732c458c5499a53a3d8c64386d6a92f4c04572456b8eb215ac36a4ba588362e6a31bc8310c6e2e94902536b95b22b949b58ac495972c2c5658cb915d9442e8858adca92b023c0498e370d8a364aa49c29904761bea09cc46102721172a48d47d0c75523e12b948d80960a62a45c7270c7152263eb87270e31))) (q (q (ReplayFast.packedGroup 6 0xf0c5b046938066040407d90890a9602046d18909117a011c1ba825106363c82344c0170d8e15ac38d40ff8d0614642ee80071cd20c2c1fa90251b8a1fb41b280930d12005c05486870fda303c2f092d9096e10ac97c85e1096e178c0818fa11f5e1bd417580ff06ea2dcc4278b171d0a4f5c56891e31fae16442b8940081ff03fc55346899cd20c2c3f6943f0e3612dc2f04683800e39a418387ed10e20d9412c8b0d0d8a214c3b7456b8b8211e462f45198bba001c734830706160fd48128dc50fda0d9437a864305d6024c42e8a1b13b62b7454d8ae5156215ac00b868715be1a0c28c865f0cb6368c040837517be257c87082511a72213c3e646878d7a448a28cc5e1096e10ac28c46838eee1de47828ae28ad7190c8128ab11cd2371457289db14361774183830b07ea1fb41758093287e1c6c25b8b7f06ee040c2b588310b8248142f0820309ca196c10284ed28d2368c53488bd0b6b0c844f8456b8fda39a4185943f0e3640941b2808f0126190c62f847913a21394a348d210d2624a2133c71f0d7a4a52125c8ab0b922efca3785cb0bc6178469a8f490d42040c2648177141208341258e92800f001c34386890b6a028c7f486430d0e1a2482b868322b60044814800f12a22494017865912e2006c6d88a0d1ef2178c2f0810102061324263856b012e497498c8e851dea099a2b5c64320ae36c450691b302063de442e84291f760ff4149929f0ad63bd498c49718c861a1c34490570d06456c0089029001e2544492802f0cb2178c2f08971012e497427a9319141a3de41064971a0521a24343800f0022190c82b8951124a1a0c8ad86590bc604042f084c9098e040c5ce8b5d137e00bc7d08fbb13c6083498c87932745083608084c9098e040c5ce8e85041a1eec37d45b5800e1a1c3448fe920521a24343800f0022019401f842b137e16d442789e28b6b1a243439029001e0044032803f085626fc01c8971003616d404b888124ba13d420a9319141a21cc3bc87ad100a359427892430b163d2c242908113b31cbc28f497180ca0044007803f0c86415c6d894890fae4a7c84090cb2632125439490608b6b1a24343868322b6190c82b86590bc6040c7d09029001e0044032803f085626fc4a8802f0b6a1eb4434925526321de46849095100e164418f8dc28b6b178c08080112196464c98c8d3d199234242789081177e1cbc4be8f4a800f001c6fe85b4914f17842638bcf0bc6083446e488392e22b622dac007114e27642da888297231e4c96a8d3091071964003868305d62e9401b8b91156e2acc55d85e31a6a040c264888314fe3de450486a097232e9442e86590d060bac00387511cfa4b644e38b9113622bd459092d117292e4601b885d0cb21a0c17580070ea239f496c89c719ce2bc44cc8aed1f420fdc1ba837725be1bdc5168b91158e26641e0835306aa10fca2c80ab21f21cec5774ce7806e217432c868305d6001c3a88e7d25b2271c6078c2721de19647d085e3181e0bac1fb83750202040c5b98883151932962b8880496e700dc1e090191f0a00745b98f0c984f00dc8778b0a974b217432c868305d6001c3a88e7d25b2271c8ea85e115e226644ef8aed15660fdc1ba8fa1049a2bdc5c8c88315092bde1fb843f20323c343dc86f8938f273c5528a9d0bc2178c26489c693b3001c73e86830c8616d4175865915b22b844b8ca9b125b286c4ca92c906ea0ddc1268101020628642f048a78fd24a1a441ce4f1d8516d600386c50fd216d4377c3070c923f822dac0071c9e13e22cec3c31f190c465cb8a63243a418a003c68306222bcc003859d25890c460038c89000e167497c800706221964175835b24ba178c96c85e11f5e303c2da8b0d163e2c5c5e78e85041a2e442e545b5800e0c44673859d882e2e6a1adc4290c862b745718ae515c24974197c7af15be1de469e84f1100e2d7457b82c904c624b41914311a04a001a108c37d065a095ca1c40078d0e190c00387df042202fc2da88830e4a0c2c1808c270e322fc42838c928423001c34182110c720c445d2835b0c862b6454e8ab315e236c454283c107ee32cc5bd8a4f114e012c6678375065e49921adc211174a0bac32c835b135a28cc55e8b1f154e178c1fb810126350d6e3218659000e1f7c1088639174a21f46d889cb062213b43fd92d91b660964783859d0bc2131c2648faf181e0bac1ad8fbb14f90d6e7d0884f06b62a8a2cecf331d6d0d6e6848a2100be2d844a4859c8623001c10886390fbe1a1c43e8bf106020d6a108c0070d121a1c108871d0d7a364c1ad4211800e36c4003821129161bbc188933f14fa2a8c90e8a631aca0d4c3bb83bf1a3d0c46652832f04ae0c44a47839528710c463ef89d9046e0c44172886d1045084634180070d0e084437786431252512c1c98971109e4d726bad213150925c602886830c8618843448f2492532ac454d8adf28da2a0a377c41b06b5084639491c8800f001c377864305664be44948643000e0acc05f86830cb235d45868af3157a08444b886711ce525c65538abd151e25c453a8cb71e722962108c6830c860acc55380bf0d0e2b441088a75064225c45478cf10eee21ec969885a92e30c841e0843307ea25c26bac0070c8602fc34182b3125235d432c8acb0ce2213c914516d859e116275ecf8d19e535d6565884f14fa) (ReplayFast.packedGroup 6 0xbac4e387510fd237f455d8ab714262ae47428bcf10f20fd4125865f116e250c1bb865f0bbe040437f852b1739092e7d78c0f0495271e00389c7157a105c69349c79f5e303c17582591b662f3c3d78e0b17322d747c78cdd0dba3ccc7604503800e03fc1ad8291008a0bac73e87f913422aec55b8a1313a6263455f8abd041a1ebc70586d1179e2e6466e85031e66178a4d0c41b1a4d08366078faf089e2f3c2a189a114662c5c5478eb71ef2178c10685e093433ebc60787af1c162d7466e8f8f0dba245679990268dbb3e3c69e87791a1207a4403826305920c8c5af89151ef2146647d8218889f3ebc6078a2f163e2c545468519057d0d6e3ef863906b50a462278291114e1b7497c48a78d7e1e4c9598b788dbb03fc2278291114e001c0a184291fa61b7442789a1040a27341169328934301145a58f228dbb177407f80451f5e303c36882eb141e4bd455384ed0f5e2f3c66e8f330dba178a453c00702862a84453945f1a623afc54448a796162c3c5508a2713422c346138b988523011407f844f05d621746078faf0cd60a4451b8b2115522e5c64786830bc10a4642e82eb01fe0114227866b27320bac07f8045089e001c0a1829110ba19ac3a888a716e63ebc60789c70cbe196c04088cd191f196c1fb8fbb00062e92295c48f0a55271e42e82eb0bba03fc02287511f5e303c4e34b739f5e28bc5528b151d0a0fdc6808b9706ee295c11d810302022e942f08a110b2212f42b88eb310162b3c539831300960e0c14e4a11981e339c59c466b9f5e303c5858a271542309c2f085e5179e19aa453cc0f02a6229c5088b730136282c66b8a0e96e7196c32f8faf181e020459c88cd16e6323c5454b739dd6333c6778f0d049a2e5a508cfaf0bba4b644e3c5e121de271a453cfaf181e289c5508b091512309c77583f70df24dfc3ff93a082a728bc5858aa5151a0fdc5cb8cdf1dd6054c5d28b730bc10a4622792f901fe190c022844f1f5e10a41758fd3179e28445198b0d154e2c5c742941f0522229c32f8b39181e323e1fb8e4e914f0d3c5198faf181e0bac7d088a6852317745e78faf181e0bac75b82909423011432180ff089e10a47e98bcf1f5e303c1758b990f5e3e3c5088c8f069e3c9432f808111fe213c5518eef0ef23742792c7af1f1e2e645ae8c0f0d05323e2ee87af1f1e382c5e78faf181e0bac148865f1672213c55193a914f928466138aa08ff30d0c1ef8c8e889f113c20d8007130e0c2461d938721221eb40228e7d073603fc1758c0f1f5e1fe47928cdd205228dc5878a910cbe196c37d8c591ef2232437c8ad311de177c3e6815d1316284453b50299f1e33747d786d105d631645e785431e67197c45b892f28c21722792c2eb145e2c7c5858b21151a197c32d8f791a222b3c3e68a731e0b34e4759877d1f1934467b78fb88ff303fc0228faf181e113c20d8007130e0c2461d938721221eb473e85e125b21fe496c8b0b16422a3466f8fa1163e303c17591cb0f9a29cc4618f8d1d65113e022841b1cfa10a407f864305d6303c7d78d110f5a0c24848844f0a322f3c5188eb794662c345938b17151e197c9d48b389463303c7d785190df6316437c8bcf0a86197c75b8a3714613ade32f8faf1f1e020459c88ff1f1e177c7d78c0f20d2356c749892715153a4e69e93a919de086228cca2f163e2c5468485189a23106c58dc00710f128c658c8a910c6f3de477a4519963e2c2c58a8a8d0cbe196c5108f7916c5113e2ee863709da113a022c0ff0c860bac56e8ae1008a2ac46fe8c8924ba2b8c1978ae4808b03fc0038b1b028601143ef835b90fa146418092a3104501163218b1b01fe001c0a18add06b6196c0228a310c862a6ca2f8d311d7e2a0a518c64315ca2a6c57089db1436265457187af046f33747dd40458c8603fc58d8a9b000e050c2148add06b6196c50d82eb13b6197c6d188bd15c226542ee808f01262b7c34987e9289e4b244f48d011f762e5c6f4804508ce344411d84eb158a012c739887906020c1c518923d05321dd41c1879b03ee08da739cb6522f52c6e175864301fe2b840038e7d0836146458d8692991f4eb45bc4b1b8c8639f4571841b0a322b943d78e0b158a1bec4c3830918764e1c3e6936c930f106c43c47cd8e76414a349cae115c62b943d78add13b6286c56f877916361b521adc64301fe0bac3498ab11bfa32241ad46938d2603fc3218ae10bba0bac21488828d2703fc3218ae1000e106c28c8ae51cfa2b8c3d786f9083614646478ae48d07131c4c345198fbe21f443b40ff8bba0bac0478093000e217437a8e6906ca1fb46e2902506160c1c28c86890d0e03fc55c8ab71426274c4c68a97157e3a1434184b709ca178432f865b01022ce44af884f0f9a2af436294950ede3f84397877702ea2994403831d16c11a0e215944681ff1fb40038e690616023c1b286890a323714341869301fd393e7428ce68d27196c32f80930bba1fb4185868707ea0bac34980a91749339e8448b94974b196c32f8c0f1f5e42242a588c91672233c477815b13920dd41628d0111c2330a162c3c308660b141d248e19192238402e85cb1e42035c0f48cce972b152c7d98b61078610ca4e4caa915463a145b08cef1a511a4e04985dd0fda0c2c1fa86f505d6023ca1f808b0e36079c4e484b709da1794629869292e3)) (q (ReplayFast.packedGroup 6 0x2b445578a171502422476843af883a05b41d785e90ff312d45d1808c896b190c25a88188bd310748fe80131f4e17a484046ef932a286c4ed8add15b2415c5718ab115ca2b7c5628a830ac61de4278862719e2124c66f8fb2856b0ad49bd8b788583004416046b996322b4c24a92a088ef3e3c62084951b7a3ee425e91b8856b001c43c87eb1b320ad423b8d170e421af486087cd222e12846df4477856a001c43c87eb1b321eb443a839b1b8a190c022885d064e05ac7ca863b18220804a3e885716f220cc23383b905860a84377872f0d724a8423b8a3713ee26c458c8a771522172c24b89011e16035476346ef93ce326a35cc4ed0e5e4a849ff8477004a172c6518f8f1f5a3ebc1ad8f0b01aa017c661892f16b6126c1078d3d11ad0d6ea1286b8864f1fac3d680971766004c00893191fba26fc00d877909e234e440284851e96162c4ec42b5800e21e43f58d990f5a21d46e28045056a345c35e82c102d640f431d8b7908e6214c42b86f105ae0ee2160c6bd012e3fa400990811526006c2cc87231d663d2a15ac0071b32011432181a302d630445bc82c325420ad457293e716310ad695081fb004a06441228d8709de0ad40dc869d036e35c46ca42b59ec61a9c88685991f1a3de4540424595c64c0484a8ade83f72b745a08b0883473fa4009801121024c644df9243003501160038643008a02fc3f68b4e828b1af473240458ff2024c003824503461fa46fe86ef028601142dd8e2307ea0c2c1809253028a2c845bd8a7706ee03d45f185f309ce1434305829923e6479a0a2c9ef000e024c3fc8245034637f43f486ef114e011471183f506160c04929856b028a0b044d4882f06b616ec003814303f60ad45bd8a6506ee03d45f183270be50d6e3218fb121be18a40848be2856b16ec4f4837701ea2f8c2f984e7064e182c53894730732325c53041fb8b762c2c55d837701ea2f8c2f984e7064e182c5398cc114ad051600387e91c46494c183830106160fd42dd8143114e37f4047809303ce1b3415a8fe10eee05d44198e4703ea05140fd92e505d60d6c4e98a13157229fc1bb8b7b0daa4d54120849716be03f487b435ba5ca152c2dd82eb012627a41ba8377006a03d45f185f3096e139c57b850d053229820fdca2706b505160fa932523d20ddc0fd829701ea05142f949ef800e024c3fc8245034637f43f486ef0286229c0228e2307ea0c2c18092530ad621c42dd8643154227bc16089a9105e214c91e8b65195a27ec5f185f101ea4b2c0848629288a086c42b8b7904520dba4fdca97154a16ec0a184b709ce1bfc1238a63064e17cc29280f50212010467d8a4693df2a8c04780930d9a0ad43bb86d7196220cc7238205243a2a640fd829700960e522b5c5bb0c86050c5708b7b14d20ddc07a8be30be6139c193c60b0a1a0a7414c91f30729011600387f9048a068c02287e90c861bbc0a188a715b22bb457a8a9d1bfa2acc5778af107ee0dd42b5823b16f629ac193830110e2214c91e89e7158e16646de849509fe2ef437b8041040a524a4f3ccad16ca39cc6dc851a864f1fa41938b7893531fa443c887110a647d2160c08f0582022a2b5c08f012615ac27546ef800e09140d187e91cd21b143774913955e36f455c4689950236f4545435b93ce2c249bf8a88854f2a6c5508aa31b7a2a62122cdc506b5068e3fc92f90ff2244c00381a31ece22040a185bb011e024c1228b0d154e2c7c55e83f716f629d41ba8377047603d45f185f30ad60804273860b0a1a29641538f19086e2a3c1898299045a087c6b6808a848b1fe448981a3000e091442786888ad7005c2b546898d122a92122cf6711020fd443c884f0f5a050c2dd808f01262a945cc8b8f096e298c5f185f127f2043c09981350489268655083f7156d1a265cc8377096e43c20d1c9130b761fe40478093000e190c73487ed204a0c2c344928d04022f8c2f991f1096e136c31481a325f2272c565940c83471af48bf8833232a068c9704987955e332455c493593f62a62489c7f9008a46aa3fcc9351226001c3fc836506b6268420d8e7d011e024c2a189870b76388c6cc8309060626a49c38d1701164fec5bc83e10f520ba4115874d169636fa4d4c41b1c461eb404980071cfa16ec6cc8365011e1be425b8be30be23f7c0878d870e8a04cc09a8b8f048a29d49a68efb14ed261e00387f91342244c022836506b624d42a1841b1cfa0bac4cc8a1f13be2bcc5428ab315ea3cbc37c90bf1dd2261c1848c3b13522bbc9c387cd158e16645168f6f097e4ba47f38f271a2126a63bc937e926b244c00387f906ca0d6c4d0841b1cfa01145788b0b15762a3471187ad06120c0c04985bb1b322c7c59082eb011e3ba449a8d1701164fec5678599100a1ddc5bc826507c20ba41158a72926b2c844f78a2f13522c5469e84f11442425476c8997198616448898f8c9227190c00387f906ca0d6c4d08e7d008a024c56e8ad915c22b8c5418ab115ca16ec3d78d990df212dc5f180f50f5e1be425b89db14362654175808f1fbe2e3c1bb8ac507fe12fc4678d11122624d24e3c5e50dee0de2281cd0914424e22148cf330d0503fe5db822b00e5011600380ff06b60a44281804524ba229c125d447152d011607f8503000e0d6c1488045157e2aa46fe92f6808b03fc0228503000e0d6c7d78c0f0522) (ReplayFast.packedGroup 6 0xfd420f8191026207ec223882d04960eb41c9831104761c4c38d8e190a1e053ca2a9473253a2a9a0fdc72f242a20b46db8ecc8263272c88581e302622a048db84951515078e4c38abc82633d8c2a58acb15e62a9c5b78b1715a24e8425e8e850632284206dc0071b8a011432182b507ea107409892550d7a21ac042911b0ac605040fd839303c6036c57a8b7f14b5078e02886211eae19240f141fb8c860d0c1ef90c10b82482c1138bb51a360da40158399232e1bc206dc621072607ec06d854b062a26b44f98af314ea2a3c9b7908919be0dd47d582430a2d036e1c980510c422acc5bf8377149203d48a78f5723d6036c0f143158736152c1938a89150226145309089062a34da193c54b00a20c9c03d87b50632201c405843717d21dec3be81b91eae314c5b088f306b616640e48a4a86b732dc0e643278a9601442a18f63064e0c846608ea9086e2fa41e581b903823d5c59c8c5314962d843bd8d36864f152c5358a671302422466f8b3920322d8424885c883f7265450d89db15ba2b645718ab126022b145418a691d66189c66f8d370f6a230c3bd8b6282831c8c9e04131856a10740038dc5008a07ec09887eb001e0c9a098c643008a001c6e282b507ea10740fd84b509da0e6c0988141146e27dc4d88b0f157e2c9c58c8a7712ea158c684908913b23424510837504864dda0a0c5e9000e371415a841d03f604c4321804507ea12d41cd835b069e05045158b17134a2ae453890891a720c56754877b0efa11620a0c34f07ea0e6c7c787f90ac613640a089ad13e62c3455e8a751db2422469c8785062905061ef83431a7a425427882050b16121468d8369225204f40a0851c86b7001c6e282b5083a07ec09885e907ea4ffc1ad89eb1612269455c8a711516189c4618eb306ea337c377435b8bd2001c6e282b5083a07ec0988643008a0fd425a93ff181e328c277835b28ca3ebc35c8f7926822af453a940106ea0f2c377c2431f1917a60038dc5056a10740fd81310c8601141fa84b5073617a451b89f713622c3c57a8abf164e2c6453b8d0921123cec377834f13b30c544d4c781114d0c569738459062a10ca4bac41d23fa39b2377cb270ea647122f4c0071b8a0ad420e81fb0262190c02283f5096a13b41cd86f50dde0d3c2f4931915de28ac4f58b1716122ae453891ff0ac651943da8ea917d210dc8f180810d3a2484406877d07a117a6377834f000e371415a841d03f604c4321804507ea12d41cd87f90bd226b45198abd14ea42247548e8508b21e14453d00d0dad17a626c83df068634f42788205090a346c1b4839901ba17a23fcc41d07ea0e6c7c091fd001e004c7a58925211225444df8ea91d0a45b469e46ef800e371415a841d03f604c4321804507ea12d48a086ef26322bbc4f58b17134a2ae45388a8b0ac6422466f87b51186145c1ba46ef87ea13bc2b186b915e64d0455e8a75151e422466f83cb1daa234c4d346b989e2121435c85c3069605b45c646b989b217a62f486c918d61c6a2f4d045167d13be20e91fd001e004c5068f4b1f7e26fa098c045000e190c39790cb010e04c426c89a9105a279c62444b58736265450d8add20ae2b8c5588ae515be1de469e900d096a0d3c4538a6906423aa46798be90b2e116225ad35906ea08ec88341fb856a10740038dc5008a07ec3d687eb0517003c0d141fb800e371432181fb13b22a4c32180071b8a07ec4ec82b5083a011414590cb026227bc4fd808d0d9239548f783af9712346a145c64313b20f7c1a18621008a1d3c14583bb1c0a346c4ba836883f7190c15a841d07ea001c6e280450dde1ae432180071b8a07ec02282b507ea10746c3910b1f1e3d8c1d7931915de2c5c4d28acd1516158c31394651a210ebe32180071b8a011415a83f5083a1bbc8858f6303f60ebc05485e925410ebe20e80071b8a01140d183af096a1fe49ec920a896b20c41a484b501190ebe0228633075d07ee0038dc50c8613bc4ec81fb15272c645698a2d892a2ef42e68205018a346a0fdc00709de0d0c0fd8045056a1074865813113de27ec04686c927c127ee00a85c302da096c31d947d0e3127be32180071b8a276409889a9241602345d3816d0c8e08a4837926d12eb0e0c062897493b32b745718ab115ca2b7c5628779114e34dc53444ef83f60ad420e83f5000e371432180450dde13bc3218045000e371415a83f5083a1bbc32481e30c42442c4ec805107263d5c9ae929728121de4664936914cd276620e90cb07ea27644d4920b0c7651f4635871893531b244d449d9883a432c098816d075e023441689a984aa39520fdc6430c420ad420e80071b8a01143a781fb06860f7c453828b0776381468d8369018a0e0c4ba8b191a062b4a4bad10b1a3a41044c38cc9158e25d4525428b868605940b681e3237e0a2c146836b1eae50b2453c3df06862b7456c8ae315622b9456f8d3d040a0ec668d8369018a0e0c4ba8a4c83f7001c6e2874f0c86188415a841d07ea011437784ef03f620b441885c10b86044c70782550e3612dc9ec81651bb60ec40f18203040a0a2c0a5940d1a7a5022277cb270ea64f3a0fdc643008a001c6e282b507ea107437783af0c764f645bc864724064a84161853d271e00940fd8563015213bc7b185e915de28ac58b8ab9159a422432f87b5103312445b145e9892a)))) (q (q (q (ReplayFast.packedGroup 6 0x36c00181e3003a150c14582bf28ca303c3e280d7157e284c6d8929f167229fc2818ab881af0afca328c0f0c86035c37d8cdd171e4ef41cd8a3714ee2ce45cf8b9d11d60ddc05483f502ba2a441a183df212230446a9817c82bb3de40ae898a81af4ef451b820b15220d0c1ef8a3704162a4415f9465181e271c3ab875501f6296c06b82470dee2e7c53b846f0706123c1b4822d1631035e08080fb119e236c60786ff098e13042ef8a191f4207bc06b8eed11b9082e15f9465181e3de44e38757041609341b98f708417303c37f85df0415078e9de8b20803b190c57293bd1a29000e06d8643003a2b8c4d689f314662c345798abd163e519415f81e3154e0fdc11b8d0106ea3eec469908903f6000c47042bf899228920f1c39b163e2af4586885d03c60ad612783fd06e9078ea328a3313e6395a00ec0db0c86007496281e3051609646d9820d8f5e3e3c5e78cdd16ba382c6079465049e2e7c59c85e311f63ccc3bc8d3d275237420f1c9951436276c56e8ae115362ac43d7823700fe196c496401d8ff6036c3218045000e007456c8f2f15e22e3c5358b5d049e078c2b1820d150a0ad411683ae856b2e643fd8aef23721de469e8cc9091e3744265893911fd083655987fb1e5e2bc4576864315b2032c6ad89df143e2664774814f1e19078e3f982ed22b5053e0e083ff06ee067435040cb863e1df4403401d803a1fec06d8643029e1b44106828b0a86032c55d8a13244e1ebc62c8cdd16ba2f3c1278f330a09032e3218c5d041a150c06587af18b22f3c0f140cb8c8631741068543069e0e6c3fd8045000e28bc06594650ac60ad41609089057e1dec3be84591f6610ca160c3df06860fd41608c1102ea071c841816d215208b48df42b5a8ca28bc1ef8343069e0e6c00387ad0f6a2ce46d1891d117a21e41fa9089056a3aa466083d105a60c6c69b8046856b29cc116836916fe0e0c52b429196963152106c3df06862b745708ab116ba4db411683b0829f00741a787fb01b6190c21d828b181e053c55d8ab90f5e2d7412786dc829f190c1a787fb0876053c2b18c0f0a86083470581e38f5e3e3c5ae8cdd173251948348d5b049e1a0c59c81e31e65083658a8d3d040a0eba0a7cc0f0ff6150c02280070fe6032c17687af17322d745e793191f1e1a0c5c78d5b049e053c7a681e391f63a4a00ec0db03c61b441068c0f0516150c00e8abb1426382c3d78cdd16ba2f3c127891481971fcc17680a2803b036c00381e3041a150c1458c0f0da2011415a8563003a3e3c06582f1151a382c5cc8cdd16ba093c14842f18ac642247c78c0f28ca344415f90190ef63ecc02f880b086e24bc34e85c9177e5182065cf8f181e51941608f790b962a340658cdd173a2d72160cf8f181e51941fe8b39057e1dec75042bf9f1e303c403880521163eca00ec007008a036c0f186d1041a0a2c2a182b50ac6303c3fd87ad0f5e1ed45bb8a2f19be3de46d18bdf0ea60afc43c83f506ea40641288f8d003a1a9c218880c857f230c75e42b5981e1fec3f982ed0022003c00980a3141a254470587af173233745ae8bcf049e0c42106c7fb0c86265450d8ae115621ebc5cc8cdd20d22d7466f936b099229a45ce80a925861f320f1c6430ff6036c15a82bf1576078c10642bf8c860a2c2a18c5d008a001c1608563057e0bc47c782fb162a2a2c7058b9919ba2d741fe8311973e249a17dc7fb0ef23324403831914620e82178c2fb0f5e113a15fc54b029e51e458a414f8a9642241cd8d3d1a12053c806807b0cbe0afc97342c18ff61fcc16082ed883a21e2160d31901462834a328a210f5e3de403442b58ff62b84558869303c71ebc9ca40db808a001c06d888110ea30b420a841903c5092e7c6880a84332fa45ca41318f6a3a7a06dc0db000e371497c82b50262511a0f5c77d063a201a0c5c8cf16b604044c7413181b604c400380451b8a47b40c5824b056a0fdc5cb823b03d61eb40a092ed172e0644844884f04310ad606d82b5152d062e35e800f002202140c587ad0e420b0215ac04501b6001c8f689e303222a9c4e789891542092c09882b521120dd411d814114c6090c0f587ad1e0907ae34385c103d50ad635e83f510f21eb40a08a631a7216c43bb87211905092e32180db139507ae022800710f245fc223413181b6001c6e292f90c86036c00391ed1b8a011409889cb03c606440f589f314662c345798aa7157a2c5c1fb8e8506ea0bb4844823b03f611dc568821900961cbc1c1915684332af41fb89f3135a29d4a008ea9048616720fdc3f711a63cec50841eb9e0e011400391ed03c60644098834f03f61eb446287791a7a13c484a8f8f051609644038d390b220b2418c8da3116e23f44a1821908d607ac3ac41fb808a001c8f681e310f223141fa819105160964962814f9a7a40343bc86db1a12152c844806916c21ed479d8b388263190c00391ed008a4b944e5814f0f5a04c40f18191075a07ec5538abd07824d04397824a83f73c1c77481fb20320ad2125c24b25ca3ba40fd9019056a2a9c17689cd27420dd40258205062639d215ac25905162314034c779212a01a440341fb93424a0414581fb07ee2a9a145c037006617944ef41fb8ef24254510880705e23e320f1c00f002651d2098c9cb03c60a2c0c8813107ee24d4553414f8c86272c022800710f2) (ReplayFast.packedGroup 6 0x1e6c15883e11a862d6406c8e390fdd02be00185bb008a001c6cc80af01b310748fe80130fdd02be00380450006388c03387f301b205ac43a85bb10a63664704863b11ea2de442b83b905ae1bc4150947d17f2042c07a85270c8630443d6820b015e150c9ab8f310eb21de47e6942481b32f0c5d98be2815f001c00185bb1b32011471180670fe6382443a864320ae2b940b58c110c7651f45bc88f510ae214c5fc85f1077203d408582d706f218a4378823b179a47da042c6730b9100760fc825a8007001c0018085003a1f9c6fe9436803b00740428a9d0006001c057925d0d7e2acc5cb823b01b2050c1cf8d311d7e2a1206cce370fc2494c34340af810a007454e804522b6190c56c8003000e4f5457a8aed15de054c0a18af1015e0fd420c902124a63f0c55984eb16fa2b1ca2c89e7150a0b144358ec2815f0074577800700060214576804522b6190c9ea8af502a62bc40a18a9d15b237f455983f71f8602bc2758b7d158e51644f38a851d8607bc416885301b107be93e85c30c622752057c8790f5a1be425b80ae82a72a7471b87e10d8a10649298ab3172e08ec38d871309ca1cbc17d8d7481b34ac45bc401d8006001c9ea80850c8601140f787ad0fc2050c00e925d0d7e1e4c6988e3f0dd602f42428ff909421dcc06c81910b922b846ad81fa803b000c6fe8003000e4f540f787e1010a0b0414581430f5a1d4442e801c815f2d2c4fe401d981e0074a3282ed02a6284c55f8abb15720afc6ad8cdd0df6093c5cf8e85015d054e607801d05da51941fb8b970a960a4c0a9824904b1054e5908b7302a50bb6a328a0f154a2a5c15f8cdd1dce3692160c6430fc21eb44ca8a1b13b62a6c57086f9099208dc6fe8ab083df02140018045000e2c6c92981ef0582050c27582ed0d7e34fa176c6430006001c9ea8085028637f40229021058a0fd442e801d05da2afc55d8ab9283e2abc5bd89e714c90bb642e8643010a000c0038dfd27aa0074022841f204231f418a8c0f0516050c162819124a60fd43a890890a960bb41ba829306210c565c4918c8623011420f81911642303c12c81e70492450c0a9401d803a2c2a176caa1154a2aa455182bf283e3a147d98a9913ce39cc531804126e50b060428003008a1b1416087931a7e00ac9ed42c1800607bc0038b1b1bfa0114042841f034e31f492983f50d8a06446fe82c1156e2ae41ba82ed18cd0bee3b0927c85db284c4c689d306ea0ddc5bf823b0202292438d84b709ca142c28785e10e5e052432d8a65018a08fc1218fc50b990b0636290a10d8a001c6fe93d505820bb45cb83770476040438d84b709ca17843978ba5122e090c469843714ee0bc634e880a85db06441768c6b08550bb65518e851552152c1459089181e12dc27285e10bca36f4397865b01f604045318fb3174a272445d42c195423c3c680823b14a61c6c272850b0a1e352a0f7c00700062c6c6fe8045010a107c81082c50a4e064492983f527aa190c4ca8a1b15ba2ac454d82c1028613ac5708b9706ee37a4127824d0202220c50c865b173e11bc242928303dd0b163b0863a8583107c0d38c7d0d8a0b043c993dd005634fa160c6c50c862a6c558944f172e08ec38d871309ca142c287872f02924fac494835f0ec22dd2149c2bf181e3b9c1ba8237049e1bdc64785e082af48740ab401d956e268400e866a84b3303c5178abb154a4c8458a90891d0a4e741bb81011162036c477815b058907ee293899514362b745588ae115360fdc1ba8de906ee093c08088831432196c691846f090a3a940f7cadf13ce122456240d98526278c82b800f00223fa40518097003624940178951211234045cb8377057e51941278101046e23840fd4085800601140038151010a456c20e80d882a31f9c0f7887081b300a443c915b01b205ac999811901121d9c61d4085800605443f387ad000e0114042839b0ea221741458259083a0bb40514259800e0114042839b0ea2217443a82c104b20bb67f4800f0026004415f946512a21bec1278e568583028c12cc0d902d64ccc0448b7910ae30920a8c0031ca6001c176800302a20114607828b07361d4442e887910e20fd412c81ef1f4e3fa48fe800f00263a1415f8951119a36944a084c70a5509661768085014607be29b8b7910a60ac43b84151808a001c32181510fce2c4482b80d902d64ccc4b7808910ae367408c4151800e011432182ed10f221c482b85371762482c31d88531c29021671b87e10d8a107443880850a6e4fb49f78150831714a4a3140db918e330c456818b02023f6200ec24f06e9000e00380030416007464492f8803b001c001820b2356190c02280db000e000c92e88810ff6417410581ef0ac610a47e9825910ea0fd451989ad110221c43d6801c84b34bcc12c820d051f1f14197420b91023c5a0f7d15b0146415c7f48011001e004c979820d137d078e5f48d0a82fb476c5bc8853085a17220aec2d70579035e116838306d1007666e91b28007036c3218045000e000c00e8ae3135a27cc5198b0d15e62af45938b1f1b6218e45478f79057e4ef4553815d172e341458b824f051d0076001801d15ea4ef4962401d8006036c06b80070286007402282591b66303c1459465201e36c44278a0f14fa05747838ee91dea2a8a0aed3531b6221f4a24882d00ce37ac43840d7808a)) (q (ReplayFast.packedGroup 6 0x68c10d86590431086e00188a324aa481a105c1a3000605a432c820b043319bc4b6865900062c944dc8a3f15f241fc6bc420b8c861964001820b0bba25b432c8003164a2ba44dc8a3f16562b0c58e8b1323f641fc696420b92da2c9457489ff16562c4c1068af884031a0426d9366834718fc0d181fb8006481a0fcd209165507be0e08c4f19c5068e00188a31692000c3178b7900c20b6c1dd901b07724044212925b1c9105fe5749323163905a68fc8b2e82c31e4470d882282af08bc37641558026483a0a8c7231fdd04d6009800f002226fa099d271183903663f68870800718fc00140af8d7a4652034d1091ef23a1415f946516c501160e9927e806f1cb46954007a4e64c7a001c643000602fc003887b169e21d43f08069008a02bc01b40458e3e1af4646864700c231a201bc069006e190c00180bf000e21ec6168dc5008a20c42e085c301122ebc3238133248a16bc7ff80d882672de41f78d5c81b3190c00180bf000e21ec43a8069192a01142e185c1011200dc5d78051105a069c0d883f50c9203c49c08391029220f46358716808b001c001887b10ea01a40d68c95006e190c05f8b4f0fc21eb46168dc5056601149288deb0c762de481d8b6507de03646998ffe81b3272c0f78d8725d60364311883f0e5a213c7cb40d9870e2e241b84069806e190c00180bf000e2d3c3f087ad10f630b46e282b3008a003c03280111fba099c0d1872b1ce61c5c4168c5e806f190c00182b3096e001c5fd887b10ea02fc5a787e1176602bc0d69491185a17042728ef7006e4b044278af31a022af201bca9d19ea291a015c7a1104900a635e871d0e21000e014925d006e000c00380691a7600aa034cfdb02a900ae01480370006001c04885bb008a345c06c8be30be203d4015860b014e329c6e78f008057000c00385bb006e00a406c85f117c603d40228d1700d249745d0864302ae04cc09a810926f202342998b3d276e12140158d190b924b6a06cc5bb0b0a15f49db8e2280d3138c3f59192805300dc0018007008a01a4606802902a237f4810406980d200dc00180071742024402280d91fb63d9c8728e2281b301a401b8091000616ec00380d92776055e32186291389036601b800301b2182c63a40d9800e00dc0018ba100d2190c06c815707ea05846ca8be282c3190c0038ba1221612dca068169173250420abc0370006001c5d080690e8a082c2dd80451c461eb42c294570df62f8c2f88b8f04762de40998135025649bc8ab86e514ea4fc453840d995c62b8457287af048901a6001803709c62f8c07a8dcf1fc500de0348007008a000c2dd815301b205840a1803724a606c45f185f316f2139c280942b000e000c2dd804502a601a406c803724a605840d88be309ce080425b841902ae1eb412d4157800e011400185bb02a600dc0b0806916f21e6c778825f02fe106406c925303622f8c27382010be606b442e86430bba06449ea814307ea12dc161850d02ae0c5493e415798a60e548f391e903f249248ab87b90f764e640ab92f3116e254c336869f1002078c7c68eeb14fd05fe00180070b7601140a980370362106403480d924a605845f184e70402190c62993d5096e0fd40c88a1b13b62b7454d8ae115622b9456f817f0ad6293446987b9103a0c4c10c8b38806f001c022800300d203640b081430b76054c32188751bfa214c01b86bf1a620e7c71f86eb1c3a080425081f50fde3904324810d246905a65908bd7162900de0b08069000e4f5432180030b76388c43a88530f5a37f402280d902a606440b491911ed22fe42f8853916ca32b407a810b00760964314944516f2215c161821d25ca4924798821b0626202c0fd81f9006e0ddc6828379049e50cc66a8a7e82d3058403480070006388c3d68dfd008a03642dd8153096e05a4269820104b707e412cc5bb24fa391c3b2942f0fdd0806085907c83f307e437c81fba64247a20fcc6f9154905a60b080690c86000c71187ad000e4f5425b817f1bfa21d402280d9028616ec0a990df1f620684273862902d2005c00c8b7910a6097c8888e1d017a0b541a681f90d660cac0fd8dbd1f9507ee2d58b0a83f30e0c14b417f8df22b820b0c007008a000c03480d927aa16ec0a981910bba190c71b87e10d8a4cec1fa9253083206c40d38be30be62de4324864710a62da425b84db05863f842578e1d24fa4f743f78629054202a405a811525c209840b0816903f605fc0fc94110a964b94161868907823bac1d2815b0b9223bc7d688b483f72adc4898abe83f3152c0bf81f913ee2b4c58c8e8d0b1a36d20fcc54b0d123d8c1e08eeb27420e9418c880102b61a7c4778573119105fea028b0882d30a9c554416195ba2a6c5588ae515be525c5628a8319ae165447b84fc80d3001c00180450b76054c03480af8b7606c40d6949117c501a602280031c46001c03387f310ea22043d680af0b76054c3218069251a08045f185f302fe05a40b084b709b61c348b7862903f203c4970814103de213ca0641f9868a38720f7caa1154e2aa45519243153101a60f780450006388c00380670fe621d444087ad015e16ec0a981910c8613847b48bf90be223d407a810b0c522de4a3f82c300d23414a23406998a62a844e78aa715522a5c5238aa303924e1403441ef815e190c4e54153801e162206cc5bb16f2) (ReplayFast.packedGroup 6 0x11e414a830d060a1dd4903410780960e2401d814d01ba03a41b6825309ea0fa464085f7074201cc114912f237e3f94417833328c61cbc12f830d060a0c2c3a082e910f2012c12f830d060a024c7f0855b1976031421494630e7607e42e6828e807704ac08983590212042c1b682530076134c2de8fdf0256041c0d8874307a2044c1ac836d0212094c01d84d30b7a10b41f4810b009610ec5e18695065a2264945443b812615e412f851d225e1274039442d87d222042f8885b0cf20e562b0865686db0e24072814383ae312a089c12b0712050c87580e906da074c2ed81130aba10ea0a1c12b0712012c0a18f57022604941ca43d1800601aa0a1c1b1020e04ac1c481d30366312c06285cb019e050c56d428f95b22b84572828f15b90e8624e85590a39094e10f834507d246fa0d8c10702560e2402581b10122042c0e9944321d6094c00c8a3884a704ac1c481b103a6312c072810b020e012c048909715aa08a42ac8072836304ac1c481b107a2094c5e184d7088d094e09583d1020e0e24025832d28c60a7410f83a10212134c2f685ef0fdd06c6083812b0712012c07480dd01ca049412992cb03621484269811284a7006410f905b04a6004408984d7146906c6965849d228e01cc199842c820f04ac1c4804b0e5e33dc1b08107178613641e885230a4203a406e92cb0af612841e38c2b0225041e3978389009633dc09581070362074c0448c4b09aa039429185210aae04be8a393c900e504ae095809107d204ba095c3890256182c223c39502250d8612b832d053904be09583610e5e0e240258cf7025e0dc420f8bc3020e06c4044915508b613541398716873f167c28f436186c20e24095860b025e0fa4440845f0832520c0894361871204ac1b083e906e10d861c4812b0c16113c1cf914718fe0d1c08981b11bae0a1c1b08446889f20bc63f439f843e0e7c01d860b02560e2402583e918fe20c408981b11bae0a1c1b09198873f04ac1cf44478c1646bc10f8229045a04ac09786150c360e240259147083e10b419c8e73088e147c24284b3002e044c04881b10fee117c9508c1110a60aea223c60b0c3616bc048811308770d1c92c442d8baa107e049808f065a0a74041845a87a30e240258c4b0a4614840eb8557075f451c8c4807286c30e2402583610212135c269810b007631c45e143618712012c1b0829d28c607c41d0c25f0126023c1d0436187120ce4196836108a60dc48d293e9040a0ebc4188347068638f401f847909a237543fb8e6303f22bf41d8cd3d25f10d861c4804b075e0d1c1a28ad502260d840d881d308bd0ebe1c48c7e875b000c3488876874313ac00b8112873f0e241cac34718fd0e4e35e87210dd50d7e2bd85870d750d6e34d8af91cfe32e2197c3e91126216a195cb07165e10a453d8ae9163a2b5c34d813f1b221b141328dbd0f5a12dc3b7876d0e361d847b5853924fa0192193c89110b60c6e3278f5c862b0c447c180be86230e2c5838385071e2a545618a5f15d203cc9208aac85f746c4449927b0c8602fc5748c0924ad0bb65618a5f287a0b1632180f285830acc583429384a2241448488a90102196c26185e084cf07fc4178a050ede15543ba4259817e2a7a10cc003153d083635f8eff0de208bc1138f1f0aa601ca105c643153d08069fa915e83474c2c3e0884d262d05f609385f682d3082c0b481a313ba190c0b481a30cb2086412c817d2412212c6f98ad114ea08043e0908e82fb096432c8219000627fc5958b1315d22b5c133817d00d62c945c786fb041a29ec11d8af917ce1a14340832d22d105f6001817d15d1099e0018ad720fe2c940bec72102f9096612c86590432482442592d9135a2b4410087c124c62c7c1fa8d7915e61a143408b9b0269080632c80030d7a1c841008e4904ce2bca12cc659043210a400189ff16562c4c5748a9515ae0a4c59287c50d3e1a842c88cb704b10a4e00186590d7a1c841008e4915f2099e9af85e1096e1c42100c0030401096ea328af884b30844504824b81aa05e41aa4219800613b410c884b268908664558b128423065c7ba41698346000c31f821102d2000c9238643000601ac214865904321f044258ae3135a27cc5198b0d03f22c7c1ec8b8f1af229d457986850d0243fc37d9263026a08ec1fa840d065a092c547837d0686304422d829d18fe04dc6f7424b9db24d547bc8b5f049508660018b2513fe2cac58983a715d241fc5c7877909da1be41068d3d212a16447d491fb100e123c16483231bda132a108c1a30c86082c108800304321a04342884b03f204d42088b9a8437359453a42118006086434086850b7619645958b1d16262ba48b48d3d040a47ec6848485091e05fc26d821b152a0fa41088a7b04b22de41ea920684b32c745958d3d040a2c4c51f89ff1b2e156c12c8a5f187e25f405490ad240d096626d860b1e2a0dfc28e812706e1086e68482eb0ef228fc4dc842914423efc53d872f065a3f5ca3187ad14be201c61f8b5e843310a432c92d9043248244258ae3161a2c5c579940f213e34d408192ef04362a3c1bf824586862e2463f421b9ffa26b47bc821b0f0a2d844d388f31e79086e86e9009134d08664ff8b2b163a2ba457c91fb1a7a178c96682050202086454a8fe5240d08667bc899684172c9c001884b165d068e00181690416))) (q (q (ReplayFast.packedGroup 6 0x28346ab90028bd7190c05f45e98022004c00785eb0022003c00985c712c6000c07992fb12cd17568b485ab800637022d3c06d05623f822cfc8971969167642581348b2b16ec3f7458d80260044007800322d2025c200865925fa219c4d9800322d2212c09a93a502a91626200837710ce03d432c86f9096e17da2b5c4c118650f1e30184db0bed0c3626d8a35078e006423a8e3b0e2e2d0c1868f528a4743642bd85228aaf17bc0d992948a671df47bd452d8d7a3a8c295cb8b0e2d14a678a8f2d0216458a28fc3e90f3a3b3a28bc55d06de49cc2ec86568a1f06240ef450d818a03a4935450b80c2063c36586f10aba11cc31580728a0b288c0018a3e8a072b0c0018ab48a030f144b844ef82b21db2275cac9092a2bf2273c6c708e241aa25ac00315f511de1a1888f07be216c60f9273030a42d2227c3bb076a06b482544099fe6102495544479c562baa1b6c40906e907f62ae8072821b127462180911cf503b62ff85b3095e21ec44881fd108a487c5f5810d089e0db4329864310ae03b441786c50d8e1b2422a85db25964a9c5dc84e30d2a115c90340ed8bfe16cc4198447077a1a540d985f509c212c42ed80b501d9111e2ff85b3227e2ee427080bb096203b21b6c1fd095e043435e8d8d10a630e2086c5ff03fa487c257889310f60db422384ab094a127405385b31b1a215c429822b283a1bb46988e5f105e043490393512705111e0fe84af1b1a214c4b4436d8bfe07f45f5921f095e2244449887b08ee16cc1b685db0c8603b43298d8d1eca005400b80b1016a4a9c5dc883302b21964367934b1b090db60fe921f0bfe2fac2578477088e0e9c5e384d710f62ee444886430d2a06bc21184a7093e224c1b6911905760eda1b6cbb90cb2334c1b6447f909a2aa46198aa4888f190c0fe921f0bfe2fac25784770caa0e9c253847f1bfe029c24f889310f601cc223810d0176003c25a885726a21082223c0a701ea21ec44985ff0b66397c42b84d1088d12d607a887b112602ec17a84478976111a23fc0f510f6224444986590366043c34a809310ae10946ec8cd3088f2b0c6828aac874f17fc23f846e83fb12bc23b87390e861cb40fe918b1b1a21ec44888930bfe16cc22385f50be204240858659096a25b41d344bda17a0dda25ac64300da2d1c73786950afe4d2c25a444780e221ec44885ff0b6606847e384470c86214c25e84e709ca0e9a273d2a5253211f472f44e590962c0226cc401156913461a493b8897b190c43d84bb160d12d62d98a29254a397a0fec72d095e20e43a1889110f611dc2ff85b3096a11bc3218d8d10ae214c6fa92af105e07f45dc85f51c9606843b6920683fb12d46c6872d0bfe1d0c23784af1072215c957882f045216cc02781fd1bea3884449887b08ee329c04781b304be44fc14a84b7276638a425dc84d041512d639687430e7211fe23f849c89674abc039449d8bfe16cc24e44af8bfe16cc6dd8ecb1086391439c872d070a11bc23f849d9f9e2ee223fc47f012206cc621913e88ff043c00b8653096111de39f888f1d9511be2d985db01da02c400b8bb9261e17d2227d01717b2366c08686430d2a39e42c3827d22a1111e30b85b91df910ee3c190cc885b1e6c4cf4427817e2c1a20fccc716490ec63ce91a886db3e7c55642bb86964f0a129c4bb097e2cea0fcc469099506c636b880721c20b2413191608317143c028413b90b60f844cf413980c244ea097c72d108104ae2e68ae8820f01cc6058e028077062c0958073020e0e24025872f19ee0d842ac803b01ba13d426a849d0a3d04ae083872f0255041e0c581070c2a0e24025836d02721cec28a850b03620ebc03980dd027644bc12989f5025d06c61f48389036231fc9f4834709ea154c1d041b187d20e2406e813b04a613d40d8832d08b60c2c18783070822105c14a820503f21b2c7f041b181ba094c27a813b07d20e240d882bb06d220bc4188e8a85770a3c04887f700e20814143845b082607e45a3852f057507e60fc83b1243506c606e825309ea04ec1f48389002614b41d09331050e06c422d43a1905e20c424141b1818a0fa41c4828708ca220421385cb019d04e60c581070c2a0e24025813906660cb4039803b01ba094c27a8559093a355428f847b036220ca147c8810832117a0d8c36315a900ee1f4803b0712012c63f8e5b27d20d1c0e9828f09e904e60c5803b0712012c14e83a118fe396c09c882f0686074c0d8830d060a3f8490343a1a8c6087c1c4804b053a0fa4083813b083e097a1cfc0dd09e90db60c581070c2a186c3a08c89183e401c2ac8656851f127400984d1073d06c6083860b0c3604e4049830d0616044c43c418b80760e2407281d71cb504e61c4804b03160a72095c2290666518a083c03b16ce074c0258389029a0374074836d19020fa412984f5020e04ac1d0807304520ccca3191bf0e5e1d0c21d883107a2044c21686948257134c26881138d22000c34b410780960e2401d814d01ba03a41b6825309ea320408384d50226000c2d38b7900d608a456a41138076012c1c4814d01ba03a41b6825309ea2d9c0e984d100260fa408984170896104459a9206822700ec0258389029a0374074836d04a613d423e847b08fe012c1c4803b029a0374074836d04a613d45b381d309a2004c19683e9027222046bd8c1108fa) (ReplayFast.packedGroup 6 0x2cd209ac77116da209c24085a50a7502e63b787710c9e1b2c29d40b7a44221cc2c38874816336342e99126800f0f7c1a184491122224c43d888f000e005400b82770dea02e416980b10b72038c211836b1376413441c883b00e2176ca0184b102ce40ac0498424816302e4169844904ee1bd41a6800710f6224c448813506860f7c27a942d016e02c49a88833055a10940488457232217cc3048fb08183125452540b984ee1bd41a68007002a1124447887b1126224409a834307be144c228804d017203049a88c150b1a1e4c35f8c57002e02dc1b5883910761094375809120563262060c34d08a202e42248891026a21ec13b86f51cfe0f7c1a18513009a001c447889302c602cc060836b107220ec32b85590aba149462b896d267102e609a83df0686144c0268451069a001c00a8449112216fc4198c570b1a058c05c80b306d6346c41c883b0dc6195c2ac8525234516361ef847d170509de1a68007068609dc2df88330b1a1af457f458d84ee0d0c00385bf10660d3400a8449112204d41ef842309ea50b4070858d17061b1457f458d80e2195a27ac34d000e0054224889106860f7c4dd847d80e201b432b442385a6001c2df834d089221ec449889106860f7c6be85ff01da108c87d84250776024c05c8bc484ef0d3413b8aea88a3001c1ef8d7d045e363213bc1350892224443d8277069b112443d82c485a7001c00a834307be3044059926f13750ab6575827795f62c1c4d78a5081df219c3db8b0281d7139458340a581d62d1a003c449111e21ec4498891026a0d0c1ef8853058a306c0038d8d0caa37d432982b105ae0ab4026836906de145c169883b0ba60d34419809108ae029423e86c70b5e44fc28e8e7f239e09dc2728b2f28a62be2003c00703e60b5c16980ef031a11441b586c11072429c37540ef85a603bc039836b1376157441c9434889313d42248003058913d61ef885b0ac2025c1a1801508a22cd40398ff101664322228c06d031a26ea224c3df10b6158404b834318360b6c6c68073000e06340f989ba826b0d0c1ef838720720da41b582b301ca037408c82d700e604d40a9c56110b504d61a183df070e0dac06e836920720acc072811903e60b4c16b80731122224c43d813502a639fc1a6808f057a2d1c29786cb0eda1eb41f6c4d910cd0d361a1817126a2109460a42d3811a022c04485e882a70d0c1c3836b01ba039481c82b30c1a054c04680890d2a4d220a9c3430b7a20cc4ae86cb021605c45c1411986860f7c08c413590f60e1c1ef90390581029644980a51569046688e9090814b224c32180a481e339e486c40a585662ad204bc34307be216c5e98c0b0f5206149398227170500fe0018afe8073221c5208b530b5610646a3401b8cf204ca009c3ef10b50046566877915a1003e2ea80130022003c4d5800f0026004401f809709ea283400d8f4b007225ac10a8951124a0e6c03540a386ae0d4c0bd82d3123d01ae1a986d70db20d5c0bd82d321b500e64258135001e0a6c05180a50036004c008803f012e13d4506885d00722f0c1f6823d12ce0f645e989630232190c324844508962744078814728e100fe14d80a30022004c007803f0b3a1b141a6842900260044007815300d6258c31f8fe8869b1eb4967429b8b5645a400d8f4b171e21845bd4155848e372a032c7930d7e3dfa01ec7230d7a1c5a00dc01b0ba900be216813a80370a6c7f4801b007a028c017815500260044007884d205e259a017c0970802004c008800f12a200bc3db815306ee067437c86fb0ade177c12788b2807b006c032803d0b3a004c008800f007e1b14967403d90ba109401e80130022003c38187f5109a259c08c8962807b21740088013001e00f2032c0110026003c01f80650bde167214dc29b10c2006c1ba884b026a003c008801312c60d3401f8065136605542f780a30dee16342f08594869b217c14dc01b00d6054e6b5809680d7004c008800f0cb219748ad89630b76054a00dc00f0026004427a8013001e004484c8fe90b5645a414d8963007e01941a68449026a01ac2f786c5003626bc8ad401b8022003c009801b21323fa42d59169085209844a8892500ca16ec5e687ef007a420432c8723189a166484f896b038a4ba44058ed916bd01ae2f485ab00260044007806b16f20ccc32185ed13a111262d5884b22d10d362d591690026003c0088963002600440078c891366006a14dca0d001e0044009803917860194801829b07120efc1a98355040a031414a8451028d0a6e0088013001e0d348018389141a258c2d591690072019414d884d12ce0ed42248b78853742647f485ab22d20a6c33182110d410a6e2d583f5001e0044009896321323fa48b4829b10ce196432e85958b2a456a14dc5ab22d2212c2f4837520060e2400780110026258c4a88039005e019442f88d30c42020414d895f0bc21bdc4d987ca8c4316ac8b480130022003c01c80650f8e1ef4051919d02a90a6e469837506ee09847468da3000202ac5ef835704a2081437a806b0535112619982d705290d368018389001e004400989630b5645a44178449069a04642ce44498bd216ac8b480130022003c01c8065109604d48248e9513a211242f6829507a21cbc391820521022ef44b545ef8e521c522f6c0130022003c01c8065053a0a641be8389040a)) (q (ReplayFast.packedGroup 6 0x4ca3e9ca85150e19740018a9480cb01943e9402d871a00b214fc6bd053d2166700833e909303c486c85f10bee024484d40af89c202ba41ec3f7153d20ee4f48afe90730e0489a483787d2307c3d2881b262a38c2413cead10b508c63618230904b1af46d0467f868a0d1c044467d863621fc224420d800621fc32b4009812e1e4c5e98009031e0832224c44910b5055e3d48156890319f433f401b917e44f4302867900361bfc61784808a5b1af475d884107223bdc29689c109be48622e2c5c51a2d207ea16836a900321cc9fe87f98b0e044a3f7c893180d1f6e1a183471e3e11cc044478b8d7e1e2c75547d988be1194180833c8fab06341c08d331c611f4e35f879317a6063c03982e30a163e4a36fc7cd0d7e0acc29d858109d21b7a3e6c6bf0ee64afc27489ec8f571cb490f40658aa61574032467f8cfe003a1a5c34b01111e8600c86c91d4d1e6632186bf0dd61bb495f89ed0f2f0b9c2c0876e8f2b1f4c3ea800e8f230cfca3b478f8f724984402477d915212345b045ed8e8217b23b3c34307751d965bd8a6c8ec320b43afc76f0b021dca140c7e3050116fe41685bd0b7615563b787750aaa14ea291c57d0ee90cfe2df85bd01110cae1c68bec81e703cc3114111952a171c3fd869b06562b5c079872b0ce2182426d804d0222148c388432b952a171c3fd8ac309da166419f8f8b0e5a1c7c53d8b1d199233cc595877706550cfe5618dc914bd0c460bf85c8853f05441c2822d0f520a7c880833e81e703cc17dcf9d15d103ce2e383110b8e1d0c3af923316262c1c05f80f317ba0bea3afc743070a001c556875f025e212430980bf1d1d1d7e3af8e7715d11d7e4488893070a357c57c85c70ebe39fc09f8bdd05d91d7e1c285c7084e2f746af936083634d543c281b08e070e14307861d106e267c32883ef27ee004a37bcd5f009d13a638182b3000e1b8c381835b05660e3c91d860d1afe1bda1adc2b3000e0d6c3718ada86b70e3c1ad8bdd056613a443d8e7f111e2bec3abcb030dcb22ac564435b8dca0acc274887b15f63ce43a8835b15911d561dd83b5035a1092372c2b315b60acc37284e9111e21ec73f8853156a2c1c58085c9090a0e3c20080ef15fe1cb45ee86c50dd61bda38ad37f0e2a172a1adcaff09ca0d6a3a2cdc916051c563bb8da901091c363af901a8e17365c42d4709800e1b8a37fcc2f0dfe107420d800e8dff30bc37f470385662b6a37fc87522421a36346800e89d30acc56d82b3000e2a1c65b8a51108e13a437bcddf15f91b8e3718a868ddf4c4452846e585660e2c1ec8dfb11261ddc2b0914b1812195c1fa84150312119419c8aff160e2bec58187b701de39fc6af8ce915911b8e65b8a508dbb0f5c44991728b8317045f946cf85724ec214dc419082e0a6a357c5b90b6e022441684ab2265155e2fa85570be119d633a800e8abf1af43908286865b0b941194287877a4a52142c7e301c31f94007408d8826003a041c37d07d2038404680830f322d1c3cd81d701ca207c1b893e906860d1c044885308ca117c1968287050a1abc2af408d87d2225c60f818917ed020e42980e1011a020c1f480030ac21aec0c691a51b2d1aee039865706664a2a041c0e107d20df435d87231b2e1b3c1a18561075e01cc199846508ba04dc0e9924f010644ba367c6bb0e460df41f4913906d10e7e41786c70d920e7c63f46bb81c21aec172822d226d1aee1f4837d06e203942b0807306660a7c09b846481c30fa41be80e110a60fa41be86bb234a15841d7818917ee24dc6cb46bb811a4562070c34718fe0da407082e50ac201ca2e1c5c30b82022235cc5f90be6136c3144697836a34ba2afc6c5001e25cc81144b38e5a0a5a046c08d0ac2029214bc89317f9022e57e8b011a7a2c0a044c089011502961be8e71228e12ca046c08d014a0d1c1a2882f222e20c41be8cab0abe36ac6cb85610f560ebc17280e90f560ccc14f8297009e095c26a945b0e224f4c3fa80030a7d157e1be84a50abe365c3d583af05ca03a435c408d86fa1ca43978723011a157c0528d97075e03a46f3408d8ac21a5a045c08d0116003a34bc7230e5e1ca41a38343068a0df48a380a51b2e1eac82483af066603a4027912f0e161c241d086970d7649dc29f46bb8122493c22d845d1132078234bc831105e000c440853f1cc221c2052c0a50d2d1ae62af849f00e6013c639469786fa41dc6c646918f1a1f3c394869110460cd441086c50eda153c34b80728d231ca43e786c50f1a1db438886b90d7601c434846bb8e521e3436287cf0eda19ac38886b90476225c56180730b4e2e5c55646b980de19240ac469780da2de458346938f9e1b143c788250a9e1db2348ce67160d1a1e1eb841308c1186e0ee861b16cd19ce3ed87d9001d19be6068185168e3642335c6c51fa1197e4268af900062baa31cd01d15dd18ae0018b028c43000c58245ef911a407a2f6d48d290d0b5616a833c8bab213428145d38006174c3b7876d1e3601c40ac45d380061e543cb81591e361dd201ac68d0d160a6a019c033006a0de22d5c3891825167639d8c348b2b3a744428a410a27003c33e8b5089eb105442c413388a244f433c813313ba4884240d3e30b59114609d84498ca2302a211c6bf0f261bac2ae8c68869b224413b83bf19650b4e3029210855b0e4442142778ca2) (ReplayFast.packedGroup 6 0x9c43d85eb0e11188e6fd84150ac21b722f5cf3924f116b610a826a8a2336343d4902c8a1f2e3c53644af895e36ec57584f59c162b221adc0bb08a20d6a15dd06914d904ce4488450803712d492684b50c1a13d400d936320ca2244587401b89ea04cc37a84b50c1a16cc0138b0f14ee224400d82bb24562cba27ac4b50c1a16ec27a906511222bea27ac5b30ff604cc37a84b50c1a16ec57d889124f20aec2288cbc857720fc0328748826712d42dd81330f562bfa099c5bb09ea0aec0138b030b7629b400d85bb0a1e2ad200dc89105a6009c00d81330e91143e28782d30b6616ec448851108a21c7c96b45118a2205fc8eb45118802213475483bf04ee267c8a294288a1f16ec5434509880210ca27ad24d09690c5e18b88191db912d62dd85b315b616ec37144778dde2b6a060ccb70b92030452a44638a1e0d7a0efc1df089b069c2d641df8b5a236c0ef44418d16363a21ec7e70fd2003a1d3cb09161a1de4587439d99922b221a3ca9111ba2a2a15dc5bb15f506963c980bb05a634c40d282df0bfe16cc4228c5706ba0aec3cc42df8d7e1e4c3758d311c7e15440038f7c834b1afc3c986eb1a6212942398e3f000e1f3205dc0ed017602fc39c82d315f61ce490f87ef01760b7c0d280ed017e2ad45438a510392335c54f42df8e72487c52e83850ded0a7e12a8bcc817702ec0d2c0ed0e720b4c274413f90f61bfa05dc6bd0fde1ce490f80ed004e069438b8ea324022ebc19f8181009e38fc14f813f0bf233ac0448bb50176081470e8282834b1ce416981a5154212d479441a581da1ce4169921f09b61af42708bb5040a08b416f839d074e355c53e83f7034a000c1a343a7948a333c5234347909a4f2a16fcc9f15350a0e56d8a51034b355c543413fa2ee4d7a094c34722de14aa028c4f91bc606d405b8112804f142409f873d1592009c21e813f0e7e0a0c39e8051074e04a40d282df0cb21c94220844d0a124b7c62c87ad169e1d92013c0270a1232ac56d4129874e16cc094444d827e1c942848afe874f0e9c21e888f225910f6013850915b50e9e0138509074e110456d43a78a1204fc3928aff004e142456d813f0e7a1424564813f0e4a1cf414183a70a122944800865f1539009e284813f0e7e0a0c2e384770a2210f4013888f03ba0e34458443d887a04fc01385c70a120a0c44784f5249a0e3473f84631bf6113227ac283027e1cfc23b85c70a12144223bc13f004e1cfc141888f07020fa441b885a88c71e8c40d8bef081e119221ec13f0e7e009c27a8509111e4cb421e800f0fba21cc2e3900b08fa2e842bf85eb197910f609f873f004e171c2848283111e141c20c880f102e019c19781a908c60ab61c68510804f1424447889d087a009c05b88f71e3a2382013c027113a10f42e3813f0e7a1cfc141888f205e11dc31182ac804f227421e813f0e7e0a0c47a902f08ee0b7c32c8027174210743ef48f5913a23d447bc50905be196462d8cbc91eb227421e8509111e2eec05b88e18fbe141c3e88cbc913b142409f87250e7e1d965368aff0e2b2c1c6b38ab48253185c09f8283111e35bc42182df0cb22ee46d681290bb6194c7e345eb8f1a3d3a16fc509050617ac57e413585b20b7c09a45eb827e1c942848aff027e1cfc392873d0bd610f438a889d0eca2994123836d152e353c220938c8ecb04fc39f87250bd610f439e82830eca4cac220817f23b11d96284813f0e7e10043b2489d8a122a1a38aca67155e2b3c6b38ad68bd7142409f873d159214241418afd0e2a110409f873f113a17ac54e489d827e1c942848aff027e1cfc28484c11a2629b238ac13f0e4a1cf496e888f027e1cf4141889d13ae2b345408a17155e3ba438a489d827e1cf4392828316fa4efa2f5cd751565142609f87250bd511064478391a22a32a2061c0c3011104fe09f87a5111e32746c683911022142421e887310e2141c42084410602044c19d84e9016d0e4609f878d0f4a2de46c68c9d072213a465e450790e606d443843918a0e223c420813f0f4a3274284843d11c22274a3583910fbf003c08987df17550e4660f818900c20e4420c8460913b223c28488e1027e1e943c68c9d00c2307c5f887df001e2de4447889d10ea107465e489d836a2272470cc7b1741227665e86b5830a38bc1db81ff0579142609f878d0506141c3d28d8d16f214243c6888f107e1e946c68b790c3e1394a26451195b62a1c57e8a51203a29b2284c4e52815141e09f87a516f21e340038cbc889b3a0458e8ae926c222744bd413f911e216c0c7883f089a01cc5f7911905be20ac35a8c650c26141c4138003027e3b4c0fd444d911e21040c780711a1a193c3298559089a4c1c274850907e50a0e44787310f3a1444420885b031e0b7c22680730aba15646d78283260d14463ce8731111e20ac41f885b0d6a34340c78c6500e614441718dae8303182439584db1f0e161c2ab40b386860f7c68d83bb0166060408c48dd9502332454148db831216b2462c8750832003a45dc4a50de122c64cf83eb1a9903060608a4c8a2f1afc0058b910a2d14ae29587108fb701b43c9800b24e60d143ed48a9870648e20dfc6a1037e1a7a385d2990b4e16041734395872a216a1f8c3f10e151f5644983e9065e2cd43cd87d4910709dc43bc061064d21860018afc826721ec16986050e6e))))) (q (q (q (ReplayFast.packedGroup 6 0xd7e426802c85472244302813b0c623894017929309c217c474584830cee14fa0efc03f0c7e2c1a099c6c525250186099803f005a18fc747403f910a13d40ef82a300c216545ea867925361cdc2ad8003007e2baa151c595110a13d4030884317aa156c4388875147a110c1af41df910a13d40308bd500062bfc0018ab500c213d494d8739000629b403089e9026600b20c0c7bb236901860c0806109ea22140ef87d70fda1fac3378481001e024422641df80c213d4442929b054621d418781df0fba20549d7800e83bf221427a88432536060403086b10e920e2c0ef809108c50a8e1518060864f005c1a5418180c20604151c4810fd203620c0c06109ea22140c085e910860a8c74d887524d2168451e418180c20c9c187886109ea221400182a31d3619a40c08513005a1acc2ea8aff14da0d6c54345138a260362193c88510e9018606c888500c10606003888509ea308c05b8327004e2eec240887103be267c0c0879b0fe513d627a934f01b113d6302800315d6000c57f861900062b2426086050c3a000c27a468d96fe294227ac4470bc900fe001803f160613d4580466f910a19ba342ca5101a62b6a340cd0114a119be890848110e919a630c874325351836345868c8b5b228419c85a91b1516ae4448df10b471204438452d833a314c8578668869b19dc33d800e85771a14340800e82130a9c2fa85f10216042414342a7905a2ccc19f42978e4e168c410427d8d3e1a842a48cec84d31ee43fe91df188d09663e38be08433077445085aa806b0a6c01a8874834b172c2e48f0b2065060644888be805b0964016872b1532082c54d871f113900b60c0829704162a6c01691cc830300b4523820b1536060454e82191542224406c8277069a21dc53e4181834a00b4013825905a6060430484db1092013413e852d1799060601682d315422a5c0138aa90302291a0d2c02d148e2a5c0138aa9108a2104448887b15422ab415d86090303372454c402d804e2aa412c802d14fa3e2c63083870ce22a744228a990c3a20da016c02d0b5a0964306883f10f62ab40d281810b763a020d2c2590c1a20fc43d87ab11360d3c0138aa904162d5c36281a5153e09a43379295096e0a9a2d6c20b1536221c30f8a990b5a22765be8aa2910f096444d8a9d152e2a841a78115108a20fc1c7887b155a19747d080d9110e227477987ad19f92276276898904162a6c43d8aad004e2aa45318321069e283c551921d0a1217241e58497118e22f44f84887907e009c443489b8c3a48422d6c20b0b59223e3078c00910f2a645548a9d112220de43d8aa1187a2ab240dc6131d352066331931c8b5f227c45f455b8e62226a118c4ab0ab616bc61a86f300e208c210cc9af043117fe2ff884482731b04044407d827201f212cca9f0c860962195c61f06551ac64429278885b1d046ee40b9817207ee0fd8cbc817302e4556887f000610b44cf864f0d622a8c35f8bd300c20b6417187e70ee6142c29d46b18c9a2a6c05c8aad10fe25fc09a8aa9152e24dc53e8989141e273c774827700c20efc3d687e10fd21f9c1a98355154a278c10780cd0df20904a1081910876233c2628b5a817318fc740406184ee018413b8003133e0b648b880b8826b000c3c687d10ca2267c327813504ed16263db8588861b182460c804d1e06358439584db0a42212418686b10b66338240bc3390b521d04415880f8f4a32723f7ce6b044e038a3efcb611fb22ce23e6c6632139086610c8aac8efb1b5c36a820f0ef91e8e36386c925951e660d99164836301740d841a38ff6068a3b2c0032419139e00c84e68ec306bca3d431580060c5239fc167207917ae2db85ea8c6348bc06c45b98fc222ba2dbc6310b8505c674380d881c716dc0b8408981c602220b1c1630111059e0b3808881bf037c04440dd81ba02220b6c16d011102d605a808882e316e404440a98152022200bc01702e1005600a8170821f0054087473d89ae182c2fb470994c62a5c7548aa88dff0ff46d146f78696315a377c4d9160d17a64438a4110e221d43f384190bd11b8e24286e28a272214377841d0836144a377c88510ea21cc3f484808dc7172456d46dd8f6e2bfa043cac1010d19d6426922886970d241a54087801e1f8c0434119831a363432180e305ae046232fc3e910b6063481d82e50ac232746c686568c5718ac8e8440b8816234c43341cb8bc21724350869f177e072c2b288f1126213320bcc1790d41188e5698b210d361774581800323a232e230bc0d900cb24dc03245eb8b6e194c6c6879b254a0abc3b0853a8b8b445403ec655166901ee03d807d0f9516b671f80d880a31b143f084f9269e378c0288507083619d4089857f176106063958f15030204260849154827f04fc38281090be914b636280d8895f06d46c942c58c2e0e3c7c142698b7618340858268830306046154129905e0d1409442bb948e2a844d78a9c827f1b1c3648088825f138471d40d981b2000c162920681b332f4075887b0576036432c813f004e2c0c5808aeb095e04bc1c784470bc5036643a8c2d01b2144620e800e895f29b40038a87095e3efc57e44af827e188c43d80070a221c7c2e2852c85770aec580435b8642091c2d642bb857603ac0138b0315fe1ebc2878aff10f612ba15dccbd01d6009c43d8aff16062b6c15d835b09d2) (q (ReplayFast.packedGroup 6 0x4c435380d5042228242bb87b31edd11a61a583ba86f71ce41e843238546302c37942f39eba343c1b742a38006190c5a58ae8852320c4858833e838b49ac57480d3152a1af414841bb965e043c3bc8b2b0f061e143bb82c916263e740e2926b160e031407a8ae9147e26e44ff82a315f2096c2e485e30bca06ec24284b714be27f41bf867f18fd0a8e1f4864716f2192406280f505461b6410293031a36466c15d8c290b810a8e0628a3f137227fc24290350cfe466c1b5925904460dfc53d80a914be0344818823f06f1071657487830f0a2c4c4dc89ff038a1a7c35088030546045461f81bf05e629ec93b8b0685e7090c137826b02363242151cae9085228fc4dc8211210a3a220e2c77916561ddc1f486d10cb2071452f837f00760a8c73f850d06e20dac87d8b590cfd0a8e30585f7096e136c72841c58cb21de45958b13022a2c1c2db927714f6071412d819d033e1ae41bd82471649071608a865915d21e0c3c28b13147e26e44ff81bb15f21ae45928e5121fe15bc8c241bb8b96196c07d80d10fbd043e59786d105922c4c36b86d5040a121408781bb0b16166456b82f3152a0fa41518a5f038a1a8432c84690646190c73f43238bfa0c8a234c2c907d20a8c52f8de115d10c8e166836906fa013428e852509b61d1a179cf7905f506ee5978805101a0bcc02d86d7040a10a451f89ff0d4e1a7c0e281bb2156297c040891b0646359454a83e905470dfc2868370821f2cbc36b86d5059210a45898a3f137227fc087805d091a151c76c946f0d4e2034855819905e628246d1808112360c8c1048263115a03dc1bc410f8daa1b5c51f89ff021e3e746438ae8821f2cbc36b82050daa0b245898a9507d216541518467091211a433f919b15ae40141b4808914be0df4728810f19ea2be2087cd9b17b206cc08742a38b8e28fc4dc89ff05460df41bf8a7b14be084c4be88c701ee24ac1bc849904c633c2151c20507d2171c2148a3f137227fc1b880c501d2176452f88c7125612642cc82a312fa03dc8a945d9858636322cac595059116d60c6907a8b2b1b54574848f152a1b5c1f48ae90b96081451f89ff018a0dc41be837f14f6459c52f4577916a06647a244a988ae06da164cb0709520b244518ec303f514fe2c887b3212912a616488a3152a489417d8aad15860f042e38ccf06aa081406684a9163a3e94285cbd30846002c285873b193112a65618aad1dd6333c51f89ff1c4d0b2645182c9165625bc58342c991462cc41648b1d24aa2c1a253c82f170d0b263a88ac3165e1b442538a9506860f7c1f8885b0ac201cc17290c505b641bc05990910776190c1fa84f1285a0b241c19342894f1de43a88a3f13fe13c436b80eb05920d54321890115d10b261cd82c91dc9109e10a8d2906bf232c4638921117a16d41e7435b81be176a186c0190d9a156a160c3f10729018639b82c100c20364176c6bf1a621e4c4f686eb05bf1e5c3b942d38e6e48ca030c2c10c7e0182160c203000e0d7a05ec6bf1a621e4c95f86eb05ce12a42508093017a156a101c2df04061cdc06c86bf05da1bb41609365160d0b0653d8027165e0b7c101873701b2108c4498ac306421afc17686ed0dd6128425482d305822a5436f859485db080c3c980d885831afc39b87931869080e0138a7b163a0bb454a8203164a0b04561835b165d0b0621385d884070bb416982c101b246b416f872b04063b4c26a86c505a60bb49128239869620ca101c2df0e560bb416980d90d8a080c419823d005a3db41a584d50a55080e2ec80e310620b7c06c86c514f60b4c1768577165e0c34395823d005a0ae429f8855223208e4354876f094e080c5b2870f1ffd176616982ed05810c365618a951626206c77b8a5f160e0acc01683c11d690b06160922485db0b7c2ec830d10720bb2186c671004e0c32176c5d905be19c458382ed15f117662ec80072655176616f87d501b1109e89880d885bf3e7457480d9084e0c4438f82de8b4312140054595805a10249d0457782e22c1a169c2d3163a03644488ca100c90b4e06c8a7b11220b4c4bf8883005a2b0c6f28a948ab71dbc3b985810a7513be3d680d909de1c4229fc3b5089e1d54185871288bb024c0478698827b1cdc25585ff027a26da0d3c89307020fa422e8465034e31e2289c093011e044c1b24503969e12bc5a644f58b062d3a258c08906d511fe58187b11601118e3078c22889b41fc592444388fe3942169c891005d0b2600182d305922a52169c0030ff610a441a8aad068618fc5bc88a317124322164c0030ef228fc4ff83cd21a90a8e402880d05920bcc5af42318cba140a0efc4ab0e6e184c29285210aee08c209fc34b28ed04e66c683ef0caa3634605822f02720dbc41788bb0cfd04e66c6822f0caa302c2ec86f10ada04e2031c0710f4e018a086cf150c16042c2af85f0816b21c4439841b0c1901be24089c3001d018611e82b30059006e448801b00de192c030406f9d9601bc2d986051f9101be765813f0b66006c0ef84711f8e043403787050169077e3028ecb027e16cc00d846f1c421c1427080b59d7202d4419413f8b66006c30288911d96210c1c2864b0e92018438284e10cfe20ca030c5b30c0a33842fa867b1cf6449425885da8037006c302889118c5006e302869b00360184169889124f204fc32681df0546) (ReplayFast.packedGroup 6 0x15402b807500ee01e4029809912ee027404f8f8f101a1eb43bb8779146604ec5178151147e0dec5098a3f02c221944bf92d882c331ac037415180de0504503825704763364037887310f221fc8bb85a3144d04ee7c787ad0ff601bc11d86f5186228fc0e1876f0d9a27d4439888110fe0fea04cc06f02c228dc10c8099027628cc35f8f8f0f5a070c3b7413b82c228dc03a807700aa01e40298057013226f4037823b16b9026604c8141140e1af410c87231dae3d0204cc141140e1af410c81511416026404d8ec5143604ec50180d3024504ee0a08a07043201bc12a823b05ea287c2db8a2706f203d430d8a1306f62e5c51f813b141d0bd619f829b89b6043210cc77702c228dc04e809f101905862c5889702c107d62fe84ab0d5e38820b0c141140e1cd43ce90070ab22fbc42d406fa732289c326806f02c2285c0a08a070132027c50d856d14563d8401e40b98b4a003a037c07500ee015403c805300ae26f49cc8a2703ea28dc17a80b9147e01bc507829b07ea0fdc10c8a1285374e6451381f5146e02e451f854b14260864805829a817307d451b9399144e213481780b8853b241c433421982c2285c04f809909fa12dc1de8a1f2732289c0a08a070136086419c88a11406013c0918299053a08141be8a0b06a6034c1df8a1b08c217ec3558dac85eb20d42a741f5877a287c9cc8a27013a026c7c781f50f5a1ebc51f8a330cf20bd443c8dcd14250ef60b08a1700f201dc03a805700a601542ee83bd272e26f21dec161142e026404f84fd077a20b40a08a07096e1c6c38b87ad0e523e3c51b43bd82c2285c2ee9399144e0504503809d013201e403b807500ae014c04f8055077a25dc2a38f4127a213f42e08485096e280c30884af0e5228dc7c7880d0f5a1de438d86c5146512be3d087170d8e0d6a1dec161142e026404f84fd0282281c25b84c1007a28ba0b0c141140e058451784af144e16dc50f8bcd22a2136c41686c50d921b1c3d68f8f146e19cc3eb8697147e1cfc1de45a38b6e287a257c4af146e168c3d68f8e8b4705045038161145e1cbc04e807900ee01d402b8053013e0154690871312ee1b144d38779101912be02a807900ae01dc02980750282281c0b08a2f0e5e19ac4d384af0b521cbc44487d71bba168a0b0c1610b1501be44485ab1be21f7403743fb946e284c04e809f0a960fd42008a3f10161eb443c865925b1058604e809f07f6058451b43fb8282281c04d809f112e205c1fd45d98e7608b41b4882f18ee19fa09dc87f0275170604c809b0df916de74c85958cba141210fc21f067d15b604c809f092a13fa2a7c3d11445151e50d826f942e12547a041f58f6e3e3a0b0c80b0f6e141205fc0bf1445050603a807700aa01e4029805702824dd44de413f88e204fa0a0c14114160584130826f146e151c2db81f50469151e1378a370f3a09bc2b68a3684df05045058161105e027404f8fb70a9e3c4c3908205101a3c247a0414182c205041a181fa82c3058413744af909628fa137c4af1416151c130809d0132027c2ca85b7146e3edc35e8721142e09bc11d84fd1e8212dc24286f10eee20243d691808b2b165451b85b780aa01e402b807700a601d47b98977042a3c4a2cacfb70d7a153a2a3c14101b112be2a380c50132026c0918a03095e0da41bf858b9426152c20085048aef03940ab81068adb058476d454f813a027c78982051bf21bb21dec84d141d05861028f12817b34c49b281570f261bac95f80bd1b1a15420a0c161146e0504362809d01323e3c5fa826e82c30504130816110fa225c51f8a1306f7027404d833b880210da0b0c6c50f9e1e343b7876d104620840b082fd0a9e0cec5f7859e8283027404c8141047609ba0a0c14114761cac3928a3700aa015c03a807700f2014c1bd8977077a3c4a292c84d01e50ef650b86c5013a026404f8f4109fa1b4c25b871b0f5a20220a0c37b106a098404e8099228209bc789823b040a0ef4292874f0282151e1b784af877e12ba0a0c3430cfe283c26a842b028114963628099013e1f3c3938f5f0e3512be95d83e91425126624f85da89131b14270871b0be21e642fa43bd818a3c4c04c837b04c2450402a805700ea01dc03c805312ee026c0918a0301d2286c648809d013e32c450b8727101a28da1d6c76d0ede154c16c807286f71c8450b871d146e1b1404e8099013e3c4c27f8205090a37e437843578d8a41ca19ec9930d410c8e5928b8f14f50c56448884081e703cc5834311a61217e217ac679111a50c44468b531d3a003a16fc87310e2105c24042a389f217a4150c3bd095d080e230833d090e024c04783ac82e30a8416f4141909a28fa088c8991d2d03ce32181710282000c10180bf062a0acc5568027081218fc5618a5f15d22cbc1018b131e32044407941418006080c18a814115d2187c18841c582da0eea0a0c00302822c941ab863f16f21924151856d06460714117822b105e1b0453d8b7b244a0fd40b682f486af000c1e8837b040505be3e18b8e8283000c35e814102de18fc164871d038b2de41518ec882df000c9e3820282831af40a082a318a9050632180030282071452f414180062a540a08a7b022a10a435e89b913fe14146448b2f0c7e2c4c912864316f219241518c0b07d615b457482c3072605bc3b28ad7040a2cac455859906ae))) (q (q (ReplayFast.packedGroup 6 0x14c035457b80a600cc82c45798066014c81842938066014c14940a380a6028a177c05300660bba2b6c05322c11566029868281b700cc02980da8aaf00cc5ca408580a600cc04241e38066078a2a7c05300664ed2034c03300a601a211bc03300a608da2a5c03300a634422a3c053275114be0298b5e8a53014c4ac451b8066014c573450d8066014c31b45058066014c7d945038066014c623424180a600cc12044f580a600cc7dd44eb8066014c6d244d780a600cc45944af8066014c5e544a980a600cc6e1445980a6116224dc03300a625f224cc03300a6265a243c0530066321a232c0331205110e02980331fd90fee029875a87cb014c50c43d780a63f9a1e8c03300a63c321dec03314110e7e01980531e410dee0198f8c86b300cc0298e8c867700cc0298f4c865b00cc456432980662d6a17ec03300a62ce217ac03300a6368a16ec0530066233a16ac03300a622da160c03300a62322040c03300a60202153c05311690a2e02988ca80bf014c02f428980a6231a137c05316c109160298cc2846700cc02989228463014c5cf41f780a62e720ebcab704622aca0e8c6a90aa60c320ddc3df1fee0e520d1cb2f16262c740dd8fbc82d31dd42bf8554821f043c58e4161868a089c28b414182823dac00e41418eea15fc34a8555011e439a09bc8592181049e00183e911020b02043c72f0d8a021a070c28101c104961be85d88077058401d40f183a6042c0a5409d8c1614a426d89e10bea1b2412e403b8282182c01d837f106a0fa404e80030b7632240938169026e049478a83d101e20b342fb8369096e197c9b2844b21f62e0422140f18c1603c42698e3501b905a664485bb07d20dc463f93651c6a19fc16690fb065a2d640b441278282182c1bf8835034631fc1668649024d068e0a0883501ca049c1f4837f0c160b341b48b7905ba088c22d80dd07ea134c0a8cd950bed049e64483e906fe05a415d8b4703a22de43168329247a116a04ec3e902820d6401d826f007605041ac816302a202741f481410c1600ec1bf883518fe0da409b8125024e024c26b873d21fa39e42bc85870a3a1ba43a3839f0e35049e04e837f18fe04941f4836903a6075c01d814106b2058c30586950bee0e5425b84db09a6112c06e81f32122110a04ec09d06fe00ec4298012813b00ec0a0835902c60fa41bf883502a231fc1b480e50cae01c42ac855d0aa6049c04e81a303ee03743608232834708140a0803b106a4cbc0d184d301ba089c04541a38c16146c3a38227067e120c06e409d87d2182c01d837f073e027426d90cf21f61c6c3b98487246e116a093c60b0126135c87e851b0a3a049c39e8587034608cc3a381f70e35068e11386e1067e398406e41518c1620bc4188343068a19fc16684d30bea03d408583790d2a08ec4bc933d03464f92009c3e90fb20544009416387d20dfc122414180760dfc0b1800302820fa40b08245910209bc1ca885b03ae05420f8c243049e29ca0e2c2fd05a9058e0f881c50c2a19041f28162840305dc0e541c582c207c4100811508520fa464482451d2a214c5bc82c3038a21347f58989153a2a6c32e85cb0d4205dc50e8aa8838b0d0c7f282b104462d640e2424583e208041bf828915c621341228aa6851307c4425820180760dfc10081fb0686143463f420187d20dfc2868c7f06e20d0c1a2867f26ca0cb4100426f912e147c1f38394843324dc27241f182820dfc741834318fe03140edc5cb15b505061bf861501d2050463f4161913205820e8c41117020bf422d4163828240120b0c3e900760dfc0ee8f1d10b6054623282e10fb1050633f883101d21262084cc65066e363205fc4db0e5e0a9c5a140b98e5e136c3058108813f3d0c1158d8c813b1c8435e84db18561c5c28d8c8b03e215ec19f855681371c9c6498301180902662f08aea80ef10741da82b1076e057c03985411c72059c365846700ee115c71b800303222d1c3b6885b0f5a1f4443d887f110236342ac855d15fe2b6c71c8833067e0ed415885c90b96031404c8d1b06d6026c3128399045a0a24275409b818a0dac1028115242e08cc36890b909da126c49788c1008e43b453640998b92009457d828b00a62ad45438aeb1ab63c2c15f88ad0dfe369203cc7d3151101de15c82b102ce057c297807280eb1fec644805680df1d0484940579606009c58240558e5a1f84362871109ea140a018c60d230d007e029801f00622d8a029c0530c86288a029c05300de02fc51d405380de28ec04c8141140e1cb418a805500a6286a02aca270a0a0504503806f14760b140768a03135e287a029c141140e01bc51d80990e5a0c54513809b013e014c50f85950d49014e0a08a0700de28ec03c807700ea015c02980550176357c1378976813314140a08a0700de28ec04e809b07160cec509406f80aa015c03a807700f2014c03789a710961412037c06f047602645078dcb0a09026605c8a13013228dc09dc3d90b3d02e602a805700ea01dc03c805300de08ec05c89bd0df61eb40e18099146e2e5c95d854b141e0efc1fa878d175102e604c8a370b1601bc11d80b9141e372c1ba8a3f07ea222c60240b98282281c39483390d263b4c3e786c500de095412b91a707ae01cc05c8a270b6e287c097915d0696058c20981d11a8a12a205cc8a103b620a434380b88133) (ReplayFast.packedGroup 6 0x2fa469c8eb306ee3eac2a485670a59004e00d8ab506fe0fa400983e703ba0e5200dcb0314da2bf456d801b006e0efc1ef883d1d5100de57d899d10b609dc4cf877716020b9416d8d3919e6332468487b30166166c54f89470a02415200dca6d15fa006c49b8b00804f0604759401b800e1a6c5818321085226743a887791a7a203469c82130f5a11fc3da82c903be21ca003c0d9003629b402b8ab5006e21ec01c8afd000e01f42e28a871bca00b2003c0271606006c5368057156a0c8401b803f15f621ec01c806110b60e543cd818d00a22a1c0038e31005a0e1c1fb8f5514a1014601b887b00c200fc1ca8057156a009c5818afb003629b4190885b0eee360c1e0802d079605d44ce8ce31a7233cc1bd87ad0f7602d40288afe80c3009c581801b14da015c55a8321006e21ec1df80610eee360a030c03710f600fc41385530b722bfc1df80271606015c55a801b14da0c845c7843307ea18c202bc037003600e457e8057150e0364a138adb16fa2b2465b832b14a1015e01f832f034e02ea01bc03701e6006c536883500ca2b6c02b80611d02001c01380d90b8a44c400d80391b1a214c42b82b109f607441a082350c3503b63de82fc80cb03cc41a80570072006c57e869b14da26747408e8f000e01945438ab5196e2df419082150a120f341e585c9092e09a205dc02711260e041f4801303120e52032c8351126019201bcafb1122141a00dc039006e2b6c05d8dbb1592009c58180ed0e5a2bfc08f8afb007e006c079856b15d5047e076872d15fe00dc56d80bb1b762b240138b03023e2ad41c58bff15d6130474b8b991601047e01b8adb017639145288dbb1592009c3a240ed806e2b6c05d8dbb1592009c5818e4514a220fc420860f0716047c57d40bb804e00dc56d8b03112203b443d8afb15d603cc4d78a51071e0b1405d856b15fd02ee41a8ac911a2384201bc03714a200e457e8f391bbd01565be8afc806f32dc5438385006e2bec44883150e06210a01bccb7150e20d402b838500aa00dc7c184b310f62ad40798dc9159218244d78aea80ab32dc5438007005a149465b8a87070a02ec5758d5f1592015432c883500ae075408fcdc9156902ee02a8aff0d3620d402b8cb7150e00e457e85dd283e39fc4da8ac880ab2bfc65b8a87000e00b441a805700722bf402a8aeb283e2b24699887b0a49015641a8057196e2a1c1c28d5f0dc9013623c85ae807300e402688931569013601c804d10f603ca026c04d000e3a02026c85d00aa013408f4061a0a22bfa026c0bb009a018208fc0550176047c536803911222bec41a805704ca2b2208fc83500ae03643db8aff0e3e0bb202ac11f15fe1af438f80550f5a03645a2879309dd047e41a80570f6e015642e8039112239fc6b54039807220d402a4039980e29b408f803f02422b240968aff0506036435f879300722bac2608247054645243b6857f02250a8e3d687008507047c0eac5e901b104b608f86bd0e3e0a8c06c4121980e2f4430b411f906a015c0ea8aff180e29b441a82ad1592047c7488a51025a0e042318bff15f60484575412d850620d460382ad023e3a4409642ad97a20182096cc0714da29440ea8aff048e20d4564811f2002183c575846f025a1272141c835055a03ca0eac83509d1047e08f84e915fd047e5648b0501e6075408f828318de0ab2141c28314a10756079838d03aa210457587310ad62c0a08fcac914a2047c141d00115d5047e5828443160a12d45648a51180e29b40218a870d0a1bd407980650c0a0a0c102811f01ea17d40d0884b16021afc3c9878b0dee16be26e932e89d32c14603871f216e2ff41c684e9047a019401644e9950e294438f8a6d0b5e223c6018ac90d0a111c8a942ad9d02019658280d91bf6001c1ec802700ca44c459a879b09d2062415687d880ab2c1402a850781b200fc01784439d0203ca02acb0501b224dc543806500aa2bf42e284e914da085466680b7877e216c3bb86d680ab2c1455a8e81005a03cc1fb80b7160a036449b8a870782015c57d8ea914da015457f8f1914a2419c4238aeb08862b2428387ad18b10196650806487430e841a543b186861ab2193c00325120ed43b0832686370c6c59a41098d7a0ec4084464197de470a084c79d112e1e7c38e864d021118de69a8a508c631eb43db8b4d01e50b4e14589570f11078e3bc8ab8834f224c74881a683bf0fd40f1413da0361a52026c0ed004e0b4c0ef813d0099152e0e381c10a95027e39d8655013d07d639d81f5013f302c04f462581d2363442b861c816302c407144558d1637fa170c65308a9069e0d382e11b19187e1a28ba28c3b0e0c8c4461b85d23632221c113001e49c443a413d827a077a024c44300911866040891b0649184e3788f990de5184635f92bf0de117fe16e894480c71c8c03145fb8366329a2ecca8721222a7a051c77f0145170668b86f70e7d1446846913d0fd21f9c28845b79ab60f9437c45ab95fe169665c8ac880cb3abc39c80648b47194c6c68bef0f52216a2cac3290489109e16e824480a7014c744435f80a6109a134c05306bd00ce029803304d109f6019805304f914b6029852c834b014c01981a4830300cc0298180862f014c01983168b17014c019877c8363014c0d8450180a6140221dc053087506fe01981be84a700cc029825280d7)) (q (ReplayFast.packedGroup 6 0x9a40098b070d3207666b580ef08fe2bfc362916b0aa9004e0c98ab504d22c0c12e830b0cb2267433c886d08362bac54f801314da07645648fa304da2bfc2f084b7052710ac0fd426d98b21ee427a41d983262ad454f80ab150e2bac6808a5103b20c6c0fd401383262ad40558a8704c207a46808a510c9a004a134c25d07ea09a4436826d159216a4216809b04ef29b45bd8afe84db077c12e826910da19e4575826d15fa106c54f8193156a0c0417583f50cb226742768d050206040413b829314da1ca42d5429383262ad454f8de505073c7454342779f46208c3bb8117065a40fc17a426d883633e40fd4269832640bc210425d836a064c240842483bf1eb432c81df160e19e424087ed15fe2bac4ce86fb0ab21be20f4c193156a19f42288a8701562a7a0efc7ad0cb20fb40c9c26903be098c44c819303d209a40ef858704ba11743fa802f1d05097613681e903be09a41a6830304ba1182136c6ab03bd07a60ef8269111a21bc24083030fd22c040f486ab08c107a61ec8c5083bf077c5838269032607a4446826d087a3c5c0fd426d92fe4ff20f4c1df03d22c1a0c9c80f0325098e18781b50b0e003a0c9c193159216b453685a91142267c19b882b0e4e2bfc67f82688327064c54389dd15fa098c53682150c9a2ef456d426393ba2bf40c98a870c9a098c23b4269913225fc16f80ea84c722643268651133e193c1f586ba84bb0f64741408d8822023211ac64d15b5082e31b8aea83d322342f78e9d05be1fac007419392fe22640c98bc1133e078616d80b303f5077e4bf84e4832722645e082e5193905c63ce8d1f0aba44620adc10107c904d61ff82fc822f43841ba40ad83ba202c37c856505f902ae1fb8ccf040a0f041aa81170736406421a84331f0a29b418c884f03f602ac57e86bf1a621e4c00587230e762bfc56480ad02e20e92056c177032602b40ad88ef11d60b040c08be0815705dc1e0899d041e02ac16383a5032602b40ad88ed11de23a419682a70876123436a40ab933a2444487890b051610ec36a848d065a02ac682411796060f041cd8cd707ee04d409e8ccf06aa2e5c68290190866003413180ab022e077a0eec80b100e0b442a4826e826b2a7c1e087fb03ba19647418dc5026a2bfc57d83f7027a0ad45bd865b203218642194135953e225409a884f1601077654f81dd109a2bec5838895026a07ea0eeca9f03ba17740f041e581722bfa0f0ca9f07821fec6678355087e0fdc5cb8d05203210cc78c8263001a02ac0efc105064a246447341dd800e0f041a783f70852267457583f9199e0d545cb8433040a3d2411d81e904c600341898a6d052617b42d241d59e7642ac6b1880483a3040c1bb81bb833e178a0d3c29f09b60cfc2fc41a383464e4c88d841d03f5068e39086bd0fc2021c8bf8711083a09542e94199895651fc6c641878d8a43020bec71d054105ce20e841b001e1f743c68ba10afe1dc41d4885a829711046f8800f0c1a270a0a1c3df06860e540dd9273030a07cc2c6413d87fe084421a412d8ffe0604090c433032e10e208fcfab114d04661a38a8e8223061c0f240f18566001a073c167076d037e16a8948819b47842aa401d860a007205dc01909be464a05ac6c108e61baa058c3452161029634e843880cb033406a8594808b1064022404f9d2e214c02b806107d2509c08891311956190c01f8d8d0272019416b82ab04be0224027912f1d022c4c56b8b2f14be2c740878a7b04da16643698edc81130dfca0b406580ae0fa405881391b1a190c0309427226204446558065105e19fc3b78773256a11cc2c0800f23ea4c0c181836306ba176c22d8c790c0239fc74081a280cb015c1f486531b1a1954a1380610c8600fc0888cab200a02940328089245a081405a826d0dba2c0a05ace810645022604486cb0ede1dcc95a858103c2003c981830306ce116a032c03f284e3a5c655844518fe0224365876f0ee647d49c540619d2e0d0c3218d8d0562179c0598445023231fa02bc06502223fac655913102223a5c030806501760f643218d8d16060ac44298ac915fe29444ce80b50b321edc3e6880b05de0c4c57e861b00ae08ac3a640d98e164fca05dc4bb00c902d63218afb159229442cc8c8480cb509c7ce4061a84e0444655803900ca01847ce406595ea188c5874061995600e4088806116162b3c8e988aa80c304443db8061273e2b1c4c885e3179e30c466e823080c315ac3218aea807316cc74b942702221804429803900c23634329864310ae02d4032823d041502d615892990ab6056429a813d1b5900e674b860110a6509c088803907b236343298643007e0ac405a834b01be09741da844b088a052a05ac6010b66127c26986cb016a26dc70b813d02fa147201cc6010072082a032c5b300c2190c6c68653007e019451480de816b13747064065871216cc0788a2904ba156c155800f12f217ca030c6bf0d961b34170835a8073190c08880610712012c01c8b47007e019436580df04ba0532032c653007e385c03289b7029a127c12e406581be134c5aa4061a84e044411e403981ce00e202bc6bf0f2634c437584ad094a190c2ad82d71b1901463298d8d0c8644640b984d0807f194c6c68643055e0c3201cc3890285006e58384010d3622545818321086e066400d87bf0f7a135a00dc3210802) (ReplayFast.packedGroup 6 0x213454f8061013501f602880371602023c03e86c51d060df4860821f11b101f601b8b0100a201f40308e8280fb10a401b8b0107d200fc5818051011e02cc36286f5160e0d3c56d809b00fa20cc19f85cb018a1d8c89390cf21f6213414085d9011a2a7a059c6f5160e004c0b08139013601f43c8409b95b6004c57d8aeb1cfe172ca328d3511560804350408f80a22c1c01b8b01007e2c0c57f87b70a1e023c0628037160201445838e8100c2076a047c37d00a22c1c1f4836b00fb0d0c7404051806e2c044408936806f0fa401b80130ea20144045884b040a2c1c440812710b607846c6405180261d4403e403780a200dc54f884d07d2004c5758b071102054c28f885b0272195c3d4818d03124694101816307ea1a3201bc097110200da028c0130ea2014403ec1fb112e32ac0a140519096004c57d8b0300a20fa43a88b070c1a220442d887510e21ddc20c87ad001e30b457f8ce920d22b245368455024a049a028c84b011e004c583841711020144181887280ab125456d405187d22204954403f87d2167a01bc84b160d00c600a81fb1062195402840158bd60054a138ab50d9a00647238a87015608e454f4015960e00541fa803115fe004c01b911f1f22235201bc0191d061b3411c4015806e2c1c01880150f1a00fa00ace811c0238e499992b507c6005201bc055150e01f454f803115fe1b341a286e715d600dca138ab5133a2f3c43c87ad046d01f615c909080ab00c457f805510fa2c0ca138ab510ba1b343a880ab153e0d247008e390dce1eb421e83bf0df22bac0c8942109920b0442840558b8a01f454f8a870156509c55a4037806e38e499981af0306005201bc0370062004c54f809b016621a402a40b38b0e4ad434a409b8fa23a0a02ad42700fa09b455a40378d9a00640b481ff0d9a17ac4194031806217ac3f086cd16ea404c0ff852304cd00c601883f500262c1c3668019006e08e47404037a23e3e442f08867096e31b2018cb07000e004c74083491c020ae42e287cf1842228a017c8811bc5006e43e8c048027064c55a8037150e02ac54f801b002601541b280d9005e29443038031067e21fc89e8c2d23f901560c98ab504ba00dc54380ab153e006c06c87fb002600bc52886070a2244f484693fd07ea2eb40a8402f806e2a1c0c98ab504ba02ac54f801b01b208d4009811519660efc288887f160211248518afd0c060e7200dcb0703262ad412e80d90bba1fec34d907908020ddc11d801b14da00bc57f81df056a03bc301819d1592096426b402f83262ad411a8037150e02ac54f80d90b8e004c05f8ac916fa2bf401e917509c20d2c3c8401b802603640038193156a00dc5438b07080209741bb80f520a22bfc1e384e50d8a41e411d828104c202ac54f85dd0ff600bc00d8d6b0f5a026c8b581d90e9e0d2c15c8790806f064c02a8a6d032a02cc57f8715006e0652059c0b309ca2c1c01bc23503262ad402a8a6d04ba1a6c1ef887f0cfa00dc57e40b381b2015453685dd0026064c55a86c507be14440178187160e006c19f85bd1ad60ae471c87ad0199015612e805515fe02cc33e8b070326077c35b821881672bf40598195953e2134583887f126e32f2059c05515fe09841a78193156a097411a85c706860f7c0ca8d1b01660da4062838321fe2944a16811b18220fd408f81bd0dae1e3c08b851905f906f612e877916020ac44cf41958452267a08dc1bd01f2047202ac23501b2004c05f8ac900aa08b4391867d1a6203aa06cc0d9150e046c0ca8afc8237046c11a825d0f06341a08dc23515d6064c55a825d039a2bf406c82690d362674844899f0b92172c161848f04de0a2447988df03d229b419084372176032408d849b04e107a611a8aeb0b96031406c8a87133e193c0c98ab503d208a491f8e2b1a0a2a7a0f4c99f0b960fbc062861c839b036454381958cfa2c1c11a884b1602267c2e484851dbd03660c98ab5046a09a412e8aeb211202ac54f869b06ee337c5bf8101203207342a0908b223203640ca88f111e60904224887f160e163c16e8319218503660c98ab504ba02ac54f81cd046a2bac134901906ee040466f9089086e44341908a6d03d22c1c2c7884b05fa2c0412087930d7e03644cf4241933a2bf43c1858a83d308d40c98ab504ba2bac0e6826906ee0404844887f03d22bf43c18240839b08d40c98ab504ba2bac134901906ee04045bf8cdf21121fec009869b133a09bc47985cb039a10dc21a910d0a0a0d442c78f3b160e21fc0f4808b0b6e378c57f41bb833606ea134c19304d221fc377426d81562a1a134c3f5002621d40c986ee84bb064c55a8b03205e2a7c055828283bf2ad426c87b71ad61be41bb85890bbe2baa04dc7ad1e7e11fa009c013160e077c426826880270974575809b03be22240098659180a16aa04dc193156a077c44484810b5210b404d8a6d15fe091c5cb826883bf064c55a81df160e1204581825d15d6004c32c899d10fe448457f85e1179e131c2ac84f516ba2a7c0178b0083bf2c0c32c8193156a077c6578afe83bf212c580884d153e077c36285a7133d097612e828304ba064c55a80ab04d340bc54f425d8cf22c1c7408193156a19e4583840118d619e45838193156a100433b834d03be19646b581d9056e11fa009c1df0cb2064c55a83f5036a0974049830b060e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c01b801315f608f454f83d92036115c4f6806f10620d2c7b9839709c22c0c08686e48053005457f804d008a2bac03e802f00262bec34a84e30b0e00a42af87568073005457f804d008a2bac03e8037150e004c57e80391606225c04786950ce602cc53682151aca1ddc14b8cab0db2015456440b386721ca463d408f912e005457f804d008a2bac03e8b07011e0ce477183d91d01023e00a8aff009a0114575807d006e2a1c0098a6d047a35947168a9e80732bf400a8aff009a0114575807d006e2a1c009808f14da3efc58086c500721a54271858702824cf201cc01515fe00dc5438afd011e29b40038fbf16021b14026804515d601f458387fb1d020f640488413035206cc22b901b007220c4881806f09c21c5c1cb8f150e9d023e3fd8afd002a2bfc026804515d601f4583802f011e1eb423f86c5109a2a7c1ec80351c72033404881a9016600e2066c01515fe1b143fd801315f6001c34a915d010e0a1c99e8ac9214a09ec72c8c4c811f005457f804d008a2bac03e8b0710962c04047804515d6005457f804d00fa2c1c01b8a8710962c0474183d91d1e10a44ce901b056201ac10782171b1a069456d40b389c21c6c097827f25c5023e362801315f61a5404385870afe2b24895876c80fb40943064045809a00bc00a8aff00261774347888100fa0fd4602887309f22c0c3d687f9160203340478afd0ef2201c5368313008a082a047c04d00261774347801515fe220403e83f510e61fe40c88c05160600dc5438afb005e10a404780b2819b004c02685dd0d1e220400a8aff00fa0fd427c8b0110e61eb46028b03006e2a1c57d802f085226740f58fbf15fa023c56d8d35019901f6009801515fe01342ee868f06ea08ec03e84150832044c2c1829280fb01f401b8a8700262bec00a8aff009a17743478b7f110200bc214899d180a21cc27c8b030f5a2c040f58fbf15fa023c56d80cd9ef2287203ec01515fe004c02685dd0d1e0ddc2238881005e29b41c4807d10e613e43fc81d3051e0f640fd407d802a2bfc00985dd0d1e2bec1ba823b0832098c0898583220e1c64564872911562c0a02bc21500d501360268aeb002a2bfc02b8b07005e213454f80cd00fa0fd420985e106ea19cc25b84e504763622066c037150e005457f802f00ae2c1c0268aeb00262bec4ce8b03019a036457e840b28ca266c350859105ba03841bd843b201103860bc817706a90366017801515fe004c57d81990dc903360178037150e00540268aeb00262beca32842901672b6c69a8f791156072a056c37b00a61a9203ec01515fe015c5838013109a01f454f404d802a2bfc02b8b07109a2a7c02684e480fb32ac033406f88be116c44b81c4805f005457f865900ae00bc07540579102409461688c4805f196400a8aff0026015c0178e7e80af196400a8aff005e19645838e81009b0f6400a8aff000e004c01a804d09c6138401c404d9c720cfc36285f10bf203d41bc823b0e361c5c07081ab02160edc1dc82b10ed20e846c691e50c5100e671c834b076e0ed40b382b71b8100d636283f5011a31ac1404015806e2a1c0098afb00ae005456d80390bba00d41fa8415011a2c1c2b1884b06ee0dd4580824f009a198c17a88e51e1632dc082404d87ea0f642cf80ee806b00e4009801500ae00d407583d9110221cc78b860d061238bc1ca4035802a2b6c0098afb00de2c0c01c805707b20e6c01b8a870852267401a8e39160e0cfc3db804d01de1bec7bc82f700fa2bf49aa8ed9051624841e7840d171e0d4c29780ac80fb004c57d899d0dee119c350869f1e16065c2c881f6809b2c1c56d801315f62c0c37a899d0cb2198c33080b315fa1bdc35f879308ce013478585f901ea01f2059c6590f6e2b6c0098afb16fa30cc56484b70be217e430580f514a21a1408e869d20e22012037c01500ae004c033c47d112e0f641ca859f081e0cc435a40398026015c01c8067027603aa033c89707b2105403388730ff23b8c4088e1e8073015c37a801300722c044258b07110210544008f168073004c5818057007201bc5838e7f01dd01be1ec8881082a3c5c439870d0ff100e600a8adb15d6004c57d82bf00ae0f641cd8037150e10a44ce81bb046600e4583888117a62bf437d854705ee0bf201ccaeb00262bec21481bb00ae0e6c1198cdd057e267470382310df5005602b8cab16061bd40378b070f6e004c4ce86fb0df212dc00a8aeb1cfe131c70982310bc5005605980150dea013c02b806f160e32ac01b80390bfa02fc07783f5019a0d2c2f88bc703664492066c5e71b1902fe32c886302a102ce02b86f501d601be65583d9284e220420a885b1b1a194c32a82db064d015e37a803700262bec0598afd00de13b405f8adb00ae2c046558cdb160502fe0598afd16fa01be0598afd006e2a1c0098afb133a02fc56d80cd15d601bc034d0ff00d101be01b8a87153e02cc57e801315f602fc56d80cd1d022c1c4408aeb18a22c0456486f5133a2c0c3c687d100d201bc20381f106e903366288b011d0600d64408b53148200d205fcc511602509c74140b39d0622046288b010f262f4c5f785530aba184204dc66d0582253a047c8810b4501f60fb837880a31ee42814015802a038a01fc6cd0d961dac2bf857d06221d9a01bc051160e00dc580803f160610a404786f500fa) (ReplayFast.packedGroup 6 0x4c57d899d11860c8467180330ea61ed4679903706f500ce00a8ab500262bec69c82650eee2b240cc86e30725005e00a8ab50026001c1a78033009a21740378a6d002e2c0c190803f00ee0e6c1a18d1b06d608141cc826b022a08ec1238aff011651dc02380b1012e08bc19f80990a26023a045c06f14da005455a801716060c8401980771a360814135824715fe013457e90fb01161b5c36287e11bed01de026806f14da00fc00a8ab5002e2c0c190800710ba00cc54f81fb01262e5c68283f7012227a411d80f5086e294457f81b90d8a1f842158e190e26062c0a44017809a005c009887d126e050c0fd406f802e2b6c03b806f0b9101de02680330026005c1a78015156a0fd41fb83fd07fe176454f834307be346c102822d00ee022c43e814280ef2a7c42e875100ee0adc4b28dc10ac60bf2037c01715b6005455a801315f60134019899d06ee03d403783bf07be3d7409e8435086607ec6288541037207240e3893714a221f41c18e5b028e2c0c5648041063e141424a859909fa0b4c652406f802e2b6c00a8ab500262bec1bb80f5009a2174019899d00de2a7c0fd8093126e2bf443e8e85092a2c0c56480e1106219fc06683830096396c0a681b90c1610d48868aeb0a0236040e882fc81c3005c56d804d10ba01bc54f809315fa125456481fb126e21f45818015156a004c57d837706ea00cc4ce836f255a485c1028a51088e34a40e480f7231e10d457f83c5049a15e2037c01715b6005455a801315f600cc1a7899d07360d0c68d9217045a294457e81c91d0a10d421b82cb21061162026c033000e004c57d801715b6005455a899d160e3a0c10c834307be346c45187fb0b96172424284d9009a485c1168a5115fa07240688d4916fa3a143538435086e198416580e2809b005458384d901d61e347418a6d16f62bfc27d875501c243ea019c0c5006500fe00a8ab5077e0f7c54f81fb20aa24dc43e8b028067076c00bc01315f6005455a8031002e03a42eb8a511a92196402680f50be6111a00bcd8d0586194c7ae813915fa1954018800700262bec00a8ab5133a00cc5838e8301d6086468d926f24da0ac45a388a3040a08a40d680170ab629b43ca86c50c8a2bfc29d803f0dae260c5758e7f01ad00ce09c8afd22f22c0c0198b0103f61de468d82050dad00ce6c6803100662a7c1a18d1b24de2dd411483f504ed00ce3a88015156a03bc575868100262bec00a8ab522f250ec09c8b0310ba363416186531eba2bf4018899d0c3a29b403784850bb6185456484931156099469b865b00661b4c788857a80df45e45818015156a36343298f5d0c3a29b4190813915fa1b6436a820500de0dbc33f8d0507ee04042338be9093503be09c86531eba2bf400a8ab501de29443009183090a1b64102836f0cfe280407a8d0481df45e458186531eba363400a8ab500262bec6a48dc9012219645648a6d0bfa08a4166836e81c709bc65f40e18e3a356206cc7b91ba5035e34f85e10aca09f2059c6cd21e5024e5838d9f1606024c41788310cfe02cc09c80cd802a2ad40098afb14a2072400383f7133a341421b910d086a03d422380f9063e0f141bd86a50cb23d6a059cd9f1606004c09c80b314da08b44548c0b072a1bc4251820c8167004c57d8adb002a2ad41fb8467133a0c845bd8aff172e41546718be90476090c11f83c306f63acc3d68d2122d61c6c5648aeb096e3ed406d4093960e367c581809314a2035c5368015156a0c840098afb133a02cc57583f719c62e5c68289e920aa2fa4121823f02022bfc1e1837b0d7a3acc41987ef1e760e7c56d40b3960e024c52880d714da005455a80b3159220ec35e94770e4215dc14840b3960e17746cf8b03002a2ad40098afb133a166413287ad02721a9c34f8adb0382071c32c857310f219b41fa894b12a625342ab82d51792122c24887bb099e13da049cd9f1606004c57d8015156a26740e4809114da08b41b78517018a2c041fb8b971a0a048c08d910d086e08ec07b804106260a64391873b15fe2b2412682531731024600a8ab500263b8457d408f896e464c215886b057a1762023c015156a004c57d832119c60814113826b04e2090c1238aff0f222bac32d82dd1172011c69b859904ca023c2bd877b0d4e071c00f408f863e338c2998eb319de15cc13582470af501f62b3809a80df1ddc2a0878316063d7468f40678af21722031c1c1037610d202acb7d067a011c2188270806300c4071404d802a2ad40098afb018a03a477c8a50808b216c7178185083621ac1dd834b232602ec23d8471001e51dc253841d077e406c43c403780722c0c35e8013009a0af4022807100da0f8416b87ad0fd6216c378800f10d608342e880370b81013628983651ed60cfca0a40458d7a464c15e807100da0f8416b885b0de208342e8813e807b1af43f085b909f61dbc15c91930afa05641738063168900e635e8dc502fa006a01bc6bd002a2ad40098afb0332129456486eb04ca1c8c536402f90fa0e42014c7d110fa05cc4394015802a2bfc009804d008a2bac03e802901263972014c01515fe01340228aeb00fa2c1c0098039005206d4017884d153e00dc0848066806f1c8c0d481b501221af403e83d908ae0d2c270803d26ce34c4139827508b500be0268039005206a40da801515fe0114575807d005e)) (q (ReplayFast.packedGroup 6 0x1d9a008c01115a500b62f885fb0be9007600e802d106a213401c403d83e6057201cc0030025007601880f0803700748be83b88007000c00d403782da001a018c643000d009e0e084050869005e2828439221a0f2c2134015805a2aaa009c0f31661001e00d80eb002e2a1c00a8ab5000e004c0558a9f004e2bf401888a3006e2f4a018c01b01d6005455a8017150e02ac54f802715fa00c401bc3bf22320d4c102855d001500c600d80eb002a2ad400b8a8701562a7c0138afd00620ac43c986bf17a6363456d8a150b9227b424287350dd500c600d80eb0f261afc00b8a87000e005400987730ede1604173800b0dd608141a983bf17a6204c45140278026005455a8007002e2a1c00d80eb01562a7c4ce9075004e228c01880330b8a2b6a019c20f034900c600380150036004c4518017150e02dc1a9402fa09e1d52013c015156a005c5439075004e2b240558a9f00661504742911915b600c46c6802f1ae6006c00a8ab500262bec2fe86151cfe3524528402f803603ac00a8ab5002e2a1c0558a9f05621e341028215005d00ce3fd802700262bec00a8ab5002e2a1c00d8b070052212c4ce852900be35944a48a6d006e294426c8032806f072419e403380262bec00a8ab5002e2a1c00d8b070052267412287fb159200cc01b80e310320b7201bc01b160e004c57d866110ce3cec3e381e515d500ce00d8b07002a2ad4009840b056a079473f40298c4e218c7d0402780362c1c42580eb002e2a1c00a8ab5000e004c57d80ab153e26745be8adb0b8a228c3fd80290926363401982c3004d00ce00d80eb002a2ad40038013002e2a1c0558a9f16fa2b6c2e288a30f1a363415888570dae3594102802f94da0cd41744029802a006c009800701d6267457d8ab5002e2a1c583884b16fa2b6c0558a9f0b8a228c3fd86d90daa085c01385931b8e266c34f84f714a22bac25b8601017d009e29487870c4e071c4ab840508063d1c040401b802e2a1c00a8ab501562a7c4ce802715fa00cc581802f10fa00a456d814b16022bac742803700362b2424a8bbd097228842e6820f00c900de00a8ab5002e2a1c0558a9f00662c0c43e814b15d600bc56d80291602009c57e899d0bca17840ce86591b8a143457f401b802a2ad400b8a8701562a7c0198b0310fa052c575802f15b600a4580802715fa267425b8cdf0a1a2bfc00d863d291100ce0138afd002e2a1c00a8ab500262bec055899d26aa00cc27887790dae083c01c8037007e0114122853f007a07bc16e404580262beca3784f0807f005455a80131f422bea01ec90b127a0a942358758806f00dc0138afd002a2ad400b8a8700661de4855865900721b5c1078fbf09e24d5405582fd0102243449f8909054a15143ac87ad0f5e094404a837480731ed48234033804e2bf442e8017150e005455a801315f602ac4ce88d712ca00cc57f803908760f3431381c7284210e409688030df20fec351403980662bfc0098afb002a2ad400b8a8710ba02ac4b28fa901b2053c17e4037833a067c1bb4033933a004c57d8015156a005c543802715fa217405588d7007229b4466894112ca2c049aa8033006e149c2dc869f0eee151436a4039842a35946a8835302f610ea01bc85d002a2ad40098afb002e2a1c055896511ae2c040138afd26aa2674019803715921a7c32c8e3707ea189c122843b0926153201bc6c50fc2005c5438015156a02ac54f872f010e463c388841d15d612dc7fd8e368067005c5438015156a004c57d899d0b2216642cb8ac9048a021c313819107fa0bf2013c85d002a2ad400b8a8701562a7c019875100521e4c46b89651606009c01e8afe804f1e4c35f801315f6009c53680370b322b242ce873b19062b6a01bc01315f6005455a80370d3e1a9c18c81c105fa0604836403780262bec40680511015009e00b8a87002a2ad40098afb133a230c01383cd048a165c67980511d65009e1909421087204840e3837b004d00ce00b8a87002a2ad40098afb01562a7c4ce8b0100662bfc01b8a6d118646848348b03005e21f46cf8adb02960efc7bc8aeb06a63c2c15f8063040e0e7a01bcb0100662bfc01b8017150e005455a80ab153e00fc01c8b02807f367c0b88735077e2dc201ccb0100662bfc00b8a87002a2ad40098afb133a2e643d78b5d019600e456d824d007e1dec2cb8b92807f3de4785824507560ca201cc7af1732004c57d8015156a267404f8ac90b3212fc2a586a6806f005c5438015156a004c57d80ab133a1ddc605879d02ea2c0c5cc87af01b22e4c5ae80cb0b2e0914485893d03da11b43ac4033806e302c0ba8015156a004c57d8017150e02ac54f87a722321ddc5808039160600cc53687230d7a267401f8917063e011411d825706f20dd40cd83f506f620143d6804704aa13ca023c3b507720d2c0af80bb001d011638b871317661eb40c8837b100900de5808015156a005c54380ab153e00e4581803314da1c8c35e86eb0dda0814110822b06a600dc1df804503f900fe5808015156a004c57d8017150e02ac54f8039160600cc53687230d7a00fc3bb87530dda202c1028221045616641a9803715920efc0228106807f2c0400a8ab500262bec00b8a8701562a7c01c8b03006629b439186bd100e33c43d68ac922fe4e4c38881a304aa446c26a873e8067005c5438015156a) (ReplayFast.packedGroup 6 0x8ec0e5871b159a12dc2cc84f709fa2064248801e802f043c05880f70022023c00b40fd8022043c0478936802f1efc3de8401126e005c3c287830ffe10dc972814a802f10043df87bd0f5a1bd436d811702ea217c7d08e8506ea1b5c36a83770476403401281cb029603f400b8a8080b7057408780b10f7e1ef407b805d0022023c02d8aef080251947fe9089126e25dc80c8a8a80b7303c08780b10f7e1ef407b805b0f0a1e0c3fe819b82961a9a02dc10f016203dc36d87bf0f7a100408b885f1f421b5c36a8377201a009402d80fd05b901760ae80f70022043c04780b100622b7c02e8199932a10046b58c370cc624dc5418ed9028f189c00b850505e101760188adf02ba00c408780b1002203dc02e87bf0f7a1eb44ca86f508020664562949710320b740a387ff022e05d20ccc0110d8a043c058803109b6072c4268cc504762a6c09b81b282eb1efc3de85991a6e2064040890904a241e202ec6c500ba2b62076c14b0d4901763d6865d109a2a6c2d387bf0f7a2654200946502e603b416e8175034610ec02e819882bb00c45728b19021e02c40ae90b3217a12f443380f516fa03fc32c8f2b15a505760ae8031021e03dc57287ad163226c400886c50dea1d4405890bd033608ec17c871b039612dc5698db50ad2526c2c9803f1f56198c7d08528833742f41ba415d80221bd43a8810f0c562bd42f081498ae2067a07bc10f1fd602c202dcfa11eee0912008c011021e023c0ef81fa8023501c0fd810f016200443e08c4523f2016c2ee8feb01ee212c58b8b1f0df6016437c8149151e3ba45be854712660574202840310c60dec217415d986e05c20a4c10f011e0d0c0f083f10ac201cc2e580c5218903de01891bc80b7043c058801123f231147ea884b15e62c5c58f865d1f42016a008c1fb021e023c0ae81dd035e0e6c087808f016200c407b81e11c9a06c41d38d69238e05248fc87790f0626b40a98a5900522df4042801106be066a07bc1af021e00c43bb8d9703620f7c1a1856100e603fc862861f106603dc36380dc836302c40d88e4d248e02c4887884b16fa32dc56880b914b107861ef885a835f043c04781af03bf05740eec13b181506be087808f0276044c88c885b03ba043c0188777035e01cc1729390835f02c499b940717b6491c80a81df035e47e47428f7926aa0754a3284a883bf442c9d391f91d0a3de46de865d0a9d077608780b103b700c472641d9944209120e8caad017a34c475f8a94839b031409541cb89b636220e2c43721a610d20dece8511ae09120ddc2fd05ba09bc21d8d06836b100c18c942117d204fc22c41b394d24d6483141b190962c5c10d8a8e835f06bc5748b1d152a47ec24386d6835f4054a0391f909da491c0d88e4d100e20144d18319211606ba0d8d24b1e6a1b5c24386d4835f07542ff41378d8a0d0c1ef90c1026e0cfc15c844e835b0ff416e41ab85ba141421d8806826f430409b833f23c20ae42df41a98cce19920d1c43b114e09ba0b9cb4702e5067e0e888d3007f00fc3e5411d8dae2ef400840f7a75650b47f840c7818e03dc08e419b817229d20ccc1d50daa51bc2544197909a4bfa093c12702461e520cac26f0269064e2ea8a96832305846c6413587fa04d20c6c6bd0e42136c295418b905e1b3436584b08313041c3b94127824e061c13c8036830f0424365876c830b060c3af817c830720bc3658181806e0eea0bec2b125320234097928882f71af46d340ed8f7e03b20b6c6c50fc605b20b9c1730ed905e625b868882ef1db48d38173820e01ca0b8c3ab099505b6086876c82d71134597401980321b1c270833f090505a635e871d09ce1baa0b3c55d016b04ec039402b8e6a058c0158127006e1b04375855d00e100ae39a80bb0276044c05a853d11f201cc2ba8335005505960b2882f02420eda0b2c8330dda1bc41d9873b0aa202ea0b1c6c31aed058635e87231871056609d8158807b50b401e415f81fe51da0aec85b02264462090c03702421b04419415b830a088c0acc11300e500f63b39351007900e607f83430c3e20cc09d81130d8e01cc01b80e7007203743d180bf0155054e0698c911aad0276393809c829f216c0898bee8117022c00e814e82a3022c0a7c84b0025052e0e381c1084d0326064802482932afc0f18abc828f2fa421d8cf0828700348cf41418f862f8209fc8070a92202a079c31d062d016e32e80f280b3016c02c413d8d7e1f6a036c06d2619001e316800682771924003412f8c6a001a096c62f000d049e0b28006824705ac00341218c66001a089c647000d043e31f8006821b14dc00341098a72001a083c531000d040e2e1800681ff16ec00340f997ca1432079c7b70a35016602c81b0810b02142e5402380460772060c5c7018103c6081815a813b02e404e40718e6a03fa032c0710c810086010806481df16f42444025804a15e2075c0230ad9039e038926c817b1afc05e40e18e764f1206cc37d075d0336364829e8197000c34840bf8576001a05dc63b000d00564268014803b007431040b7803a184a058c01d059102ae00e86b8813300740874095803a48c2049c01d1c31024600e8a78811f0074451408b803a2ca203bc01d072d01be00e8b2c80c700743144051803a1d32026c01d1645011e00e874e808b0d2c073403f85aa258201cc3db0552))) (q (q (ReplayFast.packedGroup 6 0x19640248a7b048e4f3420f40498f3a00ac39a8163020500ce00880050f3a17240fd84850686410c09d81130242172c03980c501cd009600880050f3a2d2c4124021806249d200fc13b022617242e5807305860322006c0bf021617e2002c031003e2ba40878b13163a2cac56189b900221fec02e8fa100662a540028b251a122884145826f1236003402a8cb714be29ec3fd87c5064a338c17e87c302821be46ad8ad7096e13143a0860b009600840508520801b2ba44dc8fa11a1228843fd8af919720afc07186a5038203e2002c01f00662a54087803115862c4c02e8fa1002200145748b1d137241d43fd805514f6003452f80b912f500360e480c71aae12646654005803e00cc54a810f00622b0c589805d15d22c747428fa113722be483a8245126217842f186f504b60034002820f177a1b5c266807f01ad003657c8101137241d4137824515d2036c01284c302561b6417e81ad06a200341ba403380ba00c400f8ae9021e2c4c58e8b2b158626e400887fb03f63a145168033164a017c0e48a5f013a29ec4f291a1171e1f0c0a540338062007c574810f16262c74595805d1d0a07ec5618fa1137200e457c85e30bc24b34080825b013a00cc53d84c31b02126c024837321a1017e1cd8ae9163a34241a78fa113721a9402f808f02de038a02ec031003e2ba40878b13163a2cac56189b900221fec0338b251a1207ec03e910f1ef2288402e828b00aa246c3e2832519c60b743e1906c80fb043c5898ac3002200c45748b1d145a213c59289b90ff601f452f809d14f639449ce84ae80fb0d3c5748b1d164a34244dc81c91bc201f402f845904de2be40a1833b1a4902761a183df0706485c1b480e502261d2a03ec39b069e17745748b1d164a072402f8d0913721f1403e808f04de09845bd83fb1ca101f60e480d10d4e046c03e408f88b20a2c874405f8f02438a02ace851ef2354410a805f0512034c1a98949117a0152033c031003e2ba40878b1d03f6004403380ff0072443c5be8ad7196e027452f4067803e2b0c0188ae9021e2c4c58e8e8503f626e457c825b0cb600cc03c8f7920ea091413782dd026a0dd412481a48067007c561803115d2043c5898b1d1d0a2cac4dc80110ff628b40198a7b00ce071c844833d07fa037a033c9e5032a01261bb83751352040411f806680672b5c39382610066297c0258383284633dc0554033839203ec024401fa44600c4087801f006600443fd8e4d03f6150c4258fa1135a2c5c9a38b1f1d0a219c08f840b0f8e2dec145808e8067501c8e3801f002e076c01980110ff6043c018884d1f42212c4d69347154e219c01c87ad151e3a1483a907916fa14a411d8ad11aca454453a40338dea00443fd803281570f7c1a18b8302261fc41b5403390962bcc9a385e10292219a00fd4070066007c00887fb00623934331866110be218c8e3884b135a2c7c08f8b8f056a3a14052c081011f052c48d81c48067471c01980ff0cb20044087803103b6212c9a3837716fa03d4568809d0155017668481d880b700e40fd4033803e009e32e9014803f043c9934017821e3faa008c10f011e02c400f801103be27e2008c10f011e004400f80330f5a00c4004879317a6063c1df86bf002e02c47f58027109a077c9828aa9131229f41f98f7905860b64171875f0a161fdc38482eb06f635c2019c79317a6063c35f83ac803f0044087808f016200c400f898d15622afc55c893714fe00a69aa884d004700cc035401f802e00443a8810f011e02c401880fd188a3fac056802900ba007c58a8a8b1ef2016c433842f0f921014052859105fa0dec28280231149016e7bc86610cc6218c80c805b0632421c09f82d280b7067c02d40a58b2e35c202dc9770a0a4ba41e580a4803f00c408780b100221d4400b80fd1fd6023c056802900ba311476c805b0bba05e476c8c450cc2198c00f86630cc23b644268c45151a1bec6198059036a0b540cd893b0b3205c202ec19915bd00a67f58c4515ca2c645908a9100ba17746b586f90cc23a145be8029221209bc294893303f21b5202ecae50c562bd43e48e1300b902b608780b10022005c04780ed0f6e21340568aa481db043c0588011011e213455480ad8276044c88c8b3480bb18ac57a8cb91f423a1488480e301d9005e008810f011e00c436280f7002e002421187210e4608f401787ad03be2aa42d88a96805f1e4c3b7876d13da1544005401781ee043c018801715622afc55c80110d8a023c0588117109a24dc54b8a7f015a03fc02e87e50fc6003c05f81230176044c3ae8769021244641a5802e815b3b644c681d71566427c65b94651ef201ac10b80ac822f005c08780110d8a02c43d6884d152e01762d3813b02e5005e0ae80f70022043c058803100ba005c426811702ea2a8c09b89a5080235ac0a3819f9f5a17220bac117002e03dc02e815d0022043c04780b1006224dc0ba417990ce10bc7d08405080616440d54175a5ca35ac76c8863028f198c330865901fe05d47bc814682eb0ddc07a80ab0bf23c540bc4117802e03dc02e811702b9051e282945c822f043c058805b238235aa02dc011021e023c058893700b619842c8842e80b73b646078d6b0cc61f4c00fc401028d005e0ae810f01621efc3de87ad01ee017400886c5011e016c00b8401126e2a2c83c90190c4e) (ReplayFast.packedGroup 6 0x1aa00fc0070012000400f803b1fca0f4c102811d019d007e003839b00022f9401880cf0852008c8874007800e009409d801b0089001e0128009000e00041ec83e71fca2d1c87d83b10ece02340ad81830ebd001e012800117ca00c409d801b000e007c014c03514c1007e00084290051006e5a380010d8a05b4089817d00e50026004920900124ae400f810f0012006c01f884d14c6006482892d6803303fc36288330cfe04a408484e1008e006428a802c80370004214823d1546262453e8cd100d50026004801b003e043c018884b161a29640108039135e2bca010c7c12521002600d839b003e0004214800913622c645938a771522471410a80a28013007c00d8001006200248e3910f10964d6c53a401b8062017c02a810f003e00c4015865d003601e48e08ad914d64074527401b80ce006c52a8cb71515006e00f8c5307360004214805900ce007c03b801b0041019e00f803100ee29a400d8f51171e2b8202ac01f0062017c02a8b1914ee2b94548901d14b5017e00083d9068624dc09d811300e60ac42f38767088a207a02ac031003e314c1cd80010852015402f806700b22952033cd3514d618e4542405f803e00c403b8c5300020e6c2148055003601140108059948a015c5214045962a1edc9a640218042407401acf37171e2a32010ccb714c1006e07f800107b2043c3628035004238e400d80930fca0a1405f812300ce011200dc1cf05fe521400d405598a600042148adf15064d64035402b96122b745298a89203a29ba00fc01f00fa482200fc07d257201f4087803f021e00ac03e801f0062017c02a93130cc2198c982884d188a2a8c5238aa50f6e43fc37d80591bc206ea00fc07d2572043c03e803f00fa043c01893130056017c982884d1546291c61f805525ae1edc6ad801e80ab015403887e5017d01f6000805f06fa00c4012803c80bf017c904805f23f200c402f8001019e4b94425910f000210a40148b1680f74b944258a59151e102c6598d57187e0b3c0df407181fe033436281a7010e029c6a28067821202ea02fc025006221341d18a7c805700c4000802b00be0df4904803d80020fa41a188d9007a31fa02fc02b03f60004018802b02320304067405580020df41f486c50106061c09d867f255e05ca024c025007f065c33a403781fe17c42f981a10067029c05d402b80620094426939a804b00041ec813b02262d1c03982b1066608740c2402181fe1b14099883309c200b2004c00915bd004600083e9220900265718a83019e46ea003cae11ea221345c78a9b019e29a2000c00300010016469857a800300c400880050002001c0048021229a00c400880050002001c004810f004208f439a884d03a100860878409000a1d4400887fb00622ab44c48a9715362a8453e90191dd241e41bb8025047600845528b7b056a093453180490e6a219c71f87c709da4b1c1e880e3103100863e7814480131afc00480bd0e66390c08385511dbe02d2003c113000a00443c6812722321b3c08180070042305c15b818323e9008688c83b9056202d2003c78d024e44640ac80bb056204242344001800a1d4400887fb021e00c400089b915862ba45898b1d000e2c940108409155a047c1b689e9049a00cc01583c1010900ae742802a8067071c1e28434805703ac29486d6804326e43a8839b00422a547bc91090379001e0028011021e032c0038037244900060188033007e0004204930503264b944268aa314fa2a941ba811f049a0692000c03100664b941cd800115622ae453f8023a212008a000c401021e150c0028011007e00cc3a887fb0056000400280110f1a049c3a887fb004a2dec1bb82b501ea012443387ad030e02cc1a581031712030a024c6610cc60b0404088e7123607140e4804880034b9458a8a8d1d0a00941ba83771ef24064137852911c624144ad8d65196e0154433840b00f6000412840558cc601267cd85ca8057043c2a1800500221e34093803f006200cc97287fb15be2b841bb8b7b023e0ad401586a1053a219c0e081c90bc21eb43e38359030e02cc054402b8cb2198432e866300560b0456c8541103a239c07f9119020a02ec3678109015100fe018810f0022001401b930508121d443fd8feb109a2a8c0128b7d153a0d5c54c4037800a00443c687cf0d8a04ec0bb4033800a004401089f90022001401084090062043c3fd8007260a0d3c7f5884d154626245528b7b06ea093c742811f0056219c7d087c70296023a015c6610cc60292010c78d024e0f7c3b3813b02264dc2003c011000a1e3408787cf0d8a05b482f81870ede041c33f8f5d0276001c097817302ee0abc16b82ab08420dbc00780dd259604440db400583f6008408780110ff62cac5869347004a2bcc0028033163e00ac94740338f3a057c1a5802b02d1009632e81a910ce178479d88d3053a00fa010c021000a0044087884b15862c4c0128033152a3de401b81fb0bba2c9415a89b9009200ac53d841f16f6230c5c783ff0f860bd41e888e51a92000600081048057077c07f879d005602fc096885726a204ec089882f00e101265928659009229ec20f8b8f033a15cc04d4037964a2c4c15a89b90f3a2be415f81fb03be01542f185e11972131c0788ad709d6079c39983f50206017441986c1006e215c1db405d905e38cc1a54055964a)) (q (ReplayFast.packedGroup 6 0x14476f822f094219fc28b400d800e00340048005001e006c0fd800106fe0fa40ac8edf045e12140e68370801f002435e8007001629ec006810f165e2ba40028b131372297c0138af904b634d46f0865b001e2b5c390815702b1003e2cc80431dba03cc242880d170a09c2005c009000200141f481251be6002c0fd400d801204e40024009800e2cbc58e8005021e002453d803115d20034592809920d2091c3bb8b8f16561eb43ff8113030e09ac33f82050da60bca006c10f000e00c45748b1d001229ec597800516260004006803b14be003c59591fb1a7a34244f2848f00b62c741048ae913722be412d8de101b5003e0038001000a003401d8a5f00622ba458e800914f62cbc4dc801915f234d407d8b7f1d0a37842f28fd907ae084c694400d800e00c4a054009800e00140188ae900020df41f481590276044c11480d906d2031433f85cf20f600ec0bf4005800a001c0878b2f00020024595801714f648941ec9069164a1af40068721001e0e4c376805d094205644f68225030100360878007000a00240068017244a2cbc5958a7b152a00c45748001022a2c4c4dc842915ae16640988533001e22ac3538211003e121424880b700a608144aa401f89ee173c2b780d50779005e006800700122cac0028a95021e2c4c59789b9000210a4130803115d2005c592816b0f8a007c0148ad6803f16647c48f6f25d23de42974017803e0012007c85303bd00360038a9514be00c47fa4009800a001c087800900564892004c009000a0004014800b8f2600ac087800700462c4c5978ad71c7e1c8c0ac813b11564fcc32c855119322cdc23a80bb256a3392004c005000e2a5452f800b05f500160038b2f163a043c0028b2b0ef20262002c007163a2a5408789b9000210a40028a7b047a015a002c10f000e2c74004803115d204543a88b2f152a2c4c4dc800108520e240128aad1dd62df456b804b001a2be412d80691d0a2c943978361002e00143bb8785087605b40299071001e360406281d305ba396c07a8fd8800b07540028806802f09841898917218e0b0c297400d80962ab47758389165e2c7458989b90c1602e45928099221243fc3c1826f20e20314625814d037203d41bb86a108ca1a9a004c10f000e297c58e8a9500622ba40a98098800f001c004800d002e482400dc00106fe044c1ee401780120004006837f07d2001c09c802b02b23b7c117848506e203142e79304801b00348fc802d002e00c400d800d0012001c0ac82c310964b945478ae3005e197457980ff05360082017c69f0d42102c108824b06f500b600084290036005c018800d005a002408a86630cc2212c5478a7515c63ac47ac86a704960ef2016c84b2669006e0048001000e00a4006920900624b9400b800100120e24006800703be033c0ac885302c208ac199806503860a54020884b151e3c2c3e08ad11d622c7c455880b09fa356c331891704a50036003802b2572001c015879300620024087801b047a499c9898a63001a00d45a58392801b00ac35f802f153238fc61e8051153a1f94383828501fe0032015c793000205640898032803700041c4801b005303840ac401b804a00043c9814f0d7e38fc391928526261664014801b02b208ac199821d26063502014c041051a168427f401b80022fbc1f584530312041c1e492bf0529002600491f9006200240878a5b28a22b94003800b152200ac53b805f004e2aa40aa8b208013001c018801b0012482400083e9012e00f41a18445076e50b49378158804f03fc0af80af0c3e00b2004c00100360fa408780310012001c3c9805f02b202f476f822f0a2e4c0c33f91030942018c02880ef007d006e018801b006e011401380310012006c01c925f005232dc86b8a58808b212c03d8ae2807303fc00d80310012043c003815f007207ea01bc10f006200da01cc34b1a2e1384016c18d00c600b200dc0090062043c11e8001000e1e4c0ac81130066298c00d8035a0a24ada019c6bf02fa0434036401b847a00449338a7d148e002e6ab80d3040a028400540118276006a004c007000200241f48011234a19fc09c85b48057004433f800107d246941168023027a41ea004c10f001200ac01a8037004e00ca01bca53151232dc56e40358056043c0048007013e2dac00381910f523632015c10f00120122011c6bf0f2600042ce8191009d00260038023021e002400b803100661964015800703f603fc00083d903be00d439d885302b2058c19983d500ca097c0b28445290100d6031803680670004904807b019d00ae003801f8e46008c35e81dd0dd900260038009003e008e1158158803f001c00f86bf0f26043c0058d310e76018c2a8932f0eda161c2c285f701fe00ca00fc00103ea013a004c79302f605840b340078012001c95e4009800e07ec003801f00020fa4004803b06fe00ac000837f07d2401407480890316013c011867f1c6243ec0238c9b0f361dcc0948fc08057213454d8a99177a43d468140238002189474b401f800e2f9400f80010852213453e80231535007e25d8007800e47e40038b190012000400f803b00c23f945698ae5040a2ef200fc007163226c41cd800108522a44012805714ed001e00391c7000e0024000801f005600ec7f283d3040a34f45688bbd15c500ae1cd8be5000210a4425910f23ba) (ReplayFast.packedGroup 2 0xc002800701220004009800b00ea0022005c151000b00140058000800f0004003800b912e053c3d28158800f00140458005003a001a004c06f0012001400880948013414402640078026009400a40058006043c0038b2f001629ec0048001000a0fa40068b2520d22cac01580bd02b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2167777 : (runProg 6 (evenMask 217) (s2167777,get4 s2167777 0) p2167777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h44 h45 h52 h58 h59 h61 h64 h91 h110 h122 h123 h125 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2167777 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2869,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z837 65),Z3978,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1541 27),Z2253⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u126 Z3294 126),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z987,Z4051,Z987,Z987⟩,(R u65 Z1685 65),Z2419⟩,⟨⟨(R u27 Z490 27),Z3496,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1144 71),(R Z4135 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1827,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3905,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,(R u71 Z2000 71),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2906,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3996,Z875,Z875⟩,(R Z1582 u91 91),Z2270⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3310,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z4082,Z1004,Z1004⟩,Z1722,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3603,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,⟨Z1181,Z4154,Z1181,Z1181⟩,Z1849,Z2676⟩,⟨⟨(R Z709 u143 143),Z3923,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u61 Z1443 61),Z2042,Z2792⟩⟩,⟨⟨⟨Z141,(R (R Z3100 u122 122) u123 123),Z141,Z141⟩,⟨Z902,Z4014,Z902,Z902⟩,Z1618,(R u110 Z2360 110)⟩,⟨⟨(R u65 Z412 65),Z3359,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1056 u69 69),Z4099,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1754,(R u121 Z2522 121)⟩,⟨⟨Z569,Z3668,Z569,Z569⟩,Z1214,Z1905,Z2692⟩,⟨⟨Z749,Z3942,Z749,Z749⟩,Z1482,(R u121 Z2107 121),Z2817⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u61 Z3226 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z4032,Z951,Z951⟩,Z1637,Z2390⟩,⟨⟨Z453,Z3417,Z453,Z453⟩,⟨(R u70 Z1099 70),Z4117,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,Z2571⟩,⟨⟨Z610,Z3825,Z610,Z610⟩,Z1300,(R u110 (R u70 Z1951 70) 110),Z2732⟩,⟨⟨Z787,Z3960,Z787,Z787⟩,(R u126 Z1516 126),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2882 u52 52) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3982,Z849,Z849⟩,(R u27 Z1547 27),Z2257⟩,⟨⟨(R u71 Z308 71),Z3298,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z991,Z4055,Z991,Z991⟩,Z1696,Z2424⟩,⟨⟨Z504,Z3505,Z504,Z504⟩,⟨(R u71 Z1152 71),Z4140,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1831,Z2627⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3911,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1418,Z2005,(R Z2778 u62 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2910,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z4000,Z882,Z882⟩,Z1587,Z2275⟩,⟨⟨Z368,Z3319,Z368,Z368⟩,⟨Z1032,Z4086,Z1032,Z1032⟩,Z1731,(R u110 Z2462 110)⟩,⟨⟨Z556,Z3633,Z556,Z556⟩,⟨Z1191,Z4159,Z1191,Z1191⟩,(R (R Z1874 u5 5) u45 45),Z2680⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,Z2054,(R u126 Z2797 126)⟩⟩,⟨⟨⟨Z164,(R Z3104 u122 122),Z164,Z164⟩,⟨(R u27 Z909 27),Z4019,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1622,(R u126 (R u110 Z2365 110) 126)⟩,⟨⟨Z425,Z3376,Z425,Z425⟩,⟨(R u6 Z1069 6),(R Z4104 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1763,(R u121 Z2529 121)⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,(R u121 Z1260 121),(R u6 Z1921 6),Z2696⟩,⟨⟨Z758,Z3946,Z758,Z758⟩,Z1487,(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170),Z2824⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3245,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,Z4037,Z963,Z963⟩,(R u1 Z1644 1),(R Z2404 u45 45)⟩,⟨⟨Z463,Z3441,Z463,Z463⟩,⟨Z1105,Z4122,Z1105,Z1105⟩,Z1797,Z2583⟩,⟨⟨Z619,Z3867,Z619,Z619⟩,(R Z1317 u122 122),(R u7 Z1968 7),Z2742⟩,⟨⟨(R u1 Z795 1),Z3964,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u126 Z1520 126),Z2201,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2889,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3988,Z856,Z856⟩,Z1562,Z2262⟩,⟨⟨(R u71 Z312 71),(R u126 Z3302 126),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z4059,Z995,Z995⟩,Z1704,Z2430⟩,⟨⟨(R Z525 u91 91),Z3524,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1158,Z4144,Z1158,Z1158⟩,Z1836,(R Z2641 u123 123)⟩,⟨⟨Z686,Z3915,Z686,Z686⟩,(R Z1422 u91 91),Z2019,Z2783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z4004,Z892,Z892⟩,Z1601,(R u110 Z2307 110)⟩,⟨⟨(R u65 Z396 65),Z3323,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z4091,Z1039,Z1039⟩,Z1742,Z2469⟩,⟨⟨Z561,Z3642,Z561,Z561⟩,⟨Z1198,Z4166,Z1198,Z1198⟩,Z1886,Z2684⟩,⟨⟨(R u71 Z729 71),Z3931,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2063,Z2808⟩⟩,⟨⟨⟨Z190,(R (R u61 (R Z3129 u45 45) 61) u62 62),Z190,Z190⟩,⟨Z921,(R Z4023 u45 45),Z921,Z921⟩,Z1627,(R u126 (R u110 Z2371 110) 126)⟩,⟨⟨Z434,Z3384,Z434,Z434⟩,⟨(R u6 Z1076 6),Z4108,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1773,Z2541⟩,⟨⟨Z579,Z3756,Z579,Z579⟩,Z1286,(R u70 Z1938 70),Z2700⟩,⟨⟨Z768,Z3952,Z768,Z768⟩,(R Z1506 u62 62),(R u110 Z2148 110),Z2834⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3258 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z4041,(R (R (R Z977 u28 28) u52 52) u148 148),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,(R u65 Z1670 65),Z2410⟩,⟨⟨Z472,Z3469,Z472,Z472⟩,⟨(R u7 Z1118 7),Z4126,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1803,(R Z2592 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3872,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1321 u122 122),(R u7 Z1977 7),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3968,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u126 Z1526 126),(R Z2217 u123 123),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2896,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3992,Z866,Z866⟩,Z1570,Z2266⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u126 Z3306 126),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z4078,Z1000,Z1000⟩,Z1715,Z2434⟩,⟨⟨Z532,Z3548,Z532,Z532⟩,⟨Z1172,Z4149,Z1172,Z1172⟩,Z1845,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3919,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1426 u91 91),Z2028,(R u126 Z2787 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3096,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z4008,Z897,Z897⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2317⟩,⟨⟨(R u65 Z405 65),Z3351,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1048,Z4095,Z1048,Z1048⟩,Z1748,Z2480⟩,⟨⟨Z565,Z3649,Z565,Z565⟩,Z1207,Z1895,Z2688⟩,⟨⟨Z739,Z3937,Z739,Z739⟩,(R Z1478 u125 125),(R u121 Z2100 121),Z2812⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u126 (R u110 Z3204 110) 126),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z4027,Z937,Z937⟩,Z1633,Z2382⟩,⟨⟨Z443,Z3390,Z443,Z443⟩,⟨(R u70 Z1091 70),Z4113,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z586,Z3817,Z586,Z586⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u110 (R u70 Z1946 70) 110),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z778,Z3956,Z778,Z778⟩,(R u126 Z1511 126),(R u110 Z2161 110),Z2838⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3263 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z982,Z4045,Z982,Z982⟩,(R u65 Z1679 65),Z2414⟩,⟨⟨(R u27 Z480 27),Z3488,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1129 7),Z4131,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1821 u44 44) u164 164),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z3900,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59) u155 155),(R u71 Z1993 71),Z2754⟩,⟨⟨(R u65 Z830 65),Z3972,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,(R Z2222 u123 123),Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z840,Z3979,Z840,Z840⟩,Z1543,Z2254⟩,⟨⟨(R u71 Z301 71),Z3295,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z988,Z4052,Z988,Z988⟩,Z1687,Z2420⟩,⟨⟨(R u27 Z493 27),Z3498,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1146 71),(R Z4136 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1828,Z2621⟩,⟨⟨(R u70 Z667 70),Z3906,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,(R u71 Z2002 71),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2907,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,(R Z3997 u45 45),Z876,Z876⟩,(R Z1583 u91 91),Z2271⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3315,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1005,Z4083,Z1005,Z1005⟩,Z1725,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3610,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,⟨Z1184,Z4155,Z1184,Z1184⟩,Z1850,Z2677⟩,⟨⟨(R u71 Z714 71),Z3924,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u61 Z1444 61),Z2043,(R u126 Z2793 126)⟩⟩,⟨⟨⟨Z161,(R (R Z3101 u122 122) u123 123),Z161,Z161⟩,⟨(R u27 Z903 27),Z4015,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1619,(R u126 (R u110 Z2361 110) 126)⟩,⟨⟨Z417,Z3372,Z417,Z417⟩,⟨Z1057,Z4101,Z1057,Z1057⟩,Z1757,(R u121 Z2523 121)⟩,⟨⟨Z571,Z3670,Z571,Z571⟩,(R u121 Z1249 121),(R u6 Z1909 6),Z2693⟩,⟨⟨Z751,Z3943,Z751,Z751⟩,Z1483,(R u121 Z2109 121),Z2818⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u61 Z3227 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z4034,Z952,Z952⟩,Z1638,Z2392⟩,⟨⟨Z457,Z3424,Z457,Z457⟩,⟨(R u70 Z1100 70),Z4118,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,Z2577⟩,⟨⟨Z612,Z3854,Z612,Z612⟩,Z1303,Z1958,Z2736⟩,⟨⟨Z789,(R Z3961 u45 45),Z789,Z789⟩,(R u126 Z1517 126),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z3983,Z850,Z850⟩,(R u27 Z1552 27),Z2258⟩,⟨⟨(R u71 Z309 71),Z3299,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z4056,Z992,Z992⟩,Z1698,Z2425⟩,⟨⟨Z507,Z3517,Z507,Z507⟩,⟨(R u71 Z1153 71),Z4141,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1833,Z2630⟩,⟨⟨(R u70 Z676 70),Z3912,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1419,Z2011,Z2780⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2911,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z4001,Z884,Z884⟩,Z1589,(R u110 Z2303 110)⟩,⟨⟨(R u1 Z370 1),Z3320,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z4087,Z1034,Z1034⟩,Z1733,(R u110 Z2465 110)⟩,⟨⟨Z557,Z3635,Z557,Z557⟩,⟨Z1193,Z4161,Z1193,Z1193⟩,(R (R Z1876 u5 5) u45 45),Z2681⟩,⟨⟨(R u71 Z723 71),Z3928,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1459,Z2059,Z2802⟩⟩,⟨⟨⟨Z187,(R u61 (R u57 Z3116 57) 61),Z187,Z187⟩,⟨Z911,Z4020,Z911,Z911⟩,Z1623,(R u110 Z2366 110)⟩,⟨⟨Z428,Z3378,Z428,Z428⟩,⟨(R u6 Z1071 6),Z4105,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1768,(R u121 Z2531 121)⟩,⟨⟨Z576,Z3752,Z576,Z576⟩,(R u121 Z1261 121),(R u6 Z1924 6),Z2697⟩,⟨⟨Z760,Z3947,Z760,Z760⟩,Z1492,(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170),Z2829⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3246,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z4038,(R (R (R Z973 u28 28) u52 52) u148 148),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,(R u1 Z1647 1),(R Z2406 u45 45)⟩,⟨⟨Z466,Z3443,Z466,Z466⟩,⟨Z1110,(R Z4123 u45 45),Z1110,Z1110⟩,Z1798,(R Z2588 u122 122)⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,(R Z1318 u122 122),(R u7 Z1971 7),Z2745⟩,⟨⟨(R u1 Z798 1),Z3965,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u126 Z1522 126),Z2203,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2890,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3989,Z858,Z858⟩,Z1563,Z2263⟩,⟨⟨(R u71 Z313 71),(R u126 Z3303 126),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z997,Z4060,Z997,Z997⟩,Z1705,Z2431⟩,⟨⟨(R Z526 u91 91),Z3545,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1163,Z4146,Z1163,Z1163⟩,Z1837,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z688 7),Z3916,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1423 u91 91),Z2022,(R u126 Z2784 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z4005,Z894,Z894⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),(R u110 Z2309 110)⟩,⟨⟨(R u65 Z399 65),Z3324,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z4092,Z1041,Z1041⟩,Z1744,Z2471⟩,⟨⟨Z562,Z3644,Z562,Z562⟩,Z1200,Z1889,Z2685⟩,⟨⟨(R u71 Z730 71),Z3932,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,(R u121 Z2093 121),Z2809⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u126 (R u110 Z3198 110) 126),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z4024,Z925,Z925⟩,Z1628,(R u126 (R u110 Z2372 110) 126)⟩,⟨⟨Z437,Z3385,Z437,Z437⟩,⟨(R u6 Z1077 6),Z4109,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1774,Z2560⟩,⟨⟨Z580,Z3757,Z580,Z580⟩,(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),(R u110 (R u70 Z1940 70) 110),(R u61 Z2702 61)⟩,⟨⟨Z771,Z3953,Z771,Z771⟩,Z1508,(R u110 Z2150 110),Z2835⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z4042,Z978,Z978⟩,(R u65 Z1673 65),Z2411⟩,⟨⟨Z473,Z3470,Z473,Z473⟩,⟨(R u7 Z1120 7),Z4127,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1806,(R Z2593 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3896,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1339 27),(R u7 Z1978 7),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3969,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,(R Z2219 u123 123),Z2855⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2898,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3993,Z868,Z868⟩,Z1575,Z2267⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3307,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z4079,Z1001,Z1001⟩,Z1716,Z2435⟩,⟨⟨Z538,Z3550,Z538,Z538⟩,⟨Z1174,Z4150,Z1174,Z1174⟩,Z1846,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3920,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,Z2033,(R u126 Z2788 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3097,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z4009,Z898,Z898⟩,Z1614,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3352,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1051 u69 69),Z4096,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1749,Z2486⟩,⟨⟨Z566,Z3651,Z566,Z566⟩,Z1210,(R Z1900 u69 69),Z2689⟩,⟨⟨Z743,Z3938,Z743,Z743⟩,(R Z1479 u125 125),(R u121 Z2102 121),Z2813⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z945 u91 91),Z4028,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1634,Z2387⟩,⟨⟨Z448,Z3412,Z448,Z448⟩,⟨(R u70 Z1093 70),(R Z4114 u45 45),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3820,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1296,(R u70 Z1947 70),Z2727⟩,⟨⟨Z781,Z3957,Z781,Z781⟩,Z1512,(R Z2167 u122 122),Z2839⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u126 Z3291 126),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z984,Z4047,Z984,Z984⟩,(R u65 Z1681 65),Z2415⟩,⟨⟨(R u27 Z484 27),Z3489,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1130 7),(R Z4132 u45 45),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z650 6),Z3901,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u71 Z1994 71),Z2756⟩,⟨⟨(R u65 Z832 65),Z3973,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1538,Z2250,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3980,Z845,Z845⟩,Z1544,Z2255⟩,⟨⟨(R u71 Z302 71),Z3296,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z989,Z4053,Z989,Z989⟩,Z1693,Z2421⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,⟨(R u71 Z1148 71),(R Z4137 u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1829,Z2623⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3907,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1416,(R u71 Z2003 71),Z2766⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2908,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,(R Z3998 u45 45),Z878,Z878⟩,(R Z1585 u91 91),Z2272⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3317,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),Z4084,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z554,Z3613,Z554,Z554⟩,⟨Z1186,Z4157,Z1186,Z1186⟩,Z1851,Z2678⟩,⟨⟨(R u71 Z717 71),Z3925,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1449 u25 25) u157 157),Z2045,(R u126 Z2794 126)⟩⟩,⟨⟨⟨Z162,(R (R Z3102 u122 122) u123 123),Z162,Z162⟩,⟨Z905,Z4016,Z905,Z905⟩,Z1620,(R u110 Z2362 110)⟩,⟨⟨Z421,Z3373,Z421,Z421⟩,⟨(R u6 Z1060 6),Z4102,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1758,(R u121 Z2525 121)⟩,⟨⟨Z573,Z3689,Z573,Z573⟩,(R u121 Z1251 121),(R u6 Z1912 6),Z2694⟩,⟨⟨Z752,Z3944,Z752,Z752⟩,Z1484,Z2112,Z2819⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3231,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z4035,Z954,Z954⟩,Z1639,Z2399⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,⟨(R u70 Z1102 70),Z4119,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,Z2579⟩,⟨⟨Z616,Z3865,Z616,Z616⟩,Z1307,(R u7 Z1965 7),Z2738⟩,⟨⟨Z791,(R Z3962 u45 45),Z791,Z791⟩,Z1518,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z852,Z3984,Z852,Z852⟩,(R u27 Z1553 27),Z2259⟩,⟨⟨(R u71 Z310 71),Z3300,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z4057,Z993,Z993⟩,Z1699,Z2427⟩,⟨⟨Z513,Z3519,Z513,Z513⟩,⟨(R u71 Z1155 71),Z4142,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1834,Z2632⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3913,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1420,Z2016,(R u126 Z2781 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2942 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z4002,Z886,Z886⟩,Z1590,(R u110 Z2304 110)⟩,⟨⟨(R u1 Z373 1),Z3321,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4089,Z1035,Z1035⟩,Z1736,Z2467⟩,⟨⟨Z558,Z3639,Z558,Z558⟩,⟨Z1194,Z4162,Z1194,Z1194⟩,Z1879,Z2682⟩,⟨⟨(R u71 Z726 71),Z3929,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2060,Z2806⟩⟩,⟨⟨⟨Z188,(R u61 (R u57 Z3118 57) 61),Z188,Z188⟩,⟨(R u27 Z913 27),Z4021,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1624,(R u126 (R u110 Z2367 110) 126)⟩,⟨⟨Z431,Z3380,Z431,Z431⟩,⟨(R u6 Z1073 6),Z4106,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1769,(R u121 Z2532 121)⟩,⟨⟨Z577,Z3753,Z577,Z577⟩,(R Z1263 u91 91),(R (R Z1926 u46 46) u166 166),Z2698⟩,⟨⟨Z761,Z3948,Z761,Z761⟩,Z1493,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2832⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3247,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R Z4039 u45 45),(R (R (R Z975 u28 28) u52 52) u148 148),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,(R u1 Z1653 1),(R Z2408 u45 45)⟩,⟨⟨Z468,Z3445,Z468,Z468⟩,⟨(R u7 Z1113 7),Z4124,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,(R Z2589 u122 122)⟩,⟨⟨Z625,Z3870,Z625,Z625⟩,(R Z1319 u122 122),(R u7 Z1973 7),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z804 1),Z3966,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u126 Z1523 126),Z2211,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2891,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3990,Z860,Z860⟩,Z1564,Z2264⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u126 Z3304 126),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z998,Z4062,Z998,Z998⟩,Z1707,Z2432⟩,⟨⟨Z527,Z3546,Z527,Z527⟩,⟨Z1168,Z4147,Z1168,Z1168⟩,Z1839,Z2643⟩,⟨⟨(R u7 Z691 7),Z3917,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1424 u91 91),Z2023,Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z4006,Z895,Z895⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),(R u110 Z2311 110)⟩,⟨⟨(R u65 Z402 65),Z3327,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1043,(R Z4093 u45 45),Z1043,Z1043⟩,Z1745,(R u110 Z2472 110)⟩,⟨⟨Z563,Z3645,Z563,Z563⟩,Z1202,Z1890,Z2686⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),(R u121 Z2096 121),Z2810⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u126 Z3199 126),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z928,Z4025,Z928,Z928⟩,Z1629,(R u126 (R u110 Z2374 110) 126)⟩,⟨⟨Z440,Z3386,Z440,Z440⟩,⟨(R u70 Z1086 70),Z4110,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z581,Z3810,Z581,Z581⟩,(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),(R u70 Z1941 70),(R u61 Z2714 61)⟩,⟨⟨Z775,Z3954,Z775,Z775⟩,Z1509,(R u110 Z2154 110),Z2836⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3260 u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z4043,Z979,Z979⟩,(R u65 Z1675 65),Z2412⟩,⟨⟨Z474,Z3471,Z474,Z474⟩,⟨(R u7 Z1122 7),Z4128,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1812,Z2594⟩,⟨⟨Z633,Z3897,Z633,Z633⟩,(R (R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59) u155 155),(R u71 Z1988 71),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3970,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,(R Z2220 u123 123),Z2856⟩⟩⟩,⟨⟨⟨⟨Z35,Z2902,Z35,Z35⟩,⟨Z872,Z3994,Z872,Z872⟩,Z1576,Z2268⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3308,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z4080,Z1002,Z1002⟩,Z1720,Z2444⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3599,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,⟨Z1176,Z4152,Z1176,Z1176⟩,Z1847,Z2674⟩,⟨⟨(R u7 Z704 7),(R Z3921 u45 45),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u61 Z1432 61),Z2034,(R u126 Z2790 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3098,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z4010,Z899,Z899⟩,Z1615,(R u110 Z2356 110)⟩,⟨⟨(R u65 Z409 65),Z3353,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1053 u69 69),Z4097,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,(R u121 Z2516 121)⟩,⟨⟨Z567,Z3661,Z567,Z567⟩,Z1212,(R Z1901 u69 69),Z2690⟩,⟨⟨Z745,Z3940,Z745,Z745⟩,(R Z1480 u125 125),(R u121 Z2104 121),Z2814⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3211,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z948 u91 91),Z4029,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1635,Z2388⟩,⟨⟨Z450,Z3413,Z450,Z450⟩,⟨(R u70 Z1095 70),Z4115,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,Z2568⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3823,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1297,(R u110 (R u70 Z1949 70) 110),Z2729⟩,⟨⟨Z784,Z3958,Z784,Z784⟩,Z1513,Z2170,Z2840⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u126 Z3292 126),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z985,Z4049,Z985,Z985⟩,(R u65 Z1682 65),Z2416⟩,⟨⟨(R u27 Z486 27),Z3491,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1139 71),(R Z4133 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R Z2617 u49 49) u52 52) u179 179)⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z3902,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,Z1412,(R u71 Z1997 71),Z2757⟩,⟨⟨(R u65 Z834 65),Z3974,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1539 27),Z2251,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3981,Z847,Z847⟩,(R u27 Z1545 27),Z2256⟩,⟨⟨(R u71 Z303 71),Z3297,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,(R Z4054 u45 45),Z990,Z990⟩,Z1695,Z2422⟩,⟨⟨Z501,Z3501,Z501,Z501⟩,⟨(R u71 Z1150 71),(R Z4139 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1830,Z2626⟩,⟨⟨(R u70 Z670 70),Z3908,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R u71 Z2004 71),(R Z2777 u62 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2909,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3999,Z880,Z880⟩,(R Z1586 u91 91),Z2274⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3318,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z4085,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1730,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z555,Z3632,Z555,Z555⟩,⟨Z1190,Z4158,Z1190,Z1190⟩,Z1852,Z2679⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1455,Z2048,(R u126 Z2796 126)⟩⟩,⟨⟨⟨Z163,(R Z3103 u123 123),Z163,Z163⟩,⟨(R u27 Z907 27),Z4018,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1621,(R u126 (R u110 Z2363 110) 126)⟩,⟨⟨Z424,Z3375,Z424,Z424⟩,⟨(R u6 Z1063 6),Z4103,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1760,(R u121 Z2528 121)⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,(R u121 Z1252 121),(R u6 Z1918 6),Z2695⟩,⟨⟨Z755,Z3945,Z755,Z755⟩,Z1486,Z2117,Z2823⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z957,Z4036,Z957,Z957⟩,Z1640,Z2401⟩,⟨⟨Z460,Z3427,Z460,Z460⟩,⟨(R u70 Z1103 70),Z4120,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1795,Z2580⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,Z1309,(R u7 Z1967 7),Z2739⟩,⟨⟨Z792,Z3963,Z792,Z792⟩,Z1519,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3987,Z854,Z854⟩,Z1558,Z2261⟩,⟨⟨(R u71 Z311 71),(R u126 Z3301 126),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z4058,Z994,Z994⟩,Z1701,Z2429⟩,⟨⟨(R Z521 u91 91),Z3521,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1156 71),Z4143,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1835,Z2639⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3914,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1421,Z2017,Z2782⟩⟩,⟨⟨⟨Z88,(R u121 Z2943 121),Z88,Z88⟩,⟨Z889,Z4003,Z889,Z889⟩,Z1595,(R u110 Z2306 110)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3322,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1037,Z4090,Z1037,Z1037⟩,Z1741,Z2468⟩,⟨⟨Z560,Z3641,Z560,Z560⟩,⟨Z1196,Z4164,Z1196,Z1196⟩,Z1884,Z2683⟩,⟨⟨(R u71 Z727 71),Z3930,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,Z2061,Z2807⟩⟩,⟨⟨⟨Z189,(R u61 (R u57 Z3123 57) 61),Z189,Z189⟩,⟨(R u27 Z916 27),Z4022,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1626,(R u126 (R u110 Z2369 110) 126)⟩,⟨⟨Z433,Z3382,Z433,Z433⟩,⟨(R u6 Z1074 6),Z4107,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1772,Z2537⟩,⟨⟨Z578,Z3754,Z578,Z578⟩,Z1269,(R u70 Z1935 70),Z2699⟩,⟨⟨Z763,Z3951,Z763,Z763⟩,(R Z1505 u62 62),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2833⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3257,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z4040,(R (R (R Z976 u28 28) u52 52) u148 148),(R (R (R Z976 u28 28) u52 52) u148 148)⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2409⟩,⟨⟨Z469,Z3446,Z469,Z469⟩,⟨(R u7 Z1116 7),Z4125,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,(R Z2591 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3871,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1320 u122 122),(R u7 Z1976 7),(R Z2748 u125 125)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3967,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,(R u126 Z1525 126),Z2214,Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2892,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3991,Z863,Z863⟩,Z1569,Z2265⟩,⟨⟨Z315,(R u126 Z3305 126),Z315,Z315⟩,⟨Z999,Z4077,Z999,Z999⟩,Z1710,Z2433⟩,⟨⟨Z528,Z3547,Z528,Z528⟩,⟨Z1170,Z4148,Z1170,Z1170⟩,Z1841,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3918,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1425 u91 91),Z2025,Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3095,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z4007,Z896,Z896⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2315⟩,⟨⟨(R u65 Z403 65),Z3328,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1045,Z4094,Z1045,Z1045⟩,Z1746,(R u110 Z2473 110)⟩,⟨⟨Z564,Z3647,Z564,Z564⟩,Z1204,Z1892,Z2687⟩,⟨⟨Z735,Z3934,Z735,Z735⟩,(R Z1477 u125 125),(R u121 Z2098 121),Z2811⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u126 (R u110 Z3200 110) 126),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z931,Z4026,Z931,Z931⟩,Z1631,(R u110 Z2377 110)⟩,⟨⟨Z442,Z3388,Z442,Z442⟩,⟨(R u70 Z1089 70),Z4112,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z583,Z3816,Z583,Z583⟩,(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),(R u70 Z1944 70),(R u61 Z2715 61)⟩,⟨⟨Z777,Z3955,Z777,Z777⟩,Z1510,(R u110 Z2156 110),Z2837⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3261 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z4044,Z981,Z981⟩,(R u65 Z1676 65),Z2413⟩,⟨⟨(R u27 Z477 27),Z3472,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1127 7),Z4129,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2613⟩,⟨⟨(R u6 Z644 6),Z3898,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59) u155 155),(R u71 Z1991 71),Z2753⟩,⟨⟨(R u65 Z828 65),Z3971,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1535 27),(R Z2221 u123 123),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2903,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3995,Z873,Z873⟩,(R Z1581 u91 91),Z2269⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3309,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,(R Z4081 u45 45),Z1003,Z1003⟩,Z1721,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3602,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,⟨Z1178,Z4153,Z1178,Z1178⟩,Z1848,Z2675⟩,⟨⟨(R u7 Z706 7),(R Z3922 u45 45),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u61 Z1437 61),Z2038,Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3099 u122 122) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z900 27),Z4013,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1616,(R u126 (R u110 Z2358 110) 126)⟩,⟨⟨(R u65 Z411 65),Z3355,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1054 u69 69),Z4098,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1752,(R u121 Z2519 121)⟩,⟨⟨Z568,Z3663,Z568,Z568⟩,Z1213,(R Z1902 u69 69),Z2691⟩,⟨⟨Z746,Z3941,Z746,Z746⟩,Z1481,(R u121 Z2106 121),Z2815⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u61 Z3225 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z950 u91 91),Z4031,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1636,Z2389⟩,⟨⟨Z451,Z3415,Z451,Z451⟩,⟨(R u70 Z1097 70),Z4116,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2570⟩,⟨⟨Z609,Z3824,Z609,Z609⟩,Z1298,(R u70 Z1950 70),Z2730⟩,⟨⟨Z786,Z3959,Z786,Z786⟩,(R u126 Z1514 126),Z2188,Z2841⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u126 Z3293 126),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,Z4050,Z986,Z986⟩,(R u65 Z1684 65),Z2418⟩,⟨⟨Z487,Z3495,Z487,Z487⟩,⟨(R u71 Z1142 71),(R Z4134 u45 45),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),Z3904,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1413,(R u71 Z1999 71),Z2759⟩,⟨⟨(R u65 Z835 65),Z3977,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1540 27),Z2252,Z2863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2167777 ok2167777)
