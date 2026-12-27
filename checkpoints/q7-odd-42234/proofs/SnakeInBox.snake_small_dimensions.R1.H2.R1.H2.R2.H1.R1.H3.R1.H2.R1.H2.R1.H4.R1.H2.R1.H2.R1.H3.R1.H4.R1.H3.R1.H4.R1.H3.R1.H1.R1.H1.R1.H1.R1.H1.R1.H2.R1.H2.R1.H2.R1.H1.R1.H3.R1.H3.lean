import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (lf 548883) (lf 103916399583387) (lf 1153043564894748832) (lf 3391859)) (node (lf 117108525670547) (lf 1630279) (lf 68727060930667) (lf 14228324436)) (node (lf 12819095707) (lf 14966972619) (lf 9445818463007429755056) (lf 138553766936676)) (node (lf 3288703019) (lf 122610379350171) (lf 3195149) (lf 3288703019))) (node (node (lf 1220741) (lf 139100906021045) (lf 1603340847750594628) (lf 1245317)) (node (lf 963853893275631750) (lf 128107132035269) (lf 139104127639757) (lf 16107503728)) (node (lf 1351717) (lf 5704933443) (lf 140754200477928) (lf 1351717)) (node (lf 3288719399) (lf 16980353243) (lf 3391803) (lf 3288719399))) (node (node (lf 1679517) (lf 139650796044462) (lf 196819963920422) (lf 2080901)) (node (lf 50031738707987) (lf 120410282221763) (lf 7584211051) (lf 125356808634426)) (node (lf 385063) (lf 120960574849172) (lf 141304358756543) (lf 385063)) (node (lf 132503030849709) (lf 52232909938767) (lf 3490133) (lf 132503030849709))) (node (node (lf 1450129) (lf 55531042086981) (lf 59930565173323) (lf 2080903)) (node (lf 10537361557) (lf 13758980293) (lf 1657386792662171728) (lf 16644735060)) (node (lf 58827831877675) (lf 14564368585) (lf 17249050873) (lf 58827831877675)) (node (lf 103915996881045) (lf 14967087313) (lf 3359079) (lf 103915996881045)))) (node (node (node (lf 1597573) (lf 102816351084699) (lf 7181475939) (lf 3539315)) (node (lf 117110136316053) (lf 113812943986883) (lf 62129722662989) (lf 15704719466)) (node (lf 8191210140627843104918) (lf 8781650092566125297862) (lf 2023651) (lf 138554169589866)) (node (lf 11879686315) (lf 122060556427418) (lf 3211535) (lf 11879686315))) (node (node (lf 1122439) (lf 139100905971869) (lf 128108474425541) (lf 13422862408)) (node (lf 119307280507017) (lf 128107668971721) (lf 132507057823917) (lf 12483723322)) (node (lf 99517413499043) (lf 6107586627) (lf 2072701) (lf 99517413499043)) (node (lf 16040468655) (lf 121510733455517) (lf 3547567) (lf 16040468655))) (node (node (lf 1302673) (lf 4765294659) (lf 136904835899593) (lf 1474695)) (node (lf 120407060603027) (lf 129206509461699) (lf 140203907735787) (lf 116561655005256)) (node (lf 95668720124038) (lf 1108007568621101254) (lf 1153061708850118878) (lf 95668720124038)) (node (lf 1080961229026295952) (lf 17114587355) (lf 3490135) (lf 1080961229026295952))) (node (node (lf 5570256915) (lf 117111747289283) (lf 131407546245323) (lf 14228267092)) (node (lf 12684894365) (lf 14832771277) (lf 132507192107217) (lf 128657222615126)) (node (lf 102816082665643) (lf 136903762026649) (lf 3187075) (lf 102816082665643)) (node (lf 846776247694688404) (lf 14967054497) (lf 3506535) (lf 846776247694688404)))) (node (node (node (lf 1335443) (lf 846779546229620890) (lf 15772459235) (lf 3219847)) (node (lf 7822230220957683957892) (lf 963883583378350214) (lf 110016382146554406048989228) (lf 2080920)) (node (lf 725166411895472272) (lf 14027448521) (lf 17114800375) (lf 17047617648)) (node (lf 11879686309) (lf 1810525) (lf 3178789) (lf 11879686309))) (node (node (lf 1122313) (lf 1135011022429847708) (lf 1062977070778040516) (lf 15704563818)) (node (lf 972865490711134356) (lf 1663051) (lf 139104127590573) (lf 15302295652)) (node (lf 125905692598437) (lf 1531274456545771540) (lf 1711436585126035516) (lf 125905692598437)) (node (lf 12819226791) (lf 16980353237) (lf 3162443) (lf 12819226791))) (node (node (lf 1695879) (lf 13624713411) (lf 136905372803241) (lf 14362402902)) (node (lf 120409073901723) (lf 1053955576194228418) (lf 140203907735727) (lf 131954818023496)) (node (lf 128104447385737) (lf 14564384981) (lf 1148553160883421374) (lf 128104447385737)) (node (lf 417811) (lf 17114587295) (lf 3342685) (lf 417811))) (node (node (lf 10403111059) (lf 125907840344261) (lf 129207851638955) (lf 2031761)) (node (lf 14832607389) (lf 15906611405) (lf 141303419347177) (lf 17047404630)) (node (lf 129205167038635) (lf 136903761928345) (lf 3293443) (lf 129205167038635)) (node (lf 1531963) (lf 14832836769) (lf 3457387) (lf 1531963)))) (node (node (node (lf 172037) (lf 8389107757) (lf 15772442787) (lf 3441021)) (node (lf 5838659603) (lf 1477224663142154308) (lf 132507057873069) (lf 14228455508)) (node (lf 11476967587) (lf 16174948553) (lf 141303956300009) (lf 11476967587)) (node (lf 15906218149) (lf 68725718556701) (lf 3162411) (lf 15906218149))) (node (node (lf 9887797121271134814212) (lf 4228341791) (lf 1062977070777794724) (lf 2031749)) (node (lf 1269787) (lf 12175328513094859710530) (lf 9298240007368015970476) (lf 2080948)) (node (lf 8412490009117514285188) (lf 121510330671253) (lf 140754468700348) (lf 8412490009117514285188)) (node (lf 1450033) (lf 139103053717709) (lf 3375445) (lf 1450033))) (node (node (lf 927837191354318982) (lf 1017924579749298371) (lf 1080992018976014504) (lf 2031623)) (node (lf 4093878293) (lf 6241787981) (lf 1144046262788374702) (lf 117661971955796)) (node (lf 1044928033423917192) (lf 16711885015) (lf 141304358969585) (lf 1044928033423917192)) (node (lf 12148170899) (lf 140202699579599) (lf 3391845) (lf 12148170899))) (node (node (lf 46731190509587) (lf 8412634141899923931268) (lf 1062978719843958954) (lf 1376408)) (node (lf 10805829783) (lf 7449731147) (lf 9445818464107210014928) (lf 17047437402)) (node (lf 129205167022243) (lf 12765570287955625001034) (lf 3482023) (lf 129205167022243)) (node (lf 105016045559987) (lf 1153043565163249872) (lf 3441009) (lf 105016045559987))))) (node (node (node (node (lf 9518817198302440767492) (lf 105015911276715) (lf 1153042465383121056) (lf 3424627)) (node (lf 117110136283283) (lf 5839069255) (lf 62129722712109) (lf 14362542166)) (node (lf 14966579355) (lf 16040714443) (lf 811091) (lf 17047519332)) (node (lf 3020251173) (lf 121510733373595) (lf 3260685) (lf 3020251173))) (node (node (lf 1351813) (lf 139100906021037) (lf 1603340847750594596) (lf 1376389)) (node (lf 963857191877664902) (lf 128107668906181) (lf 139104127639725) (lf 2031784)) (node (lf 1315075282931302404) (lf 5704933395) (lf 140754200477912) (lf 1315075282931302404)) (node (lf 11879702699) (lf 14832853149) (lf 3440955) (lf 11879702699))) (node (node (lf 1679533) (lf 139650796044446) (lf 136905372803301) (lf 1187975)) (node (lf 102815008792731) (lf 129206375243971) (lf 7584211023) (lf 131953878499386)) (node (lf 96218610196643) (lf 1540282755446358086) (lf 140204310388927) (lf 96218610196643)) (node (lf 132503030849705) (lf 52232909938719) (lf 3359063) (lf 132503030849705))) (node (node (lf 1712273) (lf 97926681079912863791333380) (lf 13355938164705535475786) (lf 1245329)) (node (lf 12684861595) (lf 14832738507) (lf 1657386792662171696) (lf 138552693194836)) (node (lf 58827831861283) (lf 16711885013) (lf 17249050865) (lf 58827831861283)) (node (lf 103366241173668) (lf 17248805085) (lf 3408231) (lf 103366241173668)))) (node (node (node (lf 1204359) (lf 855787295844221098) (lf 876643) (lf 3252619)) (node (lf 117110136348821) (lf 118210990497987) (lf 62129722662957) (lf 16107372656)) (node (lf 10805829789) (lf 1712209) (lf 2023603) (lf 17047568490)) (node (lf 11611234469) (lf 999920078253801626) (lf 3244303) (lf 11611234469))) (node (node (lf 1237127) (lf 851282596235411612) (lf 130307497681093) (lf 14228168788)) (node (lf 88520954912905) (lf 8560262142083443769540) (lf 139104396091597) (lf 13423247432)) (node (lf 125905692565667) (lf 6107586579) (lf 208915598770268) (lf 125905692565667)) (node (lf 11745452199) (lf 139103053766861) (lf 3342661) (lf 11745452199))) (node (node (lf 1695889) (lf 5033730115) (lf 136904835899561) (lf 13422362631)) (node (lf 120409073885339) (lf 129207314800843) (lf 132507192090831) (lf 117661166649416)) (node (lf 128104447402149) (lf 1108007568621101206) (lf 1153061708850118846) (lf 128104447402149)) (node (lf 1466419) (lf 14967070879) (lf 3359067) (lf 1466419))) (node (node (lf 82814444134824463330082835) (lf 125907840311491) (lf 130307900137643) (lf 14362484822)) (node (lf 14832378013) (lf 15906513101) (lf 141303419363561) (lf 131955757547606)) (node (lf 129204361732267) (lf 16711885001) (lf 3195139) (lf 129204361732267)) (node (lf 103366241058964) (lf 17248805025) (lf 3359083) (lf 103366241058964)))) (node (node (node (lf 1597587) (lf 855786745484361882) (lf 15369789635) (lf 3375485)) (node (lf 7822230220957885309060) (lf 963883583311200390) (lf 132507057873125) (lf 1474728)) (node (lf 2885984291) (lf 16174948559) (lf 16712130775) (lf 16913465468)) (node (lf 12685025453) (lf 68725718605909) (lf 3227941) (lf 12685025453))) (node (node (lf 110512261243017) (lf 1135011022027194524) (lf 1062977070778040484) (lf 16107044869)) (node (lf 972861642219094152) (lf 58829979623499) (lf 9298240007368016167116) (lf 15704948842)) (node (lf 125906229469349) (lf 1531270608053633044) (lf 141304224522429) (lf 125906229469349)) (node (lf 16040452263) (lf 14832803997) (lf 3244363) (lf 16040452263))) (node (node (lf 1433759) (lf 15235326147) (lf 132506789159081) (lf 15301927012)) (node (lf 120409073868947) (lf 5167996997) (lf 140203773485263) (lf 16644636744)) (node (lf 792726454291169416) (lf 136903762043093) (lf 141304359002361) (lf 792726454291169416)) (node (lf 3959840787) (lf 140202699612375) (lf 3318163) (lf 3959840787))) (node (node (lf 12013756563) (lf 125908377215173) (lf 1071986469458690250) (lf 16912449553)) (node (lf 1302559) (lf 1695823) (lf 132507057856721) (lf 128657491050586)) (node (lf 102816082649251) (lf 9150562459341049888920) (lf 3326211) (lf 102816082649251)) (node (lf 33539064487979) (lf 17248788689) (lf 3342701) (lf 33539064487979)))) (node (node (node (lf 303109) (lf 8389107741) (lf 1053967672365564066) (lf 3473789)) (node (lf 5838725143) (lf 1477220814650114056) (lf 139104127639781) (lf 14362673238)) (node (lf 15235063971) (lf 8855378520966094717072) (lf 136905775456473) (lf 15235063971)) (node (lf 15906349229) (lf 12839492372788972978204) (lf 3244331) (lf 15906349229))) (node (node (lf 1286277) (lf 140200551866543) (lf 196819964149830) (lf 16912449541)) (node (lf 32437539397651) (lf 113813212455107) (lf 9298226494919463764140) (lf 109963645616186)) (node (lf 8412526037914533249156) (lf 120960776315076) (lf 139104060407996) (lf 8412526037914533249156)) (node (lf 7583703087) (lf 139103053717661) (lf 3391829) (lf 7583703087))) (node (node (lf 663569) (lf 1613893) (lf 1117020815994978472) (lf 2031751)) (node (lf 6241361941) (lf 6241755205) (lf 1080995317913600174) (lf 119860995244116)) (node (lf 1044931881915957384) (lf 14564384921) (lf 17249067257) (lf 1044931881915957384)) (node (lf 12550824099) (lf 140202699579551) (lf 3424613) (lf 12550824099))) (node (node (lf 1243008891726479364) (lf 8412670170696942895236) (lf 1071985919098699946) (lf 1474712)) (node (lf 12819112095) (lf 14027448523) (lf 9445818464107210014896) (lf 128658162139236)) (node (lf 837765199746654370) (lf 12765570287955625000986) (lf 3514795) (lf 837765199746654370)) (node (lf 105016045559963) (lf 999920078052524192) (lf 3457393) (lf 105016045559963))))) (node (node (node (node (lf 1204357) (lf 105015911276699) (lf 1859683) (lf 3473779)) (node (lf 99516339658901) (lf 5839052867) (lf 68726792478821) (lf 14630977626)) (node (lf 12819095703) (lf 16040714439) (lf 811059) (lf 131957099724906)) (node (lf 4094009381) (lf 122610245001371) (lf 3326221) (lf 4094009381))) (node (node (lf 1613957) (lf 139100906021021) (lf 1603336999258325028) (lf 1474693)) (node (lf 963857191810515078) (lf 119310502109321) (lf 139104396091621) (lf 16912810108)) (node (lf 99517145063587) (lf 6107619411) (lf 136905708339416) (lf 99517145063587)) (node (lf 11879702695) (lf 121510733455565) (lf 3522875) (lf 11879702695))) (node (node (lf 918828892453732484) (lf 1144019321196232862) (lf 132506789388489) (lf 1245319)) (node (lf 120407194837147) (lf 129207314784459) (lf 7584210991) (lf 16644522042)) (node (lf 92370185240710) (lf 1540282755446358038) (lf 140204310257855) (lf 92370185240710)) (node (lf 132503030833321) (lf 14967070935) (lf 3408215) (lf 132503030833321))) (node (node (lf 1812111379) (lf 117111478853827) (lf 13355938164705535475754) (lf 1474705)) (node (lf 14832345243) (lf 15906480331) (lf 132507192107241) (lf 17047388244)) (node (lf 10994520702001000833058) (lf 14564368537) (lf 17249018097) (lf 10994520702001000833058)) (node (lf 103366241173652) (lf 14967087265) (lf 3424615) (lf 103366241173652)))) (node (node (node (lf 1335431) (lf 855787295844221082) (lf 811075) (lf 3449251)) (node (lf 6641530511650192507012) (lf 118211393167559) (lf 68727060930637) (lf 2031768)) (node (lf 10805829785) (lf 62127843434569) (lf 1859763) (lf 16644964464)) (node (lf 12684992683) (lf 120960977551514) (lf 3522835) (lf 12684992683))) (node (node (lf 1368199) (lf 1135011022429913260) (lf 130307766132933) (lf 14362386518)) (node (lf 119307817394325) (lf 8560262142083443769480) (lf 139104396091565) (lf 14228553812)) (node (lf 125906229436579) (lf 1744981) (lf 208915598770236) (lf 125906229436579)) (node (lf 12819226795) (lf 139103053766813) (lf 3408201) (lf 12819226795))) (node (node (lf 1302663) (lf 5570601027) (lf 128108474212521) (lf 13422878792)) (node (lf 102815008776339) (lf 129207314768067) (lf 132507192090799) (lf 119860189937736)) (node (lf 128104984289447) (lf 1108004270018969750) (lf 1153061708849987774) (lf 128104984289447)) (node (lf 483379) (lf 17114587351) (lf 3391835) (lf 483379))) (node (node (lf 10134659219) (lf 125908377182403) (lf 131407411962059) (lf 16107044881)) (node (lf 12684861589) (lf 14832738501) (lf 132507192074449) (lf 16644751446)) (node (lf 102815948431523) (lf 14564270233) (lf 3219847) (lf 102815948431523)) (node (lf 319511) (lf 14832836817) (lf 3391851) (lf 319511)))) (node (node (node (lf 1597603) (lf 1548349) (lf 15369789603) (lf 3391869)) (node (lf 1237015) (lf 1646665) (lf 139104396091627) (lf 12483625018)) (node (lf 6644129827) (lf 14027432137) (lf 17114783959) (lf 2081016)) (node (lf 15906250925) (lf 51133398294557) (lf 3309861) (lf 15906250925))) (node (node (lf 7379382255801213173892) (lf 1564735) (lf 1044961022799544484) (lf 16107217008)) (node (lf 972865490711134344) (lf 58829979607107) (lf 9298240007368016167084) (lf 16107602032)) (node (lf 125906229502117) (lf 12544200348022960848916) (lf 140754468831452) (lf 125906229502117)) (node (lf 16040583343) (lf 16980353229) (lf 3342667) (lf 16040583343))) (node (node (lf 1695903) (lf 13624729795) (lf 136904835670185) (lf 15704580202)) (node (lf 837756402579759250) (lf 6241755211) (lf 140203773485231) (lf 138551887888456)) (node (lf 1044931881915957412) (lf 119311441764505) (lf 141304359002353) (lf 1044931881915957412)) (node (lf 12550840499) (lf 140202699612367) (lf 3514795) (lf 12550840499))) (node (node (lf 801725406134829203) (lf 125908377247941) (lf 1071986469458690218) (lf 2080785)) (node (lf 6375596059) (lf 5436465227) (lf 141303419314385) (lf 131956025983066)) (node (lf 129204361715875) (lf 1794139) (lf 3416479) (lf 129204361715875)) (node (lf 11584834534455804051498) (lf 17248788641) (lf 3285391) (lf 11584834534455804051498)))) (node (node (node (lf 565253) (lf 103916399665325) (lf 1876069) (lf 3539325)) (node (lf 118208171548823) (lf 128106595147973) (lf 130307900350669) (lf 15302197348)) (node (lf 12013854883) (lf 5839167571) (lf 141303956185305) (lf 12013854883)) (node (lf 8707709976289488486564) (lf 14832853205) (lf 3309867) (lf 8707709976289488486564))) (node (node (lf 1417349) (lf 140200551866527) (lf 196819964149798) (lf 16912523388)) (node (lf 50031738724379) (lf 120410416455883) (lf 9298240007367613317292) (lf 116560715481146)) (node (lf 1368103) (lf 120960776315028) (lf 141304358953199) (lf 1368103)) (node (lf 7583703085) (lf 9298154428528259072156) (lf 3424597) (lf 7583703085))) (node (node (lf 1187977) (lf 55531042021443) (lf 1117024664621220008) (lf 16912539772)) (node (lf 6241624093) (lf 7315497029) (lf 1144046262788145326) (lf 125358553464916)) (node (lf 1044931881915941000) (lf 136903762043081) (lf 17249067249) (lf 1044931881915941000)) (node (lf 12550824083) (lf 9371950412022486253726) (lf 3457381) (lf 12550824083))) (node (node (lf 99516071190675) (lf 8412670172895966150788) (lf 1941613) (lf 12483493946)) (node (lf 14966595743) (lf 16040730831) (lf 9445818464107209818288) (lf 131956697071716)) (node (lf 1053937981860438178) (lf 12765561280206010400794) (lf 3383707) (lf 1053937981860438178)) (node (lf 103916399648939) (lf 1153043565163249824) (lf 3482023) (lf 103916399648939))))) (node (node (node (node (lf 1335429) (lf 105015911211163) (lf 827491) (lf 3506547)) (node (lf 117108525703317) (lf 5839118407) (lf 68727060930661) (lf 15302066276)) (node (lf 14966841503) (lf 16040845519) (lf 203416228479026) (lf 16644915306)) (node (lf 7315365933) (lf 122060556427466) (lf 3162383) (lf 7315365933))) (node (node (lf 188423) (lf 139100905971885) (lf 1603340847750348836) (lf 13422362629)) (node (lf 119307817394327) (lf 128106595131529) (lf 132507057823949) (lf 2080936)) (node (lf 125905424130211) (lf 5839151171) (lf 140754200363224) (lf 125905424130211)) (node (lf 12819243183) (lf 139103053766869) (lf 3350935) (lf 12819243183))) (node (node (lf 9961593105864873607174) (lf 139650795946142) (lf 132506789388457) (lf 1376391)) (node (lf 102814874558611) (lf 120410416439491) (lf 7449960495) (lf 17047175226)) (node (lf 95668787273862) (lf 1540278906820018198) (lf 140203773386943) (lf 95668787273862)) (node (lf 797232803100295312) (lf 14967070927) (lf 3473751) (lf 797232803100295312))) (node (node (lf 3422724115) (lf 125907571876035) (lf 13355929156955920744490) (lf 13422362641)) (node (lf 10805813397) (lf 14027432133) (lf 141303419363565) (lf 119861129461846)) (node (lf 10994736874783114616866) (lf 136903762026697) (lf 3162371) (lf 10994736874783114616866)) (node (lf 99517749035156) (lf 14967054545) (lf 3457383) (lf 99517749035156)))) (node (node (node (lf 1597575) (lf 855787295844155546) (lf 811043) (lf 3187075)) (node (lf 7822122132367603810436) (lf 927851487757353094) (lf 68727060930605) (lf 16912679036)) (node (lf 10805813401) (lf 12396576851988690042896) (lf 16510632114) (lf 138554572243056)) (node (lf 15906218155) (lf 122060489179290) (lf 3277077) (lf 15906218155))) (node (node (lf 1630343) (lf 1135011022429913244) (lf 128108474179749) (lf 15301910628)) (node (lf 7969714099905612644488) (lf 8560262142083443753096) (lf 139104127590605) (lf 14362771542)) (node (lf 99517413531813) (lf 1531274456545771588) (lf 208915598639164) (lf 99517413531813)) (node (lf 16040452267) (lf 14832804045) (lf 3490121) (lf 16040452267))) (node (node (lf 1433735) (lf 13356277955) (lf 136905372803273) (lf 14228185172)) (node (lf 120407194820755) (lf 981897982156300482) (lf 140203907735759) (lf 128656283091016)) (node (lf 128104984289445) (lf 1108007568553853078) (lf 1153061708313116862) (lf 128104984289445)) (node (lf 417827) (lf 17114587343) (lf 3440987) (lf 417827))) (node (node (lf 10403094675) (lf 117111747322053) (lf 131407411765419) (lf 2031633)) (node (lf 14832345237) (lf 15906480325) (lf 132507192074417) (lf 138552827412566)) (node (lf 129204227498147) (lf 16711884953) (lf 3227907) (lf 129204227498147)) (node (lf 3422871575) (lf 17248788697) (lf 3441003) (lf 3422871575)))) (node (node (node (lf 873787397950718084) (lf 8389107771) (lf 15772442819) (lf 3416479)) (node (lf 47830836371475) (lf 44535120453701) (lf 132507057873101) (lf 13423149128)) (node (lf 11208532131) (lf 16174948557) (lf 139654621749462) (lf 17047715964)) (node (lf 12684992677) (lf 68725718556749) (lf 3326245) (lf 12684992677))) (node (node (lf 7379454313395251101828) (lf 516155) (lf 1062975421309026468) (lf 2031621)) (node (lf 972865490711117960) (lf 12175256455500821782594) (lf 8855504637150434525356) (lf 2031796)) (node (lf 6641602578041397330052) (lf 119311307415701) (lf 140754468831420) (lf 6641602578041397330052)) (node (lf 8781505959783715651750) (lf 16980353181) (lf 3342673) (lf 8781505959783715651750))) (node (node (lf 1695919) (lf 15235342531) (lf 1117024664621449416) (lf 16107233392)) (node (lf 981871590655615122) (lf 5436448837) (lf 1144046262788374734) (lf 17047289928)) (node (lf 8560081976655523119240) (lf 14564384969) (lf 17249067261) (lf 8560081976655523119240)) (node (lf 12148170915) (lf 140202699612319) (lf 3375461) (lf 12148170915))) (node (node (lf 1220629) (lf 7822338331541218279556) (lf 1071986469458493610) (lf 2080913)) (node (lf 10805829787) (lf 5436465223) (lf 141303419314353) (lf 16644784218)) (node (lf 129205167055019) (lf 52233044189259) (lf 3449251) (lf 129205167055019)) (node (lf 11584834534455804051482) (lf 17248690337) (lf 3408241) (lf 11584834534455804051482)))) (node (node (node (lf 1122437) (lf 103916399665309) (lf 59930162520133) (lf 3383707)) (node (lf 711652314142883974) (lf 128107668906183) (lf 130307900350637) (lf 15704850538)) (node (lf 8338730055520019054755) (lf 6107603027) (lf 1153058410315186392) (lf 8338730055520019054755)) (node (lf 3288719403) (lf 14832853197) (lf 3359035) (lf 3288719403))) (node (node (lf 1417373) (lf 105015844126878) (lf 196819158614054) (lf 2080773)) (node (lf 50031738740763) (lf 129206509478091) (lf 1957999) (lf 117660227125306)) (node (lf 319523) (lf 118761551593620) (lf 141304358887615) (lf 319523)) (node (lf 97318524526761) (lf 1826911) (lf 3473749) (lf 97318524526761))) (node (node (lf 1319057) (lf 55531042054213) (lf 1925227) (lf 2080775)) (node (lf 10805813403) (lf 14027432139) (lf 1144045712696787118) (lf 131955623329876)) (node (lf 1400875) (lf 136903762043033) (lf 141304224751857) (lf 1400875)) (node (lf 837768498751226002) (lf 14967087321) (lf 3506533) (lf 837768498751226002))) (node (node (lf 117108257235091) (lf 8412670172896167501956) (lf 62129722712165) (lf 13423018056)) (node (lf 10671579287) (lf 13893198023) (lf 9445818464106941382832) (lf 16644866148)) (node (lf 1053944579064422562) (lf 122610379350219) (lf 3178765) (lf 1053944579064422562)) (node (lf 103916399648923) (lf 1153043565163184288) (lf 3359091) (lf 103916399648923))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13400b402f805e005a016c02d002d01460288016805700ac00b40398b4e00e2001c5a70005165e2d385968637174c18d456f8bea15ba187c60b061d164e30585928b33183c2cc45738c1a15ca2e4c6170fa516a630b85cc8b43185c2d045a58c3e172a035c5a900d516362d485a48b0b17542e445078c12141a2c1c6070a0d15ce30185068ae31814283406b8b1a01aa01cc585007115be2c18038800715cc001431b8ae2000a187c56f000502662038788804f009c04c429389821e0a091c01b0245098e00e826280f7016c1874019803201ea012c0250f290a460128792851f00bc149427b805e0a420e4c02f051d00de012827a805300a401b41c780c60c6a046c0210119023e010808e81230084048406180c2071a0cfc0610391044602f8110806b00a401a41818302067a3a0c02f0e81027e015809e814700ac05140a1805602820a3c02d028d029601580a484ef009413b40938042024a0a2c02d02890526016814884fb009413e4279804a09e213fc02504fd04e601181388277008c09d4137804604da3f9c0210fe51f1617087c4845f0094117480588961492401c505039e048c2114801808608ca3adc2cb070d180630b86010eb517f627d82fd0a0117c62fe85f08bdb185c2f647ff82d206da24bc497093201122c3c4a10a6d011e2c380468ffb063c0be47d58a2a1f523fdc4810a591fe627d82eb09fd1fde28885208ad715ac00145dd8bba082a3fac45506e2149a3f9c06f01c202423f8c03306e202d2207c18b041504fe09f840f08791fbe0bc820a8fdb075410545ff8a2617fa3f5c5130a491fa614583488fcf0f4c2a847e18a261f82281c50308751f9622585208fc7121c3ef47e188aa17fa36dc3250db5140e28183468fbf138c29687610bed12d6109820b01c61cb2253c4a9094d12ce259804309691f76020803f096d0eee1d3853904870e241c3819b01c61cf402242418486014c12043b987760ee402247db876a0edc02247d98082010c11547d783ce078c076808e8e971d2c01284348567101c15947d5879a15323e9c6010a0d1f4609384328eeb00b43ba47cf89a208ec2a547cd8386134427f47cb879a1ed23e4c5110a2a1bb23e3c0e30719161e30785868f8b0944168478988761e2421043df8a0e0f7c1a147c3804200941a047c18a32143a3dfc48704be1dee295877b065d16f630685bc8bb718342ed447188e20e3a3dec11b08351eee23882128ad3101c243856883bf077c28745fb8bfa17ea3dcc51506911ede0ec850e8f6b14542a447b38a9212fc3bcc2830ef1162e2c580468f630a0c2f3c3430b8e17f42f3843a8f4307542874743890214aa39ac01301a61e8230ac55b0ce115d63a1846487bb099422b40958a2a0d2a024c3e3009219c4288809506c6148a025c5750c2a14aa024c735012a012c024839d07b91ebe2f086128f5b022405b47ab8982102c21d474988321d223d4c08303d1025604a8735879a19da335c35f0a4519a626e84728bff0d7429245e58c1a17922bec57d0bfe141a1efc5c50c2e180204ac3df00ba025402f80b50cc5190e10a852e812b19a41df839100be01740248643012a02dc0514095812a19ac03b831d0e691e9e18e832e8f4b0c7419847a3874214e23d0c2d1071d1e7e2aa85368ebb14543ae479d8836143a3cdc72b0aef15dc2ed47998ac614d2395c4850a591846204847f084115ae308856a8aff15fc01c456984be10822b3c5690acd1c8614183428b7f1214295437b88421c842ed42b384be10842df832e817b05840b1837b06f202f406082b505661caa2d8c60f0b6108be12882e104f908b6117803f04591df618b877c8f2f0bc402283b709751e5617682768f270bb413e4731875a1cc23c8c36d080106a60d484f88f1f050c0ac478d832e01123c5c4c90e7d170e30f85c28f1317842eb47878a121e16099844708651e0e2058781850610ea3bfc4110a1d17762868474894f129c02244258bba10923bec4a70a011dc625587708ef715dc2de4779880e10ea3bbc407087d1dd60d880588ee70f141a545d98c2e17623b8c4ad00891d3e289874e8edf1154292476d83aa08323b5c4870ea91da618984fc8ecf09d40224765842e14ba3b1c4b100891d8630b86148ebf0d64289875e8b830e741c4457b8af617022eec3330b7f17742fe85be8b77185c2dd475f879a0d2a3aec3d3069d167e2be859e8b5f15ec2d7475b8816141a14dc28305351d6619283c1050e0d0a3abc5650a3d178630f85e0884b097c2124755880e108a3a9c5110ab61d461b785228e7b0b8c39e474f86a60d2a0cfc19f02c91d3621a843305de12a4022474b886a10cc17782768e830c143a0474982f211ea3a3c40908fe11923a2c409090a118a3a1c6130bd7187c2f54741836a016239fc5110ab2152239ec2e50a691cee0ff83888e4b05a4107409b882a143a04cc09b01321c9239cc5fd0bcd1cde06983888af315e42ee4735868a0cc42e1857d0b711cce21b8431089604da398c3ab00891cbe11284a08e5b11d423d819b05ca01122c0c1b1023d15b601c856d0b01159e2b380028e57000c01c85670c1e15fa250c4a309420112394c2cb0e4f0f541c34725827e05042c4c003008e15ac30885888e47162402347218a5615de2bb86188e3f094c12884728e3b020c19f471b824a079a38cc089067d) (q (ReplayFast.packedGroup 6 0x9b4314404b8096171210dc21b073214ba247c25b06690126024867684c7123c0de84e280931854331804906de19c2003c00704c522ae16683869153137423a48a788161192452c0d30421228e242842291430e4c3a1437b890e0dea3bdc4810ef51ec618e87b0913f094c13e489d81a60e3244dc25304f122662ec85c4912f094c43c4895816e02d403680a49127022419e483f855a20fc1574891893a09ac239830504b11fb611087ec911f11fc231481d8e3e2072446c17908f122160f381e301da2212445c1d503c6222610e821f0089221e0eb841503ce078c219843501da0bbc442c19b0089160620c84690332160425a488382ee082c0da84749103142c106821301e20634022487f85e203c4022487d90f60edc3ed8771044614da43dc5390a6a08943b84853894208a429c442786320d841fc401b803a006c213484790a60e222d3c663001a003c00585a6811b03b4046432785460092124c249064d00160028846877300141dc4849800a2122418c0051061018e0028062909b00144264587800a161a41bc005106d1e36002878c8ecf00143b34243800a090a3e1c0050f850eee00283ba8c9f00143274651800a1942027c005009d1936002864c809b0014026402b800a00aa028c00500a100b6002802c869b00141a6402f800a00ba253c005094d1f6e00287da896b001425a4497800a125a3ebc0050fad1e5e00287968ee300143b84731800a1cc23a6c0050e991cce0028732808b0014022472d800a1cb2250c00509411cbe002872e90f30bbc13c487785c20b3a43ac0e301a91e661d8879890e7062c0bd4871895a14da437c0e501ad21b62ab853490d704441ff44e989d20ffa434c4c90a95219e1b1855b0a452196203843c90c70e1c183847290c3134c1ea855089d71544275854c8c4b101c210402181a20e22002c625000a008242fc3930a5d217611d820a86ab0d5419f485b836a091a1cbc1770476084a17cc3970a550ade17c824b84960ada20fc3d7070d00ee1e4854c8013085c29640078ec214ac2dd85c9083e0cba002c009000e001401d85f48c430ffc28e83fa807b02cc08680a48077216c01e803b0c4a0754310485b800a002400385610a16148c1b785a690b3101c2f3485780ae08fa310c2310c4121562be861290a70c041c64851820208fa427c1c9069d0fa608883e901f61532426c49f093a0112425c08903c92126113822900891e3629b8535086603c43c643b9844608941dc804505de14d2423c323074e14e429a8223044a0bbc0224845868e17242e248438ae6210630c852c907f093c147483d864a15ca41dc50b041a084c0c68232907308340c682128ffb1db410881ad0ff90b66099843280f714b4295821b04320b6403d40fd87f2100c07e81108af315e421048378266127c24e81e303ce03b4022483586a20cea419c0ff013d1d9e19e833f01e21d9a418c00d001e00aa0b3c1130306059a3b1c7630c3520be30985a506f120b62c6861c905715ec2c14829833608aa413c29d049e09e2411c39d067915e62bc85708ec717ec2704063895e1d8a02fc25f0c210126411805f00c60124201482587620cf2411c05f00c610022dbc3b10a7101ee03d80390b6d208616281c6900f0d841ce8806903f094440ec2e104f1183618f832e86e30dc43064343886610dc2248276864f0c9c1a1481b86be1faa40cc31d06851906320838c9027204c1c34817892610c240ac4190a1d204e081838c90230384037808c901f126c29d480d84aa0bfc0e446658cca002c007800d0b95202e0068028901300342fa480784e60cea3e9c26d06751f1e39c85708f8714e429b84b10e611e261b887888f2b0c74378479381720e223c4c4490a3d198620c816f08e9173e18e85728777003c005802c86cf104424f8436848714e4121853486470e9c29c853503361f0c1dd8323093612bc02280e301da0e341a0832b86021f12191c3a70a7214d40cd87c307760c8c07680450e7a0e3403786408647066c1d387c3067a0d041b382ef04f2011412887c686430c841918566826f10d42188199026d0ca61958329017e162205ec5a30b9e02f40fa465d88161bea32dc1cd0ae5195e288854c8cab0c3c2d9465382d611da328c1790969193e0bc849708e9193624b84728c93015c180847b0c1605ea1a6c02f00560d3231ec63d0c8f1c2c24287028c8b130423146418206035231ec70b0c5a1c0a31cc407090a1082316c4090841008e3168705090a1bf2010c0230042079a31ac41903ae143a318c4eb09e211ca317c4170a1d01760eb850f0236078a00fc05d003d18b624084870df518ae06a838c8c530944134861e8c2f00440ec86168c47010406a4621804600840f5461f88e6182c25e46098232182230bc0830273079c0f281970271183e16682588c1b1124292460b88e6063c23d4609831604da00bc635002d181e316860a8c0b18ac30446038c7a181a2fac6390c09175632086028ba718c42fa45cd8c5217522e5c6250ba5169e31085cc80b318bc2e540298c46169a00fc01f005100d600f8034801f003c02c400d801a0162005c00b00b1005e32b80168c17194400b46098c9e005a303c65d002d181632d80168c07198400b45f58caa005a2eac64d002d174e32480168b9b191400b45cb8ca6005a2d3c647002d013e0278016809b) (ReplayFast.packedGroup 6 0x1bc436b85d70bc20a4a49fc4fd0f821c52311c00f0016188c13e492380de248a49cc22f127124f630d80089277008c29649358aee002231ec63d0e2d24ce01b827f0026188a320c2a105ce09fa315c2e709f906c602080430461026e04d88db001a24cc0d889350c5506c620a842f036118ae499809b0c56236c006823b123207ec06581db034e06b40da86410d72005402e893b11f6116413780450252067249dc44f09fa0b9c13c405d8a320172320c9330136236c32049338136236c00681ad036a24cc20a84750f8a24e61c3893787920902384c0230e121c02499c933126b1064496493380a618ac00a8011123203544918041124f248413c462b813600543158927082a10bc49781b1001a0344083838b0f8a0b140bc827708ea111426e41b183b606c4498c173023d24be11d823d0019249e315809b002a08bc01b8387020e003411d89271257115435347098e1211fc3874927820e1906006823b0e2918ae00a80110c5610a413e822f008219041c3462b8136249c315844d12561f14496800d020e24b446b800c925b06d40d6847492570e1c1e486a68c57005413e822f008218aa494c2170ff5249e00a827700820b84315c62b124b041c080838a8c570044315492381c20352490c2a30679226e35786b305261aaa04dc09b108f015c02a823e8fbf130424087de829b102c21e409b80ae076c04d8847040e053420a842f088e051a0a6c09b002a226c227827905c2053244dc09b0e2a00541ea8727057a0bec13c82a30cbb15741fc414d8e4e0532278c44b028d1176203865c828f051c08f409b8136053602b8055048d046e28b850e8137076c0a6851101360f5422e814d0a22076c0088847040e07ec06583870a1e0af4181811b1136152422a84f091f308bc1c3445d88ba0af447c445d871607ec29d414d83b6248420a842f1246211c1398275040e07ec065845d023e01140a6819c92472484217841507aa076c02b8923089a051c08f82070711248e00a827705c20e1a490c3d5070e0f5402a8015057a0bec117827906c2208c1fd80e701121ada46cc045058a19322d7c88911b103fe0d8824680e303fc03880a485330a0c18e82990b5e160a48fc0b7100a007a48ec5ed0bc5246e006890e8f8f102c3e34871844e21c248cc8470f8a0e32030c4fd09f2068c0c4844700c1136e029805509b51e4618c8790922f111c47641d383a615f248ac50d03cd0d560448354922320b40fb490b92162442489c1a709f924460838307036a243e005890d801e1752485c307020e06d40064909859a237a483c00f0016003430347938eca07dc1c88792920b011413a833a92070d94470833c920304d4442843680f30f2c03c44f783b2075c2ea437d87260df2278c05700aa011406b82cb09e2067c259819c89e313dc278819c91ff0e241c380cb058a01121a9c51306a60d2247ec5570fa923ee09281e2895714e429a84ab109105d60ba800c91f314ec47bc2250446011243dc55510f521f62b1887c8b0305b410540498092160243fc04910fd22060248880910b0124442488b8092222a43ec04910f921ee024887a910f01244434005809200121dcc04907712126024884880c70124031484d809221322c3c0490b0d20de02488368f1b01243c6476780921d9a121c04904851f0e02487c286470124191464f8092193a328c0490ca11936024864c801b0124006400b8092002a007c049001d129e02484a68fb701243ed44b5809212d224bc049092d1e5e02487968ee301243b8473180921cc23a6c0490e9900d602480348e8301243a0404580920112396c0490e59128602484a08e5f0124397486f8422082c080886e91eb01241d483a5008923ce04480eb0679228e20488a291e30124424853711df06640f448098092003c40448ed809204cc16c843505de2212174c3fd08020ba40e3488980922222274c19b033207aa273c4e709d1202e024800f101523ae18188e9871e1d741c388e781ca22ea472c23b041606bc2a848e3867a0d041b0827891c301241d783b30089237e23c8473035e05ea429c47310a611da46ec0490992193423b854b10a710642b6c1ad02f515ae02488530a6902ee00a82c902f901e602482c5008a0e8c062838880d715b42b58079017601aa45dc0ff1175039e073811091b7041c46b48d98196084246bc1010711165618d859491ab133c2a448d38c3216f43d348d1820a01d2467c1c707f123360c4806091970d641a448c984be0262463c049059a0b1406580d3008a160402748c584be230e14180988d53073435448c185c60b4245fc8550a5522f6082823e8d870e3c1c380e501a91b0636184870d8122ee03880d4911f01242a6888f0a9122e635a86ad0ad21aaa418c049001620c245bc17304151f1e3e387aa916b0f64459c4d30a91225e0da84da8c070124006800f0016180a448c1a702b5223e0828740877706cc02483ba8577105c15d44d98092038402244d789ae015c26c42bb857622421ccc25307312236204888e8c930c1c324487388322232433c51110cd10ae215889682330464439483380e220ca3bac0490ee90eee00683ba8c03073430048b183b6143a457c5bb0f4d22b6304820a8cef02240f34671863a1efa159c31d0565047608e81488cc7088429d4629890a102439584230c2b085409081e28733))) (q (q (ReplayFast.packedGroup 6 0x15dc2df419f903e09e4176838682770e9c14841078016035204dc3870c4601543e2407381360bb403981f90276004c1288253020e150420d842f04ce110c225819f11ae080c12343e590ae1ebc3594203803e0e440d3889b040608540fd88890446143c1c7851b0a260f9405280b50d1e14bc30c85e510ad106e04d839d00e604ec083854104a609440fc809b05da09fc22a86a7033f252c2888948827707e4039809b05da09ac09d841b085210bc225834311ea067c486441b813609ce176839d04f904ee0fc809b05da04ec214842f11f1067e11d8511033e080c287413b81360bb40fc826b00e60e4412d827d04f20e9c47a84550e1209cc09d86a5056214ac1eec45d0c32186c2ed85f108421bec32286fc84e71c2413986a4827708ec288819f07ba04ec3de850e8277075409d43dd8406143c20d816d125e06741ea81fb071d09ae221844f04f107e613583dd085e01cc083854104a6094404d82ed07460114324871f0a2e143c10281f9071e251c44dc1ad034e0672429c6e10e0e1c34376889b0e251c7e1e2838f040e07ec0ce81a7048d19264a5838f03f60814308c1e30d6d0f76039826b020e24dc1ee8610820f094c1288479125a1c7c103838f020e214a308c09b07421922277c4ef0dfe1c1c308870c8c9301cc13585410136190449b8253049e09441c8825b0e12254432482730e2d19261c782050476003c324830892a31c544a5c23b07aa003a4a4c38f040a143a49bc09b073a24da4a1c17108f124de039826b04a2093c3208715047608f400783d5099e0c22135c09b073a09aa2a0c1070a8104ee0ed813a92430f4c48787410f69244e2648474921f0f4c3dc456d83aa15b2486c92d02e211d423c890b85961372193c105106109ae04d8291004a091622686a28407080c0fc819c84830dfc239830709b901ce120807304d610a404d8327048923e61ce8342864f0dfc2a38472848b01cc1358429013609141ce8025064e0a9c22688f9020a03ec05a867891f324b411f48db8f6e08fa122c013059a091214ec025064e0a743dc48d787460112039c93700e50d3628581d703b20d3244dc31d0ef51ace35a87430d65215e44d86b480e709ac21780730135202e08f804e80e70e8403985411246202c1c7407385da0e8c0228541047e150402b81ad034e1f140ce838f045a035403981e690a70c1c007453f8dfe101c29f482d905a07d23dbc7b70c6a01323adc1b5122509ae04d839d04d5150602a81010f8a0e3a29fc6ff0e260dec38644ef8bbe15ec37087a70dd909ae04d82ed04fe0a44117826b12850916122838e84e714ac30c85db0c7909ae009824507920e3a122c0e50202035204dc09b04d609141398429085e24b42a0826d11b61d6c277895300a214fa277c75b125a1cdc47f838900a205c40fd8475033a13bc26e475b8eb6151c2a284750406143a3adc8ff071205c410284750a861dfa2a0c26b04e610a4496824501361d6c429810712a6150413385d48a83214c083824504d609cc214892d0eb6026c4a68541060e243a429c75b04d6091404d88ab0e6e17523adc27308520914135875b0a8e151423a82030efd1d6e122823d04d609cc214892d085e026c4558737070e01441628343101115b644481e884e7214c2b688db048a1d6c139895304d6026c42b82650ba9215e40f890b0a81214e1e4875a84e70914135809b036a08ec0d6892d04e6150428680d3058a084440ec8890d711d6e122826b013622ac39b85d5013609ac122873711560e2410288ff02e20e1c3ad850908da15242ad85f48eb711d4324c5430a1d15b6122826b013608bc492889d070e09cc2a08547060e24322a0c477040e0e32139c1b50e3e013a122c54111b609ac214892d04e6091229fc00b0ba909ce32488db04d61504214809b04e609d41e4892d07121d6c06a803f01be15b423a8245070e0b2c29f84c90ca7071c1ff464984d61504214892d0136194c32481070016003c3cec3c90ba9194e1358541085224b404d88ab0ca6113446b80290eb71d6c0054653929a1e7413b454191b6150411f4623870e0e2440f89231241150604d826b0c46236c0da86530e3e2074162804f05460cf449183890482020c0d381ad0a8214d44a5813b08aa1ada311c22f124a194c31183870c920c1c44f804310a5188e117862307191e7602188de8ca706d4329885284d7026c3ce842f10ae09ac4a888f9048d09ae02b81ad034e1f1444e838d009e07ec065826b1291254e0058301113925461e4894f8e6e24e41c347a983b21ea24a6c2e104a209da42bc8570481252e0418081045a25260ce80448bcf1c2c36b87110de20a0c18e840b0982179a4a2c70b09021c4242bc3c910ad23e602a87c51249215e1c483870202202e42b87c48f3b202c47c809b1232034c49c81fb040a032c10388db0f3a091c0d3804f04ca09a4022819d0e2a24fc22c812f0d7124fe22886a68f3b0e1c11d87270a8a003c3ce49398f8a094402848f991f20902493c7c5070d23e61e4880b12320404491838705c20944493480b927208bc492880b127e23e44a28947878e003a4a2c92b006d24fe38a880b845e2494393800f001600dc4048455101524e649c822f013606d411d81a7071a0e1c06981fb040a013c29d82530c82096c49f894392561c5249fc93f078a250638587110c7a) (ReplayFast.packedGroup 6 0x1cc09d82ed070222041ce827d066e07740ed879c806f00dc009825104a609ac08d809b070d046e29d8535071a204c3e081ff10e9026e13580730076046c0a5803704a2094c076826b01360efc1e2892b0bcd026e1368363013505fe1e383cb001d05d62058854823700dc1288813078e003c12980ed00e609ac01d83c5071a032c0a583bf023622ec22a85e68237096c136826504d2011422c81bf09ae05d408d414b84d6159429a803704d6052c12883cb089e110c0bf8933071905fe1b187bc829700dc1e583c7001e09ac2b28251071a032c0a580730076094c44d844304b61ae40ea817e84e3142c105426b806e094414e42018b861b5c37882a70e4107f6444820a823705a408d819c8297068c0a5417f841605d610a83dc829705a40d7862b008903b6409817f1136003a01bc2e70276096c076814b042a00dc1c38389129e054c39d82b105c21f141008223032e09ac02b8175033e1c2422a82710d4905d621484f0806f0b9c3db813b029603b4195838d03fe032c40982e7006e05d40fe851107aa003419b830108ba1c2410a825b081e1154352893b0c32176c210869c881f200413c43378852143a180c5110ab21f3a0fec2e7029603b410a825b0df60f720bac32b113a172a0a5c0ed027600dc039814b129e054c0ed858082970cac44e881302960f542e581db116e003204cc283097e02620a5c32b1026115c0ed833681db0b9c09d8073029603b439b8387071223fc39d80d1032e05d4288854d0aa211b43e0417585c209ac16585d5083205d2076c2e70f6e01cc09d86630aea052c173803b00e604ec3318457081e01cc09d8663006e0c041c28617045e207c151833d03fa03b441d850e881f01cc09d866305ce00dc214844902fe103c4a681fd070a084c3bf81710a3620ec07687668aeb052c173813b0886113c40f838d040211dc26487ba82970b9c09d80730aea1fbc0a5873711fe013c02881710bba00ec26e414b80e60b9c01d8073027615d40a584568fdf01cc09d857505ce1eec288855910d11eee17384430276113c40f84568cc721cc1c280fc8c2f14341c287ba8aeb076c3f741fd83ba07f422dc04f1151052e1c2814b0419115e44e85d4881f0e34100847881fb076c07e43dd8e061c2c3cd8716866f082c0b9861685cf00dc35b42a18e0e1c4c3cd86fe84e30f7449d416d819608ca0a9c38707120b840658044829707742ea4147890215d43fd411b829606da07ec179042500de09d807303aa00dc07e82ed067223d4444840f0ad903f601b811b06c6208c041808b00e600ec329813b028e096c0a9881f04f218f417385d50cc621cc07e85651281054e0ea826f02d9051e21782751115046e01b813b02360a8c19b8147103e0a720a3c42f04ea15b208dc037027601cc19e81470106224c08d8271103e116c01a819f10260f1c2fa8125001a050c0e1815284e30cf408d808301160754150826f0cba05b64448045041605b42ea411b828e020c04581d508ae09bc08d41478106022c0ea827502372224022820b02e205b43ce894e806f04ec039803705da0a44012888908921db40698270806f01cc08d8037028e115445d479b8f3618e20a3c13b00e6051c14ec29d0e29234e06883cb0715046e039811b089622ee01d86a690c724c4006411b827607540398147053a10a431e811a8cbb0f2432e480b899223623efc87300a21366239889b09b90a761e4838684e310bc0ea8271111215b4105876d09b205b42fa414783aa0b841178889085e082c3b6856d01a613640b8816d127104ee0a38795053a04ec3db47bd88360cf214ec1470f7a0d8c411879504e60a7440f841a853b0a7449581468f7b051c3ca8037089e08bc148829d04b61c0c36387170e22101c24381cd0c7a0a9c2bc47b78ac214d22f3c5e70dc91ebe20d89190f8a01544914669913605fc3344795828e0a7437dc44b0d4d0a760a38073007714442ad803a828f051c1d08715028e096c1ce83c9053a0e7437086ed0e261b141c8866191a61d920a3c1470e29194e1b288928c7b0f141c3446f8902138a20fc6c70e2e251400442a78f2a1b920bfc2cb10c505d60ba817e845b0b2c1e3838682ff11d41dd880b09b9051e436817f07ae1ef411682a700a601542178429083e0e2417080f7019e080c026846f0c7a142c29e8147089a194a31ec17f0f7a0a9c21487b70d6d0a9e1eb8055124d08b61eb8055083e0e2417087c50992080a0bfc7bd085e10a403982a704ea0f241c4817f0e521ebc064c00b01921bec022417f87920e1c31e89230cc21f1428580571176011406a801102fe079c116819d03721c4c36287070e1a085c3ef48bb81c607a435b463d8792157431e84c90a9d1ebe3d78808854f0f241c38389129a248c15182a705420fec06f8111117602ca31ec7c50c7a0f542a748f9839a1722036c06d00551ef63de8714913711cc0d784788f7b09cc1e4819f070e0e2415182a1045e0fec07b862282d705ac0278143023d1ebe26a871f8aee013a37dc4d502d611d2359c739127919862a8863d070d192609781e282070f141a4409b81362464081833c8c7b0c0c3e24617878e00322bbc41902ea11d20b7c41902de11e228bc3cb0711080e06280cf0406011220dc38702060e32101c6610099040e0818922807b02dc30b803c83f31c0c38587170c7a)) (q (ReplayFast.packedGroup 6 0x2d607d810501690b6e2438008857b0bc41c340dd81ba0ade22386a284a708f4315804c820f03dc06f8106840f0e742e0834107fe03dc49141fb857a01120e0c4c9092607020fcc3890682040449141c1882224b423a8119086d037638a820701ba1c541e487150e261bfc0e084eb0f92157415b401d8bb21d842f6801c83831c5410387130dfe08ec11e82a3099e1eec1e984450dda142428581fb0dc2070438386b704a60e440fc4253890a0acc16d41c18596094c0e0872883f71c5411d823d05460e6c1d441f98e6e0e241c381f9019607ec15e846700890ea63838715047608f415187130dfe0ea439b8389070e07e406581fb057a011435b84678252078a1cdc2cb07350ea61c883a50b7e18642ed86b71146048444542078e2a081c1e487150aaa090c39888710d6d0ade20382b684a7125c12942078e261b1437f84070e2a0f242ae83d30dda081c370831d08ce0ade2a783a90992178c15b870688cf085c11a81cd0ae6168c30c8792840f1c542ae83c90e261bfc1ce85c10aea081c1c38707103e12143ca84bf0a9e04043f743a98a9e12fc3c082db8da6114c351420789921b1438982170a9e15241d482350a12125c23a8473125a15140af82cd040e07340fa83910b1a187429742b78ada12fc2a74185801a003c02c40dd90f61cc425682230f3d00762df86390e561214451801d05b6085406e8185041615fc0af85b108ca0adc23347ff87920e8412146c98db21de4364477180aa015c267823f0a9d0f4e1e487d50a2a1dc413b8921088a13441ab826a84ef0f4c0828101071e145414f827687530ea43ff4631847618c402747ff87120314311c6230fdf0e2449183408fd305c43e045458082010c2a240ed882e0b34076447181a611c421447c188ea143410947bb8aba1c52207c03f081d1dc61e987b48a8b202c3b88044840f151410383888f6f08f4497800f001618123b8c509058a2372103c203040e08fa0d0c7390bf6131443281a109c5106e1d385390a6a088442482ef05ca106c1a044a181960e221d6c4a1075a1cbc29c43ab875623dc29b462981a601422e8c3ab0a690e6e3058628869b00e42e8839a8643142c3f4834c83a715fc19081d30acd19060ed821089e713cc3208770841b06b410647958da60e7437f8407070e1e5415886ed08c624743c1479d82d2082a3cac39d0c7a207c1ce88348ecf05044324727843a04bc0fe466385ca0e1a330c015082e2422328c417059a182a321c07d03cd190607483fe85cf077417388d1001516be0ea85af008918c620c81db0ca118ae0ee82e68c5323d447f42f785ee10ea30bc88903aa1776106820b01961772307c4170c1d17760b8804483ff0d840ff45cb8bb21d84314459b81ee160606f81108aeb0e74213456d8bda1d842df832b0e8914ee021890089eb020c1a044f189e204d4398880e89e3065c24d8411025a212416288de89df0e3c072884c89af04cc2088837086d132e206843a853f0d3c14f834a881f022c207446d873a194a216c42d006d07e60fc8726888b0f5446a442f83b6084c0db80d1001910a60ee88a4823f21cc0bc811f059611d40d984dc881f23d41a043e18656118a1eec27d07030e241c380cb0582011219bc389071e0b8c440432b87220ac41c342e781a61cdc41c827c85c3032c04d42a987fe0aa41fe42a38016202214ec8ff04fb0e7c46b4277901a0d3a135c00f1062213a129c2cb099611ca0ffc39d067507e6163805082970b1c00741458eda08440d6817c82770c3c2cd409f86920d6c04f409b832e08ca039c00f01a20e3a01bc037074201cc04d803b03f1026e09d8145006e0bb413e801304fe0a8c320822f01360e4412d838f074607e40a580d501ee10042ae853e829701cc01b82ed0276051413e809b104e07e40ff83a3008a08bc1c7889f0722096c068894309de052c2ae800f048b13442a741f9806e0bb409d814504fa026c1d1822f071e004c13f82a30c82227c1c8825b048a035402a80f7080207e431884d8848b00dc176813b028a0e8c022822f113e0e4412d894303f105160a2807300761bec0a242018a36146417441c181ca0e3a0a2c037074205143ca824f04a204ec04d803707221c54474825b0e261b8436286610dd9051603981c1007605141d08036828b09140e08145085204ec04d803705da0e44039825b129a09dc127838f01ca01144a1885303ff1f541f7890e8383051421784290276026c01b82ed0e2a112c2248343129a093c1c780e5008a250c44583a1037e07020fec1d503c507061c883e50d4906fe28988ca828b04ec04d803705da01cc2218447088a1c544a6827709d6005412788810296051407280d1001e011426881c10ffd067609781e68317064c0db417f8ada07540c581fc8297133c2a784f50611046e0c6847881370f1408d80730076026a08dc0370742046c01b837f0722096c139825302fe226c0fc411b81361124214811b006e0dfc1df839d078e13642f3411b813600dc1768443089e0e7413f409b806e0e8408d80370722096c1e481f90296046c1e2813b0136099c1e483bf0bcd052e01b814b02360f241c8825b03f1052e04d817f006e0f8c1f082ed074601140e084fd035e0f241e2813b077e0e442178267033a1c4c10086130c8504ee1ce80368237026c129803706fe226c0bf409b806e) (ReplayFast.packedGroup 6 0xaa602e8526853f017428f41b186d601740d886f1051f14442ad851e8363101c1b5828d04560174293855b053e149402e850b03620e241c783f3045e0aac12a82ff051d0a7e18e86a90ae6186400484870e210a36115805d0d7a1b7436f8407090e1b9410b85110ab6152429684bf0c32186c27885db0bca17ec1b584210876138412d828106160aaa139c2ad049e09ca126c50109fe126426f422b80ba08ac2b2852706de19f2115c05d0aca149c1b78359049a1484285851103620e241c8822a849b1ae42b287f68363023c0f281e7036216fa070c1970089023e03780e1011d08ae115871683e7101c0f9422b8e060a9c3b28407049907ce12f828c81c71ab435886af05661aaa034c0130c160e3a02ec06900ba038c2b083a10f4614d42bb8062828f1f0c0f9884881c701a402e81470ac20e843d1853509e6066c3ec822b096e038c074838b07fe0b2c15481c6851b20ac197414780ba01a406dc56107421e8c29a884905ca0af2036c55f10e21cc4255405d80da0174034844b0d2501b602e8069051a01b4034839d04ee188c40f881280db051c03484010a22036c036829f06ba1ee416fc55b111d01b6034851100d90a3622a869284cb1bac36f86fd05661b420cec4ed0e0505be45c86b082d70bc425e405d80d201740b5842d04ed05ae02e816f02d50636288828c82df219c034416b80d2099402e814705be01a422a814702d6207c0cf8037070e09a425e833909d105ae03484550666051c2078305033a175420c81d70c6a049447d851b06760e9447a888502d605bc485818c833b13d40ec8083033a23d2182c60f0bb209ea132c05d00d2051c22c86a704ca0b7e25982d7806e09da146c5710cad0996288863504ee00dc1378265097a066c0cc87a900510a2e260870a84ef0e740fcc363067501760fc80690a22051c2cb81f900d2144402e8449085a104421e803b0ab6152426a84d304f6183c46d426b8892142428585190a3614ec13e838707f20bec16f81c683f301a437d805c82730dbc042810f123d017606d840100d2144c0a3805d08aa01b61e9851d0cae07e43da8277116a06d4135405d80d2144c0a3845906ba0a7c3dc832105ae0a34145888f0a1e01b420c830500b901b60368138880301a43538455087a036a0f4c25f0dad06460c8819303d1036e0a3806906ea100431d86730e1e1c0437186ef0e2e14442ad8549097e036c36a84550d49036e18e825f0ef2230c2f1848b0912036a200c147080217442b687028ba301a428885978076156c2b8c549108e225a2b6c401028e01a4353845509db1b9436b825f1281100603484010e061d4c343440180d2051c200845509da144401d855b0ea6152425f84d5047e03cc345848709e20d9c35f88c50d750d9e24383670c4e192c33386cb00d6085c2aac1bd0fc50d9e243836689e3121c35e86b30d9113b6034840108aa051c36384e58e22121c37283670dad12be162849b873e0e1a200c14700d211641b586a70a2200ec2ad8549097e135411f80fb055210041c8830b0d42121c233c7630a5506160058184884b121c29f4367926a15a20a3c069028e1e2c49f403d81120da401e411784be07940f1807702421092016c11700590cce3a7836706a5036e2dd80db0f4d051e0348147127d036e06d8332887b144c1ac83d38ee60d241b3c80d05ad051e03485590a2215242728037028e01a42ac85110a920f4c22184bf08ba1144227869b06ce073434a4367869a0c7434c434d8ae21ce43c0869684870a0c24288c880d70734203831d0ae2141c2bc873904c2097421d843d027e0a1c0a0802700d61c8a103c3a7048507e628a846683e712bc2e8414781ba13b410340dd83f2153a06dc0db069901a638a80dd00d2051c38686c50e0e15b4351844d0da607cc28a870d0e0e1c4c24084c108160d9c233c5490faa13bc44b43678a2a1b14004861b0be2118c158863d05ae15520f9c7130902130420586ed0f060a0c2f187610bda118c23282b103e60bd61ce838683e71c4c370831d0ff607cc3e342d7870e239c1c7414780d210b42088147093610dc27886b6828f01a4216871505ae134c26a82a3028e22ac1c48387019e031416285f5008a04ac1b342d78e2601a420886c50e2a051c455872907120e1c05c82c502ce11f431c414780d210b4351846704f901a638a80dd0d8a0dd438680690a8a051a150c515108e1f9a0a3c6ff0e0e11fc26084070e26002410b87e30c32186c1508147037a176c2fd85f102c61dac27083e105ae0bd412585b50b2e048a31cc20301920a8a034c56d00d114fe004824d8cb61862034c6ff01ba1c3438984870d8a01a41c480b902cf073410b8009046e2442034c6ff01ba1c343898487072214ac29f86190c26167c38986ff0e1a176c3b586c508be101c10b861d0cb218dc0e6823703ee07d42b9811302ce0934034813a8b9f173c376461d837613143f1460b86060b420efc0150826077a2ecc05500260b1c06a838e8b7f065c07180448b6308ac2bbc0e3071115b638a85458742155c121430583620b4212cc3050606096402841f9873a07e2234c84d08d20e8c2a2455587de1dca03cc27d00f20e1a2a2c0c5071513be18288ea89d70b3445584ef0cc1119e0988366819315dc064804e87c3102c32243a98596182a118c3e10a550636396818d0461)))) (q (q (q (ReplayFast.packedGroup 6 0x15c1684093836200a404885090a1603f41048387129a024c35c80150a1204b4135874a812706c404880290a12142c07e8209014a024c2ea42098e2e0e441cf827d07ca080609a888a812714241c48387129e0e0406582c70126112c100826b0a36007c08887f3016503f607e8247125a127c14e40fd848218ac2ee86170412175407e80cb109a026c1a14209859a22ac13e8141128502460d88209033a1c5c22c825903ba1cdc287839108e20aec04842598baa105c16688ab073e09fc30f860f04b209ea160c6f10dae2314381420985820e7c1048029069e091c02b873504fa11a42ea84130a1e0814353838f08962534049434f858209f41c88209036218ac23485d508261a9c225809304b61b9415387110e161dec38b42c1841211a44a7838901960e1c39b8029014a175420982c705820e0428781c70126075422586210fe6007c088836f016508262088209074609f4426894302e2243423482cb07060b343e0862b009e1372173c41101fa185c41c821308d61cca104c8ab0e6e1044116838911fe11a43bf8209093e116a014c1b100aa034401485090a160e241c7839f04fa22044a680fb0402024c0ce816f921a05c40a08210812710d40cc8430805306c40148093033904360688516812701540298073021a00841cf83a304fa11640b885d508520b9c4448092821b06c4175807300521c5c02a805306de04341c8827d08b205c42ea842905ce01f4048c2150121043607d8055124a20841fd40918a5e18642ed816e805300a4048834f09121a9c0688055089600841cf827d02620432244c0d10c56028408483f107110d3e0398459009a07743bf42eb80e6034431580fd009901ce029805500e5024601480910d4e034402a844b0a3e00841fa839f04fa1cd409880a1021204361c7854105a2104c21a409180aa014c26e80d104820bac08580fb109a1fa4022402986de201400f80b506de201408680d10c5600a41b78805003e0e2428783a303aa024405b42eb80aa014c26e80d1082209040e383fb074609f44268171121a1f020d8c56107421e8c0d8822511ee0bac39e83ff07f2234c1b78110805700bc015834e88d31054458420d841a084222cc1db102911262258148887b0e3c460838888770d2440683868467066c11943ad875a06c2212c4110cd20e34065884c87af14441eb42bb81a611c41c782c5111100a620a841300510516444804501960512120c411093a0b1444d84d90cd2090415d838f01a61f7a207c44b11d90f7e21b803708650f5e1808559088a0ccc483417d907205f21d5c28509950e5e221842c86670f5c15ec23d0a9904ee09d816484a714441808559088a04e420783d70cad06ee0dd84e283630eac29a4159847a05620a3c14703ba034c1cb415981a203f402983d704a601ce1668072828f13540bb8333082e0b3423d413984761eda036c06907921b1c0ac806d027215840a3413980d20f240d8840508161c2c353844b02920b64476818d006a21342858138836301a41e486e5054e1bc41df81b1057a1a9c20881cd089606341ef41b18aca110c0d2c2730d2101b60ac806907920efc0d2806d074215842b585610bce1a9c3fa8690834b01a41e486f100d20f240d284070e0506960d2831d00d20f240d887110e2e109438141b180d20f242b28691127e09ca0d2c06907921b920acc06907921ae20a4c133036205740ac81a5029110b6208881687bf0c741ef82830dad0fce0e183f2881f002c007840e8843002c007800d0b99103e006860488031044249892c87e7114427d404983b601221bec31f06f901ee2b188710fb612aa02dc05b00f50b9e06982e68037006c401414583aa05121b8c371123d0e9623588c68717010c478404982f201221b3c1d50ff90d761e5846882ff010c0bf433986721eba1a5c1db10c50cce26a863082070d44081432183ae23ea182c4190c9d08ae1e2822a85a70f242a2428d874e0cea05dc0570175092e169824a84cf094443b4141833621fa06dc4c702820532034c0690ac2036a0efc2ff0559036e03483a101b61e8c29a819b0b6101a602e80690a260d6429241b1825a221a0c6c13311da10d413384f680d306c40c686c700ba06c4034818d03be0c143538411051a23b41b5850b0edd0c1615382bd8e16107c0bac1cd02e9077e0c6805d0aca0af413980350d4e04cc443815d02b2070c0a4418d83be0632034c6b9036201a40c6422f87fe16041c5418d80ba156c288851f06d600ec2a481b5031a08fc2088469086210cc4a6822e80d306c402e80690d220b962b2827285bf14241c4838f04fa25342548430857b1594154c36b0a4d01a62b2851100761e2c39f844509a201a2146c411051901a611f810100d10a3609982d90e96127c275422f823211e20efc5590a220174290406987120e3c17182d100d2077a0d8c1b10e2e0174288855b0a4108ae289835906960b7c46541b18362144c1ac805d0a4906c60d8822b06de1a1a115c2a90ab61c0a0d8c28d045601740d886c10d8e1afc288855b0a9212fc46286bb06d60a3c36341b1836208ac117855b09c908be0d8828d04560174117827386de149a117c68b0d22144401d8549097e06d41b380f3047d06c60d8836b00ba0af42ad86a7006608bc1f98273055d08be1c38389045e01c41b580330fe20fdc15742bd86d6) (ReplayFast.packedGroup 6 0x16c36987070e261bb4024870d0aba042408583130f8a0374268810707fa0d9434640498816130424080490525042e2e080d1073a0e1c2ae8109062e0c4c168814b04760912084c55d0b820e7432e83ff06ca166a07fc1c5025e057207ec415025610ca071c47d02cd02d63ee882881430ee429c409b8e26024e0b386c48123155c103408f8e0e1bfc242871280b7156c02d408d87aa134c165839b071e105c314407f908e08fc3ba889080d301fc19f405b811a144402d8147066601a41e4854909a6169a046c51106c60f2414f406d903e11dc40f842b08f5016e288805b07aa152418182f480d30da4291405b873a09dc1e48926800b0014146403b874e106c29c8005011a0d02015c5610a3d009639e889c804305f4109400f82e2126423a400d801e00340154017804214442ad801706d6148a00bc021079201a40d885110ab6152425f803b047a08ec115806d002e094c222878b07ae1084497800f030a002c30182430ba5005e01083c900d206c403685110ab6152425f803b047a08ac3a8805b002e134c18182fd08ba1c24117802507220e7c13e826511160484097808f0bb6108c34e408f8c321d0c34f4017847a08ec210892f0272003c0c2800b0c06241c00b84871189016e1e48549047a016c269830305fa1c2411780798722038a036c021079201a401d823d047614442ad85490ea6169c181838f01a60814047850e80b708f411d8664805f15942288272804300841e280690a260d640df86b903aa143c12b802f0ede1a9a017c3c500d207540df83590a2610ec406839f04fa0e3c44480d303c604a4017404383b610bc1058213032605b2010c06d00420dac0218565089e149a021c6a70042010c048869080871ae40ea802106d61dbc284840f08aa149c2b082950126010c38486f10c7e1c44381870b0516172c2f185f70f56138414082870616016c155861904b6176c316404383aa0dac3b78509081e115430b807900860e7c18a82c511fe08b426c83bf12360bbc01482ab097e0a0437882a710b21c0a049c36b08aa149c2b0871681230dac01980b5048e015c1b58455006609cc41f83f71129023e209841500a101e61e582ea80430084036405982be06da014c50b0a1205dc25a402180421a9a012c6ef0dc61c0446286d4804300a42b2845104e600d401083c70796246c0e1852702b60f9c0d984fe804300a42b2845104e600d40128053038600840ad815d01fe050c097862b07ba013a010c029004a070c029856508a209cc01a802110fa016442d80ff07e61fe40ab819904fa23fc25d4059805200940e1805300ae15942288273006a008443e80790a3e0164065859b011e125c11980910776139c0ab819904f9024627f830b07da047c10581cb0dca117437886d70e06097c14c408f8aca0fcc25f84cd0dca1c5c32382c080b301641c4827d02821c9202cc1c308a215941f98501035e01641f6873b041d01e60e184510a1601641f987f900f2032c02282330f3901e6440838880b3014c02b81af0776084c10582e102ad0096014856508a209cc010802503aa149c03c82470c561f5c097812504fa0e0402c86070c0a17340498407063a045a03cc05501a20e2413e83ed038a0932012c0290aca1144139803510fa0094123891b062602441d1827d038a17f40c781990466055c08e820a804b00a4228856500aa034401280fb00f2137c047809b07fe13e427f819504f9026e1f68516811f0344228887d0aca043428f83a304fa142c0e284fb031e08cc10840798052034402a856508a20e2403c81c5049a01ce1f68526804b03442b2845104e621f431580a10212042c41d851f07e2145a010c0290aca110c01083c70796009403985a70136023c42d81a7035a1df427d84a90b5d023e07e80cb011e129c0bf8045062e06a43be40fd83aa1db4109888903461df204dc3cb08861594293852107ce026c42d81a709fd01ce03980288137142c284887d01fa032c3a6809b115903f628585091076084c1d18173071a253409b4025805215942218273006a112435c40218052110c2b28021004a015c189824700e602441d1827d094e17f40c4819304e21482048c3ff0b360e22012c0290042009403980910b4e03f41cf820104f903f62b28737012607f4096813501f9047e39b817302d203f61c0804e8127222410f831710d50246221887d0aca246c29385210a12142c16f80cb094e1d34218809b0c122534105838707da1d6a039c44305c90096221856504e600d448d81c30efa00941d184a0804b070c22184a7008a0fcc09883bb02ad0086221856500aa014c06882df0a3e009401084df07460fb425384f8804b0e5c03982eb129a0094492402980da00a41df8091074203f4048827d00520e8c1bf83bf0bce10440b8884d08f1024601483bf0bce024401483bf012603f637287170de20a9c36b87110e061c8444c8568812715841d6409180520efc2f380910a1600a41e58241084a25341c282e7048e2074106409180520efc2f3877f08b210940ee82cd0ba9012648e8462805306c4014809101260674285850900920e7c13e817101fa216c123890d02de0e9430f40fd8a1614242ee888102820e0c23c40498e6e0e1c11688ff04b200340248883032e047a049c0910a16142401481b101fa024c00980d30c561cdc1c78247073e)) (q (ReplayFast.packedGroup 6 0x11540c64015806611340a4400d8b2a006a005c6e503d21c0a004c03f002e0f24004800b00aa015c26980150039002e1e4800d001600fc01687ff00421adc36281cd0e26017428585090dc21bb418e82370d4623b437f84070a0e15cc2c68619013500b600683c90012002c376803f0dc215242a684d509920a8c11e82d30d8a017438986b700621a8a006c03f0dc20f242ae85570e1a1c4c01086c5042e0034284850b0f920174351831d0d6e073447686ff080e121c421400d801200b41518053001a027434640538aba155c01087130d460f2402e802d05461b1401f86e100121bb435b80310aa2214445e80fb0d1a0e2437685570e260e441f787650162186403b85bd0f4900c607982170e1a12fc02986ff0aaa00c2029c35d08220b62018c70d0cde196431b86ff090e01aa016c55700421b140e682370e2600fc00483c900a613542a880ab0eea069c2d686a300ba00b4006807f0d1a00cc05483d2805b1b8437686b70d1a055403f8133006200cc05a829b0da500860048147020d002e1e485150faa0314005810502021dcc3ae838f06ae203200ec0e3047e218200ac2cb09a60f243a4829d071e1944314400d8a2a0f243b9875d06ae0fbc45581c880130f240048021001a1c34267854f108e1a8c010800d0e1a002422284cf0626016428581c509fa06640cd8610801b00240108055079200343ea80c90f69003601f86e10dda0c7438382d30e261204260840b002a1b140e6800c802b18dc01f86e10e0e0b4c38986ed002a073c0e881f10cb2032c01f82d30e0e1b8438981f10dda19bc32c863700390086010805b0e0e155c389855d0e1a002402a83c901ee034c04f82810126178c3d540218d4618dc01f86e10e0e00242ae870d0aae1c4c37680150d6e073436281cf03a2072c260848105e619641ba80210c32186c2ed85e50be20f8401686ff0266078c10e805881971204260861b0be2229c2fd86190bca0eac06d8263027500b631283ab0caa092a010c6370cde00fc37087070aba1c342ab87130dda00540e681cf03a2196400ec7fb0196086c10c857f0b32159c14284c109021eac2f185e50bda17e4453818108dd0056260840b063a1204006c5730bde18640814009803a0f241518009002a00343ea4015803a0a8c004802d0d8a07343ff803f0dc21bb418e8707081615cc30c85a30e260f2411b809a8013007415183c90aba002428a80cf00b5002638385570e2615743868481007e1b84376831d002a1b140ba8008802b0074151823d01a20f24010801481570f24055405987920162081c3c90461032e24682f881931d0418189210eba0e3c1ad883280b309f41c380cb071100b61e4823d01a20cdc199401d87920074062803f00b200b437087070dda1b1418e840b039a15f42b986130b4624a438684d10a9e08d404d40c58faa06d43da409389020f243b085ed0e860cac1f0402d80b20f2400e823b0a9a153c28584d1035e082c10a87070e1a12043fd861b0be200b41f0405985a61c4a00ec55d0aae016438387130e1a120402d80b9003a024a02dc51507920e2402d83ef0691027e28a83c9013e1d7202cc03f0aae157437087070dda1c4c386831d0816120400e853f0d890076383855d0e1a13042ab87130902102c1e4801d0a7a008406288e50c3617c4231802d8d6e0ac424d88888043075435b401d84761c1c2ae870d0982155c3898481081619bc1e483750042154437f850b003a03142f185f70c3605342f8813d00b1008611d83c90aa2142c2ab862b0aba00840d5820b005a010c0a0819b0cc612e2021c50907bd00b61e4802d01920f72010c23b0792154428585570c56015c01080c907ba09f4027811f025a010a064c197019103161e487430ff60e4410a80c4804308ec1e485510a16142402980570696013c1ee80c902d2062a00ac015004103de27782a0801b0414080805b0eb9002e005800c802b005421e40e3859614241d4847b01c600440bd40dd898a1d9a065c0cb03f50246048834681ab06f424184e2816b1b4c12f86fe81571d842d0809b842e1e4a048c1ef087d0166271846503720162024c539016a14d201fc049007e0f242ae857480b703741c7403f879201242e08361007e01bc411403f81560f241ce8387058a016c02488070122170405c88ab0e520d8406a803f02b2013407b863507fa14f4101847d013500fe01f82a281ab016c35b403f80a6135406a804f083200fa07ec14111dd038e02a82cb0d850356029814701a900fe020803f0c3e12f4166871e815701241ce83c906c217044038091070e12cc07187c5006e015418882ff07f60ab406f81110156208a071c1ff0091037617f82550879033e26d81010aa1032611d879c818b047c42e408d8a121532024c049018a132404683c900b60e742e084af0aba1ca445581030a9203741518509033e124c06440c5873a0f24046805d0092016c07180c5019d038e02483c9011a12bc1ce872900b6024438985c1017222ac36282a309aa033c20880e30191033e02d83c901221c4c2e080b90e1a023436286ff090e059a062c8ab070e0e2416280c5019e011442680fd0be90236024805b028e0234083c1590545040e455838707120b1406284970405023626982cb0e920232024c3c9073a0e1c40680490a2a040a024c3c9073a0e1c15885c10122) (ReplayFast.packedGroup 6 0xd641b1805306d60dbc004804b019a178c3b0868b0bda1a2424083e10d161a141bb8742819b01c411e823b0162156c288810d0a92133c1b7868b06b20dbc341808706de03341498688819b0dac1b7867e80971a0406686cf0d961b44366848100620e4c02540cd81c21a2c34080cd0f7e1a1c071c7e50cf1038634085e30bd21d842c280310dce1ba445086ea819b0e4c37387830de501c61ac836300a60dac1b7855b0a2201c407080e30a96033432b84bf077e04340d780310d0217143b080e9016a0754347820b042a143c20287b10d9e1fec36840e980a6195c1df80310b8e1ce442b40e381c602cc070807106b20d8c029836b06de1a2430085e3052619fa071c0e306de1a2a071c07106de1a24070835906c60dac1b7855b0816014c07181cd0165038e28885830b0a00c41df854f097e1484228834c81c30d641b78682819b156c180810d0cad008e294808f0252008c01780cc81bf238421340d98aba1f3c086854881af0a441fc40cd8d12121434340c7821a153a062c4430ead02ce36387530cf902be18c80a588a61f3204dc297065d020e2038108800f0024003404d81060132048c0c7009901f6066804c80df01f4026406580de0132009c01301ad004600880d6803f019435c8065003e112c147836f0cf501a607480df020100fe000868a803f007c01cc0650d7100c6390867e803f021c038855b0a2200c4426849d092610440648679021e0dbc3c4801f025600e41e6810d07a2151c07781ad08f602bc01f82ce80cb1044034851100ca1d4c33c408b87660142043c5110ab601c411e823b01b101c62ad85110cae152c26a810c80d300f420886a700cb04cc08b836f100900f608d86a6806300c401dc84d0076005c045809a8063002438a400186de1c4400085110aa6148a000c001051e1c42000c031002e1bd436f870f07260c7c06286d10cda18cc01e86eb00ca00042828283063e17142f1809080cb00c436f80c50da2005c37a870f07260c7c0f986fd08961a8201ec7110a22156c1e687b9111e1d7a000c5bb00020cc2018c0310d6900e61fe8403079e071a018c36901120cfc062803d00ca02241b4825b00d2142c0eb80e31126149402682ed006207ac10a853300721c3c382879b100a1bf2018c12f02a200c4022406981120da433b884b0e3604bc0268269010e0112032c3690022004c0ec80690c86224c09982ed01f500f60448369003e00c43d680b301f204d403280a5007a076413a884b01c2079a032c07100c904d605983690f5a03e403483550149034640f839910f211ca062c6a10fea156c388407186be224c1fa87ac806f00942288017006b0d8c2b28526804b005c00284b305ae00d400b8363013609dc1ce85270a4a142c19c891900de00943248321028a09a40264025802e009413b839d123201c400280090de2096c04d83630e12204401b838707d61fc438587110e061b5c26088c2806f207c3e282fb0066077a01ac0050966005c13b803701360e7419c891901a201bc01d846d03c21c9c444815304de09a41e38035009a1e3c058403b80121ae2012c3630fd5001600b80050ac20c8a002c561018a005c002853906d223dc012803a81a71584069412d87b2133c3da402b8a2600aa039c07b00e5033e37883250df101ce03984510d2501ce08e855f00e612ac33d407580ea0132039c073095a12540678796805b00b437240738abe14d41da855f0a6a14dc0788045032601cc28040cf8abe110c06785090a41033e25284430abe033a095c2e9008203ac46741298d3e121434e41038452040a065c56b01960504010411d8ac209ca031c561004204741148062824b075c0ec804c823f0494113822900c6047a092c5570239047e3ed886c823b14dc29c84b10fb504361e7810c82371424285840e822f112c0a48805086a0a9401a410d87a202c2085c82f0a55042626182f709c1041e0ea8210810f021c078833c81670da404480b2820b11542b082a8803b15ac00e80ca82071f7429b4081847a08ec058405186c6014419e87d301020132080c1790c8103ee13c871d009901464708904809f022c1d9833c809b0134028804f016102a61b68033015103de0448365104903ce18f88be81db0f6c1ec80b081c7142c29140d981620f3c45940d380b2018c1db82250a71033e29a843105da1e32015c3590055032e29c83b70b0d0326423854b060e153205bc2ef067502d62b082210a7202d405b80c5874e005a05ac2210a6e14e417881d5002202d42c3804506ce01bc1c540b7844214dc29c82f103aa21bc0c78045016b03bc0f240b1813e0a8a055c55710da007429b405d80ba0162054c31908a60ab202ec72f00b9027e48d806706de169a033c55b0a22148a032c5130cd500e60a080f1082e0bb4128811b008900661368341028210da003c0ed08ad00063b085bb063e217c295832f030e036416e856f0072163c2d585f300ca00640008067000d01962dd831f065e0b742d4825f0922006403380650b9211841be409b86c6208a029c2a70012026c02986d8813b1b5412f87008137014c36d406986d201a2049c83d0df101fe372831f00d7005c37c405d8a72128c3ed405b8ac2016629b853504461f6a029c31f063a1b9a01fc013014900c6045836911e602da016c31f0df100862b085370a6a00761da88488037))) (q (q (ReplayFast.packedGroup 6 0x142c00783f907fe0134005811106e6039c020834111c6207c01f400b899215741e785490a1614243b8810f014e02b418284970c9a002c1648074809b01541b680a30222166c073806900ea0b241448308801f13242ae83cf0ee21524284800f0a1621f418980550f9600ac470806101de03ac07280f102020134239830908fa015c3c8828900b5015e1c88048809b006c18983cf0aba1dc443e84c90a92142400788e100c2039428580f1042203bc02b846b09fa13e4026814f03ce1ada030c4c900120ef4171864c8093006c37686d30dc20acc37f402b8aba1044264849308e6012400480610626099c0158401016208f40e0402b803613242498049082211cc0048029056e124c2088433005610b2024c4930091002e23a800b08e500a62ae80290019017e004805280bb101c42a82da80b7028c03a405981661b12000c0010e29014e00d86f6802f0c3426184e0801705dc0b8801701620afc05d800a807315cc01c40518a2a04b43e780b101da0af2021c0431229013e04280430e99013623a88cd09f9011e03b848e808b21142f181ed0eed00a601480c68033022409980188063025c018404388261054037403d898a06ea01ac0210af900be01a802e805b00b402d401f803e00b4033403b803e0c6a001c01f000500e6016801f017900de00f802d065100d600f830e8063007c2b3402f803e00b42c54027805a007c0234025805a009a010c1cd0d89007e32c80310cbd006e0188000802f05e40b8807d01860b0c022400d8aba03643e784cf00a5002e0488044800f155c02c4005811219dc097890280031a9c000836b0d721dbc2858005009e001c09786770d21001e470804504de07e2002c6a7000211541b586b90a4e1594002845f0ede046c3818711020a1c5c24384070bfe1bc4285863f0cbe19d4372801700fe1be400d83930bc215f41bd852b01ba07440e7826104ba186c18785fb0b66019c04182b90215000600080070aca00e4002400780021a9c22581a48003002c00086f106b200d438880070a4500063538001005e1a42000c6d700021b9400b86f90e061c4400280070019002e00087030dca1b5c35385130de2005c37c800b08a214643888005001b003438b80cb0d7100361c986708017000400b86e50d4e1a44017811d00161c42003c001002e1b942b0800a80031a9c01b800d004200042848519003e10c42198275024e04c4045804480030d8c29280210ac21c5c00380370e221a9c22587030002101c37886b9004a18642ed80930d221dac0e580890242079a012c0370e22121c00286a70a5a0b6c10a86c706420754317804d03c900861b1852306c61a9c293844b003f1ae43818407006e1c4428986f1000e033c00683630d4e008438b8487003e00940e6833b0d8e1c9c470403786c600d63538565007900360038001019e003435c401b8bae184c21186150a59003600d8407083a11f41b186a7003e0734363800d0e4e05ac05b84bc803f15e412d87190d21006e381801b003e001200dc6a7089600d2003c6a7000e1c0c225801b007600d4002401b8d4e0e7400d836300ba010c06280048037049c0988050800f09dc1ce83630d4e107401b881f045a1ef4409863d013e1bc400d847d10e6001a02ec41107bd016e32c86370b1101262088912807f093c184403d88a2149a016c66f006219d2015c11900ae099a012c25b083a001436b85090132034200dc25b083a1b5c0bb809900d90036039805d000b1ae435380050fc20002002c70b000a1c4400686190bca1bc414986d706d61dba006c0050c3617c430c85e50bb618fc32f870b0e2200fc28485130de2102c14986d70d4e041400d87170e121c0c0128745114e1dac37c8093056a060c08981d10019001635380050dca0d8c35c804f005600b438b870b0e221c0c23f841f0a561fec3938391042a01140fc833d064209a4026402d80560014372802d076215840fc80a1009100b600286e5076215840fc85b700420bbc424402b8d7200143728363007a016a002c32d00d6001438b86f9005a00ac37d8711007e1c0c35c870b00be24ac36b405f816a02cc20486750c7e197c02f825f0bae177c2f5857b0e8e2234197816102c60b5415a839503a500ae04e802b010e018c35c409d820a1a9a043c6f10e161c0c388847f007e231436b406b8e161c44240832d0a560e4c03540058012001438b4079903222bc2e24071817201d201fc03f098200c4385405d8ac2017200cc1e7003207aa033c3c10786162a00cc50d00320492029c10d057a02c2000c00100621a42000c3590a26014c291881b0002224c1aa808907ea0f8c1d78371104e0d4a000c3590a2600c4000805b900a1a9a000c01706b2144c2918561000200c4372800b8e2e1c0c00586f9080e0e4c1bd405380621ae2025c1b5064d00c6033835906de1a0c018836f0ab61444071403186de1a1c1ac836300a6012c0598407039a17242ad835906c60dbc1b5805300b600c41df85110bc61ecc33f405b880e171402580b306b20d8c02988f88097021c069804b00e208f411d80b10ab614440868549099e12fc17e835906c60dac1b780cd0d0e027405a805b08fa1f741f4807907fd027637186d50e12027446140d380960dbc069868e819b0d6437780b50d5d012e038823d047602c42ad8511021a152426784bf010e) (ReplayFast.packedGroup 5 0x154000805f0016121c02c802105b6085c11b816700ba186430d86130c3a176c2f285fb0b3e1d5404181f5022600da004c04d000f003c02b8011001a00ac019801d00020024029840b000e00c422380390396013c022805b042a210201ac011042e08e405f81f680670044000805f003a0024003800d00560e4c02480570066003a006c00f0022000402f801d007e0c9400480530816001c006801b00b2184c10b8531072200d200ec0110002157400480530816001c02f805100b2085c00e802b0a5a0c7c00d8612803b007400040298a2a018a00ac0150051013e0278028803300640144005800a00a2031c7a10051018626b80288097079c014404583d600a2021c1d5005100e60998028801b00a4006855d03aa0224329890301fa05fc0c880810a861da2018c0290266010c01840358ca600a2019c0290aba0c64229836d015200cc05282af049e03fc08680df01ad00c648b8028805f130424088a701b604fc0b2401f818200ba00ec55d0069004e07a8378802301140148001023e000400e8013007e00c40158001003a014c03d804d023e002c22e805f063e155c0818011004215f42eb80590b9215cc2f785e30b8a02ac23e80550eb2036c260813f0c4a229c211801f02c2048a00ec5570039004e00085150aae01ec47e87cb020600440648896802302ac2ab805f0442075429c87db031e03f43f68107047a00440094025804a110201ac51506a20f3401a4031806200a201ac095111e1ee2018c0f7001d008e1c980f28027004c0324007806211f40118045000e0002011c0010062009c011847d001a00a43c38056806300a401a806100f600c201ac059046e0084033802b00a6015423e806900d6102c02b84470f0a01ec3c3806308721434209804504b6085c000805f0aba03241c9831f0072006c2b983bf0b72168c0468549066a07dc025803480d7009c022811f000101a6099805680cf00a403380570032003a033c47d00c21e640184063882a1f4201ac07700e100c6029804d08fe002a013c0530902013200fc3250b22164c013801f068a0924018401186ea0042009c3750025006e00d80348043006c010402d803600b2030c01b011d016e00d85ce80af006c3514055803618da029c01b0e0d013600d870c808b006c389404180361b4a01fc01b0dd900ae00d86e08053006c35b400b80361bfa004c01b099200ac2ae800b0052031c00480af0d45002e00d84c90aba1f2c015800b0102002418c86a30d1a114c019836d107d00263e5801b0012014c01086ed0da61bfc1928283080e1724022400f80361a32005c01b099215743e5802b00aa0f3c18987710a92)) (q (ReplayFast.packedGroup 3 0xe4c295861b0bf600f400b86130b3e0c7c02c8021001a006c0b38035022a103400f400780ae001c00880550006009c208847d00160104002802b007210dc12d894d0002017c1c9847908e6057c25f800d005200fc141860d00f216e41e085e10b86140c1d58024801b004402c8021042e08dc41687648017000c02b8015001d001602b80030032003a001c055002200240058001090e101c02f800d03e20014015839300460dec29581d1039e097413086190c36184c01d80030bca17ec2f881a10b4a16742da8083005a004c15c84c101aa00ba009c01107260c7c009837c800b00340218057000a003a006c0110012) (ReplayFast.packedGroup 2 0x4001805680030044004800700160104002802b00a60004260805f063e0e4c29584670c3216f42f2809b0f55000e00880030072001c002802b0002017c18f83930a5618642de800d0086012c0238060801b002400880550016010400380050056)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466228 : (runProg 6 (evenMask 217) (s2466228,get4 s2466228 0) p2466228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h51 h52 h58 h59 h61 h63 h64 h91 h105 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1462,(R u112 Z2486 112),Z3835⟩,⟨Z454,Z1746,Z2755,(R Z4021 u12 12)⟩,⟨(R u71 Z726 71),(R u71 Z1999 71),Z2911,Z4151⟩,⟨(R u6 Z1060 6),Z2306,Z3373,(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1514,(R (R Z2562 u52 52) u58 58),(R Z3904 u12 12)⟩,⟨(R Z524 u91 91),Z1837,Z2787,(R Z4044 u20 20)⟩,⟨Z845,(R u57 Z2072 57),(R (R Z3100 u92 92) u122 122),Z845⟩,⟨(R u7 Z1116 7),(R u112 Z2358 112),Z3591,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1582 u91 91) u96 96),(R (R (R u51 Z2619 51) u52 52) u59 59),(R Z3938 u63 63)⟩,⟨Z599,Z1883,(R u51 Z2807 51),Z4083⟩,⟨(R u51 (R u27 Z916 27) 51),(R (R Z2168 u105 105) u122 122),Z3247,(R u51 (R u27 Z916 27) 51)⟩,⟨Z1193,Z2393,Z3713,Z1193⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1710,Z2706,(R Z3978 u63 63)⟩,⟨(R u70 Z664 70),(R u70 Z1938 70),(R (R Z2880 u52 52) u64 64),(R Z4120 u60 60)⟩,⟨Z1013,(R u112 Z2260 112),(R u112 Z3302 112),Z1013⟩,⟨Z1312,(R u112 Z2463 112),Z3784,Z1312⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1471,(R u57 Z2493 57),Z3841⟩,⟨Z463,Z1773,Z2765,(R Z4027 u12 12)⟩,⟨Z735,Z2005,(R u121 Z2936 121),Z4160⟩,⟨(R u70 Z1086 70),(R (R Z2325 u105 105) u125 125),Z3384,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1526,Z2570,Z3916⟩,⟨Z562,Z1842,Z2792,(R Z4049 u26 26)⟩,⟨Z876,(R u57 Z2081 57),Z3158,Z876⟩,⟨(R u71 Z1146 71),Z2362,Z3620,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z301 71),(R u1 Z1644 1),Z2687,(R Z3948 u26 26)⟩,⟨Z613,Z1890,Z2834,Z4102⟩,⟨(R (R Z950 u91 91) u115 115),(R Z2217 u105 105),(R Z3258 u125 125),(R (R Z950 u91 91) u115 115)⟩,⟨(R Z1214 u96 96),(R u112 Z2411 112),Z3722,(R Z1214 u96 96)⟩⟩,⟨⟨(R u1 Z386 1),Z1724,Z2729,Z3994⟩,⟨(R u70 Z673 70),(R u70 Z1946 70),Z2888,Z4127⟩,⟨Z1032,Z2265,Z3318,Z1032⟩,⟨(R Z1320 u122 122),(R u112 Z2468 112),Z3791,(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1479 u125 125),(R u121 Z2519 121),Z3868⟩,⟨Z472,(R Z1797 u115 115),Z2776,(R (R Z4031 u12 12) u63 63)⟩,⟨(R Z786 u96 96),(R u112 Z2042 112),(R u121 Z3026 121),(R Z4164 u63 63)⟩,⟨(R u70 Z1095 70),Z2329,Z3488,(R u70 Z1095 70)⟩⟩,⟨⟨Z141,(R Z1531 u96 96),(R Z2588 u122 122),Z3930⟩,⟨(R Z576 u92 92),Z1852,Z2797,(R Z4056 u26 26)⟩,⟨Z884,(R (R Z2140 u44 44) u58 58),(R (R Z3183 u58 58) u61 61),Z884⟩,⟨(R u71 Z1153 71),(R u112 Z2367 112),Z3661,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z310 71),(R u65 Z1673 65),Z2691,Z3960⟩,⟨Z622,(R Z1901 u69 69),Z2841,Z4109⟩,⟨Z993,(R u112 Z2250 112),(R Z3263 u125 125),Z993⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u112 Z2418 112),Z3749,(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨(R u65 Z405 65),Z1731,Z2745,(R Z4010 u60 60)⟩,⟨(R u70 Z679 70),(R u70 Z1951 70),Z2896,(R Z4131 u63 63)⟩,⟨Z1039,Z2269,Z3325,Z1039⟩,⟨Z1428,(R u112 Z2474 112),Z3806,Z1428⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u32 Z1496 32),(R u121 Z2532 121),Z3876⟩,⟨(R u27 Z490 27),(R (R Z1820 u44 44) u52 52),Z2783,(R Z4037 u20 20)⟩,⟨(R u65 Z824 65),(R u112 Z2054 112),Z3083,(R u65 Z824 65)⟩,⟨(R u70 Z1102 70),Z2348,Z3517,(R u70 Z1102 70)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 Z1537 32),(R Z2593 u122 122),(R Z3934 u60 60)⟩,⟨Z580,(R Z1875 u5 5),Z2803,(R (R Z4062 u26 26) u63 63)⟩,⟨Z894,Z2161,(R (R Z3207 u122 122) u125 125),Z894⟩,⟨Z1163,Z2372,Z3707,Z1163⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1687 u105 105),(R Z2696 u115 115),(R Z3973 u60 60)⟩,⟨(R u6 Z650 6),(R u6 Z1920 6),(R Z2854 u115 115),Z4113⟩,⟨(R Z1001 u92 92),(R u112 Z2255 112),Z3295,(R Z1001 u92 92)⟩,⟨(R u121 Z1252 121),Z2425,Z3776,(R u121 Z1252 121)⟩⟩,⟨⟨Z428,Z1742,(R Z2751 u125 125),(R (R Z4015 u12 12) u20 20)⟩,⟨(R u71 Z717 71),(R u7 Z1974 7),Z2906,(R Z4139 u63 63)⟩,⟨Z1048,(R Z2297 u61 61),Z3335,Z1048⟩,⟨Z1455,(R u112 Z2482 112),Z3828,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1465,(R u112 Z2487 112),Z3837⟩,⟨Z457,(R u51 Z1754 51),Z2757,(R Z4022 u12 12)⟩,⟨(R u71 Z727 71),(R u71 Z2000 71),(R u57 Z2926 57),(R Z4152 u63 63)⟩,⟨(R u6 Z1063 6),Z2311,Z3376,(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1516,(R (R Z2563 u52 52) u58 58),(R Z3906 u20 20)⟩,⟨(R Z525 u91 91),Z1839,Z2788,(R (R Z4045 u20 20) u60 60)⟩,⟨(R (R Z866 u20 20) u26 26),(R u57 Z2074 57),(R (R Z3101 u92 92) u122 122),(R (R Z866 u20 20) u26 26)⟩,⟨(R u71 Z1139 71),(R u112 Z2359 112),Z3593,(R u71 Z1139 71)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1583 u91 91) u96 96),Z2684,Z3942⟩,⟨Z609,Z1884,(R u51 Z2812 51),Z4086⟩,⟨Z925,(R (R Z2191 u44 44) u59 59),Z3255,Z925⟩,⟨Z1196,Z2395,Z3716,Z1196⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1716,(R Z2721 u61 61),(R Z3980 u12 12)⟩,⟨(R u70 Z667 70),(R u70 Z1940 70),(R (R Z2881 u52 52) u64 64),Z4121⟩,⟨Z1022,(R u112 Z2261 112),(R u112 Z3304 112),Z1022⟩,⟨(R (R Z1317 u92 92) u122 122),(R u112 Z2464 112),Z3786,(R (R Z1317 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1476 u125 125),(R u57 (R u51 Z2499 51) 57),Z3854⟩,⟨Z466,Z1774,Z2766,(R Z4028 u12 12)⟩,⟨(R u112 Z769 112),Z2011,(R u121 Z2938 121),(R Z4161 u63 63)⟩,⟨(R u70 Z1089 70),(R Z2326 u125 125),Z3385,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1528 u96 96),Z2573,Z3918⟩,⟨Z564,Z1846,Z2793,(R Z4051 u26 26)⟩,⟨Z878,(R u57 Z2083 57),(R (R (R Z3179 u58 58) u61 61) u64 64),Z878⟩,⟨(R u71 Z1148 71),Z2363,Z3641,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z303 71),(R u1 Z1647 1),Z2688,Z3955⟩,⟨Z616,Z1892,Z2835,Z4103⟩,⟨Z981,(R Z2219 u105 105),(R Z3259 u125 125),Z981⟩,⟨Z1216,(R u112 Z2412 112),Z3733,Z1216⟩⟩,⟨⟨Z391,Z1725,Z2736,Z3996⟩,⟨(R u70 Z674 70),(R u70 Z1947 70),Z2890,Z4128⟩,⟨Z1034,(R u112 Z2266 112),Z3319,Z1034⟩,⟨(R (R Z1321 u92 92) u122 122),(R u112 Z2471 112),Z3801,(R (R Z1321 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1480 u125 125),(R u121 Z2522 121),Z3873⟩,⟨Z473,(R Z1798 u115 115),Z2780,(R (R Z4032 u20 20) u26 26)⟩,⟨(R u1 Z798 1),(R u112 Z2045 112),(R u121 Z3028 121),(R Z4165 u60 60)⟩,⟨(R u70 Z1097 70),Z2335,Z3491,(R u70 Z1097 70)⟩⟩,⟨⟨Z187,(R Z1533 u96 96),(R Z2589 u122 122),Z3931⟩,⟨(R Z577 u92 92),Z1860,Z2800,(R Z4058 u26 26)⟩,⟨Z886,(R (R Z2141 u44 44) u58 58),Z3200,Z886⟩,⟨(R u71 Z1155 71),(R u112 Z2368 112),Z3665,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z311 71),(R u65 Z1676 65),Z2692,Z3966⟩,⟨Z625,(R u6 Z1912 6),Z2846,(R Z4110 u60 60)⟩,⟨(R Z998 u92 92),Z2252,Z3291,(R Z998 u92 92)⟩,⟨(R u57 Z1235 57),Z2420,Z3756,(R u57 Z1235 57)⟩⟩,⟨⟨(R u65 Z411 65),Z1733,(R Z2747 u125 125),Z4011⟩,⟨Z686,Z1958,Z2897,Z4135⟩,⟨Z1041,Z2273,Z3327,Z1041⟩,⟨Z1433,(R u112 Z2475 112),Z3817,Z1433⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u32 Z1497 32),(R Z2537 u115 115),Z3877⟩,⟨(R u27 Z493 27),(R (R Z1823 u44 44) u52 52),Z2784,(R Z4038 u20 20)⟩,⟨(R u65 Z828 65),Z2060,Z3086,(R u65 Z828 65)⟩,⟨(R u70 Z1103 70),(R Z2353 u48 48),Z3521,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 Z274 70),Z1575,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3935⟩,⟨Z586,Z1879,Z2804,Z4078⟩,⟨Z895,(R (R Z2164 u105 105) u122 122),(R (R Z3209 u122 122) u125 125),Z895⟩,⟨(R u32 Z1172 32),Z2374,Z3708,(R u32 Z1172 32)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1693,(R Z2697 u115 115),(R Z3974 u60 60)⟩,⟨(R u6 Z651 6),(R u6 Z1923 6),(R Z2855 u115 115),Z4114⟩,⟨(R Z1002 u92 92),(R u112 Z2256 112),(R u112 Z3296 112),(R Z1002 u92 92)⟩,⟨(R u121 Z1260 121),Z2427,Z3778,(R u121 Z1260 121)⟩⟩,⟨⟨(R (R Z442 u12 12) u26 26),Z1743,(R Z2752 u125 125),(R (R Z4016 u12 12) u26 26)⟩,⟨(R u71 Z720 71),(R u71 Z1988 71),Z2907,Z4148⟩,⟨(R Z1051 u69 69),(R Z2299 u61 61),Z3337,(R Z1051 u69 69)⟩,⟨Z1457,(R u112 Z2483 112),Z3829,Z1457⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1466,Z2488,Z3839⟩,⟨Z459,(R u51 Z1760 51),Z2758,(R Z4023 u12 12)⟩,⟨(R u71 Z729 71),(R u71 Z2003 71),(R u57 Z2927 57),Z4158⟩,⟨(R u6 Z1074 6),Z2317,Z3380,(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1517,(R (R Z2565 u52 52) u58 58),(R Z3908 u26 26)⟩,⟨(R Z526 u91 91),Z1840,Z2790,(R Z4046 u20 20)⟩,⟨Z873,(R u57 Z2076 57),(R (R Z3102 u92 92) u122 122),Z873⟩,⟨(R u71 Z1142 71),Z2360,Z3596,(R u71 Z1142 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1584 u96 96),Z2685,(R Z3944 u12 12)⟩,⟨Z610,Z1886,(R u51 Z2813 51),(R Z4087 u60 60)⟩,⟨(R (R Z948 u91 91) u115 115),(R (R Z2193 u44 44) u59 59),Z3256,(R (R Z948 u91 91) u115 115)⟩,⟨Z1202,(R u112 Z2409 112),Z3718,Z1202⟩⟩,⟨⟨(R u1 Z373 1),Z1721,(R Z2722 u61 61),(R Z3984 u26 26)⟩,⟨(R u70 Z668 70),(R u70 Z1941 70),Z2886,(R Z4122 u63 63)⟩,⟨(R Z1025 u5 5),(R u112 Z2262 112),(R u112 Z3307 112),(R Z1025 u5 5)⟩,⟨(R (R Z1318 u92 92) u122 122),(R u112 Z2465 112),Z3787,(R (R Z1318 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1477 u125 125),(R u57 (R u51 Z2502 51) 57),Z3861⟩,⟨Z468,Z1777,Z2767,(R (R Z4029 u12 12) u60 60)⟩,⟨(R u112 Z772 112),Z2017,(R u121 Z2943 121),(R Z4162 u60 60)⟩,⟨(R u70 Z1091 70),(R (R Z2327 u105 105) u125 125),Z3410,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1529 u96 96),Z2579,Z3920⟩,⟨Z566,Z1850,Z2794,(R Z4052 u26 26)⟩,⟨Z880,Z2117,(R (R (R Z3180 u58 58) u61 61) u64 64),Z880⟩,⟨(R u71 Z1150 71),Z2365,Z3653,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z308 71),(R u1 Z1649 1),Z2689,Z3956⟩,⟨Z618,Z1895,Z2836,Z4104⟩,⟨Z984,(R Z2220 u105 105),(R Z3260 u125 125),Z984⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u112 Z2414 112),Z3735,(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨(R u65 Z396 65),Z1727,Z2738,Z4007⟩,⟨(R u70 Z676 70),(R u70 Z1949 70),Z2891,(R Z4129 u60 60)⟩,⟨Z1035,(R u112 Z2267 112),Z3320,Z1035⟩,⟨(R u28 (R u27 Z1330 27) 28),(R u112 Z2472 112),Z3803,(R u28 (R u27 Z1330 27) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1481,(R u121 Z2523 121),Z3874⟩,⟨Z474,Z1799,Z2781,(R Z4034 u20 20)⟩,⟨(R u1 Z811 1),(R u112 Z2048 112),(R u121 Z3037 121),(R (R Z4166 u60 60) u63 63)⟩,⟨(R u70 Z1099 70),Z2336,Z3495,(R u70 Z1099 70)⟩⟩,⟨⟨Z189,Z1534,(R Z2591 u122 122),Z3932⟩,⟨(R Z578 u92 92),Z1869,Z2801,(R Z4059 u26 26)⟩,⟨Z889,(R Z2142 u58 58),(R (R Z3205 u122 122) u125 125),Z889⟩,⟨(R u71 Z1156 71),(R u112 Z2369 112),Z3670,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z312 71),(R u65 Z1679 65),Z2693,Z3970⟩,⟨(R Z627 u69 69),(R u6 Z1914 6),Z2847,Z4111⟩,⟨(R Z999 u92 92),Z2253,Z3292,(R Z999 u92 92)⟩,⟨(R u121 Z1249 121),Z2422,Z3763,(R u121 Z1249 121)⟩⟩,⟨⟨(R Z417 u105 105),Z1736,(R Z2748 u125 125),(R Z4013 u63 63)⟩,⟨(R u7 Z701 7),(R u7 Z1962 7),Z2902,Z4136⟩,⟨Z1043,Z2276,Z3331,Z1043⟩,⟨(R Z1450 u61 61),(R u112 Z2477 112),Z3823,(R Z1450 u61 61)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1512,Z2541,Z3879⟩,⟨Z507,Z1828,Z2785,(R Z4041 u20 20)⟩,⟨(R u65 Z832 65),(R u57 Z2067 57),Z3095,(R u65 Z832 65)⟩,⟨Z1105,(R u112 Z2356 112),Z3524,Z1105⟩⟩,⟨⟨(R u70 Z275 70),Z1576,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3936⟩,⟨Z590,Z1880,Z2805,Z4079⟩,⟨Z898,(R (R Z2166 u105 105) u122 122),Z3242,Z898⟩,⟨(R u32 Z1178 32),Z2380,Z3710,(R u32 Z1178 32)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1701,(R Z2698 u115 115),Z3976⟩,⟨(R u6 Z653 6),(R u6 Z1924 6),(R Z2857 u115 115),Z4116⟩,⟨(R Z1003 u92 92),Z2257,(R u112 Z3298 112),(R Z1003 u92 92)⟩,⟨(R u121 Z1261 121),Z2434,Z3780,(R u121 Z1261 121)⟩⟩,⟨⟨Z450,Z1744,Z2753,(R Z4018 u12 12)⟩,⟨(R u71 Z721 71),(R u71 Z1994 71),Z2909,Z4149⟩,⟨(R Z1053 u69 69),(R Z2301 u61 61),Z3341,(R Z1053 u69 69)⟩,⟨Z1459,(R u112 Z2484 112),Z3830,Z1459⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1468,(R u57 (R u51 Z2490 51) 57),Z3840⟩,⟨Z460,(R u51 Z1763 51),Z2764,(R Z4025 u12 12)⟩,⟨(R u71 Z732 71),(R u71 Z2004 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4159 u60 60)⟩,⟨(R u6 Z1077 6),(R (R Z2323 u105 105) u125 125),Z3382,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1525,(R (R Z2567 u52 52) u58 58),Z3915⟩,⟨Z560,Z1841,Z2791,(R (R Z4047 u20 20) u63 63)⟩,⟨Z875,(R u57 Z2078 57),(R (R Z3104 u92 92) u122 122),Z875⟩,⟨(R u71 Z1144 71),Z2361,Z3613,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1585 u91 91) u96 96),Z2686,(R Z3946 u20 20)⟩,⟨Z612,Z1889,(R u51 Z2819 51),(R Z4089 u63 63)⟩,⟨(R (R Z949 u91 91) u115 115),(R (R Z2194 u44 44) u59 59),Z3257,(R (R Z949 u91 91) u115 115)⟩,⟨(R Z1210 u96 96),(R u112 Z2410 112),Z3721,(R Z1210 u96 96)⟩⟩,⟨⟨(R u1 Z376 1),Z1722,(R Z2725 u61 61),Z3991⟩,⟨(R u70 Z670 70),(R u70 Z1944 70),Z2887,Z4123⟩,⟨(R Z1027 u5 5),Z2263,Z3317,(R Z1027 u5 5)⟩,⟨(R (R Z1319 u92 92) u122 122),(R u112 Z2466 112),Z3789,(R (R Z1319 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1478 u125 125),(R u57 (R u51 Z2503 51) 57),Z3866⟩,⟨Z469,(R Z1795 u115 115),Z2768,(R Z4030 u12 12)⟩,⟨(R u112 Z778 112),(R Z2033 u48 48),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z4163⟩,⟨(R u70 Z1093 70),(R (R Z2328 u105 105) u125 125),Z3417,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1530 u96 96),Z2583,Z3926⟩,⟨Z575,Z1851,Z2796,(R Z4053 u26 26)⟩,⟨Z882,(R (R Z2138 u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64),Z882⟩,⟨(R u71 Z1152 71),(R u112 Z2366 112),Z3658,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z309 71),(R u65 Z1670 65),Z2690,Z3958⟩,⟨Z619,(R Z1900 u69 69),Z2840,Z4108⟩,⟨Z990,(R Z2222 u105 105),(R Z3261 u125 125),Z990⟩,⟨(R u57 (R u27 Z1231 27) 57),(R u112 Z2416 112),Z3737,(R u57 (R u27 Z1231 27) 57)⟩⟩,⟨⟨(R u65 Z399 65),Z1730,Z2742,(R Z4009 u60 60)⟩,⟨(R u70 Z677 70),(R u70 Z1950 70),Z2892,Z4130⟩,⟨Z1037,(R u112 Z2268 112),Z3321,Z1037⟩,⟨(R u27 Z1336 27),(R u112 Z2473 112),Z3805,(R u27 Z1336 27)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1485 32),(R u121 Z2531 121),Z3875⟩,⟨Z487,Z1800,Z2782,(R Z4036 u20 20)⟩,⟨(R u65 Z821 65),(R u112 Z2051 112),(R (R Z3050 u91 91) u115 115),(R Z4167 u63 63)⟩,⟨(R u70 Z1100 70),Z2346,Z3496,(R u70 Z1100 70)⟩⟩,⟨⟨Z190,(R u32 (R u27 Z1535 27) 32),(R Z2592 u122 122),(R Z3933 u60 60)⟩,⟨(R Z579 u92 92),(R Z1874 u5 5),Z2802,(R (R Z4060 u26 26) u60 60)⟩,⟨Z892,Z2158,(R (R Z3206 u122 122) u125 125),Z892⟩,⟨Z1158,(R u112 Z2371 112),Z3696,Z1158⟩⟩,⟨⟨(R u71 Z313 71),(R u65 Z1682 65),(R Z2694 u115 115),Z3972⟩,⟨(R Z628 u69 69),(R u6 Z1918 6),(R Z2853 u115 115),(R Z4112 u63 63)⟩,⟨Z1000,(R u112 Z2254 112),(R u112 Z3293 112),Z1000⟩,⟨(R u121 Z1251 121),Z2424,Z3775,(R u121 Z1251 121)⟩⟩,⟨⟨Z421,Z1741,(R Z2750 u125 125),(R Z4014 u63 63)⟩,⟨(R u71 Z714 71),(R u7 Z1965 7),Z2903,(R Z4137 u60 60)⟩,⟨Z1045,Z2278,Z3333,Z1045⟩,⟨(R Z1451 u61 61),(R u112 Z2481 112),Z3827,(R Z1451 u61 61)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1513,Z2547,Z3881⟩,⟨(R Z521 u91 91),Z1833,Z2786,(R Z4043 u20 20)⟩,⟨Z840,(R u57 Z2070 57),(R Z3099 u122 122),Z840⟩,⟨(R u7 Z1113 7),(R u112 Z2357 112),Z3589,(R u7 Z1113 7)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1581 u91 91) u96 96),(R (R (R u51 Z2618 51) u52 52) u59 59),(R Z3937 u63 63)⟩,⟨Z596,Z1881,Z2806,Z4080⟩,⟨(R u51 (R u27 Z913 27) 51),(R (R Z2167 u105 105) u122 122),Z3246,(R u51 (R u27 Z913 27) 51)⟩,⟨Z1190,Z2382,Z3712,Z1190⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1707,Z2700,(R Z3977 u63 63)⟩,⟨(R u70 Z661 70),(R u70 Z1935 70),(R Z2858 u115 115),Z4119⟩,⟨Z1004,Z2259,Z3301,Z1004⟩,⟨(R Z1263 u91 91),(R u112 Z2462 112),Z3782,(R Z1263 u91 91)⟩⟩,⟨⟨Z451,Z1745,Z2754,(R Z4020 u12 12)⟩,⟨(R u71 Z723 71),(R u71 Z1997 71),Z2910,(R Z4150 u60 60)⟩,⟨(R Z1056 u69 69),Z2304,Z3372,(R Z1056 u69 69)⟩,⟨Z1460,(R u112 Z2485 112),Z3833,Z1460⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
