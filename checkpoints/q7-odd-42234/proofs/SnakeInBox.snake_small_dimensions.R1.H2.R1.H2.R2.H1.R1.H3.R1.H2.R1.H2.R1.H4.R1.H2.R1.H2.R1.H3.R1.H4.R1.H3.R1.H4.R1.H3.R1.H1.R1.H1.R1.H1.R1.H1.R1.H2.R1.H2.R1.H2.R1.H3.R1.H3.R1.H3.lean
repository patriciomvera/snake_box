import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2464787 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 117661971955796) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 1144036915261587614)) (node (node (lf 1695919) (lf 3473751) (lf 1695919) (lf 1695919)) (lf 3288703019) (lf 12175256455500821782594) (lf 132507057873101)) (node (node (lf 5838725143) (lf 3506557) (lf 5838725143) (lf 5838725143)) (lf 483379) (lf 1080978823360118928) (lf 1859795)) (node (node (lf 14832345237) (lf 17046683655) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 136903762043093) (lf 3227907))) (node (node (node (lf 172037) (lf 3473719) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 14630748250) (lf 96218610196643) (lf 96218610196643)) (lf 1613893) (lf 24025874502)) (node (node (lf 1812127763) (lf 3424613) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 5167996997) (lf 7449960495)) (node (node (lf 84122774184073) (lf 10201636888) (lf 84122774184073) (lf 84122774184073)) (lf 1387141674136125460) (lf 14698602707) (lf 136905775456441)) (node (node (lf 12819112095) (lf 15704342545) (lf 12819112095) (lf 12819112095)) (lf 68723570860061) (lf 1558295504352788506) (lf 3195149))) (node (node (node (lf 1122313) (lf 3457347) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 14430036163) (lf 1630362445917274154)) (node (node (lf 1220629) (lf 3162479) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 8707854109071898132676) (lf 1974385)) (node (node (lf 50029859659795) (lf 16107217008) (lf 50029859659795) (lf 50029859659795)) (lf 3422871575) (lf 121510599237781) (lf 208915598770236)) (node (node (lf 270361) (lf 128653061865496) (lf 270361) (lf 270361)) (lf 516155) (lf 121510666338460) (lf 3277077))) (node (node (node (lf 1679517) (lf 3490125) (lf 1679517) (lf 1679517)) (lf 10994736881380318609451) (lf 15638143173) (lf 7584194667)) (node (node (lf 117110136283283) (lf 3539315) (lf 117110136283283) (lf 117110136283283)) (lf 7583703085) (lf 13893198023) (lf 141303419347153)) (node (node (lf 1286173) (lf 12482723847) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 1540278906820018198) (lf 140204310388927)) (node (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (lf 140200551866527) (lf 69825364451407) (lf 3391779)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 136353669906516) (lf 774711505958748292) (lf 774711505958748292)) (lf 5570617411) (lf 193520355377184)) (node (node (lf 270353) (lf 3440987) (lf 270353) (lf 270353)) (lf 4094042157) (lf 129206509478091) (lf 130307833036972)) (node (node (lf 118208171548823) (lf 3408255) (lf 118208171548823) (lf 118208171548823)) (lf 3959840787) (lf 5704933443) (lf 17114800375)) (node (node (lf 2214846491) (lf 11274616849) (lf 2214846491) (lf 2214846491)) (lf 855787295844155546) (lf 136903762043033) (lf 3350935))) (node (node (node (lf 1220741) (lf 3391803) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 15704490090) (lf 1384489) (lf 1384489)) (lf 5704884293) (lf 196819963920422)) (node (node (lf 5570256915) (lf 3359079) (lf 5570256915) (lf 5570256915)) (lf 8707709976289488486564) (lf 7315497029) (lf 140203907735787)) (node (node (lf 119309428007063) (lf 12080685108) (lf 119309428007063) (lf 119309428007063)) (lf 101716973740181) (lf 14698569875) (lf 141303956054201)) (node (node (lf 14966579355) (lf 16643981329) (lf 14966579355) (lf 14966579355)) (lf 8389107757) (lf 121510733439131) (lf 3326221))) (node (node (node (lf 6198790635083801870468) (lf 3227973) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6789194545579406164104) (lf 14027382981) (lf 130307900334251)) (node (node (lf 46732801122323) (lf 3342703) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 6376005711) (lf 1657386792662171728)) (node (node (lf 10404368998033204142098) (lf 1089660) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 170427658059798) (lf 8117540287063797563540) (lf 210015244632158)) (node (node (lf 88521156264080) (lf 139648178307096) (lf 88521156264080) (lf 88521156264080)) (lf 516127) (lf 6376087639) (lf 3375385))) (node (node (node (lf 385041) (lf 3260753) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 15638077577) (lf 7315742797)) (node (node (lf 117110136348821) (lf 3424633) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849709) (lf 16040714439) (lf 141303419117745)) (node (node (lf 2214830101) (lf 14362001415) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051482) (lf 135804653084887) (lf 1153061708850118846)) (node (node (lf 15235113123) (lf 131953475846196) (lf 15235113123) (lf 15235113123)) (lf 1144019321196232862) (lf 105785658223678075989245982) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 128657222615126) (lf 1368103) (lf 1368103)) (lf 14161584323) (lf 15772442787)) (node (node (lf 1319057) (lf 3375457) (lf 1319057) (lf 1319057)) (lf 7315365933) (lf 120410416439491) (lf 69826572574827)) (node (node (lf 963857191877664902) (lf 3539327) (lf 963857191877664902) (lf 963857191877664902)) (lf 12550824099) (lf 5839151123) (lf 2039929)) (node (node (lf 2080595991) (lf 12482723857) (lf 2080595991) (lf 2080595991)) (lf 4094124085) (lf 16711884953) (lf 3514795))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 1333091880732508168) (lf 139654083887216) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 117111747289283) (lf 16712016041)) (node (node (lf 12013707411) (lf 3506535) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 14832738507) (lf 140203907735727)) (node (node (lf 7969822190145161576596) (lf 14228168788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996881045) (lf 186922681647172) (lf 1153058410315055288)) (node (node (lf 8191210140627843104918) (lf 17046683665) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 95509714816837451367415836) (lf 999920078253867210) (lf 3260687))) (node (node (node (lf 9887797121271134814212) (lf 3227975) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118009301034123400) (lf 14564335815) (lf 131407411765419)) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 7449731147) (lf 132507192107241)) (node (node (lf 120407060603027) (lf 1105937) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280873) (lf 990910679573102740) (lf 1720444884026638398)) (node (node (lf 3422855203) (lf 117659019165736) (lf 3422855203) (lf 3422855203)) (lf 4228341807) (lf 6376054863) (lf 3522841))) (node (node (node (lf 1302673) (lf 3391829) (lf 1302673) (lf 1302673)) (lf 129204361715875) (lf 1044953874094915720) (lf 8389533805)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 1080961229026328720) (lf 5436465229) (lf 9445818464107209818288)) (node (node (lf 10805813403) (lf 15704342535) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 135804653068439) (lf 141304358969585)) (node (node (lf 2751766563) (lf 116560715481146) (lf 2751766563) (lf 2751766563)) (lf 4228259873) (lf 140202699612367) (lf 3408169)))) (node (node (node (node (lf 1597603) (lf 3522869) (lf 1597603) (lf 1597603)) (node (lf 335911) (lf 139652339056726) (lf 335911) (lf 335911)) (lf 15235342531) (lf 23891640356)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 981897982156300482) (lf 7584210991)) (node (node (lf 1261025489527685140) (lf 1187845) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661834789) (lf 14430150867) (lf 3080313)) (node (node (lf 6375858207) (lf 14362001425) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 52232909905947) (lf 3211529))) (node (node (node (lf 1122439) (lf 3473729) (lf 1122439) (lf 1122439)) (lf 128104984289447) (lf 5839052867) (lf 1630363545496281162)) (node (node (lf 14161207443) (lf 3441003) (lf 14161207443) (lf 14161207443)) (lf 7449468971) (lf 15906513101) (lf 1144046262788374702)) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 1531270608053633044) (lf 25502392428)) (node (node (lf 270367) (lf 102264782405656) (lf 270367) (lf 270367)) (lf 103916332548252) (lf 999919527894007962) (lf 3522835))) (node (node (node (lf 1286277) (lf 3244363) (lf 1286277) (lf 1286277)) (lf 58827831894059) (lf 15637995657) (lf 1071986469458493610)) (node (node (lf 99516071190675) (lf 3391859) (lf 99516071190675) (lf 99516071190675)) (lf 3288719401) (lf 14027448523) (lf 132507192074417)) (node (node (lf 120409073901723) (lf 11274616839) (lf 120409073901723) (lf 120409073901723)) (lf 136351858458792) (lf 47834326425623) (lf 141304358887647)) (node (node (lf 10699336765825203077155) (lf 136350717116456) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 69823216705567) (lf 8523603999) (lf 3277083))) (node (node (node (lf 1433735) (lf 3539285) (lf 1433735) (lf 1433735)) (lf 1053937981860438178) (lf 50033081294923) (lf 68727060930605)) (node (node (lf 5838675991) (lf 3391869) (lf 5838675991) (lf 5838675991)) (lf 434227) (lf 12396716465226540220432) (lf 24830951474)) (node (node (lf 10805813397) (lf 16643981319) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 9076770979996205891734) (lf 3162371)) (node (node (lf 3020234789) (lf 131953878499386) (lf 3020234789) (lf 3020234789)) (lf 175926021685280) (lf 1144036915530088654) (lf 3162411))))) (node (node (node (node (node (lf 548883) (lf 3326251) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 119860995244116) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 6376005665)) (node (node (lf 927837191354318982) (lf 3490135) (lf 927837191354318982) (lf 927837191354318982)) (lf 3020251173) (lf 12175328513094859710530) (lf 132507057873069)) (node (node (lf 84023517438318590189256710) (lf 3539325) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 417827) (lf 1728595) (lf 1859763)) (node (node (lf 14832607389) (lf 17046757502) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 119311441764505) (lf 3260675))) (node (node (node (lf 303109) (lf 3506487) (lf 303109) (lf 303109)) (node (lf 92370185240710) (lf 139652607492186) (lf 92370185240710) (lf 92370185240710)) (lf 46734412128323) (lf 24025874470)) (node (node (lf 3422740499) (lf 3457381) (lf 3422740499) (lf 3422740499)) (lf 12684992677) (lf 7315497035) (lf 8523735119)) (node (node (lf 101715094462613) (lf 11274616837) (lf 101715094462613) (lf 101715094462613)) (lf 1387137825643986964) (lf 14430134467) (lf 136905775325369)) (node (node (lf 14966595743) (lf 15704662122) (lf 14966595743) (lf 14966595743)) (lf 4094074925) (lf 122610379350227) (lf 3244301))) (node (node (node (lf 9739988966106397196292) (lf 3490115) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 128105521160357) (lf 14430101703) (lf 131407546245347)) (node (node (lf 29138736029715) (lf 3244399) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 1695823) (lf 62129856946257)) (node (node (lf 50031738740763) (lf 16643981317) (lf 50031738740763) (lf 50031738740763)) (lf 1396149972701069334) (lf 119311307415701) (lf 208915598770236)) (node (node (lf 88521357631641) (lf 131951596797976) (lf 88521357631641) (lf 88521357631641)) (lf 4228341791) (lf 121510666272924) (lf 3162391))) (node (node (node (lf 1679533) (lf 3178833) (lf 1679533) (lf 1679533)) (lf 96218878664867) (lf 14564237449) (lf 68727060930667)) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (lf 7583703081) (lf 14966972619) (lf 141303419347121)) (node (node (lf 2214830107) (lf 12483354682) (lf 2214830107) (lf 2214830107)) (lf 32439015923739) (lf 1540282755446259734) (lf 140204310257855)) (node (node (lf 12013854883) (lf 117659824472116) (lf 12013854883) (lf 12013854883)) (lf 105015844126878) (lf 69825364451359) (lf 3522851)))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1335429) (lf 1335429)) (node (lf 810740302977712260) (lf 14228095060) (lf 810740302977712260) (lf 810740302977712260)) (lf 11880072519325024026691) (lf 193520355377184)) (node (node (lf 401425) (lf 3490139) (lf 401425) (lf 401425)) (lf 7315267629) (lf 120410282221763) (lf 131957301805228)) (node (node (lf 118208171532435) (lf 3441023) (lf 118208171532435) (lf 118208171532435)) (lf 12550840499) (lf 5704933395) (lf 16712130775)) (node (node (lf 2214846487) (lf 11275477032) (lf 2214846487) (lf 2214846487)) (lf 846779546229620890) (lf 16711885013) (lf 3416479))) (node (node (node (lf 1351813) (lf 3440955) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 139653681234026) (lf 26940786663461) (lf 26940786663461)) (lf 11953868503918561476612) (lf 16712081641)) (node (node (lf 82814444134824463330082835) (lf 3408231) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433647) (lf 12249124497688531386436) (lf 132507192090831)) (node (node (lf 101715094446217) (lf 12482723845) (lf 101715094446217) (lf 101715094446217)) (lf 99517816152213) (lf 8043744303020015894674) (lf 136904835801273)) (node (node (lf 12819095703) (lf 16644186232) (lf 12819095703) (lf 12819095703)) (lf 8389107741) (lf 121510733373595) (lf 3162383))) (node (node (node (lf 368669) (lf 3342661) (lf 368669) (lf 368669)) (lf 8560118009301034123428) (lf 14564253893) (lf 130307900137643)) (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 7449747535) (lf 1657386792662171696)) (node (node (lf 102815008792731) (lf 17046683653) (lf 102815008792731) (lf 102815008792731)) (lf 170428463366166) (lf 990910679573217428) (lf 210015244632126)) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (lf 1040447) (lf 6376087631) (lf 3408153))) (node (node (node (lf 647185) (lf 3342673) (lf 647185) (lf 647185)) (lf 129204227498147) (lf 1044953874766020804) (lf 7315742765)) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 16040845519) (lf 9445818464107210014928)) (node (node (lf 4093911069) (lf 14362402902) (lf 4093911069) (lf 4093911069)) (lf 11584834534455803985946) (lf 122609976631447) (lf 1153061708849987774)) (node (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139650795946142) (lf 122610245099727) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (node (lf 2751782947) (lf 131955757547606) (lf 2751782947) (lf 2751782947)) (lf 15235326147) (lf 128658095751330)) (node (node (lf 1450129) (lf 3408225) (lf 1450129) (lf 1450129)) (lf 90673421238059478307651620) (lf 129206509461699) (lf 62129856929871)) (node (node (lf 963857191810515078) (lf 1105925) (lf 963857191810515078) (lf 963857191810515078)) (lf 12550824083) (lf 6107586627) (lf 3080313)) (node (node (lf 6375596059) (lf 12483436602) (lf 6375596059) (lf 6375596059)) (lf 4094124077) (lf 1117012018962530456) (lf 3547567))) (node (node (node (lf 188423) (lf 3375425) (lf 188423) (lf 188423)) (node (lf 1333091880732491784) (lf 16644014200) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14295867589) (lf 136355549880488)) (node (node (lf 14161191059) (lf 3539303) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 15906480331) (lf 140203773485263)) (node (node (lf 7969822186296669536392) (lf 14362001413) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571364) (lf 1531270608053633044) (lf 1121531562716496056)) (node (node (lf 1318945) (lf 17046839422) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 999920078253867162) (lf 3293455))) (node (node (node (lf 1286289) (lf 3342663) (lf 1286289) (lf 1286289)) (lf 8560118009301034107016) (lf 14027382921) (lf 129207851638955)) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040583343) (lf 6375989319) (lf 141303419363565)) (node (node (lf 120409073885339) (lf 1187975) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280857) (lf 1761367) (lf 141304358953199)) (node (node (lf 2886000675) (lf 119858042454056) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 8523604055) (lf 3162395))) (node (node (node (lf 1433745) (lf 3424597) (lf 1433745) (lf 1433745)) (lf 129205167055019) (lf 1044953874766020744) (lf 7584194637)) (node (node (lf 1677910035) (lf 3187075) (lf 1677910035) (lf 1677910035)) (lf 1080961229026295952) (lf 62127843434573) (lf 9445818464106941382832)) (node (node (lf 10537361557) (lf 15704580202) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 9076798002144061571270) (lf 17249059064)) (node (node (lf 3020202019) (lf 117660227125306) (lf 3020202019) (lf 3020202019)) (lf 4094042145) (lf 140202699612319) (lf 3424553)))) (node (node (node (node (lf 873787397950718084) (lf 3359031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154436131) (lf 128657491050586) (lf 3154436131) (lf 3154436131)) (lf 14161633475) (lf 23891312676)) (node (node (lf 1812111379) (lf 3539297) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 1053955576194228418) (lf 69826572574799)) (node (node (lf 1261021641035644936) (lf 1089553) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 33538661834773) (lf 14698586323) (lf 3080313)) (node (node (lf 86441664369572614550798358) (lf 14362484822) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504349) (lf 1558297154224275530) (lf 3227913))) (node (node (node (lf 1237127) (lf 3522881) (lf 1237127) (lf 1237127)) (lf 101716168335497) (lf 5839118407) (lf 1630363545496281130)) (node (node (lf 12013756563) (lf 3457387) (lf 12013756563) (lf 12013756563)) (lf 4228243495) (lf 14832738501) (lf 1080995317913600174)) (node (node (lf 32437673631771) (lf 15704342533) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163456660) (lf 186922681532436) (lf 208915598770236)) (node (node (lf 2214830105) (lf 116558433779736) (lf 2214830105) (lf 2214830105)) (lf 103916332482716) (lf 121510733455565) (lf 3178773))) (node (node (node (lf 1417349) (lf 3260747) (lf 1417349) (lf 1417349)) (lf 58827831861283) (lf 14564335813) (lf 1062978719843958954)) (node (node (lf 117108257235091) (lf 3424627) (lf 117108257235091) (lf 117108257235091)) (lf 7583703087) (lf 14027448519) (lf 141303419363537)) (node (node (lf 120409073868947) (lf 11275395112) (lf 120409073868947) (lf 120409073868947)) (lf 136351858458776) (lf 52232641372183) (lf 141304358887615)) (node (node (lf 11208532131) (lf 11275305000) (lf 11208532131) (lf 11208532131)) (lf 8523341871) (lf 52232909938767) (lf 3490077))) (node (node (node (lf 1695879) (lf 3359063) (lf 1695879) (lf 1695879)) (lf 1053944579064430763) (lf 58829979623499) (lf 8389501005)) (node (node (lf 2080563219) (lf 3416479) (lf 2080563219) (lf 2080563219)) (lf 3959857203) (lf 132505178595533) (lf 2023651)) (node (node (lf 12684894365) (lf 16644104312) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 9076798002144061472918) (lf 3187075)) (node (node (lf 3557105701) (lf 136351925076026) (lf 3557105701) (lf 3557105701)) (lf 1441185969645944864) (lf 1004422578034032798) (lf 3195179))))) (node (node (node (node (node (lf 548899) (lf 3457325) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 128657088397396) (lf 99517413499043) (lf 99517413499043)) (lf 5033730115) (lf 23623090256)) (node (node (lf 1187857) (lf 3359067) (lf 1187857) (lf 1187857)) (lf 7315234859) (lf 12175328519692063703115) (lf 131957302051020)) (node (node (lf 87421443301523) (lf 3359103) (lf 87421443301523) (lf 87421443301523)) (lf 417811) (lf 5839167571) (lf 1728691)) (node (node (lf 8117414157133615939732) (lf 10200743953) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221098) (lf 16711885015) (lf 3293443))) (node (node (node (lf 565253) (lf 3522871) (lf 565253) (lf 565253)) (node (lf 95668787273862) (lf 131957099724906) (lf 95668787273862) (lf 95668787273862)) (lf 5167947843) (lf 24025546790)) (node (node (lf 5570224147) (lf 3506533) (lf 5570224147) (lf 5570224147)) (lf 15906218149) (lf 5436448837) (lf 8523735087)) (node (node (lf 101715094462601) (lf 11275378728) (lf 101715094462601) (lf 101715094462601)) (lf 11363464594523139899412) (lf 14430134419) (lf 141303956185305)) (node (node (lf 10671579287) (lf 16107044881) (lf 10671579287) (lf 10671579287)) (lf 4094074909) (lf 122610379350219) (lf 3260685))) (node (node (node (lf 9740061023700435124228) (lf 3178821) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 101716705222793) (lf 118211393151171) (lf 131407546245323)) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 5436465227) (lf 62129856716849)) (node (node (lf 50031738707987) (lf 16644087928) (lf 50031738707987) (lf 50031738707987)) (lf 170428463464486) (lf 121510330671253) (lf 2089087)) (node (node (lf 88521290514576) (lf 136349643374616) (lf 88521290514576) (lf 88521290514576)) (lf 8523341883) (lf 121510263619740) (lf 3211543))) (node (node (node (lf 918828892453732484) (lf 3211601) (lf 918828892453732484) (lf 918828892453732484)) (lf 102816082665643) (lf 15637979273) (lf 62129722712109)) (node (node (lf 117108525703317) (lf 3375481) (lf 117108525703317) (lf 117108525703317)) (lf 91882494582086001678942224) (lf 16040714443) (lf 141303419314385)) (node (node (lf 1946378261) (lf 14227767303) (lf 1946378261) (lf 1946378261)) (lf 94902964506261946789871642) (lf 12617996332616565440534) (lf 140203773386943)) (node (node (lf 15235080355) (lf 119858847760436) (lf 15235080355) (lf 15235080355)) (lf 139650796044462) (lf 69825364418639) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 139652204838996) (lf 810742502000967812) (lf 810742502000967812)) (lf 13356277955) (lf 23622975520)) (node (node (lf 663569) (lf 3318163) (lf 663569) (lf 663569)) (lf 4094009381) (lf 129206375243971) (lf 1957999)) (node (node (lf 711652314142883974) (lf 3473791) (lf 711652314142883974) (lf 711652314142883974)) (lf 12148170915) (lf 6107619411) (lf 17114783959)) (node (node (lf 4228128799) (lf 12080021521) (lf 4228128799) (lf 4228128799)) (lf 855786745484361882) (lf 14564368537) (lf 3449251))) (node (node (node (lf 1613957) (lf 3522875) (lf 1613957) (lf 1613957)) (node (lf 1333091880732508196) (lf 136355548954736) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 13758931139) (lf 136905372803241)) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 14027432139) (lf 132507192090799)) (node (node (lf 6789122479188201341064) (lf 12483338298) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 1744981) (lf 1153058410315186392)) (node (node (lf 14966579351) (lf 1015825) (lf 14966579351) (lf 14966579351)) (lf 68723570810925) (lf 122610245066907) (lf 3211535))) (node (node (node (lf 630813) (lf 3162439) (lf 630813) (lf 630813)) (lf 8560081976655523119240) (lf 15637995717) (lf 131407411962059)) (node (node (lf 46731190542357) (lf 3408241) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 5302214727) (lf 1657386792661942320)) (node (node (lf 120407194837147) (lf 17046741118) (lf 120407194837147) (lf 120407194837147)) (lf 1396149972701069334) (lf 972894631594852500) (lf 210015244501054)) (node (node (lf 2617548835) (lf 102265856147496) (lf 2617548835) (lf 2617548835)) (lf 8523341871) (lf 8523604059) (lf 3424537))) (node (node (node (lf 647199) (lf 3162451) (lf 647199) (lf 647199)) (lf 129205167038635) (lf 972891882010476680) (lf 68726792478797)) (node (node (lf 7822122132367603810436) (lf 3473785) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030833321) (lf 8781650092566125297862) (lf 9445818464107210014896)) (node (node (lf 4093878293) (lf 14630469639) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 118211661586583) (lf 1153061708313116862)) (node (node (lf 1351717) (lf 12080611380) (lf 1351717) (lf 1351717)) (lf 1144019321196232862) (lf 140202699612375) (lf 3326245)))) (node (node (node (node (lf 1335443) (lf 3473717) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 136353804124246) (lf 2751782947) (lf 2751782947)) (lf 13624729795) (lf 7315431461)) (node (node (lf 1712273) (lf 3440993) (lf 1712273) (lf 1712273)) (lf 11879686315) (lf 129207314800843) (lf 8523751535)) (node (node (lf 1253401) (lf 1089543) (lf 1253401) (lf 1253401)) (lf 837768498751226002) (lf 6107586579) (lf 3080313)) (node (node (lf 4228112407) (lf 14227767313) (lf 4228112407) (lf 4228112407)) (lf 4094124061) (lf 1794139) (lf 3383707))) (node (node (node (lf 319495) (lf 3408193) (lf 319495) (lf 319495)) (node (lf 128104447402149) (lf 139654620758136) (lf 128104447402149) (lf 128104447402149)) (lf 954875284410613892) (lf 1925227)) (node (node (lf 10403111059) (lf 3359083) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 14027432133) (lf 140203773485231)) (node (node (lf 7969822190145161576584) (lf 14362386518) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571348) (lf 186922681647124) (lf 9445854497302006923448)) (node (node (lf 2214846489) (lf 92369177608216) (lf 2214846489) (lf 2214846489)) (lf 103916399665309) (lf 999920078253801626) (lf 3326223))) (node (node (node (lf 1417361) (lf 3162443) (lf 1417361) (lf 1417361)) (lf 1400875) (lf 15638143175) (lf 1071986469458690250)) (node (node (lf 83418980732527781374738436) (lf 3539313) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8781505959783715651750) (lf 7449731143) (lf 132507192107185)) (node (node (lf 102815008776339) (lf 10200743943) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 52232641470535) (lf 141304358953183)) (node (node (lf 3422871587) (lf 128654135607336) (lf 3422871587) (lf 3422871587)) (lf 8523341883) (lf 6376054815) (lf 3195163))) (node (node (node (lf 1695889) (lf 3473749) (lf 1695889) (lf 1695889)) (lf 129205167022243) (lf 1044953874766004360) (lf 7584194605)) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (lf 1080961228892078224) (lf 7583965263) (lf 9445818463007429755056)) (node (node (lf 12684861595) (lf 16107044871) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 8191327264458147414166) (lf 17249059056)) (node (node (lf 3557072931) (lf 119859250413626) (lf 3557072931) (lf 3557072931)) (lf 1441185969645944864) (lf 140202699579599) (lf 3457321)))) (node (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 131956025983066) (lf 319523) (lf 319523)) (lf 15235375299) (lf 195720318058532)) (node (node (lf 3422724115) (lf 3375461) (lf 3422724115) (lf 3422724115)) (lf 11879686309) (lf 1679437) (lf 8523735147)) (node (node (lf 1261025489527685128) (lf 1187973) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 29140480991253) (lf 14295916739) (lf 141303956300009)) (node (node (lf 10805829787) (lf 14630469649) (lf 10805829787) (lf 10805829787)) (lf 68723570860085) (lf 1558297154224275482) (lf 3326217))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (lf 128105521160359) (lf 12027664488512300269574) (lf 13355938164705535279146)) (node (node (lf 14161240211) (lf 3195245) (lf 14161240211) (lf 14161240211)) (lf 7449468967) (lf 15906480325) (lf 1144046262788145326)) (node (node (lf 32437539397651) (lf 15704563818) (lf 32437539397651) (lf 32437539397651)) (lf 4228276263) (lf 119311307530389) (lf 25502392380)) (node (node (lf 2214830105) (lf 117657945423896) (lf 2214830105) (lf 2214830105)) (lf 103915929829532) (lf 121510733455517) (lf 3195157))) (node (node (node (lf 1679493) (lf 3293515) (lf 1679493) (lf 1679493)) (lf 10994520702001000833058) (lf 15638077637) (lf 1071985919098699946)) (node (node (lf 99516339626131) (lf 3473779) (lf 99516339626131) (lf 99516339626131)) (lf 3288703017) (lf 14966989007) (lf 141303419363505)) (node (node (lf 837756402579759250) (lf 12080021511) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858360472) (lf 1540282755446358086) (lf 141304358756543)) (node (node (lf 11476967587) (lf 139649252048936) (lf 11476967587) (lf 11476967587)) (lf 8523341855) (lf 69825364451415) (lf 3359007))) (node (node (node (lf 1433759) (lf 3408215) (lf 1433759) (lf 1433759)) (lf 1053944578930204834) (lf 58829979639883) (lf 8389500973)) (node (node (lf 47830836371475) (lf 3441021) (lf 47830836371475) (lf 47830836371475)) (lf 3557187619) (lf 16174948559) (lf 2023635)) (node (node (lf 14832378013) (lf 1015815) (lf 14832378013) (lf 14832378013)) (lf 105015911276715) (lf 9076798001593970114710) (lf 3195139)) (node (node (lf 3557138469) (lf 12483264570) (lf 3557138469) (lf 3557138469)) (lf 175926021586976) (lf 1144036915530088606) (lf 3244331))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178801) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 131955623329876) (lf 99517413531813) (lf 99517413531813)) (lf 5570601027) (lf 23623090208)) (node (node (lf 139273) (lf 3391835) (lf 139273) (lf 139273)) (lf 3288703013) (lf 120410416455883) (lf 131957302050988)) (node (node (lf 118207768879251) (lf 3383707) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 6107603027) (lf 135255098540210)) (node (node (lf 1302559) (lf 10201735192) (lf 1302559) (lf 1302559)) (lf 855787295844221082) (lf 14564384921) (lf 3326211))) (node (node (node (lf 1122437) (lf 3359035) (lf 1122437) (lf 1122437)) (node (lf 95668720124038) (lf 136355146301546) (lf 95668720124038) (lf 95668720124038)) (lf 5704818755) (lf 196819963920422)) (node (node (lf 3422773267) (lf 3539301) (lf 3422773267) (lf 3422773267)) (lf 15906349229) (lf 7315529805) (lf 110621361578709332567638062)) (node (node (lf 119307280507017) (lf 12080021509) (lf 119307280507017) (lf 119307280507017)) (lf 1387141674136010772) (lf 14698569923) (lf 141303956185273)) (node (node (lf 12819095707) (lf 16107315312) (lf 12819095707) (lf 12819095707)) (lf 8389107765) (lf 122610379350171) (lf 3293453))) (node (node (node (lf 11342651529) (lf 3195205) (lf 11342651529) (lf 11342651529)) (lf 128105521225897) (lf 963883583311200390) (lf 131407546245291)) (node (node (lf 46731190509587) (lf 3309935) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 5436465223) (lf 62129722499121)) (node (node (lf 10404224882845128286226) (lf 1015813) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 170428463464470) (lf 990910679573217476) (lf 69826438225983)) (node (node (lf 88521290481808) (lf 10201563160) (lf 88521290481808) (lf 88521290481808)) (lf 516143) (lf 1826911) (lf 3227927))) (node (node (node (lf 253969) (lf 3244369) (lf 253969) (lf 253969)) (lf 129204361732267) (lf 14564335753) (lf 8389501035)) (node (node (lf 117110136316053) (lf 3408249) (lf 117110136316053) (lf 117110136316053)) (lf 97318524526761) (lf 14966972615) (lf 141303419314353)) (node (node (lf 4093878299) (lf 14228185172) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051498) (lf 122610110882003) (lf 1153061708850118878)) (node (node (lf 12013887651) (lf 128654940913716) (lf 12013887651) (lf 12013887651)) (lf 139650796044446) (lf 69825364418591) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 810742502202318980) (lf 119861129461846) (lf 810742502202318980) (lf 810742502202318980)) (lf 13624713411) (lf 15772442819)) (node (node (lf 1187977) (lf 3342687) (lf 1187977) (lf 1187977)) (lf 7315234853) (lf 129207314784459) (lf 7584211051)) (node (node (lf 963853893275631750) (lf 3506559) (lf 963853893275631750) (lf 963853893275631750)) (lf 12148170899) (lf 5839151171) (lf 139654621749462)) (node (node (lf 6375612447) (lf 12080783412) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 136903762026649) (lf 3482023))) (node (node (node (lf 1105927) (lf 3277117) (lf 1105927) (lf 1105927)) (node (lf 1333088032240467976) (lf 16107143280) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 14295802051) (lf 16175145129)) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 13758980293) (lf 140203907735759)) (node (node (lf 7969714099905612644488) (lf 14227767301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973625493) (lf 46734814781461) (lf 1153058410315186360)) (node (node (lf 14966841503) (lf 1187964) (lf 14966841503) (lf 14966841503)) (lf 68723570810909) (lf 122610245001371) (lf 3244303))) (node (node (node (lf 630829) (lf 3211591) (lf 630829) (lf 630829)) (lf 8560118005452542083208) (lf 13356277897) (lf 131407411962027)) (node (node (lf 46732801155093) (lf 3441009) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 6375989323) (lf 1657386792527724592)) (node (node (lf 102814874558611) (lf 1187847) (lf 102814874558611) (lf 102814874558611)) (lf 101716973658265) (lf 990909030104334484) (lf 1720444884026638398)) (node (node (lf 2885984291) (lf 116559507521576) (lf 2885984291) (lf 2885984291)) (lf 8523341855) (lf 6376087583) (lf 3490073))) (node (node (node (lf 9961593105864873607174) (lf 3375445) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102816082649251) (lf 1044949476048404616) (lf 68726792478765)) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 797232803100295312) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 10478020867438799962132) (lf 14630838362) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11584834533905444192282) (lf 122609976533143) (lf 1148553160883421374)) (node (node (lf 29139809902627) (lf 139650057355316) (lf 29139809902627) (lf 29139809902627)) (lf 4228358193) (lf 122610245099679) (lf 3375401)))) (node (node (node (node (lf 1597587) (lf 3506485) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 14362312790) (lf 3154452519) (lf 3154452519)) (lf 14161600707) (lf 23891640388)) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 129207314768067) (lf 7584211023)) (node (node (lf 18143619768341) (lf 1106053) (lf 18143619768341) (lf 18143619768341)) (lf 1482805) (lf 102157552558725185994768402) (lf 3080313)) (node (node (lf 6375596055) (lf 14228267092) (lf 6375596055) (lf 6375596055)) (lf 8389107771) (lf 52232909905995) (lf 3178761))) (node (node (node (lf 581639) (lf 3440961) (lf 581639) (lf 581639)) (node (lf 101716705222823) (lf 17046683772) (lf 101716705222823) (lf 101716705222823)) (lf 1630279) (lf 61030211084331)) (node (node (lf 12013723795) (lf 3391851) (lf 12013723795) (lf 12013723795)) (lf 4228243499) (lf 14832771277) (lf 1144046262788374734)) (node (node (lf 7969822190145161560200) (lf 14630469637) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828761849185206420) (lf 1531270608053633044) (lf 1153058409375531192)) (node (node (lf 2214846489) (lf 98966247473176) (lf 2214846489) (lf 2214846489)) (lf 103916332548268) (lf 990912328639266970) (lf 3358995))) (node (node (node (lf 1679505) (lf 3195211) (lf 1679505) (lf 1679505)) (lf 58827831877675) (lf 14564253833) (lf 1071986469458690218)) (node (node (lf 83418980840616371454885892) (lf 3359091) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1450033) (lf 7449862223) (lf 141303419363561)) (node (node (lf 120407194820755) (lf 10201653272) (lf 120407194820755) (lf 120407194820755)) (lf 101716906541208) (lf 52232641470487) (lf 141304358953151)) (node (node (lf 3422904355) (lf 131952670539816) (lf 3422904355) (lf 3422904355)) (lf 69823216705583) (lf 8523604047) (lf 3244315))) (node (node (node (lf 1302663) (lf 3490133) (lf 1302663) (lf 1302663)) (lf 837765199746654370) (lf 1663051) (lf 68727060930637)) (node (node (lf 47830836387863) (lf 3375485) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 7583965261) (lf 679987)) (node (node (lf 14832345243) (lf 16107233392) (lf 14832345243) (lf 14832345243)) (lf 103916399648939) (lf 9076798002144061571222) (lf 17249009904)) (node (node (lf 29140078370853) (lf 128655343566906) (lf 29140078370853) (lf 29140078370853)) (lf 175926021685296) (lf 140202699579551) (lf 3522857)))) (node (node (node (node (lf 73733) (lf 3424567) (lf 73733) (lf 73733)) (node (lf 385063) (lf 136354072559706) (lf 385063) (lf 385063)) (lf 8338874188302428700867) (lf 195720318058532)) (node (node (lf 5570207763) (lf 3391845) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 5436448843) (lf 7449960527)) (node (node (lf 1261025489527668744) (lf 10200743941) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125476) (lf 14295916691) (lf 141303956299961)) (node (node (lf 10805829783) (lf 14630920282) (lf 10805829783) (lf 10805829783)) (lf 68723570860077) (lf 1558297154224209946) (lf 3178765))) (node (node (node (lf 1630343) (lf 3424579) (lf 1630343) (lf 1630343)) (lf 101716705222821) (lf 13893165251) (lf 13355938164705535279146)) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 15906611405) (lf 1144045712696787118)) (node (node (lf 50031738724379) (lf 16107044869) (lf 50031738724379) (lf 50031738724379)) (lf 4228276247) (lf 121510599237829) (lf 208915598770236)) (node (node (lf 270365) (lf 119856968712216) (lf 270365) (lf 270365)) (lf 1564735) (lf 121510666338508) (lf 3227925))) (node (node (node (lf 1417373) (lf 3342667) (lf 1417373) (lf 1417373)) (lf 10994736874783114616866) (lf 14027366537) (lf 1941613)) (node (node (lf 117108525670547) (lf 3506547) (lf 117108525670547) (lf 117108525670547)) (lf 62125695672361) (lf 16040730831) (lf 141303419347177)) (node (node (lf 981871590655615122) (lf 12080701492) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 1540282755446358038) (lf 140204310388959)) (node (node (lf 15235063971) (lf 102266661453876) (lf 15235063971) (lf 15235063971)) (lf 140200551866543) (lf 52232909938719) (lf 3359011))) (node (node (node (lf 1695903) (lf 3424599) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 58829979607107) (lf 110016824881924623630434348)) (node (node (lf 5838659603) (lf 3473789) (lf 5838659603) (lf 5838659603)) (lf 3557187603) (lf 16174948557) (lf 2023603)) (node (node (lf 12684861589) (lf 1106044) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 14564384981) (lf 3219847)) (node (node (lf 88253503491431971867082756) (lf 139650460008506) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 175925887369248) (lf 1144036915530023070) (lf 3260715))))))
set_option maxRecDepth 524288 in
private def p2464787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x269a5f6cb050a692fae5f289aa97d3185c5f3ca4311412f9639c8be3961623e25f0caff0a612cd62908b3497bf095c12d859d0b3604fc0a2847f08f6299242ac8f310a90ee620784af08690ede1dc805f076d2f7628d85b297b71cf45ecc8f70f2a24145284bd7816e04325eac4bb08692f4e02a8057012a1a2437a4bd18aee11442be481197762042593c583164d2f3e438878b1126181a5e6cb0d0a6d2f2e2e4860697930f545c04bc78cce24ea5e2caf911cd2f0e1e5874a97830d4c3984bbf86a61cba539c73911472ba447b478f928629cc493802300420be419188150f1e228c5c64bbd8d522a725ddc8fb0fe12ee62e98b84976f241c44e4bb3874e1cf25c2c3cb0e992d5e566855c90ff23ac43f4a7594ea157255ac90710f529ce5ab8791123e0d4c5398ab512961c2459fc5910e612ad63c8891f07960d4c5c08bb3120a1cc43ca8ab5170929ce5ab8a730e3a1c945a8892304322cfa539c791123e0d4c539894b0e122ed62c8873294e71e4448f835307962ecc3998ab514e52ece2c78a73925e2cec5398b80956b1bfc48c801d01ce2ad419a8baf85460cda5abc9330e161e4448f83530b121cc4078891916ae252c3b88baf128e24fc49787cf10e61e3447e8bb18ce21ce25abc9330e161e4448f83530b121cc45ab873297332adc44e4b3f97322cfa5d7c3530e1616240738519156204c42a585f702fa07125abc745175e248c3ba8023003e2d5c5cc822e975f1d145cfc62d0ee92dbe2648b6e9737151419c47cf804a008429d4791973e1e423dac3cb16b11e464a18021003e1c5c47787910f9e2e6a3c4c06f0f121ed25d6c3fd0d8a182a5cfc0f9173d2eae1ce8368970b21bc5c24ba98a1a17242ce4ba78e06195a5d2c15b0b712e8e43888fb11252e8637b8536973f24cc38580f1004a008400f81c1023e1f2c3e6878b0f1a21c444a8b9f156214ec4974b9f8b8e181a5cec5c70e992e6e0e0811e97332dfc5c64b9782b60e323fbc7930fed1fce47587f2972b2ba444e4b938d461d225c8cb8b0e792e3e32f873a971b0094011861a971729044094b89948221ca5c3c6950c412e1659d892e97071a543114b818ba61d325bfcb690fe12df6574889096f70b3c0414b798f1a2252539ca7312092dde41a83f896eb2db441a4b738f9e1e44477871696e3175c3058b6f89961d2259fc023003e18c459f4b6d91f620425b5cb070e912da647d889e96cf22643e74b658e162ac25b1cacb0e952d86315872c96bf10cc2a34b5d9036241c4194b5b8f1a23a23e9c8f30fa52d6634a874a96af18b410c892296ab20dc5a9c78d11d21c525a8c63115ed2d3e0d783ea969b0c2c1c34b4b80de05243d687d591ea1f525a4c6710c312d1e5a0880e968b1a543a44aeb8e2e2bac3a64b438aba13543a44b418f2a24143a64b3f845e248a59ec9050f2a232c3654b3b804a008459cc5050a6d2cde1cb873c8feb1e3c3fa4b358bd62cce24a85b896631c6439e8b2f91ce2cb647d88f896571e2c47c873c965316043994ac3804a00845614b278a3215e2592c5850e592c8e52e880e9643227c3118b1f8f1622aa58ec5cd0e992c6e2e38576963317bc2be4b1794ae206a58aca91063d2c4e482874a9623125c2dc4b0f8f5a1a9403748198f262062586c87116171e2c584c8e70e2d2c1e5758716960b1e4443b4b03886e15e2580c53715ff228c469887495fb0c8c43b8afb9132205a57cc8fb10e12bde1a8873295eb186c579ca7b10292bc6351874a95df1a54576c71b0e962bae4728ae9920e2412573c71b15cb1884571cab711c92b86012802315bf186c56eca930e312b6e47488eb119d2b662f6857c904f1e544134ad7804600841914ad58fea1e3c569c8ed0e312b462c5872c959f10ec2ae84d70c412b3643f8acb91d6242a564c7af10a3238c42845db8a1a176c563c43b0ab92b1621b86209587141c29b4ac18a3215fc2bc4a918e322a4440845338a6624ba55fc507125d2af63ec87ff918a1ffa55dc2fb073a0c7a55cc2f904320c8c312880f156f241c4544ab58dfe1bf42a5854d066a060c25d80649567060c2e184b1097e196a558c5190b0215da557c2f9120a242c3ca878d101e20cc40f832107f2045c1a34aad855a0972555c85511e6211254fc4e9153d2aa613a865c954f198431d4aa58cce18e2551c667149a18e4550c8f7116b241c45a4a9f85a6020a54ec7090ee21d9a54dc26f07192a6625985b6952f08b445489070fdd2a5638283790b652a4e44f8a9191f6239a547c10101fe2922546c3450c462a2e4108a8991a622ba543c0c10a692a1638683e10bee1dba541c0c106452a060c1838694ff0e1c0d785b294fb056c2d94a7b8f1e228a53cc0f9068d29de10c834494eb21ec539c79510dd298e00381fd14c529c61888313003529be32b865d054e12cc0324a6d8f5a1dfe028877f0f4129ae34786228ef31de40034a698c1e125c32d4a678c1e184400d4a65800e298e028877911e61e7a530c719068a297e4728a5d920e206a52aca550f55296e2ae8a5990f6295e3ca88e50e252956479886294a712542f885b094a30f543a54a4f8ce229361d3873a949710fc248841e9493087410f8a47800e01bc3be88f50f5929163d6806e94871ce4520c78d11f928fe37c871511ae241c4724a3d8826103c32a4a3b886e189251cc0e70a99) (q (ReplayFast.packedGroup 6 0x2eec39e88f711f223f43ca878b0f1a21ec44988130c0e0c840e080c1130e162c239812f086e03c42b14ca999e2266c68a8d4513561c2466189af0b8e01d40388d490e5a163c65489870bf61bdc07c81c10b4e181c44888930f2a1e2c40d88f9068e2cdc39e83bf13260e3c1d38b4d131d35264d78d451356344c4d38bbb131e35245d84d4b83da18626a4cd151a8a26ac3848cc30b8e23e43c588930c0e07044c3858b17812eee1d3863113160b8c10c867103f61d0c1168bbb11f132a62c78ca89a8f0e7439e4d4597c626bc6898d439762269a697c75f0ca9344e4d78d1519e201d40388d2f0eba1dc42fd89ab0b4e1c5c473878b11f2344a6a0cb37132632bc5a64d398f1623e45d94d2f998634544d78095012634e44d58d411a5e1bc26a0c9af0d5234fe4d18d3b8e26239c60bc78b182d34e64d787091a721a3435489a31a76262c3168ad09a7b2ad44484d3b8432188c699c8a90cce34ca69cc095012634de31586f29a6b22a4699c79511ee1ce2698c9a30d521bc2697c65f17c934b63c58d2b91f21ce2694c07500e21802693c7150ce2290a692cb851a470e9c6874d218c56269c33886950e72334468fcab711ed347639e81fb1a37240c40c831e99e333c468ac5c700ea01c42ff85a71a2934664828d17920e232a68ac9af136601cc03883eb170a24143ca88f71a271cf41c783a7072e263c5a689929a23039c09b4d0f91461cf2686c7391a17228c3a44d098d2a2daa683c6070e7a341659688929a07227c30c4d018d1e188267fc6170d86181267eccb1130d2aa63088aa899f718c44c54cf985f20c7a67bc3bf0ed133d621b8c9099d703046754cf381c20ce2678c05300ae17b42e14cef8c5e262a676c35901ce0d72675c4210a9933a665a870699cf07ec30c4bb7976e206a672c3cb0e9d338e327838c99c316245e04b258c561c2c5924cdf8d7e1bba66ec8ad0f1a336e485874899b31af432a4cd78cbe185a564c43d159201ba5bccb790e2533562c2873299a7033c1914cd18c6231ac4c54b1f84321be43118b1f11b1333e1a28ccd9216207e475881e9997242c664c8eb11592fb65f68718998f1c5c662c8e50f2a24145c24cc380ae014c2e24cc18e2e317c4724cbf843a188a65ec39106d132ee4418899104532e6616834511b223ec40e4cb785f2235e3ca88d70df132d600a80170c2532ce43e88fb11b131a604a808f00ea254c02b891d18d132c60e087170c0e2de65bc88e8995f0e3c39e4a7594ea3202656c2e3046132ae21b846c9953261c653c0f90382157c43d87951122181a438c0cf190221c43c58ca59126328e0e0860699432ad44724c9b99362392600c1ed1801327e0388053017a057a64ec2f90641326e07c879510f6157a646cc8d0641326617186ca992f18ac4d34c958a0a14c2649c5c90c0932463468620991f2c8c1a34c8d956a203a645c6910e91322607c855e990f1a343b34c858ba631ea641c3510e5d3206282853498ff141451f4c7d8e2e23943ca890518f71a743a44c79893616e263bc3c516392b663868ad898eb07041fc4c7395ba1862638c6130e0d31be488883b87f21e4e3c9883a98db1a3c635c2190c4531a621a844708dd319e34e862098cb1a445f74c6191fa316e3c688a10c31304e4d98bef8ba61d22585c50518c214d21fac9a303da304c3c587cb103a20d44558b0b13562fbc62d898b03f6263c1fa830b066e03042c2899b0b22314c4c34c6197121d021fac1ed18b6262c0fd898f07ea16444c34c5f8f2a235c61643f59316264c1fa80c10b0a314c4cd43f583da0244047833706760bdc1c783c1068e0d14078822b025a0fd40e0898697df2c2c4d58c130f16207462f898f06a2262c5f78993189f0f04611c30114ed2fbe58589ab18261e2c40e8c5f131e0d4c4c3872b0e5221f43e581ed061631844cd80f9189e030419c8bef0842308a5f7c9a317de0e3c4d7861718c729046184c61961616144d54c5f8e5607b4049808f03f6262c1aa824d130e084417c834901f216144cd4c5d86020d1a62dc093011e092412982110c5a29ac4d34a4194822282585cb0b1825316634e862298af08ac1fb4c558182314e07c8c4e98a3143c3bc4c4f83820462626c0f918970f041a34c498842153a623c437188b08643124c438e32297e52f83469883070461fc71b11d21e341e0883707f12c4e3ca869d07962c4a61ec30d061e006a61dc6690852185a61cc053123a0ccc19d830f01d930de08e8c359036241c3e44c338a6e030419b4bef812a024c32f866117dd30c6333873a9847162c4cb8505012a023c3958c2308dd30be4a78919010a03140668a64985b0c0437c4c2b871e0cca614c6610c2d309e0dd80cb02311df647a877c984b06fc536ca6d00dd308e21b8560984303e42b04c1f851a0a1c1ff4c1d8792040460dc2f9068d304e60989a298331a745e14c1791f22fca60ac1b907920ff2609c8f917e626ba608c0cb06412ce60678b38981f188c52bca57115130360e0860a98170e441fc4c098a820ce2603c1c102393016126868d0422188a601c2fb07220c7a600c65f0c312ffe28385308f3f1e7c0284bfd8dde269a5fdc3a716612fe61c78b309487290c4744bf78e2626aa5fac0cf0a692c0656e86168ef72c0430b47798ef61de25f9c6670e712fc638980cf17db2fb44774bef8dea) (ReplayFast.packedGroup 6 0x1cb23c5c78b134e16a466185531b1318ac6b34d218cbe1ce2668c8f7120b241c4828bb88f1721ec03980711a421a3434a8cd113661c243c54d5f85c61b3a690c9af1a4219c46af8d3f08422fa26afc9af1a6b19c469a86209a7f02540478caa9a43162c661478b8f160f8c3b74cd18d1a1a544d987090ecd30f648e895318792ff639c8b890a6121ce475887294e32bfc30b48a191d622823e6c8eb0f99206e69f890c8ea707ec55c45a98b52206c4d5899b00a6015c2c085c48b5326bc4cd881b13561c2c6af852110f615dc0788d89131e1d4c2d4899314cf0f0447445a99abe206c4d5887b13361c2c290857701e215cc48e895314e210542dc837f0b5226cc457c3cb11d11d4e6af881b135626bc43d899b0e1614842bb8cc31b1215cc04a809300e601c402a8053123a254c03a80571b16041c38388af14ce05744d186890cce1ce447e88eb19a226cc35f8d210ea62ff2668c99b103626ac385887b0f161cb43d6868d19a122be45787069b171c2c29085770126023c039807100aa24744a9810d015a15343858521002a15cc1068227089a09341ab87329b13357c661881b135621ec4cd870b0a4215dc039807112a601d402b8d11130e04345eb80b51b1226cc3838d7d0b7219343b787ad0f160f8a6c4c70b0a4215dc05a807500ae362c1df83d51b12264a6c5c70b0a4215dc05a80f1135e1d14039807100ea015c1f581c11b12264c1cb830107f22d741a34d898f2a0e343838d818ca616e2474c2f91afe2eca457ca67083231e240dc99b115e26cc4d7881b134e360438a80950126239c47488fb11d623e448587390cbe1bc46c3c68d178536160b586069b071a746354d81915e1c443b94b17962e0d2a6bfc8fd103e0d1a412c83d104935ee485874a915f1c346af881b134e148443d807100a6254c03a80570b8a1c4c47688d3115e35ec34686a90c4210dc6a9857d0b0604346bec017016a31e26bdc87b135e1c4c47388fb11f21eb46bacb371ae9206e661857f103535e6329838c8b5321ec2d4876a9aef01c40298d6f817605726b6c3a70641206e6b780f11abe148443d8d6d0ae61ed44d9871511ca35cc483868d10361dbc3d683bf068e0c046bac78b132535ce21b8ae49ae31c4c47488eb12162f0a6b6c9af0d8201cc03a8d6c9adf26bc3608d5f0a4221ec03980750aee35b637d86ff0e1a1af44d986950e2a357c47388e911f623ac47c890b0f1a1ce439e874b14a2268c32f838f077e264c32a85ab070d35ae1df874a9ad32a244404d67812a023c4a9807508e611d421784469acb0c543834d639316334447588cf193133464568cd09ac3234441c4acb8df21d2456588da9abf014c02b85c29abb10dc5c34d5b97c62cda6acc5cd198d1ed638988e911d6242c3da48d191a623425e2c713178a14c26abc70d0ae535562e68b6a9aa714642b94afb8e3623b446988af18d521de43b8afb06411eb638687668f4301bc3d688f505c21e840284d5181f232241e58cbb068d14ae00a80190a55353e1a38a8f06891ebe3d7806e9a8315744408d3f91a622bc3104d2b8382183268ac5c91945327e5be860696ef183444fc899112d1e2e02b80530f16170a3c6c6630e711e2e4d785a90eae0efc43d895300ae014c48e85c50a36227c38382f714e20c2c1bf898f0b720e9c207873d11f223f43c5878d106a239c40983f90642070406089870a9a163c5fb489f8b521d6c1df887b113e2a744d58715135e014c02b85c511ce1e2c47c8b77188f2fcc4d14b7791ce1e2c47c87030a3626bc43d8953123a299c0ad85b90ca632bc1c5489f8e06014c02b85c50a3626bc43d895300aa24744d387770ea6299c0ad85b90ce2194c1c5838f077a1d0c68888f9130e1e2c0e08b768f2b005c0ad8c788ea7268c3478663012a023c39c88f711fa1e543c688a9114218842c58617086e108423645a990f601d4039805700a634542d487710e121dbc2e185c50d76146c43d895300ae015448e8753070a29c43458d488ea7254c48e864f0c8e1c1c6a48a708b53345443d8093011e01cc4a9805700a624744d585a9135e170c2e2851b1a7e1aa43b786fb0dfe0e141c382750b56056c00d82270caa1c5c32f86df11ca239c3ca878b1152227c30c861703da1084126841f188e262a2d4cd15134e16a437f838504aa1d4c4d1868f193e26ba654c6610c31327e331873915432a8431d47538b52345437f838713561bec3a98385195216ac64f4ca980ea01cc038805700aa014c0af8015002e09e424c8c9f8caa197c5f289ae8b53345443d807300e20154029876f1a560e141c385a902be327c00a8ca90e0d16a62d4815b1a821c1a6a6cb2f0e8534ae4d5887b1a561dba6a4c705092e29a41c185b89a57254c48e8a710e0a21ec02b8053135e170c6a484970b721c541c188e714d21e2c32f8d2a9a9301d403986ba9a2b01540298d1506160ef26a2c6710c2d345643d807500ae014c2e285c30a3634543b887090ede1c1c6a0801702b616e41c686510935350603a807312a6247453386ba9a2b26bc1c78d13966226aa678c70d0aed32a6327827890f7330c6a289ab1a26269c68a8cf11336171c03a807119521d742fd85a7135e21ec6a488930f1623e46a04d118122023c6884d498122023c30381c1130e34462c583531a2121ee4d780950122023c4c783a705f2))) (q (q (ReplayFast.packedGroup 6 0x19c449e895b97161cea4abc06102b9254e01580290675254610c88d90c4a15662ac83489293195447a868a927b07ec55d49398b4a16f447a8064924b038448ec337066a0a8c104491785f6244e0fd831e920f0f041fb48fb892e107a47ac65505361972479c1c107fd23ae18083c104320d14471cb5d07ed238610c82311912010a46fc1f90c31237617c8e228037250400d48d3926a234a462c931118922f64a488bc9133251444c488d929a2232445c93d1115221e4948886910b24844424883924a220a436c92d10d921a649c8868810724740414861923a218242ec91b10b900e60138038805f24540174831803a20c246dc02b1bcd012601380488087021c0214045810e0112021c0310085011601880448107245c04140138026020a008c0110105003e0078082803725dc00d48d392d6006a462c967003522f64bf801a913325ec00d488d9306006a445c9730035221e4af801a910b255c00d488392b6006a436c963003521a64b7801a90c3254c00d485d92a2006a03cc079003501de03b801a807f00fc00d403d807a006a01cc039003500be017801a9063244c00d407b80f6006a01dc03b003501464188050800f20c400348039062200a3f6c8310fd91e76418879c80df22340374785911a1e1242dc88d10b91e9646287a48f0f23143c34783918a1e0a42bc8c510d1210e462885a8f03238c3c047e991c61fa23e3c8e30f8d1efe47187be8f37238c3cd484191ea22f241fc8f510ad1fee47a87fa8fcf23d43f347bd91ea1ef228bc8f30a2d1fe647987f88f8723cc3e147dd91d61f723dcc8eb0f71076647d81d8907b23ec443482991f620a23d8c9070f61066e483819a8f53241c3d4482d920e22123d9c83d0f6502ae41e80aa900b20f441647d1907a1f42255c89909551ede44c87b682df22640b747e39132222a3f0c8991105102e469840a8527234c14946f991c21be23efc8df0df11f7646d86f88fb7237437c451790da145a255c8610955102e420840a8f7320fc20547b79086102a149c805052507663f081d88f671f8c0ec47b18fbe07620cdc7dd033505be3ed816e81571ee405547a98f6e02aa037c7b300dd1e963d8806e80a31ea402847a38f4601423c3c7a500a1001e3c380068f0b1e1400347838f06001a3c0c781000d29260198a8e817b00d452440bb817602f26bec5291af91e5629487949b13162c6c44bd381262f4a6f7c3551bdd1cd61aa87349bc30d546f041038066040a172c08b05c9035601080d481af008406b41ff804607fa21ec037087910ae012842a8087007c02144f9811a13e2022c01f0089034e01080d29bcf0a5c6f343e78e160f9a5eac02d17a92f5e01d8bd6888f00fc2234501812a1402075c02901d503b601480ec81df00a407742ef81260bba179c09305e50bd604982f4838f02440e34049807201220e4c09103912ab61408aac953f00fc54f410d80760432088c03b0221043e01d810e844b00f411241138076044a178c09305e1083e015820e838b02440e24223807a088a113c03d044d10d60168434841b00ac106420980560822105c02b041537a60148de89b3f12bc6cf43b9805a0ee2712c203040e09e2711c30303fe1862710c1830b8a387e03183bc9c3b17345754e1b892a16c270cc4950cb5346668c874a91b323ec46c4e17892a195270ac49509d922ee46988ba9a9b353438b4e13808e04da409c8eb102538462ee8a02916f23ec45b4e0f8e121da2706c1a9070d382e2868a009c131a0434180648f571eac0374e07853609e21d7c3af0e79381615f82bd0689380e1ee8e018bb21d326ffc0cb075e0c823d3c051111a1e9a6fec5dd0a1a15726fdc6630e7536fe6df86c88efb1df40034ba7974e0e126fcc05108561e8c424c8e3109137de15882af068937d613983849be70e3c1c24df18dee3222423c8f5108d37be31885910e6d37b6318872e9bd7198450247358c62164439a4de9815e05cc0774de783ba08326f2c0470259378e0f181e10709378602385910269377e07c89ba9bbb228c39d48f991f623e439d4ddb852e0e126ecc68d0edd375e2e98b6a94ab13e452a806e9bab09d41c245758dfa15d26e9c4410af137463858cd49b9f1c2c3994dcd888215ca6e5c5ed0edd37263858dc89a2f19c46e048a99a2e22a26e4c63119a9371e31887329b8b124c20f4dc38a1a280a6e0c6cb1b7f1cec59688cc99d30e341c2817514dd1a1e03787ab0f2d1a1634280630d0d02f605e8ce89b7b01bc3d58806909b23cc4264ab186020f541b443e7835606bc55843e587ce01f41f24dbb91fa22546c2873c96c70f742f3874c915b2d8c4564ae38e2a2b8c3124db9866e0ccc0bf80ec9b6f0e5c4fb4db58ee22c926d9c3011b630f041a24daf8c5a320a46cc8d90df1363e10c8d8f0c412dee01e8b7a9b5b1ac41ef87689b570bac35886f29b5300a4016854c9b4f14642c0854a95e707ec5798ce69b4b25ec0414da3835615f26d0c7090e1a2852659c5b30b6a106c24d4c2d985a32cc64447ab91e61eaa579caf3063d367e207849a9b3b162c50f4d9b8c422e6430b4d998df232cc2ae4d97805200b42a74d958eee1d9a460c8f31181340e47d8d029b270bec18f4d918a622bfc30d4d8f95160d12661c11719011e2e661858b0f1536362e981c1112f181c44b8899121e2e126c5c7090ee2) (ReplayFast.packedGroup 6 0x203c5b68ae91702285c78dc5210e16162458dc81d12120d1c3a680f116353c663f8822c9e1b26b44be871711ce2db41e28f0d18053c5e06880c90f3e1e8c3bc879b042a010c1174f1587223bea789c50514313c4643b8c809e1f0acc15e822c9e131c5c4738af91e113c3638b88e515d21d342eb85d90e96239c5b68eed105207bc01182fb1e0e3c3428488d89e1b1e0c3c087d90f5e052415c836e9e171eac3cf84290a753c263d587af0f3e108c3c08f078a1603245f644238a12108c2984f0596b620aa748c3471c0a3a440814f0396de1812780c2fb07222bca77fc149157a097a77ec58508e93bee0678c7516eb2dd41904ef98c2209ac32b4ef78a0a157a77ac3911de706e41fc4ef181f226d2777c5050fb93bb617d839b1d6f03441904e7592221e4c48488291216204c17d83c507220da41b3832107ee026c0a482ad1ce91ffe14987ff1d6e28da775c013001e00f2774c32102ca0da275bca3313b616544d6897d078a3a243a5874d09ae176475b4ee58ce613dc3644eb78e2a239c4788b6d10521e4c73bc2fb078a0e4473b4e8f83f62a446c947ff8526165450589db146e3a3c2e385d3142e2d9407882fb0ffd3a3e71a8e8992221e4c48488291216204c17d83c507223ada5a5c2b9169539de190836907ee31d41fc809b02c60b6406a87bf0f5d145e04d8eb486c7138c6cf42df8b16152a149c5171cee27bc4e589e113ca17344c6895d124e3a2471a8309060e141c4858909121a243c439883d113e14c42ce859b0c0a109c2148363027e0d84262877910c61e7c27c81f90cea0b7c1494e898b9a38d42838e8a9cef145c6478a231d122832647c5171d1e3b946478e6f0b9a39dc501439985f60e6273bc71711ce2db45b4871105f607ec73b8e8586463576297861a991f3ba471a85cd1406287c17d8e850e1617342e382fb0a0635744df8589191e15da591cb23122d35760fd870b019e0c8c40a8a890b0a2c942b98d5d14392bf60678afd17e93ba64858813122d3b9e284850b0ef13b964e989cf0a0e1734746c2fb1d193b8e2e380f116c93b5e34e874a8a2f3b5c28b89cb13ca173475dc3c51d761d32770c5150f013aa61ea8c228a2f3b5c74785171d523b8245fc67f00a222fa770cb4705f6171c2e68a1f16ca323e07887ff878a323c48b45178a2e0bec76b852d13a617341e283910e9a242c48489111026207c414879306d20d9c63a813f028a1ffa757c71513b11ffe1c882fb07ee364c19082871bee07d406a825f0ffe1f0228bced71d1e145c4e985cd1d5e2764385858105f6146434e87491216207c6648621086e15e40788eb28a2f3b5c74782fb0a32145c5a385c70b9a287c0fd85810e1615cc21b8ed91156319a76fc5810e161cb228bc2fb0a5a154c63e85cd126e26740fd871511ce2da45b688d90c32186c18f8323013e19a433584070736145c3cf4edd83f63b6276bce8f13de277476b8a35122e0e445b68835120e0b8c5928a309db71a3c64c4ed996d22db430d8ceb06453b5e75489dc9dab1a745284ed38a262362768c217042a291a767c39106413b3627786049d9706fc3034ec9836e1eac4224399873207de0fb831e9d8f21344224ec585c623ca0a1c5150a26050c5234ec38a0a3ac2760cacd0e913afe5578b809d7b1e4c4884ebb9216207c6114eb985c60fda75bc32106d231d41fc81630136062475ac14901aa1efc3eb4eb387aa0d1a758c69d15953abe34e8d549d5b1a745084eab8e2a287a1ebc3d907ae29b2754ca91122d3a3e7358e8f143227445a389e29d33045c3034e8f9d1e3a62753c0d50f061f02747c50d1d1e27bc1e28b811d4b242c74dc3010fb93a3e28682fb1d363a3a751c7bf0f453a8604680890c153a7e17c88d8933f267c009800f002221a273bce77143d3a7617188ea9d3714347434e999446274c5a389e49d133a244ee4e978e121daa74ac18b0142058c0a34e938cd6237a736c6051cda2242748c7c70f5d3a3e4ee8e8d91b2242471a4e8b91b22422744c5071d0f0bec742c6f91032245a741c4290a613a0647388ed11ca2a2452e830112a139fe2e489f29cfb27942e489e29cf7280c2e48a009cf3141446c4e778e260bec7394b47878a2d1c48b4e758faa2912739c8d911cd39c6286855e9cdf1c5c4728e6d95d238d248bc391122d39ae73585cd0ba6283a735ca190b92288a734c3010689399e13386589ccb17d42fb80129cc7137427384729cc30f041cb83f69cbf09d46744e5d89ee13d45364e5b88b611843774e599132222c38b8b2f1861395e07c85629cab0b3416881ea9ca709d470486569ca3382432a4e4f8102138c726c65d11ea09da725c4e709c6107a724c03f007615e2723c1ad0221391627384469c87185c720c667145538fe5158a311c7b1a3c31c4e3b8352057271cc6670c2d38de3388667144938d61ea874c988b31144ee4e3389d617fc718c07d0d7938be27586bd1c5b01f430045fd8c220c3438345f98bfa01fc2fc4e2b80f601dc3004e298dae1b7c32a4e278a3a183c3834e23886611b26f3c42f08d92a3e0d6811293070c3438381df066525fe19a833b061a08224bdc0f9137d25de3078611003525ce4b785c30a8d25be2a681810a8d24e6187851f0e0d21ee43d85bb127125ae14a865692cf039c0984963881e10c44a44925802a0c3c492495f873a)) (q (ReplayFast.packedGroup 6 0x44009803a9fab17845c94fd3805200b42a845e58bca2e4a7e8c4210a8d3f3e283859c9f9b1a345b54fcb81822a427e4c0cf15213f1e0e7828304bd3ee67dc88fe96b324245ac401f8042007c3c78ad71e72247a7e2c6710d913f0e47b882d0b353f0640289029f7f14144e74ca983f632a27decc29172a322a7ddca7b0fb53ee646886c89e3b023478e4fab806e00cc2b04f738f561e5c0214f3380a221aa149cf3313de3eac14983c51eea17342e989e513c62cdc4818b2d0f263dca7bac3c51eea1d327dbcfb11f661e7c7dac6770e713ece1d0873c9f630e7c7d7c6790e75330e43f887319863bda7d6c87310fe227c6408e991ded3eae79989ec9f5307041fe4fa5842a188a79ac5b31f02153a799c1ef1e6a3cca7cecd050c113d463bf81b905b22912799c1ef146d241e17189069e4f1e6c3d14f1b83820352774c2fb11ad3a2627b84a90d912d1e28c857f0a8d2a0e04c81028a2f07b454142b98b06152a0f7c2fb168e0e740f7898912b2145c4e78d4711fa23dc409882715d20f147a8836906ce1d34578874b03260ae452287d51e653046596881c83df2d1c1ce829305f6145c1e28f511d12351c47e88f71206207c4138ae90f260da43a68af10e96064c60881ef0116241a744cf511e36280a0f7c2fb11ee209c1b382b906d223f44098f9d0f4a29143ec8f290a163c840a481ef1e4d2e2e5c583208a2f2d1c1ce82fb0a5a3a242e685d9078a3e947748d4711fa23dc40988270642145c1b44fa59f4a351a7d3c5190a3639aa7d2c9031f471e4c7b84e898a5a0f147a88e890e993e86287855c9f3f2cb458d4f9d8042008c1924f1d81161b3273bcd471a0a181273ac08d1cb92d1e4ed829305f639dc4be89ad14160f141c88399138e2d1c2e685d90bae174c5108a171e3a148438585891dda39d45288b1b10522d2a6e7c5891b9d3e6e0788ef69f3314142ae4f6b909e10f273bc2fb0a5a39dc4be8947144217341e283910e9a242c4848911102620a43c98d9306420da47c781ef027e05147b54f97905a22427b5c0d50f763b4c3bc4f4d89b6140273bc2930a5a16541e28e89135a25f428d852d05f61d345c08af10b8e176450b870b0b022d940788f4d138e0d1c58d8f1d14ba20a44198e769e9b1d342ec8af10e9626b44be859505f60e447c78f6b106e20d4409882907360c847a683669f2b38ec2db4f839f0616c2149c77305253e4e14c86569f2303446404f8f878a3e361c88c749f1718443834f89827e16727c3c69d14513e160d480be9f0706a42db4f8182e602bc0754f7982e6153a7b5c2fb072231d41b48f15905220d2754c21904612d2e17d832106d20d9c0648193169531de38a88e514ba308a608c033006a0d321cdc2fb073630421ccc2fb1e290a4e149839913de3aa47ba8c769d530e644f789cb1ed6242c40f8ea8850b0e7c39d828506cd3dae1cc829313de3de47b589b71eff2cdc48187931edd3ace1808eb29edf0f147b84f6b87aa38d45288bc91ed6278c5968f6e9ef30e647bc89ee9efb037c0c24f7b894e29b27bcc9eb13960c041ea8a618432298263bcc7713c93dde7ba8c769ed71cf439c839f07423daa7bacc8f12113dce7b789b71ee30e5c63a4f6f8e1614842c4830116353db64c7800f002600444434f6b8bae17644c6895d124e1a94522867b0efd3da60fc867d0c313d9e4738c8f965a2cda1ccc2931e6a0e646474f658a3215327b1c17d026d3d462e68f509ec3228c3a64f59893e18121ccc3990b2a0a4c1e08f591ebf20644818d469ebb1e1c3ec83471eb7064405081489eb33ba417d839d0642351c47e88f71206207c413879306d231d404d80d50f761f4c1a3819102913d5e0cc85d114892a4654883209eab00444414f5380222262774c2fb073a3ba278dc2fb073a3c6c774c3af11fa23dc40988271dd13c6e78d8f518e9a3d3e7a389089e3725944ca859505f6174c6a38f4f14022cb478d89ba9e9f175c2ec82fb073a351c47e88f71026209c574832106d20d9c3a58f4d81862d2a7a5cea301a93d2638a88e71e8f2cb46a34f4592023d0e44f86069e83290439d4f3f813214442af4f3d8d3a289a79dc5810b1e26f23c8c021003e1e4408d4f39902e2d9c08d4f378a2202842af439985260e6479ac93d13b93cae0c68606927b351c47e881312790e6614983c507313ca617d8f2c9d5f1f4c3cf439985f60e746a388f7104e2ba41b3874b0e9a0ae47578d4711ee2ba43a685d70bb21d2c1ce82fb104e0d9c15c83691202227c47e881310e62cb42ca87cf1e620e644c489590f4a29143ec814901a20c9429a81cf1e413c9e0688324873321cc798874d0bb21d2c15c8b8110260bec6c98eed07320c840f780cf1e523c6c7954eaf8bb2351c47e8b5b1e4e3aba799c2fb1dda0c8406481489e63142c06485349e4f351c47e88730f9e240444f88f715d22d6c40982fb073a1c5c6c98eed07320c844bc89a903de03247934f2f95121f6a796c7dd11f92d0e2f28b4296af17945ab8b929e5725a44cc8f269e5326144aa8f2788463c0e2eb8f0285270a4c4f64f258f5629147908bed0a6210a4213879f018e1df2786c83f14891ffe2e98ef685270bec14987ff146e3c344e383c51e293c8e5fa8f218a12142c3be4f1f8b0a15da211c7ab0f5e1e04211879e9e1b276c17d85951e1a28cc1e289171e3b) (ReplayFast.packedGroup 6 0x9cc32e4d7b903e35ea854c2d307d5429e13983df071942963ee8836a1470e9c1e582f912162444850c813103e1e4c18f83450456427284fc6a50ea142761d383f6a1370f1c10f83449d6f0e9475b5099836604ba605c3c11815020e16680830d6609e284bc55305f2254c006800b001203c408981a5068e06ac1e09095870e21b20cfc19f0225424e2138780a1230ef41c34f7b8012002c0068f7b1179423e2e48c889ef700340058009211e226438b88f10f2623bc44f88e716da2cb40e082f9074e37fc18f8c75183e0f1c1e481c11236245400e8cb10e8618342648f7aa11f0be4006800b001222f4845908f1189422e1d3908aa11f162c02e508d8c5a0d5a845c0cf21130c84409908791fa2eca7e9c6710e85017602c802d005201742a68fd30a36170a842c62b20710f761ee8347032e1d32841c09b028d42061ee80f5068d328638b8ca10ac141fe28d854e905f1e1c417507d90461f846444da98a3236a283dc67b0e7141e62028480a0ef32bc1c350758dfa1d9a795c5d51e5541ce080855ea0e329741a4506f8be616c2836ccaf0671417e006800b0012141c282905e963f1a3c58f4ef58b8e1dba700c3c31de90f661ec8e0082d70ff40b583f6a0d7129464a5069a0ce0fe40b48c80a0cf05b464050658b0e15da831c6730efd0fc6477889f11da234436683f10c1941860dc8606a0bf234c2f688689c0b0b6c70286caa0bb0e5c39d505b873a353282cc1fd07460c7a815c21d0689254e4a988e7165a40aa82bc2730cad40ae004800b001a22f45d9902aa0ab0f2c1a2505395d22f0a828cbb31179254e006800b0012254c819c71311312c4e38a8b1311c940a60fd8c729b2f06bc0d4838896ab07045aa83f892a740a4494830b1b2e254c02d805907753d3677387e58fca07fa6cbcd970b0a365c7a6872720662c944a05033a05224a4006800b00120d44441830b125a3ff445e4f4d9b2e1bfc396902912520c2c49683c1001a002c00482f70e0a3d343b888bd129a2c6c5969032a05300340058009205222f2827c0590052009c09b8133021207127f2c2e304323f94311487790ee14ea826c3550e61412e171822ca0931fdc1718219045940a617b800d0016002481486310c56220c00d8fff8ce23ffa814d029102623f481950299b2e40a449886ff05ee003400580092092033c49085890e660d5444183a71225412617b8d6c92b7256c1904c8d8a0a033c6468c88a08f197c579504586a62482821c137026641060cf81c49e9b00b4013805d08e23d3423a4d979b2e1c1402c805d0b8a162c6d4503f838240f61d3860d1a0a1d0a81dc671003540e67f3801aa06f034481ac429084e2992815cb372055365e004800b001a22f449a87051b2e24c428282f71e5a40ce006800b00122cdc436830b1766221a818c705038a067481385b2a05f138c2db502d8b2204ba815c929061621b2814c7050b0236a2813c1a30389409633e83a90e85408e0fe8618a0430d4c80bc0e70669404e2b08d699ad21892801c62b08e93dce20b84db088d3d0621c843b148d3ce62838bf491f3054c2db44d1992a2832205c3a711f106ee51b900308420be43858a191ee60d544e483a72026102c190881514f6185c51b8f390e16286480184211ee60d544e480f905f20e9c809840b0642203c52e8fdd16da20d40fe82291362252c33d81bb0e16286480184211ee608a402284d09e7319c47a04881881a111a268c70b1432400c2108f7306aa272407c82f9074e3ce4190440b83fa07d407c83a705f226c44c0894b0196030c80b8901104622c43a18fdd068e19ec1e487a30efe1e04522850f0872188426884d7081622042b2501781f226c44c0894b202e407e3a1901d91fa228430b501b8a1a1f7280cc5d11cad405e3f0867b0f461e7c3c0850f087215943db84cf1fe6405646c881ca02728dc1d3842120170be457a831e83770e9c3cc879b0efe202c0dd82e507fd3dce17c89b11302277410c81fb0c3622744538ab714ba1fdc6228623069208bc21d8e05020203e47b9500385f21c8438f8a3720060d544ee821903f60e9c18f88150fea2a24579865f0ce208b43118a3105ae1a343765009a0123112801c6fd0e462724801870b143203e417c83170e4228dc806880f2016297450683470a9a25bc1df8f81201e40461e089fea01f1bfc1c3838d05320ef2806c2f91ad9402e282880f102e2ad45b385610236402621b804108e1401e1c3829907193d0617c87230dfa40044ee835513920e9c7a086170842400c1908813200b23f452750038182033c2a68a0ca0030be47ffc3a715e53ff61cb8e9c95b71b2456d8714964332a410c8b20856b0ad40e9825c9ff707ec62d4fd18e023f4430b4ff987960be46bf8a4c9fef32645b488cc9feb0eac0dd83fe9fe70d1c7ee83c90f553fc6250842a9f773eec30b4fef85fa1f72531c1f514c50eb61d68fed8cfa1cea7f5c2fd11b13f9e33886951fd61d2c7f386211156332459688cf0e760fbc3654fe78ce23fa47f34fe1806e3f827f3c6951fd61d2426980370e963f9c0cc86711e3a1e244298be909a6100c2e9843c9fd719c45394fe99a5a23327f0c77f1fc13f9e34a867105760ac45c18fe591521b2a7f1c1a502193f862698fdf833229127eec34705760d227edc0c305fe0c827ecc04708e139363818e4c9faf)))) (q (q (ReplayFast.packedGroup 6 0x43d6450861aa1e736c44fe461f804a008c30f50f180b20c0c3c050ef81c203a40af502f8a3640bc5ee4ba381a23b2c5d18c809087120c42187d8a1db261c0088013001e2212875c2f91b3143a617c83449ee711d47b98470a1cf05fc07550e58d1e279a871c9cb13d23a744ef50e1984627ca86fc337016636e27d0c4031f413f5e039807100ea140c28d855d0b92267a004c0091fad3bae0048eea9ca700247294e5f8012397a03cc00900f138ae0048e2a9ca30024728487b801221ea03bc00900ed00ee004803a80f7002403d403d801200f2724c0091c9100fe004803e99d300246744e09801238226dcc0091b710196004806494df002453750dd929e2464791c0cf0382426408f8f230f32011286dc18302ee0e2286ccadd1851435e2ee8748a1ab163407550d38842185a868c58d025d433e2578498a19b0a7c17850cb85ae0932864c17502b9431e6588884a18b0a5c13b4b1585f22c527efc4c91fbd430e17190c19f52221285fc33506720d4410450bd8a0211b285dc5d30c09298e214842714c542e65678439090a1eda85ad0b321623c3c85a50b78ac2134c2af50b18c32237c85850b59da22914116828b0efd3c3e10b8f0f0c45063e07b855f031e0462859c1f9216307c453250af8a0a14dc0fd9099084e0c8c19382ff20ce18643c082910f4542962ee8b44a13307d417e8322a12f03e408c4f5f9ebe2aea84ac3a303fa0c9a848c50d0b92157282fc2dd03f208b2828c8d11931413e35487689ef714347bd504589de0b5c377503389de11ba816c43715c53dee2ee855e9ecb33245c14f07a1161bdc5fa4e798c0e34145d94e73879e29b26fbc5dd0e9936a61d38b549abb14342e4855e98af14142b049538b6225362758654928b1acc2f8876e928306340c7874c926b1dbc36b876a92531a3c17183a71b812486596883492370aec15783f680b30c1428588d88057070465880298c1a132427c401d8382003601683f880170efc1fc40098012002c006801d125222f44a98029005601644a683cb066e0ce41c7873d11fa240c5ad87930e2a0fe44a281c120890166004800b001a22f4004800d001600744948953005200ac48d88fd1202240c5ad889f0f261c544a28709066e0ce41a88353071e220c44288f303820b8c1fc860712820efc02c491b803a24a44a98029005641b202ec4270a6101662e387710ed500b65958834804f141c29a401d803a25341e58027005a0164488879300b900b60168935003a2534482c81f00b7242c5dc4059805a24d400e8bb91299009e0168935003a2534006800b0012009c44c8717120a2392013cf7b0b22248200ec02d1ef6248418b8029004e00340058009003a21b448d8d5d00b20f846d440599bee0c5c004800d00160074436891b1aba3dec4908029004e016c09780590259016e6fb8009001a002c00e886d062e069462b40598e12254c02d80590e521dac0d490909bef0c5c004800d00160074436891b1aba00b47bd89210052009c6d4c113205935764a9805b00b207140d08da892370024006800b003a21b47bd8921062e254c02d80590052009c44c871711ca23c452e8793123601741df8d5d025e07146d4c19d21213576004800d0016226401689350e2e239452e831700b601641de909680bb3dec49082f900b200a4013834701e2017409741f7874607da621c3df07092b1e1d1831f12630a1c1fb491b805a246c17c8935001a002c00488990e2e239c73c89308f671ecc1d1826092373dec2c6892080bb06cc0e281a1033a310a00ecf7b124200340058009003a23142c68009001a002c00e805d118900761e0802d126a3dec49082f90052009c006800b0012141400e88bd11d2429407890991815245674e801a803b3dec490801d0e2e16444a2401d9ef624842c8839111ce2db46c9802d126a0f044728a5d1cd2073460e82f91d6e23c43c98ab50a0a246c48a800d00160074004889907ee0a1c6fb8f090ba22b1a016cf7b1242161c016492d8d521dda016cf7b124200b408483170052009c006800b001204bc0d981a1033a24b46058c5710d924b60168f7b124204240138029025e0684004800d0016067418b8835165a315c4968d471179315e4a9805b00b24242621c953001a002c00483f918160e3c84a45679d162e12041c5831ec900b67bd8921001a002c004802d18862312016c02d129a0f2c7bd80830012002c006802d129a0f2c02c81c51ef6248417c8029004e04bc0788347103a207c412890b11e21d342e385cd10d214848198b691ef6248482782f9001a002c004870b06aa15cc441843711b207ec6ae8ab88107154c49082f912362454006800b0012162444c87171e0e23945748a5d1c061d2c5788e90805b3dec49080830012003400582f9005a16242c1889912621c5c82f8e72805b3dec4908059038a020c2b3802d00521534498808320be0024006800b05f21f742b5c8fd20a1159e01480270ace15ac0974c438b0636a21a1c4d30c41020e3868059038a3dec490831700b600340058009117a0ef404183430b122fec44c43439ef6248417c8029004e00340058009209e04bc0788343188622621a1c3a71ef62484006800b00120d544418bb305f223f44818813103e1e4c18f8c570685020e4a9805b001a002c00483bf078221b41c280830edd42b669c8834a157) (q (ReplayFast.packedGroup 6 0x1cc03880750a0e1ce44cf86670b66268c8a38de894b3199c30c40b98172261c1fa87010a96265c5b089ab14b2266c282871717da239c0678af9165a263c2988c0507ea41b42108095011e10642364a5996c226ac58486fb17ee0fd43808573083215dc05c89870a96265c039807100ea2be45968c0510c202d42d9899f0a0e1ce45fa8667131e451c4d140b997ee02441fa87010a96265c5b089ab0df6023c09780f101721c5c4738b2d14b2266c2b9841910c230163088c4694b32d844d5871711ce2be42828ca12232325205cc3f516c226ac083899b14b202e21facbf716c226ac039807100aa01d41fa86110c1e2184389809711ce2be45968b6d18263db41068c05227a265c83d8cf51336161c4c380cf004e267c8a1899305f63c5e1ce832099eb2d844d5871311ce2be464080cf16c226ac38988e715f22cb41d68c8101a2141447687f5129e021448c9101084e298c67a8f17131544065b491010c3544f603a807300e2304c7b6805507ea18441068c0516c226ac38988e70c1e21845fb87010a9e02bc5ee899f0afe266c2868e9e980b2d844d5871311da2a244738b69012a024c04784210c2e186c230865f0ce207ec4d3898b180a1bba609cb6113560fd438988e515d2239c57c8b690c1e18444308701012a024c89e91470a9e108430b84610afe197c338899b134e1bbc34686a91825451e307861120db21845b089ab0e26239c57c913d165a1c0c02a80572272451c104906ca29319c44d3514796c226ac38988e715f244f4596870319ea07b483651438e0229f267acb6113561c4c4768a8911ce2da404a8093011e2d2463989a70cbe18bc2378cf50ddd44f65fb870100e601c403a80c1015e03842d98997004e267a89bcb2d075d33f6113824887eb2d844d589a307ea199c6394bf799fa26cc2e38cc516c22fda67ecb6113561c4c4738b2d1a422d844d5913d2286269c89b862f1316171c3809147132e151c2c68cfca28f2d844d585c7010a01cc038891900ea1c4c47388ed11ca23bc5b48af915122ad444f8f690c0a181c8a3899f0bda266c2828c8120d62b3c0b48f339e6613e28a3cb6113561c4c477889f0c0a239c41e8b2d16b6021448c85070e7236ec5e2859b09521dfc262914590ca13e28a1cb611a4e26aa8a0c421227f19c45f4513d882610845b089ab0e02015c89c913d134e44dc31784611316152c38988e716d2185c30d866703f6268c4c7861101c2218289ecb611356108489dc671160144de04a80930dde1d6437a4cdf8f263b125fec66317f931a647e8cc90c412d865b0858b19be269c5b08095011e015c89c85850c5631a266fc6c119be26bc3388fe71366266c5b08095011e015c2c59139226e31a6634841908dd44de5b08591130e1e2c38086fb00e601c403a872b0e4a18c44c5913b194a171c2e48767133e1aec32685b099bf16145b04bbb8e521c941294b618e021e2c5dd89970a8e104c5b089a70a961084039807100ea337c308886101c23db44d786710c2e362653d88ff149d337e5b089a70e021e2c5dd89970a8e108437d89a30cc21a3c4d78e3914f62da447f88cd149e32644c78b5113152d8602b87010f162eec4cb8547082618ac5b08771136626bc2a58095012601cc02a80751b1244dc89e88610c221a2466f513d935e01cc038807501b603844c38f6d03820e9c52683cb12420fe289bc7010df60254049807100ea197c33386ef134619343088861015e02b42db85ff0aed2eee04a808f00ae14b489c8bbb2006269a5ddd13700ae14b489c8b610e060254047805508ea11b43938631086e10644c589af227620d445588cd0c42357c34784f7134618444308209227a29ec47f8743149a2eea89ec09713161c0c4a780851232185c6738427131e42c448e83ab01b23b144c3513b8e062da4596861919ce1d0c0f68bbaa273104c21a51378ce226ba89ac15b0b6d325e113824c985733246354bbb9856263a5b0c9af177626cc5b08fe7134d2d8637d8b6097771bec3968bbb192d34c604a80930cbe199c698512d8d52268a5ddd12d135e1bec398872d0e0601543388bbb131e0d441a9898b130e0b8c6b182190d1a1a3c3b489a3077e18443078fa910c242fc41b883314ba03040708873068a265c899c6f70a692eee4d786fb17761cb2898c671200144be53d88ff149944b64d786fb0e621cb402a8053225a1da43468671077a358e1a88d62a25b0e3c4d786fb0e62015402983bf077a0d441a9898b130e0b8c7d48835165a3f4a895cb6910f944a646c881d14f1449e2868e8b1bed02e62a98091011e01cc03880750a0a2fb4060812f01e2044c2af8d5d017202d42e385b3133d4496048808f00e2448e09b8135015a044a890ca45128213e430545e58ba6253c04289190e26239c47288ef16b62cb4574889f1b761ce45f785e5170219f433d86a51e5629b288fc0e70a954476239888108e9446e2238419082a195288cc4211a7d445e33086388ab31bdc2ac511584ea196a887c337066605fc887511386160ccc888c3b3076a0192887c2a700c944363c488c8a2170f7c13986b50ede1bec32b510984e60e141698656a20f1bfc1c3838d03060a640325105956e1882881c35106a60122880c31d11b143fe17f8a64a1fb012423750fb8a3216042a350f9897e060c0324ee18a263b8287bc30b202d) (ReplayFast.packedGroup 6 0x24c32f8667225a1bba521c9ab148626ba6b1c0e706712b662908ad894871c6c61e8a429a873db469fc3a71a9934c6868854b0a3e14640894c5d87823172059c34f0b1a039c709402b816626bc61e8be7005530f602989b30ce234c44d340b3805629ec47f88ed00a626cc4d7871313561dc46a1402b80a626cc059802b134d30e61e08f70985f1eac5e9c43b2031266e77a8606931f0fe41ff82b105c914f63158d8a805726bc01587710c56014c4d9809501261bcc3548bd2805702cc042891913561c4c47388ef165a227c5f2867d0cf645443bf8865005502ce4d786710c2e10845a481ed0d82014c4d980b9012a023c4cd87770e1202cc383853d1316263c5ddc63108e9263e049808f177514f60fd82e3131e0c2c4c9839711d502ce4d786711692185c4cd86c10eee30bc03a80b3082e111a059c9af0ce22d2430b899b0d821ddc21081ed012a023c039807100ea02cc7b68ce7131618c423740b38e0a0454049808f0a7a262c1a8825304920cdc3928211016634fc3128db911621f847eb453d8382045404a808f05c614f4393846e8a7b1c141998337071e02cc1ff8db9106e14f443f8d3f1fad30be02989b30e121e2c21081ed022a02e404a808f0b0a43ec236847508821c9c318898b03f6263c61e87070a4a36e24cdc99b1356349c4d7499b935e19c430b8b4903da014c4d9807300e201d4384899b1eda339c4c5916b22d237b24cdc05313661c244d786710c2e10845a481ed012a023c8b7898b05c63da40f88c2f0432266c23a846d1ac610dc34686250ed222cc1df87931f51266e2108095011e1614395858b133611bc4cb80f9086e14148094c2f80a626cc38481150e6216142c5899b132e30e42148427071e30bc6408b891fa545be02989b30e1245b61a88deca2d7024c0478631049945a6210805313661c2404a808f00e601d4113823d00321cb42c2844708dd459e2e38cb0a2cb0be41a4516385f223f440f83489faf14647eb899a839b073430c51618cc21b2a8afc66118e53fb62eb8b9285771a943a582bb0c450e7e1cf8feca2bb0be453c5159802e03aa72ecccb0e9d35de687874a9a6f0a2c14883fe9a53129c306428985120b9268cc3cf0e99334e5d98f6c9617199c6188619071e07b419947238cea1e7a363c3cb0d8d145e485887f1ded014e28b898b07961d1404a8093135e014c58586710e46269a615c69118552c2e28b898b07962c2c4d386951857346464c4b0b8a2e262c02983cb0e8a025404987238e461bbc378862b0ee5014e4d7805500ae197c345868900a62faa430c2d90f55014e28b898b0cbe40044c783cb0e4601c4039874507d602540498d370f1601c403980750cbe45344cf874500a60c34430873b11ee2ba45dc8b851336171c38585211aed21861c783971baa264a391c68d0d8f1d2c615890a80a7456432f80b90da6014c61e86c70e3e1c1a029c78b0172014c00b84970b6219742db8d291c760e0c38587068d8f015410480b910c230f44928707123a0ccc4cb870b01820e3c585899a8a2f0254049808f00e61b1c4d38cd30d1a39744d5862d0dde197c4d785170e454566294852710c1453653990dc8a2f0f2c28b912591fa293272ec6c7134e334c34687110e8a18bc72e50dd8b9a2e1272ec09501261dcc3794cd399a635c44d54cd387961d2c36389a70c5a0f2c049808f00e6242c28b8723931e0d4412982510406089a28bc81f10261e2c049808f05f243a43918cd30422265c4cd824d0a2e369a669c093011e0be48748a790422261c1aa82508e47207c4098093011e0be48748211049a09440f6835519a6261a363c3cb012a024c04786c70d2a35c44d5870b1336174c3a7890b19922e1c5c18437042218c4239872304a11b1e36387b513551b1e8ac91250d8e261c1aa858916a2453a363d12522b2265c1e5894f010a24640e086c70bb2437441b889507f20ff414482db0c1a39741d2914ca1bb204c3e68873045243748a6c6310b0a2bdc4c746c7838208a41e5808512322d14485890f1222228440f889f0f263b2c30583f907fa13dc27a82890d8e45343d190810fd22372892d159132e266c2e98505224a261c644915b90fe016a892c3550b2244928acc78b079602e404a808f00e601c402980750b162d443188f6d08e61ccc17c843706aa261c8ac899b0a32369c07580b10e0d45662e98a791976395a8abc15b17b945563a69153832a157a8a8c3ab0e79428e8518b84a29f02440478053026e04d405680eea29b253c04289190f430b6c3d0514b8cf20b8436551478a0a2f128a1c5270e0d44f621c90f096872ad45748b4294fb14a453e5119879a1a943a54c13892e304a6bbc0b90b661c1c1858d76a2031c1429280ed067141b61d483f69bd30c2c19c4d758992135c3644d67879629e267ac4970b6133be17183fe9937326c38c4c478d7a195a609c1cb10c1301620c844696c307340ff45e585160fda05cc0b9135d16a632f8b0087eb0efc63a40b996c226ac05c85a90bca1c4c4d988e7165a0fd439c4bf782b60e2a1fac0b90ce2269c6ba8d3081732d844d58add0e020fd460289970a8e2fdc209842101721bec039807100ea186c30b86710cce269c4d1861110c202b407085771eda359c0fd8cee961b2c340134c05817203045b089ab17da2d844d580b917ee14b45a988fd0e02))) (q (q (ReplayFast.packedGroup 6 0x86483189fd061643dc1998a0b03da08b43f887ef16d22adc52e86190c3618941a286730cea100c8ecd0f10f45418e60a83f702d639a41c9882111a22a24312862309aa1a6473a8a4520c61b3a8ebc74f23ab332c3114e5d8d2a39745c151d38b7616da8e8c65b0caa0b3413b51cf80560044007801310d9471632a91c50cb1473637d87610ca9472e1e08d4ea3931ef43e251c780561aa472886590ed2471630891c3859609da8e0c18106693e163818701035a3e128dfc4e1082a126209ec019092609e2055c77f0efa031c09e80aaa37b0c4c1888886a2df06948b751bb82a60e2a8dcc4430ae546de8db89e89a6318bc69851b79fce27b28dacbe320b92d8610c8b60a3670ea417083f69c0b1e7c3d187ab0fd2237470251b18f0a1faa8d7c7f90f3d46b687888d8a10716842cd8193210546ae3578766a353042c03b51a7835602fa8d2c5d30a0a242c484890f10e621fc596889f192a32042ae87390e7a42ec214816d087619f479951a38056091402451a186aa384a8cfc3d506020d328cec10500ed466e14989dea3331ce4451c8a31709465e14a82eea32b029c0a351938a0a141c4f185ed13c946460dc8e749a17095431d43a194a2228c82e416f9a162fca0a2cbf311fe22ec5538aa511ee20b446888fd11422404333913f1876186436486cb084e073c14184f5055a39d452287fb107e3c843be8aad090205140638f890742180c0b7518f85460e128c6c9ef23171a744f35189965a41728c3c69d0d8d461618089dea30712c424d51818ce245fe282917d9e5a1ce28bdc9f9226227328bcc1fb1399438e4ef839721c545de0d583e2a2eb16e42d8817702b945ce02f85c4a2e319c44fc516f816a0572775c02b0ed63bac3b3516b936e30e44ef40098056003c0045169a27e281a872d0e513d1453e0f6821105ae092a8a4c26f070944b688a85b90b6205dc25b85c4a22b13642568500a2030ee42dc85b102ee12ec2e250eb821215da797cf2f1a012f3e0e08bcf17e943160e281c702f2011c09950b382fe0ef23d9c2f90a0a43ac37c87db11b2366421d843910322a2443e83c1078e0f2477b87af00de03fc52487811002188c0fa868f0f660c7a6ccc5051b321be421d8439104a353a7ffc5f50d661d9a7f8c2d30d753f8e17c80f9019e070453c8c3502311cd64ed8735138d3f7e01580110026003c45e4fad88e211cc25a84349e830b141284eeb83562a7a768c1ed1691393e21084709bdb284c7ff89d09a63011c1284d1385a2268a688d08b1379268e01589a299fb199c3388a110d52284a0f7c31703dd33ee28c9100991b0be464646b98cd6408a35bc02b02e601922e0c6b701021ae22dfc5bf00c2170261ec0232165298e0118a62984b00dc7a041ef8e8a07ba609c0351da1258e209896297d713ac7274b7d811a3f7a5bdc61122292dce2028ff083771c240dd49b383ba43124d7c0b51fc5136e23884db08e926ae06d80be934f00ac5bd49a380223baa4cbca0b146e1ffc50b49938232262e3e88878930f2e4467c494f8ba21572483c3d51cd11e2e0e080f916e604622b6c3a719f10f5e1e5821921d10cae1888706825b06e461240b996fa42ea04ac70d0a321c1a049cfb307ad024647e8fad120102161ce895a80eb0e5c483407387962abc5c2407181ce0d3c19b4057873a1cea02ac3cb21d1014e2ac8c88805701cc03880750056261c042812d00aa34447b6805711fa1e2c0428053136626ac384802b130e023e1aa8dc680af01d403980710056261c04280551a223db402989b3132e0caa02ac053136602144d587090056261c4a783530e6633ec4d7812d17ce253c4d7812d1fd2021402989b306561dc44d38709135600ac4c383530122023c09a805500ae1a2c09680930172025403a8c990d1a1a3c30b89a3084211b4383856d2235253e04289af135604b4015898700e601c403a89931ed91e2e7fd898a865701d4039807106563db44d7812d010a1e2c015898713562fac4a782f901820e9c4ad4beb935e02144d5807500e601c41958f6d025a00ac4c38993a29e0d54800898a8657014c4d980850e1200ac4c381e38b222f02096c12d187a26ba096c08500a626cc3b89149135d024e04280531366024c4d78671187a1dc44d3409383c60c34096832b0126262c185899300a626cc04287090056261c4d58bc10ee226bc4d38a43872e41744908906935700ac4c38591010904b60158987010a078c1a9830f0122023c038812d026e162408941e3810a014c4d989af13561dc44d3867103c526ae4d78c3d03c701d403980711eda0bdc02a83a703c6264c188820d01262bcc4c54093810a00ac4c38093011e01cc1aa8cfc83c70e9c17b80850056261c049808f00e6417447e8813122e0c7c4c581ed06aa09240f18226932f1dc44d78a4f134d20be0ee8208876320bc1d8494f8122023c0388d30810b290c04286c10eed021668989a7135e44b404249198b1a152a042ca4317d619f433d8667134602e46f68e2913561c6c4738085165a1b5c36f865700aa1cf459b838f132609d41858209067102165968af90056261c4a7808500e601c448c80750182039c06c899722a214d4013879f1dce304c4cf512d935e269c3178dec9a2726bc039807100ea3db41d38d129faf09d432b4ded9bda2faa77aca4d1ed937b602989b3012a) (ReplayFast.packedGroup 6 0x11943178d5700ca07142a58ced22463e041029112a56f28d45e28a0ca5674acc4f752b5803208e41dc9295250f17c43579286a56728d44ee92b183f62b7a957c2ef0ee61bc2912c35124494ab61a88332a557276c4f6881985f22062953d2a3254e4aa651b85d3142d4a9e7f392a593ba44c44f752a39462174c50952a185e60aa262cca3118b22892632ca2f146e285c51486610c2e2e54632529f844a07aa94eca3718b228a2268c4d114314a6e5168a2717fa282294ccb7b0b8213b211cc23925294a5e2e98a14a52b020403f83eaa4672e5430b5051945e28dc7de8a2890eb284c6148a10847317c411c87090622005443a902f0a360e041ba81530b621c1c24384e503be1d9c318923290eb00642f882390e120c4404083bf084210d41dc806316f616c42da92870c621c0428183810eb608940f581ed041e078c43a8a2f1452276c330861720a2418a43ace370d1a4a4443a89bb139e185c949d22720a31e4c45348758a622ff443a905113a94a466c88a06a51f0be453052898e2a23c43c9924a847317c411c83750b6a40bc1dc42398be201fc1df87770c66119411c846125124a3a11cc5f1062240bc28d84330702054c2d8806509ca08043b382a90df608e40f5528f803200542108435077244040308b7b0a4207140778113025e102e610928b08164a369428a32881738dc205528b903a239c38989c522ba2852610cc2113d54a261018311077244042da870107020ccc11e81eaa50f16c428d8435096a11342765285945e43645144c2193d243644f3457180c2004c00781770e2e239c5968571166e441c436457187c6004c00781830e2e239c5968af902ee017c0b08061005e217441886ff220e0e2c13c857124921c3446992850b7a231464a871711ce2be4640850511ca2ad4596873d0e722ecc1d484a90f461efc8d68003080630840695285893234848e6457180be1bfc0c18177071609e40309107077e239457488e7165a004c37d87390e961d3432f868d0b8e195424c874500c21bf40a985b307d6441a2b4c1530e161bfc29085b30bde15c42b4800f1ea64a141f58386a50b003c01c838f222205ec0bf8f6d0a9604bc17c88c51f9243b2941c4bf0ca93946032848f1ca14a0618586570d0238248ddd111237549fe0d581a5071949f60d280b5022549ee2de8da6845f07ec1174cf58a4e33d21e9c3d107a6291293cc21724ef1a8431152498022492293ac67118e5014e43e881d00a549ce28d902f1b3e16da91bd23706713f2e7e5854ea4e332542988507141d49be03e807f0d7549b618488d6a4d71c0c19b526999fa160e2c1911ea4cf039c0415191a3220ff2932c3b908dd498e08380bea4c30e7402b925f9f820da292ec79f24b71f4c0a35259873a37ea8dcc57f2371495e406898ea4ab07d43bc52538a9a25bc0755251892e1952925c3a707f1491e923924aa49f21443d1524d858a1bc2925c1af09d60b4c924c00f00262232923c4eb035e0b4c00852458de61bac15082eea4871fa43d15241892e474291fc2e31b8148f6009800f0022234a91dc7770ed500b61cb802d1ee10bc6128824f053a0bc2732ce650a4615f291cc6ad05d61bba91bc30f061a223291ac505194115ee07183348aeb15d42bd5233810201fc032815f092a48c41798685055148c637386df055148be6d390fb02fe12f4032522ba45616ca916c51b17ba48ae2d88153091e0192914c70b0b02354a29ec58b0a7909ee14c827a99bb305473a4c598d3a337462c522785c63ea2912c2030665438687089d099fb146450b8cfd1ab627ca138c2710021488e1c2838b07c2057a910c47b14d9487603f8e3099fb33f438b88e515d2146450c851b141e147c28e88d30e0a1c047358b1d0e920efc3468e5f1d5933f628c8a17243a1c5c4738b2d0a32147c28e88d319fa37ce5d88a1299fb1c1491086af0d6233f4008873b07c237ca910c70117e6284490fcd210cad487638b88e7165a146428f851d11a609d4508921b97e6285a90cc333242f33b419c52158d1e284a909cc310cce2a822f2c2910bc924c6146893084270c0c1099054a42309a41c2520f8ed21dac16684eb001d48361c091c2a4171aac356800ea413482430786111105482632a865b059a1aac7aa50f981b62462015c02b21f1440e0159102a20f00ac883510f8056443a889c02b222543f601590fc9ca700ac7294e5f8056397a728c02b1ca100460158010801f00ac00740138056004a732c02b1cc933a60158ce89c1300ac70440498056012254fc02b153d0196015806494df00ac53752078a12142c05e520583fa1864148831ea40700ac2de85bb00c94806382851d0a3e0cdc101803aa3ff039c0bd817d202e1c142a551f181ce47c28fec2a3041947ee15283389ea700ac0098f529b4b00ac2f885f31b4947e638084bd097e153a8fbc3cb146115be2b78e46a3eb0f2c1a351f38a4a0432888c02b222147c680b833723df0a8c8f6c183077547ae15382a5067547a63028ecb1e65479e0dc85d51e8947962b9857d0b0e04327aac02b00263d528f1c4e523c314842dc8ad90b62477e0bb916ea3bb476c2bb85190a4a03b28edc0ad021943de1ef8385059a1dba706c1af1c19206610c81fb0c3622744538a5d0fee20641a2822d07de0c7a831c2e31f52271c1a983f7071e05ac4d6897d128e)) (q (ReplayFast.packedGroup 6 0x4d7e1698a3d00f14d762d885b50e020e0432d4e1b8a52386c007535b834e01dc29485b297d72bac7a9495784720fa44ab930717d60f8a860c013001e2b7c38988e711e22da43c986170ce2006c378862f05ae220c0fd8f6d223e43029acc51b0b664c8c96b4beb84720fa44ab851b08420b4c9729357147a1bec247807908c211342a580ad15822faa99eca3526034c045194beb81c2146c87c82c505960efc99e81ed041618c456f89eb0c362da4945495787724b9c9ab8957257a16c45f584eb2272018c8e249578772255c00985b7086a1c0403191d0a6af0b4c73391c4a6ab2264575888ca6a729f49a8d3330b614d3e00784e3226b14a489a534da47a4d2e8a388c4a4b327ec5138a33145a49644f54cf3861e33ca9a4c63706cd4d1e5148d8313b54d1617d9260a68715f42b98589135d4d0651b8a3315de28ba99fc9fb13d60bec1b4533d81c2037c1db82a900c91e463c8891ea67727dc33189f8a67328ac3318a30a66f4b144f98c8913714cd628185270a5223145e28898997b0bec65e52b5852627fa1f4c3e9256a08e4939815b26660dfc983933507d610bc03c53358a3616c41ef93250ec6004c63853339b3e103c03d532fa2f2277a995c0e100f13af675e8e34a62f02ec03c528d98420be498b928d1c6e498298bc9f713f643644fc52eb869e0cd295ac3e924e6069c991851b25ad2c7e373862f04160edc15443e9963e0fa411c83bf08424c5c95a932b25d64cba998c00f00354cbe1dc8a7d0b62149c996c8bd20722232995c23907d22c7c31592b4a6530bbc37852b5a62e0efc21092b50772108453e85b10a4e4c9e45e88991527222c3898a931c714c5e1dc92e708424c94009800f1fbe222c3338617113a29ec55b88ed0e263d4c3158631003631b47aa4b1f87d20ee411c83bf07be0b2c16293150b6e16c40ad837502a601e4210842d00ca0aa40f68b1f17c24bae31892fe97c3171c98b4b1f8c564baa38ec71d0e0d0fa611c8b1f07724b9c1f483b9264a10844ab8be0a64b17c42d892bd8a4e14a403d4be1a57a16dc009800f1fbe140c462888b17c238e24abc013001e255c21a5317a5ee1d3448588a116b61c4c5138c2914592c7e1dc8239262a16c498b8b1ea64702bc96e4b1f87724c542db85b107ca4c542f68763263618c499189fd1452282c51789db142e0c042828b1ea647108471b80bb2642104c03c53218e0e0bdc98fc6171f7629ec962931d91fe417298dc42125374a6c98cc71311ce4c3e5b4930ea53728245198a150a0a4a6a98bc2c505a61174378875d07c94c56293852900f14c3e59692d3261738dc39c53039c6e1cea980cfe7145948ce7218a369b1327f44f6891713b5102e0308063077508e611c840b260e004498193010472102c983801107be49cc1ba851b1b3e16c42e38153058a0b2c1df842126164c3c98a862d1b1228dc5148a2f0e9a19849194d899c6e3624919874c9b1327bc5188d891c854c5695593110e9a242c989c8a125714c464f789dd1c824002987c43300ca0814154530d8e4e1c744c1530ba602102c28d82391b3e16c42e3930700220f7c1df8421257d4c0611c840b260e4c04008530993ee27546db8e9ca60f06bc0d38bdca60b1dd43984ebd9d7a3dba980d30126071844972530180fa102c28d801524e64b7496b52ef84de07aa96cc3df07c20042205c40b04720efc21083b916f64b640d7801107be4bbc318862b25ff171c7ca92fd8e9a242c450861725f738dc5148661145d4bbe0d7801107be4bba97bca351456436451852ef877e2dec95a52d996f60c441df85b50b6205641c087010022269c1ef81eb03da4bbc318862b1f2a186c97b889d25b228a297ccccb1b054bde30d889d15d23f9c76b8a249f2b277451b8a2b1462390c10c889d156e29aa205c019002a102c3808435077201847ca85b0a5eb1d343a5869525454bce53089b4a5cb0b4c1658656881708e422e846508c20064210843507724b9c03092e500c60044169865508160f92978c9dd146e27fc5158a3105c61a3c1cb8d16a5df2b7c976cb9514694bae2e3861b113a29ec57488ed0e9a4a4638a8a34881700540ae85b500220b1416983bf0eba1d8c2f685b7151e1bc40e28503252203bc107812f0c62102a948c1ed040618cc0f1929113fa28bc514866125d14a4671b92910c2e4ba445389cd13721e4c91352e986023eea972d2e525cf06bc0d385b4a5cb005400889a702ba0b2c2db870503d54b8e96d829325c327fc7f389f8a5bf081403252dd82e6057296dc29313f94b665748ed6a5af11842a552d3a5a628ba96ac2fb17554b4e6148a28847308e4968c08100fe0f8a967c133026a05e407752cd93f227a41cc89c2a597281c2828a12a593281c4f48b3913854b1e2908d56a58b27cc28289f0a58711842268572a5831c4c51352bd8be216d295ac5c7257d08e611c862b25694ae630d8e3913ce07ec4ea52b5a56a08e41df842125724af42e384e316f64afe95d8aeb17294af611c92b52572146c2d8849509ca13642308421077e152c3b986f105ae4aec5ca92bd172a1c5447388e516b62da457492bf1dae28a295fce39210e279a95ec0e7257a1c6a5caca2714663b5c5ca8e38a57b23944788ae90f263b5c7d489c0a57728d451b87131526390a95cd02f02a6146c03f80190be24a1c24384e108c2) (ReplayFast.packedGroup 6 0x4dba1b8c26d0e0e195c36c8370a74f0fac0d581af0ae94e8e901830b22220fa40f68297040a0e2c0ad8adf11314e2e2f692c7153e1eb2945c9eb146634e49455289942e27b48ae89c6a19b08e49cf83ed0b7a0f840e283df2406151423084bb077e1084226846508ba4b1c86682a3052e4e8c9c586330402090c9b681371c2a43b40078f6d1fbe07049448898a7170a5c151830b040e4e2a9d1c62f27460c2c9c5c33507160d7493e90d0a19b4b1c1f083df077e0fa49c593a30c664db41368e19044e385400780091fbe04bc86688989c2b17c43598e14a19b1c0c1ad87170492239c8668b690716056c6a28976a74718bc9558359026e4e8c1368e190d52196424a93a5801e3db47aa928f11314e2e1f083df077e4e949b6826d1c32195c359800f00123db47ef8899074e04bc9c553a58c5e4aac1ac8137274609b43548656a7474e8450a89eb138a03e447453a18e26239c5b492b8a58f17b496343e986160fa29cfcbd504714e76972826d0cae196c24a86bca7370e042dc539983560022494c66312510dc61be837105514e5e2d2865509d61af25f7cbef13e54e563879382a727438c4f653918b4a1d9432a538f93f6351c4f55379966e4de29c6c3151ade2ccc007538b96aa43b29b4c52726d14e0e38385fd061e01da9b4c017092e4da299dd38326761ce29c4ca0b0a0a285a9c3c6ff061a0c3c72453859416325450b53839a8e4e064f4878d13cd21de4fd89eb073a21da974c87316b64ba243bca0913f627144f580cf05f621da9bfc8fd11ee2d6c57487130e9628d29bec18103060ce29bdc2d30ecd4de64f892c517894dde0f58078a6d727c450681ef13c12fae275801287db2fac11c83ed0b4a4d5c0d783e287db0fb41f252f3913236a445e4e1984d600443088e18a1870a4c4fd875ba65e2b7a1f6c23917d6430c217854508ca11841f692f30eb547369b586b3002247329b5ce151df247367ef800f113236a6693801a8eb7146c6d487090c624734169875b07c645dc39881a1034e04bc1ab85b90bfa193449c8076a39b1c2490185bd0a360efc77c87670e4e47340d581a700ee02fc492870305ee195c12a936b26eb27f44f6937187224dca9b5d0e322f60e746a38fc106cd47360e283e3026e4b949ab807902221c0c2d580be9b53480c28d83bf0eee4734169876107c645dc0d081a7025e16e43268da9127217f403b4da99b5227f451989ed138e0e445aa4da9a6d626e44fd8da913bd4dae1cb873d26d62cb494589eaa39b3be43b386fb0dfe473497285ab07c645dc9b7c0bf00ed4bce11c8beb08ba119423083ed097610843548a3d086a146c2a292031df21aa454e862f077e4dbc1f191770342069c0978077017e0bdc63b928d984623f4946871525e6239452e8a7921c14dbe31786a9077e0b2c16292e50de21c0c3088b1f184623f49b78c7793fa28cc63b89daa6df1cf41c7833903da186c53d88ed0e2a4a3659b89fa9847207c5ad871513f6308c4ec43ed889a14841f6870d0bda11842b943ed97d608e494681af0b4a4d5c1f6528d8a422fac22684610ae615d437d81ab25ca0fb2926c2d324992fae1f2823917d6480c29f85450b7a146c210928d035e1d743b285ed0ec617c422e936f26e2004c0078fdf002218ac89f801aa6e31cc416582c50de20714217842108ca18c49b8861303be0aa41c790c126e727f45178e9d13b54dc63839373127202dc9b8537380f2044c1869371825e0d5a9b7c5f10eca1d740d7936f15273f7c6d280130022003c549536f858a1bc49b6528d97d6146c9b3928d07c54db698c935ea6d71c4c4738b2d0e7a2d544e3536992ae16e29b3c07f034e367c2dc528d84722fac22e92030b7a146c210808100fa0b4c16582c51b3e16e409c815d01760efc3ab87090de218cc946820705520e3c9b2d35526bf28cc89f8a2ca6ab4bec990c7171a9a239c5b492d2a5fb229453d8b0511da4ba63898a09192a28525f5c239097644e45ea845d077210845f592e90b8e0efc95f862b0c624bf497852bf8b8e0efc95f52e98472430e1dc8bd5002e255c29385b8a1834bec5f450859416285c8a38a3297d7005c4ab85270b7206bc3ae87650bda1d8c2f88013058a1bc497d932113fa282c50b850525d1255e0bb81a702b90fa6888833884730fa49aa930712ae4d949af934f04720efc217888d117a4214446807b0b8e2faa1f4d355260e255c9b2935f269e146c1f4823908421d743b285f1147a117423083bf1fbe430444c862b0c62006c44186712262185c7b688a7223e1e4c86150c19fbe0efc860535fa6ca4d54983851b12ae0fa411c808107be4b949af86fb08c2113487c854b23b62b0430052a5a54a28c29b2d355260e146c4ab83e904720efc2108cf514fa48b45ee807900f609b41ba846108ba3f7c9b2888d26d2195c7f3801b0c563d4c8608add26cd4da6446807900f60efc346936315da3d4a9b2c23907d2255c53e8cf500f201ec9838bdd06ea3f7c01f803b08c215d41bf922d04da017c01c851b0b620efc21093650df619343b39367114e29ec3c988ed0e2e22645de86310e4e25dc44181c52246430a9b3cfd10c3619c40f6923100354d9628d865726bb1d84383535592ae0fa411c83bf07724b9c89a935d26be4d843b284eb0026171c03d935526c718ac35e53618caa196438083810b6d))))) (q (q (q (ReplayFast.packedGroup 6 0x28bc50b89ed138e185c7ee81f5073619cc612879f20321eaa9e6cd27279727e46a389e8a7931ad41338656a63b4edc2d985b1218602c42309101086608e42a5935910ee1adc057868d0ca2193403b820124761bfc0f58211181e27ec5198a2d0c4619c4544931ca78f290402b53c58ede4e542d853b781624eda9e0c2070665090e19a824306714ee67f38a06a76f10849b64c7198e249cc9db854aa72b13946cf52c985320ce2861c63301634b2421080b10e02140c382851b086a0ee4031862f0caa196c8e886a903ba1a3486192b708160ce4060939513f62f344f8539594a20f14611890aa51b0e741b64ced8af202b47244b1f8c2209c432b40b181624b242108ced09762f542a292030c5e1174946807d163e1a349ca85ab0c9a1944861938327621bfc03b80bf123a04141ae53b1861a081494f5395a72a01dc0ab85b90b8e06b49e4830f017d4e56308826b0cb52c7e94687731cde1bc414a829d053e195c381936f067203c41498b1f13f54a363b9928d0d5a482c3558011117a21b46ad8898a51b1bc414a829d05d20a7c32b86590e06125419c93bc99db18bc676475b9f06123c03e8e6f17ba06b405f875b255d39be0a681570eb60192676c0b12592113423284611cde4a343468f83077219342a58ced2762171c2f7939527914ec62d98173015e45bc0ce8575026a1c3c9c180eaa51b39bc964845d08c202c49468433278e152a946c07d086a018c9574e6fa59239bc34686ad24161aac7aa8afb1ea539be96480b1252611342308239276210cc2a59359232e171c24a8e6f251a184432993c11d1e088c03282e905a94ec69498421086a0ee403085b10b6e195471d85c7027235bc8b786fb0c22025c2bc93c5277246145c2890b12121f749d892c4a7930a4c4fd8b6b13fd4f1e21088770b8e39bc861528d8cae39bc138928d04ce4ef67478fdea51b019413b80df00f139be07480e100ca3be4446886d1cde22628cbc5b1276e16da058d2c90162113422e8e150d522f54901862f0a8a4a4c8cb85f310f6169438186591cce0a5c14c83391d1d465e964844d08ba385411c8461258e1aa45ea92031df218bc2a28421126a1db437d86ff1c52195c2d58267052e0a6419c91851d1e01dc05f80f1020a2c7c94683c113f53a3e0078f55239e3d4c7b68c3f872e3a3a58fd1850e2a239c4728b6914ba312c997861a816318bc22e846125921aa405886fb0caa195c24783b90a9621dc3aa86f10582465a43bc5b326b21adc057875b9df201da058c4610c5e08e496486a90ed21d6c38182f71c52195c1dc81e70a9602c49df475b84724b2449a85f30d521da431784612526113496384650e0e18449e09027187e0d64891875b0866152c0329323163e194c2db475b88420ee432c85b704aa04e443b871711ce20a48c293bd0eb530fe9e2854b223e0384442886d113207041cb8c3ea78b10d41dc8063081616dc10493c3a6460ce29e0c061086a152c07480df230a4efe441886d11320f0453053bd87820dba8c2c2f923094eae50893ab17014eee03f807d0d7e4aba9dcc9b1129626044ff8a3513ba283418082190e32239c47688e516d223645448a5d0c3614246228623068a07c43be84d507a54ede0d493228ab3156431253b58c02020427592aea767171c21092bb25db4bb438988e711ca2da45748ed50e9a0f549d9419f826e24940cf8132a46728ac51b923314822fca76ac9fd1daa28a29d9ce3913ed4ec6414839715614ebe1e289fca7570f144fb52ed93f60f5497653a986ba0cd29d3c1fb13d94b2631792c8a6c717c42f98a92a6bb003c0ae52c9a526108470c529393fa0f0463b4e1987da2fac47e4c718b624d6403f8d9e97d722845ad8e3925811b9e30981e90022079435887690dce0b525f4c75501750fb639e8bf31b6d0dc634a869d144908e61f6823917d6149c9b38413081e0dc4210862b0c6231c47ca92fb17d24c3c455934698e3149c9d58709274d08e6638823909760dc431583ed077e108422684350a3616f42a2920308ca1174318826d1c324e743818611252616942d5922907160e3c88892ab254a343c97a52938cb20b4c9b184eb174a01ea70cc3bf07be0f8470a81c51c32003c0048fdf1eaa006c86886710c2e4a4c8764c71847212ec1b8862b07da108421a851b0a8a480c31892c9061644441f48335040a1c8463852c9a5f62fa495552bf86164ea2948c2cb058a0aa25acd2c914250dc61f6837116b22fae209840f0a4e196c9728a3d070216e40d78bea96b30fb41b8852726ce11749488413081a103c1df842125f64afc9ae8be9261e28bc5ac8a36a6bb149c2dc837f07be004c9ae84eca57f4afc9d5c3df0be2004a9d3c5b906fe1c1a948d291085e0dc29cfc26d0cb54c06513918713b14a461b8852722020fb41b8840f081a11748668413084206bc95f92e5147a1aac00950cd87be0f8400985f10d5e13b21b8c239273e43341b8862f08c20fb4210844d24060efc9d5939d0df64e9c1df93af25221c5498053af91ce23945b48ae925ea4eb65188d45146d4e9e90193a705a6399c2d28d52a7574bec976928597d24a129d1c5d314214d9e0d7936686e318cc11c84bb08ba1134866939f2406151428d846107da10843b9924d27464e9c38783eb035605640d7936726de1c1c1b893a98622082a9b7c7030c22) (q (ReplayFast.packedGroup 6 0x4b02a13c503172a2f14a0e5425857629b2a11c9d1230e2842a0ec9cf230e28125cac3cb17294eae6e091f6a5df4bbc0085335a75628d254dc5030dfa4cd449a85f10b5a2a6c9e654178d523942a00cb7b00f638b632a8dd70d790b9e6fd88fd199229aa058c0b10c560b9a6c8c0811c5921de28d91970a950b9e058863115ea4b8c57a80b105ce21dc2a29203282e18c466594210a361084a008d912839508651789db283f1a54363541d99964304a0054178dfe1c84a0b82a3066950066658b8512122cb489f93e4a1833f9c951487788c20b9c28d854b10ee50226c8c5c7258521de17384330162118428d854b01d20194070844d15ea21dc6c8870b0bfa33b26c8ce2b1c5e3be2665d401146d0b9e57a80b10c5618c497180b10c6218ac230843500c211341dc8bd515ea332c37d87010b6216dc17380bb1c75332e21083b900c601842058d910412077432d92f12182332aa0dc81f189550664ff8a311d3a2772a0bc6ff0e420cdaa0acc6b1395504e6658a36a813146c8cb92731b3e01fc9914cd99bae254c66c540193fe28c47fe89dc9b235004a0183390a52465a57ac239016236443159409084218c4a098af513f9504e05886310472364431594090842504c997d32f13f245c44ef912f1691504e9f888fd102644fc4eb891713d15026318940913fa28bca08c9db189e503e1e0881f106e418aa04c6310a361084a04913f27f6275aa06cc11166d502638489cd13f245c430b8b69119a3264346868f0ed227dc39385fd124a21b2a02c6b5002145a652e8c4e9b2302c42108bd5086a0ee422684610c5618c496394051b2245a45054d91a812276c50b89ed03f614146c85409a7e223f44398c95227e284aa02c40b00c25004031940900c61c2438385030a5250140f6820903ba196c8608d911415502e4e7895f13c12bd64ed89ed03f62bd448b54098e02465c19c81df217d501e5038ffd139d5016030840b28070ce4199835301d9500638285b71f0635ba9ffcc4f139d4ff64fd89d914664fee59b93f991fa4fde40f8c4ea7eb2cb49f853f393f62f665ec8b36a77f0c3c9df53f18e7a4fbe1cb83a713bd4fb639e87391b6e198c9f2cb3713f13b561e58c7499974d1c6658ed4832b065452253ab946e283438988e715f22cb429d93e50e792fbe9d5869d17dd4f9e2da93e702b94fae5088c9514094fa65988a28a7cf14a42d853e5871e030419c41ef93f207bc4f453e3816a00ea58cc52116314ade78992b6a52f4a5c51a4f139e2628328e6d1cd0e912fbe5288beea7c32fec4ef4953892a254a9efc27126ed253624a894ca6ef195c68993770d794f762d985b70be2367a1b6c76f272a16d215bc36d06d20adc12f53db829a01929eccd4713e54f5e4f18c9513c141be2f9807f047224d437e906f0b6612bc6cf86a91cdd4f56007815127a74f2403253d1a39e356c7ef4ad795ae249a9dfc2f706b20c349df50e193e60f048704915872e24529e6cf5300222f1446253b98eee1da29dbc10118494de602f815100f209da9acc71311ce2cb49bc52439ab627c2697cd2f0b61483e92181fea3a30c0446c4d518a0a0c046a840ad815a00ea11ac35d123902c60588239276e08d4380851b0a522f5421a83b900c2018c32a865b1bae4744907807f0dfa1af42f9923aa41f057413884eb0b69430e9dc8a0a9baf1954166865a846b02c42108dd70b8e08d499e871311ce23948618b6915d24eb48e6c6951c6a27e2861c8e711ca2da45748749275940e60078fdf002240e492442e797aa10d41dc806100c616dc7c1916f1c7600548e886fb0af238bc3008659010209da11ad3b7016211346eb85f308ba385411c8421239a4d7c1738703046a480c9e48c4195ba351211ac42101624edc86184611bae113422e8e15047247349af84330be6152c907823485cf02c49db90c3047211846eb844d08ba38548e684330be6310417392030b4a3f44979d3cd1fbd3f4635a8e6685cf02c49db90c308c2113422e8e151bae17cc11c91cd08663104210854b046b03049798065161208e42108b6916da351435a82e704ce4f2416a8235055246141c793591fa20c844f64fd18ce23f429acc32113d135160078d44a5e7037c38988e716d2351435a8b1f00f13106210920f0a8a3104901520f8a96038407480650e26239c5b48d450d6a3be403c4d459fbe00446a2801aa39b17cc5ea84350772018403185b71c764d7400a86b523a2196437d8777241d2ce650b8a0b13da2ce44e34dd781624edc86191cd267a4404219844d08c221dc2a2920326b2375c620830d061e4bca6ebd33d279a28bc50b8a370d2a375a9accd530df61bfc9ac93cd145e28dc9d78aeea79f08040f55359840e0ce41c782990e2e195c47388e50d1a2cb4574873d263b27f45288a369c63071486848778b6212542a593591c6221da8e6c0b1276e430c880843308ba1134230823908424b1c98e854524064d7c91d86fb0dfe4f248e68187279e1a3462093d1128e26b450b89ed0e2e2b7c4768c0f03da07d45448211043e1884612809700ee09ac0f553d1a6be4f3638988e7165a4f32620c20706720cdc1c7834f0e2e239c596873d13fa31044e353cf830e4d7c13f86571df239bc14c829700ee02fc19c809701e204148c2871515be239c472802316d22cb45b68a5d156a4f344fe897d135a) (ReplayFast.packedGroup 6 0xdee31582e785ce083c058823908421b643ad8691188e0dec6bc91351f06226403c807b18810dee210837b095e1d6c2b48c8b2855311e348823901620b9c36c875b0842311c89a942a988f0b9c348823901621b643ad84210b5e0e1c189942a8d2318bc623823901620b9c36c875b041e170422e86908eb72dec2d78b3c8d230e3c3ad8d79226a22644438691110535e638185af1af11d6e210837b095e0ee472a837b0b5e171c63e838d04da09cc328806502fe30843ad934e988f0b9c05882391baa18bc6234dd586223752623c6d905ce02c42e082390842311c3818385070e3834329815b241222649588886988f1b6417380b10b8208e42108c471cab322c6104c478b8e108472a85af070e0c4c61045698ad20dea1bbc31306ee01e46234e55a26a195444c8fcd111931f61898377113222347e6865686f716dc1bd865a8ad316bc2b48b3d862231f22b4c9530b8e2cf437f838d04da09cc032856902fe38ac30081ad017d322e2f9831302b6429c9a746d985ce083c0588239084229f42d885b3245612540ac826d0db218bc64583850622226403c8c40991709b40ac8a7d152a0a8c64593770c224cb2645c159221631047a946d98b820b9c058820f245609b42d981590b62125411c84210c66322c1c28ba7257e1b641544c8b94fa2a541518c210c22397c72a80109843226444392b111050b9e645862f05cd2a6e11082d485cf2a6c17385c10b8e1084959918b13d6289c61089d8a3171c544738b6916d6462c30d81fb20df1a744ea4a9b991602c454d8311041e170411c842117c218bc80ec269070a0e3c80e50518e2a239c5b492b9274e186a80ed2ab18c62062645c0b1041e08e454d82e719160d8c2db81531f06171c188842120a2390c981838f070a09a41378065002210cc2f5929a9c8723f447b88a115d2390c6fdc3710e91322e188842117c209a41c2838f26aa4cf2173c2e70c5e0b9c058820f1536170411c845d19164f740a9831108424d8c358826f070a0ef417482d50de2079499a4c8b81620c441078239278a2f8437d8269231e322a173c0b1041e2a6c11c863306224f740ac82e70be200441378385071e10849b24de3944e318c51942e7862210849e28be10df609a4100836d070a08441c792fb26420b9a684d01d26052a6e10780b126a6171c1b191351132222c54d80b1041e4d4c1b1913500f210849b14cdb82a60ef2645c0b1041e0c44383906f191617c43aa845d250d322e18885b117c2367c1348081253d2f862d885b3095e054c0324b5986e22f0a173ca27145a0b9c5194b3d8e0e0c4c44c801b1a122232538cadf0c2e199c9d34819944e279c4ea869183f62c522d6cc8b0d222cf21b6c26903d5083e05885c10842146c2948be1077218c41078b7b110e2064441420f8a362f841b6843500c61704318820f0c56018422683b908ba14a438280b104724cb41de838702b2378a1b6cbe10a3618c4315846508c210d403180610dfa02c42e0823908420db4107851b0a5203bc29087050dfa1c0497d8a7119b61c9c1de81c5070a0e1c30b813704aa16b444e88a50ede22d4582868d27d62a9c5ac4de38e0a1c041c38de30b5a4a649774aa18cc62a846fd4cdb8ed6383c2f88e550d7530860fd869d21ea336a5f0c51b086a12741dc852901621084610862f27562dec5f053ab9842146c2e0862f0a42140c21093cd274e4ae444e88a511ae2c149f593d70632318a9d3d3a713b5308628d844d0772117429485210e02170405884211842500494d4c218a360ee42948701084230845bd8dd71c2a50a444c4c218842140c6109327946627ac51383a718c5308638a8c2125833a7c473499381f2264a6edc3a71bf533be5128cef13a931f613a838c8b8302c411c830b0b8231f425d8545240644446ed83e898fb11842e0851b0a9602c463e823901c203a41858433258244440328709070a1c1c134826d0c254b0618584330c5644440329211265931f62308c7c8fa31f444534c7d8b82146c2a580e101d202c411c842108660c2c8888065070a09a41369326953731f444645c197aa11840588239077244d42108435089a01842e0862b0c622a6c99692c714e12a6e5bd8a9b071e4aee97d861714f62da447f88cd2606276c5178edb14512a6e185838503ba500a1b6c1590be60db2538c8c5003622f4469867114e232522e0c435093a02c422e8239077244d418584210b8218bc5f08b7b15364b0429085b11f06171c2f5801104de0e141c792bb27564ed4631cc631c714ed663e8a32a7574fa451352c1884244d421a849d17c22dec03192c116f64eec9d58701276a16c29d5cb7b27761dcc21092bb06164a1c04092af09d6509c880528780224bbc72a82c30de12a6e11c80b10772108489a8435093a17043178be116f6113422e830b250e41bc9638a9b0b624f340f693ab0df61b9a9e6d2fd0c354eae00886b106164bbc16186f1266b1d543834be1913223144418079005e217445e807b00ee1c4c9e688e715be14242858af9165a30f429d816d0e791706058844d04720ee489a830b084218cca158b7b04064beca1685c1253614842d88f830b8e17ac828903904de088416a838505ae4cd41c7837127562f82a16d2c7263550ae44c807900f650a603b8c40a58307b495d861b113a29ec57488ed284e16c42e387490d3a))) (q (q (ReplayFast.packedGroup 6 0x342695f831106f20e0c03c92a08db305640ad910b1c2a1b647aa8fdf1eda44c44bb43778eb6401c8de83132556395400d40b186ee10bc05843778b4603bc07584bb089a48a468492030a8a08e421085c106ee48cc987863112124a9c6fd4377a4060ddc1368a689a1318ac2d145c187d20c2c14b8d088b4703ac07784bb047210842d185c1085e02c49b692031f2a1c0c308900702b650aa2e0c42f0b8140761e089fc98431aa451e45c18b4608e407789350dfe1bec07584bb2406108405885c10c5e441c0ad85ab273e40746104f95a4064e7c2d591072475168e07582390842168c21780b106ee4db270cc221279d0dde90183770e061844803815b26590dde9cf826d0b5612543ad900706ee0e222d1c42f0b46146c07780eb0a7e12ec22685730dfe1bec9018239084202c42e0862f220e056c2d58c7d273e407263ec03f007615d22d1c42f01d6480c28d80ef0472108405885c10c5e168c623815b18420c4480e4c478b721d6c80383132665168e901826d0b461c0c308900702b630822d1d2030cb616ac3ad900707120c4c63e88d30ba62232077c0ef01d6169c2d285c7097608e42108c471c3217b42f585a30c6244e47168f9518b2414462c8371170a242c4508cc90c2e188c330821913a93e562e281831f2941464ee8a2b13fe31b4715ca8b189d31664eb821918b1168e70c85ed01de1c2c07585a70b4608e429f9203085e02c4803875b06260ee270cce190be617c411c80ef188e03ac2d385a50976108471585c5030644e421a86310026375c97d8617114a29ec58288ff1f2a4fb49c24f95a5f6185c53d88ff070e0c2c95d92ab074e4e02715cc471c3203ac90180ef0472169c7158af5885e2bd2715d00706161d6c189842f0c6246f4441801b226222f270ccc4701de03ac2e384bb1b22386489c8631272e3e5270cc0eb240610bc07585a7047202c43ad9007062638aa623c62b01dd2e563b890508d231c4c8b488e481df1a4407785c708422e5494d85ed188d2e5607584bb0d2217140c180ef0b4e171c11c84211c3217b4919862f25da2d345ca4e1981d612ec34885c5030603bc2d38239084218bc84292fd1c322d3495c503197c64fc271dc71311ce2cb41f68a959962271a077c0ef082603ac2d28421147a25346eb868d085a004c34885f30b8e4adc3a492e912151a4621780ef81d608e405880ef097610d425d85a7220e11842d192030eb6401c18984210d211d6e188826907191a4603c9363077103be07584bb0472169c058910708c216942d184210eb603bc38183130cb62264724826d11a6480c9a540ef8b4e0e34136920317a903ae0758527081e03bc2d8427d8b1e447a077d03101d6103c20982e7152a149c00c801704721084077912f27ba17c42f985ed232e38ec864801300be05c413e846108ca10bc318820905ea4bec30b8b69119a49f4111812f05aa1a34348833905ee452498f8b399932276a348d2fb0c2e229458293930d222ce2216c5eb0bde004a077c0eb081e149c2db81531f0640c42e3841305ce2a5411c9027225e17c42f68013085e18c4077420f86161c1a077d2fb002e10842308465085a019495d82650c2e0e3c1c288a516d20c2c95f8b05119a49f407782a9025e0b5c10786cb0d1e4faa897c0eb081e40c420982e7152a18c4210912e9f2b10847ca8dfb121624246648b2d26164d1a8a4d2cb1f7544be7ca92ff28423f9c8fb50518e1217c42f987690d62004a818c62b1529407e17c8af2952b03ac2078527152a16c2721d0c927852a5672180eb081e17b420982e7152a10842178e192109390e0758a95081e104c17393b2952b03ac207841305ce2a542f68e43085e4c6a721c0eb0a4e103c2db8153152a17b47c185f1002611747214fcd81f24592632cc652461390e2098421085e4f340f6842d0d62019413282e90de20aa43aa83790e0d3426888838498cb4afc1c24a95952a03ac207841305ce171c2108c47a67a2d4c4858dfb25ed2a563b980eb081e149c2db8f8302a608e4623830b085a0194888838504ca0a5454a8012988f03ac207841305ce108431792b3172b41445ca4a9589ba13ac37842e78a4e3e0c4a98dd70025083e4f48a13140e21c44e140eb85ce170421080eb041e0e3c31592fb0c623424955437b8e121dc46d6420f81d60b9c10780b10b8208e41bd935317c20c44908437b88420d8c89a8f8306f617c454a83112292004254ac88b110e22f4315801b0cc61a46897861686f70d8c7c185c7084218ac1bd8311070a09bc00885eb25f63194721873886f70d8c62340eb85ce083c058823901d60dec53e85b10b6648ac54a815905461a44384876b0ede193438e46918c561254348861127bd1a46315932c87733924715437b847202c43ad837b01d60e3c21083b91916006c45e8671203d0ee611c80b10eb6311c11c80b10eb6083c2e084e30b5e35e41dc84610a960ddc0bf900f0e0d03ae173820f0162170411c8dd506f61a4453e85b32456221c01d807900ee00e403d803f117a054c1368385174e0bdc37f857d0d7a1dac81887250e4e448c07588850a96422c462469186f608e40588dd505ce17043488c8b0036221c7e688bca09f0e0c32d4fcd8c62395689888828d230dec11c80b11baa1a44623d13526591b6632d83830e0d1a462d7838706264cb22b4c771209d) (ReplayFast.packedGroup 6 0x1894428843c85830a2c16093009a6734cc6c152519cbe2264307925085830b049d554278a42056c1899211166a0e342f78273001d397e30883111cbd4eae145836a930f0c4c908436b93b227ac0fd8a331a12261a160c28b146602c44ec82c1269627141b589fb27563af29e1c6a3087618829d5c51b0b8e4a5c2bf8b13168e4e1c2a6920301c231f4308826b040a3be40f586ad04490dae3a39431077e0dac3a6890f113e4d2c6b5cca313890dae3a393c30d1a1b1a160c28b141227641b582c11d7627ea160c9d914664a84360830b17ce35aca188063091e13fc160868d0d561ab43a4918f12120564596907685831dcc1604d6b935225e44a183bf0e9a242c484890f19922cb444f821722a201443bf886b17b21a8c3634bd9948a13e40dc860886d728cc05885c71ad6123c94b8521162616e409c922d13f60f141cb8b3717b223dc34688270cb209541b5522d96f6056c44c4d6b8b8e28cc9508a09016226a44bc8943252e175c2ec852116262f9ca13922d28624eac6b55427a542242c4848cc9165a085c9ef53ab935225e44a1868d0d4a29143bf816100ca171477c8a7d11312f9e33d8be727094b5e40e8c4ea5433da45209024a45b4fec4fd4cc7a40648b2589c60f092e4a822b5d2030a364a9c07492d68517331c589828b0ad61d1e340848f09fe10cc2dd84c08ad72c4c14585c70ad61a0c90192f70d6e2b749b2907e8ad7509c583871301622c4c14586c10ad60f2c478879316b64eac96e874705264b6c84389de8e8f14b431a934b0e8d4b76044808b07f9455e5ee8cf526b241fc73792dc8e8f23b454482172766239c5b48b8d22ae271c6948746a2af2cb49da93de8ad7239c5968b5b079602c4589828b0b8e1d2c34693c3287a33d48ab922d1df215ac443543da40609b432b8703286e0e3c39e8e14a787171c888830b286e455c9168b470ba64f0aa1bd20304da50dc32c428b8516331aa1dc00f1ea950e62638620a86f16ac1c55435891e13fc260543390c613e2957c0af06710b0695786f105821962a18d111061650be1c3838502a64f32a16ca69118939ce59693b51ce534a6477889f11ce2da40e08d290c1a129430b47478bb223b454482172766175c5228841108e239c5b48b8d11e21e4c33f877f0c2e18640df842b08061884312874704560ff2a14d3850efd0a2e1459427924625644c489db0e26500647388ed11ca2cb49da8a8915d21ce415d867d27bd0a2e1458712a7d313e430648fb8c1e23ea145c8ed15124ecc4738b69171a23c43c988e515d21fd457c93e9135a0a2c50553e991de227c9f493f3811a022430653e991ce2da47b493b511da2a2410b93b3171a2cb49efc5d70bb229148a8877e842f085c3528622a75723c43c988e716d24eaa842ca0b085242129ebc08b010e3aa29e6c26d00c94f0e1368ef914d2234a9ddc8e7165a45429dacb2d20f54ece01b80350c4941b624784c085bb0b748364b139626331a9b2c42119ae02c2779c77f07623bcc5224f25852e20ba739d1511ce52c4e5899364851717642eb85d305161d2c35287af10a24e8c79293ab8bca237a145c5d90bae1d1c1e68fa527561ebc46f81f905160a443cd823311e6010a9b2c71311ce23945748a2913aa4d942e385d3142223b454489d5276627542bf88e514ba23b454482190c4a0d2c21b80f10ae94ece3a38c6aa75717647925377a0ce1cf29b2cb69140a23b454482bb11ca29747b48af9127625c44d0936515e24dda9d1c005042a10f43125385885219ec30b53778432084c1a581971e494d96502893b12e226843a39364a6db133c83c455596d22cb4585440989a61554204843ca6cb1c544728ae911da2a244738af916d618847d2874b09a60664792535981c241fa9aac301197a312c0c880a101794d3e52889f8a69b2d4c45c523f872e48fa9a5c58d1473146c51c53479aea134c4678cc918cd4cd62be84550aed4a9e28d80e9254d4c861ce82fb06cd4c6e325838aa6271d343a4869523ed4c0e071835ca5ff0f2c51a52f7a4062f72977cd3f13dd3d4e1f083df001e3d4a947d34f14f93d4e1df83df07c23d4a89cd13926493d4e7a98f55251e3db28d5c5f123554bb61c385a712692a2e17c8a8b20a94ba65748b411dae4e8a961c311071a0b540ac801097ef0c4c5fb52bf8a4e4ade24b841f0caa13a471652b396f609d40f584950cae0b4435e52b194e61d2a953d2030a9d3f8e185815b1fc629f2950c441083d4a6e056854ca533149c2d985b102a6122c032528794523404517521182b629f480383870b72480c0c19209896217128dec51b2406153c86a85469497292c03d518f801e3d4a82bc6ad20ad462e24a86ab0ca945ce35287aaa2d3401c90151498546480a89cc49100f544be2488012a217018c8b94fe38b7212c48888f95969a0e2c16582789cab1e043fe4e1593b628cc94789ec9bf70a8c1de4435976627ba077c527002605642dc40eb8e164b0a058c0b101d612ec21a852701de4402684c3a713d52bd60bb85b88f6b0f047f146d998d627422e0d3592109168e9f98a3488bb3d4c008934c889b1ed451743778432273a11ccbb313cd02c60588af50b4603bc07584bb089a02c411c87091d2e24d490185450a3610842e0845d085e18c41bb815b0b561b6497d8d090e3a184c1348385071e4aac3a1931311f9)) (q (ReplayFast.packedGroup 6 0x4f2414c92aea85b0d3c307926b01b25272348c45d285a27c434889cea85b0a2c35480b1067650d40328ef904fe117438988e7165a50b4a4fd18b0cae19549e48299052e4abe24b92af293b510c45e52af8a524abc00785f30b65525637e8763292a16caa16c28b0e2623c43c988ef113e239455a8a5d11da2a243fa88e715f22da436086fb0e02183ca4b9361012e438459d850518ee4a4c1df89350b8e2b3c9c291e99d4247a263bc5051f562be459d889f165a2da463b85c127524e14213861525ba2cdc83490b113994ea62828fab16762b3c9c292dd166e41a49d18f0f13994d8645e8d5b10d9117619d828b0d520c2c9d4806102c2017c0a994312242429c1df83e126c209d49478495092e22f4462802f1062217401d803f0e262b6447388ed11ca234c22e8b2d1512297455a85050852109c8128acf0f4643c46a753a986160cec145949b05820ecca42942d01da4ea2a4dc0b10d52505c03286fb091e41b49b086e50ed150b619d80b105161aa4a1a806522223be41369485285a0a2c38988f10f2623bc44f88e5156a23b454487f511ce2be45b4830b06761aa436080631df209b41d99485285e4a045349139117a00bc418885d00ee01e444183bf0df61c04a4b938508ba48f45308c6b084e14148348ae1060a135c2ea90b4a77f0f8496c8013001e2312994c5c7196243b2980c10700750cee885828b0d5218bc9df9301265206040c1949f0cae20bc1ae833aa653442c14594170b8a526c37d848f238d4c06317910b05160774994949b00c20d74980549b8dca18bc024910b01620a2c35494170b8a1bec38086110c1e123c32c920d126a372c72285938b2611b29dfc62f0516526c88592410d5252740c0818312fe527c32b882f277e0ce2a4fc7030c2208249be549da216490435494170b8a0eec3818611091e082432c833904ee036403c549b851618bc38988e722160774a4d932986164df488586a9282e171437d84ff1b5a4ca2a4dcb2d0c5e442c0ee830b05161aa49be94170b8a1bec3808611091e1964139920d128a24d497685f3071e1cf47ef4ae19d422b847b49499959e47a2906c75d241a16e2a4bc5ed0b0e31f40839334a92b39bc1c083e29233039448c42af9512234434c8623055e1b2aa49c39b0f3d42e685c8778a92330743d5548f8192298a637cc6f1dad523637b8eb6a91318645318616a89f152ca44944ea9173e042a554899f0249caa43d1150a02137c32a548584da2fdaa41c15b00f552067658a62a8ff146ca3ec58d0a8d246628d891884930a8c14f8248a8f72ba49894f659eca242aa3ac4870916111aa2dcca1087202f41a4526391ea331a226c51b02b60c4c931428b889a28dc1458a311a4e4cf28f5d1eb2405500628d947701ce4d2ca3a92029ce709d40f5444d85164cf4739844ca70f18440f54e739fce269449f89750e26239c472940115d22e4c5b48b8d165a1d243a686950d4a2694517945b1ce505ee0bc817b0669373637f8dcd270d51e64dc8b37138d48265098fe7142d44de04f80d4851718bc1454df98a16034a5d2d1371bf10a2e14589dd146e2e942e38a350d82482438c889511fa239c4768b6915124d947b49479196227249a58434a8f3171c4a589b1141a4e1476586050efe219427c84cb287151de2c6911ea8eb47ac058526d8f3e3b9c9368778a8e71a04a2041dd8412077c0ee943ea7471e7c3bf87ab10ca06e49f44bd98f3e1dfc85a884d0ef221945ec85d5274551c6134820524612e961458a37241223f46578ba4a8df1cf451b4de986220db25d2cba5051627fc51a862f0d2227725d2c28b241223f45d2946f051637a2a37ca7d19ea223413a83111baa0e2c0d3815328db3824a244ba5946e28d46f48b37174a27fa904c28b16a628d26f4ca37146a39045f24ba5946e2e9432f8e0903021c4c4738d3918e627bc0f68de8974b4ff4904944928da223424a92bd174948260ac920925ee09b45fb838b06222232904c159146e1c4c4738d3913de0c2c5a6838b035609d44468529017e16e40c09208a8db5124924888d28d709cc5fb546986220e2aa33c2cb070d51960608c80a8c722cc412834aa8c309941c2545f9c121ab47334e8596d22db474288d8851718bc145545d996a0c4c3834bcd863a2f32a2dc67d18e60a3439d48f99cbe146c92888990d06382424b920311f151661a789c4a8af07d415b5455863a14da049c39f0125514e4a0860694831ae452083aca4c7036c9315451843e188a160c683058145ce2eb85d91f66024c3cf91730e9548b691685b8a89f146c2a3544d8766081c1858332a89701ec24d54498c22462ca248010a48300643079240a8931ab458f5447840209ac15454458c1e125c47a52af861e4abaa21cb3710d951062478b7aa423123c0c08064a34f0c4c90891a7001d50fe890848f0cb54ff630784972316415c077530180ca44440c0833aa383470403251bb82a616e2890c30b23760192160c3b305da09b410382a885170a2c9fe828b26020a2c51982c10cbe276436086831c1244842b5900113d544864ec8a33287e058432f89a912f2250c504873917ce4a8447e88f712021dfc6648ae9113e219410b8b93224150fe0a981610cbe26a44bc89430b8e4bdc50485d70bb21ce45f392a111fa1dfc6648217148950f6302877f098e4eae4328bd89b07) (ReplayFast.packedGroup 6 0x239c47688e511de2da45448ab5113e3a849818d3b128e282c4f68a17210a141435c9498974b0a2c9bc85ed0b8e070c296871311ce239455a862f266e2da451489e7134224ec4ea8a1125723da48008fa10cf62e929bcc28b0dae3bd40e186c10c5e4de49c5871327323f84477889f11da2a243fa88e70c5e305c4a3897d135a282c50b908513b649e410c862520be10e463f8059060643c461287a3274b17547654fe191de227c4728ab514ba23b454488e7165a2da451489a1127628144ea8a11270a14147b4821915c218942ad834b22a20f1c7f053998a422a143868dcb266a0f7c004844323ca005453e910b1fc54e2e185862f0dae1b7c058851b0e264d2c47388ef06ba2da45968b67124a4e2c9c880c11eaa2c2c9575391a0fe247419b820524054e2e542870d021a4cd29bcc62f05163bd436b81c326364cdc2908a850e1a372c7a99361888651748f253378e2a239452e88ed1512239c5968bf313da285c4ed82f912a14c6e51489e7262b0e9c40c43418c4a0d0446b530394524bb669c89e6a55f285c62989c69eab3d5450852a7922e273a920c5210e1a1a4499a91ab126a1ac49cc52318a0a3ba26b2c017003210746b24c79a6ba004c63c520d8e26239c59683eca38f146c2f6870d126a15c42bf938a8ae317b40d58570a18f32c44e04c5f8a0a317a7e5c66720b93d5662989c09deb070c38988e7165a0fb431792929a8727f44f685c187220bec7e545718e1a4cd222ec0110ae1070e145845d0dbe170470481531f261aa4341865f0386350c38988e7165a3d542f885f31dea3f7a7c9d0a70dfe36b27aad0750ece48ac2dc86ff1c424c6a6a1c45d1c1217040a9828b0d521a0c32f81c30a3616f46638a530b6e17cc64584971d9a350c7ef4ecd87be397c03c4e8f949a277a61fc00f239e3db461f8f549a5f146c489c5b32646153a2e0c1c30b8111760e1845d0b8318bc697445d8c5e117428d81c305161c542e088e7240648ac5b68c8b05ce17cca248887110622f41d3891288bb18bc22e42e78c1e125c1734e29957645aa6c0c70102b636045fb445d83861c544738b2d08ba334a697c71511ce2cb4669d3f1252511760e1871511ce2cb45b6845d11de227c14586a91a5e526c0a98e291d9a3a3c2f88f9305163b347478c8b0be617c43548cd30eba0e3c83682731eda3d54489c2f9122541b632b870307193b36a2483e11679334e14586a91d1e17c42f9875d174e09cc6698fde9c531aa437d86fd20ae16cc17785c70eaa3b343784d2f85161aa47108d2f1c5246ac7c9cf530ed138a61458d2f0d5238a4030848f2882505c32c87010e0648349764e29851634bc03281531c5224d474783e1289138a63ae85a5285e1c0c7144e8f851624d47a98495257a16e2697c6a90df61bfc8c586551ea612c4a17445d851617043548ef904160edc8858f9308ba46ac3b387690be64a4463bc01318ed117635480630df61bf4697918b0cae4f249498497292a11747474f938516442c2e083b70d523be410580632462099c7c9906d0be217cc9de506d99ea24d4a4e935b1c353e4e35486fb0dfa1d548c5929319ea16cc7378e8e8b830a2c3548ef904da29a432b8659092a15ac1df83df07c24e922b5c6fb1af224d20e1c1c30b823824341856a8b8318bc2e04c2380be4a9a2e0c1c30e8e170447dc56b00c9170614581c301621c4c4738b2d0e8e1aa477c85c111f63e4c61187690ece46ac9c885f320d93e4e9a587470a361aa42a7935922ae465c2e38497218d23ee37d8f9311f5308e14586a91df202c46118945126a17cc43d906d8b4a183c7e88c77801e5272611d34b05161d749b4949d06ba249247dc6fb0dfe195c14b92188b833be49a5830b286244441369485286e0efc1ef83e114d244e47aa8b470e2e234c44280f90432239452e834a8b271bfc19a41c38c5e070c32f85930b811a462f687ac8b831c544738b2d0e724a4a2c9c6810d06382418583b5224220bc8879303067111762f9876c8677149c47d41c38c5e070a13bcc77142d070e14586a90d22195c22e859300be490441781c30e26239c5968277002a0c341ae8db884ef52741878c228387164c02f828b0d521a4432b845d2482018419d86c101c609dca2485f3038639bc0c285b3071e1bf429089350e2a0efc4728a5d20da4a4c38a88e7165a31dc478879311de227c4728ab511da2a243fa8af916d217043a186150cfa4ea213bc0e300be09dc9bc931500f216cc18785c70bda02fc07887132526239c4728b2d14ba2ad463b8ef720db4ffc4f84c77966e27ca348c45d0b26017c920833b0df61c0438186110c5e1a4438988e7165a5274611c0dd04691a4602f82090516038ca4b833926c205d438985b3017e239c47688e50b8e03c45448a5d156a438477b855f139e1bdc4a8459388ba0cec058828b0b26505c03286fb091e41b437291c68b270a2c348871311ce2cb422e833b184618bc2c94c238d523be4a4f459380920a2c3548ef904fe1c4c473845d067602c436086fb0e021c0c3078593077e2cb4a4e80970e2e0d7461188ed11ca23bc48e88370fea2a2452e8ab5015e16cc2e385ed266e438463b93fe8b270a2c49a87691b96391437285928d23117419d828b0d221c4c4738b2d255e505c03283bb0e021c0c247919725d54abe3548ef9040e50b48c586570caa)))) (q (q (ReplayFast.packedGroup 6 0x4a0e4f98c531371498e4f892c50a69124603f8017092205742dc5161a1ca45844f452518d1e445a920c09b1dfd48b699a922d2477042c0044eff87ee0fe415681891dfd2af655e8148a45b2c4c01d9334a3c7140c46c51d98816126a70bc6b31c2d474627491e29afb11048f240b5816a35f42dc84b10b65472e386923aa38f11dc71e51398eee1eb2866c49511e92fae3898b0b11c91a4668f862281572fac0ca828b219a28bc4a3897d135a27f489c8a0b0e2623b447288f111a22a2455a86910d1a3b943118621060232fc10f8571142e141421d843914923bdc2ea80ab148915c638685710ed51a4638988e50d222c2a89cd0cd13fa0a2c89c868d0e2626b44be894711da23945448a5d0c4210dc8e38a17087610e485751c78afe4b1a89cc51b219a27f45f5828b0d221db450b83bf0e260c0447388e516d229749b28a79138e16349a5854d13da03041c88a90a19b06547fd50c7887229222b8c2d30a4215c499a8a9f23c60022857c30123950eee5378299077541d6338905ca077473c6db905c9ff71c5c4738b2d1f271ce439e839722e102ae055867518e60a1c3654db7801e004481d4d4fa5964742655c48f2505322e97d8be498bf2cb445b873b1b6e18e4347905d13f131560238caa97d706543bb4b0b93fa282c62f8a1694e328bc8af8a28930f1c348dc4935a5a21dba47dc061097e4f9a47cd3fb13b11b9e1f080770dbf14a44c34171833a05c49ae4689896216e22b5c9f106ee39a22acc219139508f65ee907f034e4c8a0cac19505161b9c11e8da50ad6289c1ef82ab0bda28542e38a330dbe0c2c60b87cb11f2156405884bd0d124444a3048f9912621f43338a151352250c504850517e63bdc2ae860722fa23f4051818b114218bc6128a5903e2276236fca33144e199c4f58a4d11fa3fec538456b8ad61b7c70481531f2515ae13986b107be415c2b586588eaf369435883df11f2322c36bc31322d108f60ca828b0dce28cc4d48979128608f449a86fd0dfe1c346d0898716161b7c36b80b124a2289c3338c170f9621f44558559141214145f98acf22fa23f4181830517d6433421383c70792291a2acc195144e28cc373855905f227ac863934b20fe31544e24559832a289c519855917e610ec34f8c688ab3199c4d489431a9e2fcc8be83c911fa143c28880bd103e33242ac423d832a0a2c3738a33077e0f7c1f0918f0d5e1d5c47d91ab20ea285437d86ff047a2824282836d144e42bc18290cd935225e45f988fd1206228443987930c5e4e1452c8e3913b2109c8348c3ca15f289c57ac66722f90db624a8c6515ea294a11eca1505160f7c1f0918f14662f6451390af05f227ac8638a7d17ba16c489c815306ea121c03282050666486411e836ca18f28549018bf3076623f445087cd14b207b419c80c101ce314c4e250af944e0a2c1ef83e1231e130c1df8d4f14652f6624a92628eaf0a2c0ca86e707be0f848c786af09860efc51989a912f2250c36086df0eae28248578a270cce2fcc47e89011206228443987f3103e332444f87930c5e4e1452c8e3913b207e4213821919ce49e41a5834513d6028c9cc8bd920d22852857d18b0e0242ba3abc6df01620a2c3ab86e5032a1b9c1ef83e1231e28cc28d90af218e28548e382f705f227ac6118707219a184c8ec920300ca121c2d851d9876651c2866c41d083243328e3c3df07c2463c36f851b215e289c26183bf1a9f199c4d4897912862fcc8be88fd0a1e207c6a750c78a3646e2857c49527fa48b2842c3011b312c2e3b68b0b0d522e944554fe186020e745794ef58baa02f2632ce0923152e9660b8a2696171db43468623043229c2570c70d1b9529c631789d88dcf0654373881d13f618bc62789d88dcf27ec6478a32838710e48ec41958516065453888fb0e26239c47688e511de2da45968a89156a227c31781c30dce171c5f98ea12436251c4be8a0b13b642142828ef71d9649e47498acf020229b2373c1c30c5e29c40ca86e7062e3bd4145871311ce23ec1af8c170e2623c43c988e5156a23b454488e7165a2be45b4921b128e25f44d68a0b13b6421428292791d2631ac567868d0eda0efc8348ef2838718bc538828b032a1c4c47d81c30d823f82538ca710516065477a86e7061623ec317871311ce23bc5b48b2d16ce4d949a5835d27222c2c06092ae94e30a2c0ca86e711f6070c36089a112e224ec5088a290e26239c5b493650c5e4d2c4ea90c7138217542e881c111ce2da47b488f10f2623bc44f8d290c1a13e443188650f561dfc16c8ff48dcf065431786e7051623ec0e186c115c21c54477889f11ca2ad44768a890fea239c5b68af916d234ec538894712fa26b450589ed142e276c84284270a0a1ae493c90af159e03240688bd895c31c5498188e691f717b492046e78c5e0a2c0ca91c703864cdc98d41959dea0d7c0e186c105164de42e385ed174a0c5c373871311ce23b447288ef11e22da45968a89156a227c3c98ea10c5e23ec5f9894712fa282c50b908513b63b2c2828ef724f22b3c749877f032a3bca47dc71311de227c4728ab511da2a244738b69145228144ea8a11270a141457046e786160a2c3aa875d0be617c436f80b10dca146c38386e7083a004c8b484c10c5e23ec888826518c945a62d39168974b0a2c9bc85ed0b8e070c3608ba50e26) (q (ReplayFast.packedGroup 6 0x45e418f5499a6d60a4c1aa8abd146e4044474536b93e24dac1aa94989d7b52bc4f84d11a7e223f43ee85051a2138a605486c1295a2c9475e4abd878a2af44e3839913d92af61e2918527e20e5c47e88f71206204c3ee8ae9104e1e4c2858ed707b21d2c1b3836922d638a43528fc71dda2af2a4cca0b141a26ec4f093f112423e3a75ed49929620a4c1a98ebca96752bca1b85911f4552b639b872f0e1652b4a4c94b1a86e52bc6f78fa2a86f50dc51b4fa39f46285c9548d519aa2271a7d1c3c51eea2cdc2e989031f4626f2a57ca0b141a5044500548792562644a4389f2a95b164475e9499925626444f989f1290f27fc4fe941ba34a2ee275ecebd2836251c4be89ad146e285c95493af2109506ea0d94379e26497e92f8b36a8375264a08c5d31ee93af65058a0d14023af44dd540b9c12171425b86f4a7fb27cc500839913794ea63c98f8c9647275c4fc89e916464d72395c72b08d94e9633089e6a6eb02ec61553719932272a966d2cd140d30ae00b852926f216e249ec391155d238e50391f7259907be14989cd283e07ba442c661185503ae47190e8815302a407593fd0c624dd49fe80eb015218c4442858b0a3624f43389185265e438c82e839711fa22849b2854d0182256a9aac5570fb94c361e09354910b03ac9fe80a9110a1c2498685210c624cd4078939326624d3e9b889fca6634614997893d0ce24174a0d88fca61b03ac8c293fd015218c498689fd13b627b410c8b2321e54c368ec80a89fc327c44f08fe1139d3a1e4fc92cb13ae3a1c4f451d98c623fc449e867123b24bc64e6900113bd4766338863120ba23f447f89011142227c5c68b490c2e4e142138ded055e47626f6c9e305f637b28ecccc9276621fc28287dd06120bec18389cb131a1df45678c3d274a291249ec9f913ae24f44f44ff1940e502c4f84885815218c444241ef83de28c26c7c2cf044d34ce5178695146d260e4fe8a0b146e271c4f693af0731255e25f868a910b03ac9fe92e281d702a431880ea84930c344c1870703ca0922111c7091fe103ae111851b0a5a02a49fe85950b1603ac3848d33110a1a140588c232696151c2a680490b7603846c7838f12ae42f49868ff19fe23a5a4abc4910a0211b460284150e0e16e44ab8d6f24de1dba6c7d2fb26e61cfc47e88ff103e332446888bb27524cdc9ae913f1a0238f43478ee5080a13345b98aab09012216384851b0bfa363c21080b1086610bc232865f0d160a9c152819f19e6234c441888510da185c07c8301043241c444e4d8f8e12146c2fe858b2696151c2a680490b76038485e8e2726d20cec17b876f086e1a348ec89fd1b1e276a8ecc6211a3e3e4a6c7c3c11b1d42f601f807b217903ae11193fd01d64bc41b894211fce476295fc3710d1e28aa075d3fd0a3602a407580b1086610bc34582a7054a33cc996830d0bfa1c8488740eba7fa03ac054858b0a364d2c2a3854d009216ec90180e126621bec37f8721269e0ccc8878299290e4afc32d846d092a111a9a7c2a5040a4afc99653318a36153407085fd265a389c1949304a5f3501c4f8522d80224cc28ecca2513ae4be49a74223844618c4054422384464ff451794111a6628dc34a89fd0a4202a438589db0b0a4cd42b980f1086e18844598825286d088ea0882231a6702a4318852101521c2c2c293351aae37348ef844308823bac383872705ea18448ec930c85eb02b448e4223815218c4a0893fd01d64bc47f38a25146234cc4eb40eb8a4202a438585850ae611042218dcd266a03ac2fe870723be48b411180ad0c9a194c1f282d505ea52ae14e829f067138ae7158c6aa947508451b4ff18ece4b447f84fb99f721ce2a08c0a90c62528c9fe8a2f13fa504405454a3815218c49fe94a3125626444fc89f3139a27c4962896122e252a617194a711422d240f894a4a94f0b8c41b88cf11fa305464c8d5f1fa6409434c83ab1ce9529639c913f22fe23f447f8903084e0c1443f8cc9055e1e4c3be8acf182a2912a51d3fd2943501c96b86711d37417447e881f21c2141474d52d793ae353c96b549f9462283450c949d8ce20c048bf54418e8a48248618fe7127e26949519440a7ef4fdca4dc8fd166d4fde9fb89dca93327444de94979ede52565ae8c4e9d7b174c75e419f81ce0d4c2c7819ea8e333341a55441a34a38d27dfcfbf13a150de10c919ea86b005c086542d87aa27c2a0bc4e123bd3ab67568a18a7ff281434e8a0ca7fb18ac05451df8b62477c2dc413b86024ff2055c3c1073102a60558195145a02a44fd86330452165409d535f8a6a378e068948e9b97217c68bc7ed03fd0f0e38692d11b9504ee51386610d1e26a44bc8943146641741cb8d1711fa23fc6f18aa127ce0b8445088d11176096c5a486c91c7a129420284c520f2217c3f680510f12001c0ff83c302760bfc93052fda5fa522292fce9b11f93956180839720ba0f0492f40a9815606545168a330ce21ce49af88fd11ee209c5198a2d11422d244fd8635072e4f9c4bc894306020f041b483670fba073c7e38407015239529feceef14294f9e16d86991a2d4ef63fe8fc6a75327e44fb868f27214e669658ee913d14e464fc8c9913994e2e60189e6a463273c4e8923113954de6272849aa6bb313c4eb5337989e275298dca1114f22702981c1c113814ae65099215222d) (ReplayFast.packedGroup 6 0x27ac81889ec9f930bec7e453a9938a271c7a489b69f93422c1c88fc9146540ce21b9032a6fb280439a89baa6d7138423953558b0a2bda863d0c70c453bbe17d83c514a23bbc9a152cd878a4b323daca1913921ed44f75343a7fa278a998cf8d16ba45726efcddf14014c764e4901113ba52547b840ab941602ac4f64c6f838231ba97ccd7f13f22734075c3a704320b8c0754d7f9afe4172930d26114194b8e62789daa4c327bc51b89ff295a27228d0ccaf150d31462888c50a2f316448d0517386aa1cda896c7751bdd39de17d93f11cee23a49aa88fca02b14bc59b4fa393e627fc66893f097df23f447b8ae917de3c4c3ee4f6f937a50444e44f2993c23c9e1cb8f290e7924d62398475110213a449a4e87830a06840e34c4d878228044dd8f7115732d7439a482f93b64e9c55c4735860231322b5c43709de11aa1cdc56b073627f45058a2f0e6a02ac4f6835106a6276c4e383c1100b525491340ab93fa0e4405589c706aa4dca39ac39b141620144fe856b0e1202a43998591138e1cd44178ded87820c040e08a2f135a251c50b850514f203e440e8823103e2be45b388371d06047483183f920d201141c98f268e6b27f44f680ab14150e6e2b5839b0e6a0d441a99103015237b42909101225a3bf26f6d2f929422ac674389b88e6b201438480a90e6616445588805015215ac6f689b90e6a3a1e96289f313f245c44b08991125603e40e08f93227e45fc47e8427060a0c0c3e6877d294a04743cc82e3008937b640280a90e6a0c042b58ab11f26240c3c988fd0fba141466acc3913792ac62b589f1140e26ec1cb86710e7614be481879318710e6e2b5839b1bda2ac42978cd4956314842b5839b100a1c242c483550aee03c4998452f8a5e27a48b58921176114be8c2852f211626e2297d185072e351c55888fd0ce21f744ad852f227d37b666a8f6f06aa3a1c8c2932f0ce245fc6f64f6f9ede27a44f18671230a45fa7b7c3a70e7a23f44398f0713720bec6884cd593e227845038ff1149e0d5448183c1275226ea1cdc39b105f201405487358e1233521cdc56b01522014384839b27e2240444f88fd199221fc43988a10e6a1bdc41789f913be2d2418e8534905f1bdc1cb82fb060e0c244f4892712ba26344f187330b2232549f38acf136e109c0e0877d0c0e1754522439b93e224bc4ca8965140227845038397149e0bec9f388fd1202240c5da88a110261f7444f879313762d24287851118ea0e6c0e081fd03ea1df47008e751eae182a39ad3f111fa1f7428289e3176a34422b5c8050ee23a5c38480a91b1616141df856b13fa282c50b850506021be44128a79189e1cd22b5c8050ee23a5c3848a9d0152362c2c2872f077e1a345de882f06a215aa471c301202a313a2b5c3ed11fa23dc40f8cc921c215ac28288d7060231ac4e6482f900a1dc474b8a9d0d6202a46c585850d1a2ef41f688fd230a0f8c41787dd034e11dc28185b8905f23f447f87dd117620bc2828aa5142120be5528a04900b201441788e313fa282c51b93af1ede4b8c93089ec9edf0d44a1048e3a5c23dbc9718355230a238c7f391729edf0d441a98f6e905f20143ba80a90e5e1c2c41789fd141634cc98e8a1706023bbe777890a905f20143ba80a90e5e1c2c4174ab1a30a27a44e193cb073a033c5c5482f900a4b84a20949e900b3e8c558882f100a27f45058a37275e45e44f692db24c30e641aa89c6a2f327f4290870b06a2276c627821910422a242d98625086e4d0a402cfa30a422ac44179261100a4fc447e887322f227bc95a8f0706aa27228bcd3f111fa207c290870b0b0a15dc07891791d66277a402c80514194986290870b06a616cc2c289af0aed3dbe9fb8b3711fa240c40f87931ede313c4da4fa395621b049308fa3052652cc8cd4fa386aa3e8a930c3531f4545ce5068baba93227ba402c9f1125e26544b289e105f60f142d981391756498441488050cf619f4484890322e638d2746c5051d193a967968bb295633a945584fc185460192752c0a91ba12ac655889fd141628dc50b92a90a0a38a67528e34956320bc36080a9156252bc3994abd90ce13e2558cebd0dfa16cc09c8abd156224ac4c8941b13e52ac61cb8b371f822ac255ed43713fd03b6057817301d90c9617d93f1072e45f447e88a1102618742978324905f521c290870b015252d42bb85730e6603c421b882f13fe2af48bc89de957b0d444e683cb0432518c312482fa90e1c2c05494b50e6614842bb80f10b2a20bc149936b22f20d5455e89ee905f521c38580a9296a1ccc2908573221638a48f68351220637342208bd520061b8436d84b70b8a06049be90bf03da20bc0ef865728260fb447e88a1103e296499b54b58b0a521a543c2f70dee2a1c19a54b39d7a24ac4c889f313fe27f496285d3234a4fc43a48b8111fa1a941e7887310fe3fbc79894b1984a1572a43c6c129623e8e75e94871d7a3e8ca1b54b18d8252bc75e948729620d4c1aa8292a96338a488580a90e661bf488094b10526011c801847109fa1ba4223825300320832a58c6ff0dfa1bec88591ed0152164c19981810b8a12fc25884b723be16e4991807f00fa06744d981350cb61afc377824105dd52be75e94b3290d52b617d908aa933422c4e451798b2a4daca4c89fd27e20e9c47e887310263c1c4dc8355230a))) (q (q (ReplayFast.packedGroup 6 0x4b141cd85c70d8227f465389b910e227fc8d28b848157007c62680ab0d0e0e6c2e38b950346332ca2094209aa321f44558ef719ef29245354687873617cc2f887090156171c343430995f22cb48d088d8860f141459b88fd120221cc43f87dd113e2cec64a8c811f563e8418483071d96181c3bc81c10f76034a65dc53718491a1e65d8a17135a25f44f68fdf145e1414155868719ee276a343c2e3189e2084411881f0fea2a243f08837159e238460a868699ef2d442c88ded138d32ee67b92d7197634467fe89d099ef32ec4f1827716a2240c2c8879319a932ee282925e81570e6c05585c7172a068c65d8a371d76276a65dcd110a0a38a4a1b4b95972a285c6a88a36972b3dbc6888505185902ae1cd8cbb07361dc43848daf0b8e21c431580ab142e276c4e3850520fa313a055c5f10be61dc43848daf0e8a171c67b80ab172a003c00883c110ba00bc4189085247933de70083e3058a3a6c32f86ec9977464c9fe89ec989b007c4f08ebd141632ec3848c4d280e16445a84cbb90e23132064d1171876120200fc01f141228544fd80c905f625e44d489430b8e3a9a646c62d22e52a8639681bb0e6d245e65d915c8f6b43b48458fde8f6732244e44325801e004c67b40ab8ee21ac43b4401f81922a8400f89f90b8e27cc4f88991125625843d9401f81922a8448b8317003e0a4c05581a38b22011c3188e630c0206b40d18de081570c5c3da92cd0d2a3bba00fc0c915420c9400f83910e120c5c05593730b22371a00fc0c9122e171c18b801f1d19255636681f71ce9007e17d801f191a26144aa8ea787823662746c3c1268532361c88c8c99ef00444624bef99f20c840fa8ea69543032419289fd0192245c19285c71542285c7468a3695430324192891710e21dc42f985f10e120bec4e38fdf07223bec3588cf6922f0c9450548718c5616446c54325864a4b143acc2f91d490c962e38bef10e2171c3ac82fb062e3c9c96585050a1626649ec8969120219c4192931f113e52023acc5f105f621c418b8917189a281c7f88671263e47642c88def008e10843ac847108ea446c25c8500922f25944978a01140e0c5c1cb8f290e7a281447e88ff0cc61a3c45088bb1c7a2a8412d8c51108a2dcc30b4871862e245c4f989f11f46171c43889b9074e1c242f885f30ee2473c3588769058a0be43158def0dda411c4e649178b8e245c5f7cbef26fa34467ba8a1897df171c7ba8a0c922f2fbc2f983171fc21dc46888f270a0a4f6447e8813122e37bc7df4d1185f60c5c6884fe18ee21c243548769189a0f8c162862b0dda197c6f78fe097df48c417d8bef062e4fc29bec5051e4d48c63b882fb062e0fb447e88f71026207c9be8d11122e37bc918537d8ee20c5c48b92311bde4df29fbce8320461dfc9f0c0d10a69408e33a902281930e6c4fd8317019147a601091e8a7ab19c4a534c718a3631c2718c0471c614bd63a292f4a6db055c9b652fd8c1e4bf29d8c5070b414afe36092bea45f00ac9174fff8e1a3ffa702c61f1c093bce96e8ef29697135c5a547b981121ee2858c61f216131c66388546a71b1c149c64d45802635128d3c15b234d4dbe37d93b0a17b00e485e536d9c2e4f525abc43b16ad237630f88dc9e9b008c7a64f9586163e5281cc013207136de0098db686db17c41b64a4ba57a292a9b4c54528114d6e0d7935aa5fb1c049b751e18bda4782042c2fb0109312e17c8c4a9b9b1c146e649198b7a2462946c05f28bd3b3635a8ecc9627149c589526985f64a32923d36919e9489618692249ccb1c34732522f854e48ba87cc51f21f146e628c91b8a3a7154c93449ab8a3e26aa867c51b23a5394e3088e52a0f312849b6413d810204f2788c4a120f138063b2924697e3103c867402b854e00aa10dc77f0f3e291410d8778960b13d430248178112022c1ff40c997e20e6c5048a1513d60bec1c893e10192034478847b98372180ca5845378baa418210dc6990436188a064c6350b2a28b41c882fb1412285428289a912f2250c3dc80c906422054407881716da29ec5448ab5160a20d456785371c024fdc30c867525fa3c2a9fbc1fd0c2a0abc78547b9872214143dc8815101e205c5b68a7b15122ad4582883529122b3c7418e010cea1e7c3d592fd8d32246c31147b987220bec28283211b2607f40fa948f0f7219cc97e47b987221e7c3bf88550ef210e43dc88371c02121445886250c42246c3dbc697148912163f087b70aba174424247b9887221fc66487b9159e12129f0c39b1412285428289eb05f6289c774880f113a0e441908eed0192490e51689a912f21984a4450b981921414741920503ea523c028879f10be42e284fd2431415416e1e6909e9e931a84a284d4785ca0fea5f8c39b20b62fc41cd93e127ee18d436082fb0722351c38b8f4911ce251c4be89ad142e2da457c8b6d0a0a0c8475b80c91d06481445f9488a7c328247e4ca0b17f627825f8cbf107363f2482dc9fb27c227f27e4c1150736416c7e454119e5a4fc282dd05b13da278c28293fda7e223f49d4d1850fb9416e17d8d471e9231fc50b4d4785f6285451985051e5a351a7e4ca09141624bc4ca8a0113c2281438b905b072e0bec473866d0cde2cb45b688d91f660c842888f4a97e30e6c5f88fc9189a282a5f8c9fb13e24b144dc8bf113bd3f269d48fc927ef) (ReplayFast.packedGroup 6 0x411c74d8ecd1e0e006c01c803d118a2174418802f1b6e1af616894a911050b461a8863105e1068e388801f0c7a0c2c0d186fb0e02183c3088775265a0b0c0ad916d03c6077416885b51b022d346c88e0d07d516d60ad830b22220cb424780bf1c8e16e2168c5050e0249ac88980c1091e32042dc886f0b8e2ba455a93130f650776792820905462fda0d1c711003e18f418586bd002a09d43ba81dd256607ac0d18225059e0b4467441a38e22007c18592ad06a20ecc1da802b1b7229bc7178591034648aa0eec711003e18f435e827503da080c10281dd2242197c4ab84b3155238bc2da8159215237541c794a3129b318439d46bd8e22007c31e830b263e2534199833906a603b41c58b4d04da09cc1f58e4b00fe01dc9ad86bd01ba38b66558064929b44441d9848f1c964cb4294815b153216e44a68e2ca63f1c4400f830b263e082479282a505464e741c2531f8e22007c1858351040e392c996852902b62a64a1f91c1129a18047168e0d25af123c8884a998d16255c54c51c182b614a4185922b0dbe16e41b9848f23814ade06c8127017d392e24b852719b21a2c4ab84bd19ea3e0c725860099b3149c24b8cd9256e375c9cb9100a59b17cc37352c5918a498e2828ca6a4bf444403281531f2948c61848908915328dc5188a2b13ba4ce495f8c6d115232628f3cb5d069547661bd87712356431c91e5053a0a623da886d10d0d4d46ee8038278a3432ecc51b5193878e0b6c1fe4ce5946e4aa46725173913e42ea8a1c4390c41449638489c306f61dc48d590c721d9446e1e38c24a1ff265c07c89c6a18f17cc842c3e10ed5076e0ed82269ac31b2c6b083fea0fb13dc3028d05149941b6384837b0ee246ac7b783250be63a5a7fbc1bd0c0d3c8e1e592f49e1b2cec57f8b8c9deb2da457c93f69d7b3fdc6734ca9808204724c9c1c10a6e39d4066899319012e6607c850511421f3443f8cc90c2e425c64490b70c46109c0628ef4917321cc3e688131e451fee6af86c90d1e27523dcc68f0ef70b6c3654687806e00cc01a90128c7b1a1c388801f0c7a278c4f089ed13d23f9c4f787090ef63b347df8f291ed91dee4f4892712ba26344f3938121ca479c0a2463d8d0e18f43dc8a171416251c4be89ad1a663c3231ec6870e22007c1af85950e123af450b8a0b128e25f44d68a2f0a0a411c51492fb19521a3c45c88cf1dca1b2c36482e105b613d43bd85d5174635043d380510872200442f84810c7a097415a80010c462e64a44477b89ea1a3c2828a451cea1fec41f80d117464f843bd907910de18f455b82b514d5411e7df8ecd1fbe3ca61f08eee9953332440987cd10e62284517897d128e28a49698ca91a0210844ed8f23086e18c44e385911fb13b36766831302b6429a777c159167a3c1a75ec6871e521c4400f87091d7a19c477791249e0f01f42f98ff10dcd3bbe33888a119ce21cc7838eef13a226f47f7c591011d3bbe43f8873114214149f08f311f563bba75ec70914264b2c1d38ebd11fa2fcc3a18a250cbe3efc7f790471b6e1ad41398ecd02b641b2823c07d0be6056436f8b3d00363fc624b80ee9fdf0f7c1f08db69d7b0e9c4ba88731026325475e85349e533ca45034ecd8d6a09cc766860f1fc3125c32e4fbf8be2251424a86b315524af499285b92216255c1c086589f4718847b0843b292221127b7c3df277d3d863108ee5087210aa794c3a7140225944ca892f149e4f9c47e88a1169207d46f64f0d945e141451b92a91746350421c8749121622844398fef0fba408c74190fe8f733c3486187b924113c36506898113623c4c51883a70ce21d0c47e88a110e64eb49af8b489ddf0e9c3388fd32912240c3c988169d7b26946f18cf89d77442c4ab4ded9992207c17c8c1d0fba143c2888c250f02188434b87ae986b12543558e9b155201ea3a7c81317dd1a1e34386c10e9e263449389e313c227b4a0d89ee8e9f1a1c3a78c35146d1d3e3438ded0e9e3aec4cc8969176623f447b8873103e2ba478382f907961d6470183470e962bc40528e909d771d3c34387b91bd93a9e3a68749077e1a3472f47b98ba614145d988fd11ee2404439887f1fde2ba444f87cf1e62416c30287b90c0d1d3e343874e9d37183c8a14e8d8c562ed26f6cf130eb1366647e87b585f21f72343c711003e1c241bd877123561a1c2f98f6d064a0be443887b48d0f1dc41bd8e9707c23db43438fde9a473d845264ccb892a46ec6324c4d85f245f261aca171416251c4be89ad25520f2c17c8d9895eb3f7c00783250026004491e883110ba506a558c07d02b216cc2dc84b11c42442c2e2838b0302469c558849b003209e2558c49704ea01da3a7ca01141628346918bb88d0f1dc41bd8e97177a4b641f0800f064a004c91e82f91116141457a42c3a18628320d1c6fd178104ee129824f0586089a055c1c10e6a30d484b401f803e02ac51940c98cc21a3c53d88bb055e3c3406440ab803e28244fd8b37027623f200fc01f0156277c4f989f1132224ac962839b0b8e068c4fc868713fe1a541e5874f121621fc66487ff0aba10ec8634687834627e41cd85c70be217cc8e782ab0d0e2ac44e64b958cc23f92558c9f113e6264449592c512c227f49ea88a110e621fc5a492631dee15740f88099276d1a1e38489f116a2164455889fc834727cc4f889911256)) (q (ReplayFast.packedGroup 6 0x3261e58a0112d22664499830b04520b040648739233223f447b85d90bae207c574874b0d4a1ebc07786f7240e4152077c8730fba14c41828303212503267f3867b0cfa0324485890910e62cb402c873d22a20e3c3d190bf018203bc29c87dd084e43c2077c81f0dee14243c0821d20a903261e5874b15e2380c5c286a527be291403789030efe20343c981bf0756351a005c711003e03bc00581c3019241b4a0e8a0c8193070c00580ef0e22007c064870906f61dc48d590c7001e00447ef80132876222c42e88310cce16d2064c1c30c7a002c36080ef0e22007c185859505b6141406483530d0e45fc39c88fd11ee2284439887f15d232547418c811f56109c04e8bb9136227744e480cd21611a1e3338e4112762684a0d42db946e3e1c8c541c38c7a002c07782b1038628349ff8a051416174c0b742b18e121dc46d741c38c7a03bc1a88711003e0c2c2ca80c98192070c39c88fd114221cc64080c11a960cda0e1c505128e28dc954897d14522ee47c38b571d62242c484887310fe22dc741855d0c7210e424090f110b1032628280c91c82174c9188b84819314144a38a37255226b44be8a2917723ac4335866912162424487887f113e157476581c2801703bc97d800b0192281c50289cf0d1e3f92064c00b01de1c4400f863d0b2a1a1c97d830b05620d4c06482da8563068c28282b1071e0ccc19a81ed01822d2457f85348563068c1588743018223f419b88a11a951a1e97d8a2f134a24fc51289d70b6b2fcc10c88fd120245fc664889f060a0c0c93c8cbb0c4903260d185050d0e3c342da868f0f1a2ff47dc88ff1202109c04684f50192227c29b45b58a0a1a1c4e089a113aa0ea41d58ca71fca4f542e885d50d322284a148a448347068c5144555924223ca16dd2fb2576109c282868705b61d0c47e88ff1202240c43f8cc911a2227c3c98acf0aaa1a3c78e8537019115569818cee85b728a434782da8563141429a886f10e62adc47e8743145231b44ed41a38d1e3f944ed400b8c7a068c158800b2449068e31e835101de1c4400f81a325f61c241858a07140a282c347863116a215542c887cb115623344dd8a6b0d96070410882d704a2377c65442b18c7a0d440778711003e0c2c00592ad066a081c92f8f9500c2056493e80ed038a3782005c711003e18f407781a30e124bec1c78505001628bc4d2893f0e862d442c888fd1202240c8bf912510fe227c3c98305060603e40e085370ac20ffc1fc82b11849002e28283510e1218c45a885910b6a1a343478a2913824c0c3a18ca71206171c3c9800b0edd1ece53e9299111516d616d874311fa23fc4508cc911a22d24311914f0d950b6e28286871e1a26b44e381c11ac22e6416d82e1112a264c30644fb860a1e020d1c0ef034618f2120cb39145d068e97d81a329461ce447b8ae9048222a20d1c2c30a0a1dd40d18241129626044d88a31146e28ac6f792bf139205142ea8ca68483174c98941a386a214143ba890b121221fc1848def21fd03be388801f0c7a068c360811b01de41b45de85050b8e329c438912482370c2c308827519ca4a04355801102b20e2ca39911081df18f40d18711003e0c2c07786fb110604ec6c881a30e22007c31e830b01de1bec08d88830d820904905813b02b60fac007928f200e0e1c26e802b05de18ac37742418276171c0ad87010616061c35e8e0d1f0a0e3c88880c1093a16d4725413b82b61c046c092d70b71046e07787010df618f40d18711003e0c2c160888302b6046c6c882730b72123c890411b8e22007c31e830b034603bc37d888302b60d4431687330c1e1c04360811b24160fac007928f28621b7c1c38bd50056127427d85c71c8a0e3c3778e4b048204ec93592b7018232042da886f156a1c7e0808ef684830904237411b8e22007c31e830b034603bc37d888302b60d4431682c10e021b0403f81870d7a318444692ad0276444c060838f0082127424785b90b8e16d45068ddf13760f2c5a087c9023516d62828af514ea320401b84d510de2be455a88930f663a8435287ab10c613e485d40ef8c7a068c388801f0616339482380ef002e14a40ad8e2f03ba1c1c03f86bd111a03748e0871f0b6a1c84a428b4d05de502c9ad51c186163394717807f0a52056c35e888d01ba0304889833300c60e3c728868d15ea283436389ce94eb141453a518b946e1b1c4ed50478e22007c31e81a319ca0c2c1a882c101de14a40ad8e2f00fe1af4630888d255a03040bf838f1ca21a3457a8e4b941a282c6878bb895eb3204437887315d223f457a4e2f82b60fac007928f070e00ac8c54c6182b614a4185807f0d7a22341988bf71c1a4702446c15b0a5202fc72391a68d7b036408280be81df1c4400f863d0346339418586c111061af437e8497111a318403f85051e2603bc5058e0d177236e61c78d0e99cb1ab4139928098c3125c31e81a30e22007c185888d00fe3e0c07785c71c1a0e3c8888cab09761a3419d84370aba21f443f8b2d12162bd639e8ce4911b004c1f58c6500c250c235ec88d00f201ec35e48838d823a6c61a888d00f21af603b8af483471c4400f863d0616068c3848ecd1d36411c7df89571e0e220c00789a31b6e0c944bb803910ba20c401785050d79255e766801125b23bba441c1a30e1218f4388801f06161c1c29485031f7e) (ReplayFast.packedGroup 6 0x4c777c00f1fbe50ec00d86711fc93af697d894c9d770f841ef83bf1eda4b64009800f1fbe50ec075801a9d6f13842354cdb86224b0c1c2838d053e336a758cd61138d122e24584c09cbb28dc4f689db1a660be410c883a9c971d4c5fb831100f138be9b889e89c4b28bc4f68ebd13b52e5e1898b969bbf095416a4ddd9bba1d326e9c2ef052a0a7c1c24dcb854a08326e3c6fd220e16ca6dcc29b16720e2a0ddc1bb13dd364653e826f04ca4a6403c4d8193fe35ee4fc8fe713f935867f389c29a8f0be4844439b8192056436f8b3d00ed032603e807f1fe1002e00585210e1603242f6839b0b0a4b1c2bb843708861104775877119de00241ef8ecd15c21b7c34681ef062243dc97d838f021a220c31088ab165a1d0c0d1c1a3145d33be03f8a8507c23bbc9374ce58ce228c2536d1b713dd260e030805f0d1515be4ed8219253910b649d8971134229b20f7c03f007615f2064c0c90736171c0f7800b085a15bc4c14cd9946e200c630cccd1709260e3158ca918c2260c667d31d13fd318651b8983970a243c44f8909165a2216651947890074b8c4fe456f83de10b4005870b0c5a4d52216c00b01920e6c2e381ef085a12d496d92b50526466c85189cc896b18b4637442da4c2260c11ccc61170903260f7862b0016161425a870b0a421ccc064830b22060d4c383880308861104092858928ba0b6c30985c70bde00440ef8239071e444427f8efd08422ff46318a2a84730c2ca0181530ea50496290830b0e0e2bfc01f815b027617bc2b7800f017e0cb43a940c983de002c2c2870b0c561ccc25a8357085a0b6c98880c90b8e08e45c240c98b0a1c2c31587330a4244042bb8573024a110c2208efd09fe126c0644753a8ce0e2a1ebc9ed07ae276a216c00b0b0a1c2c0f7862b0e6612d41ab86c10a422bfc45c85c70bd617bc2168e490626056c0838579017e10dc060888513ba1d4c4f748858c6a333c442442d8c1e125c21686ad215522e629091010aee2c4c98048859416251c4f689db135a4aac17c82190852415440e8b6916da339c75b81f7117d0b1e37a86eb058e0bba25ac1ef001612d4506870b0c5a161457b8c6f110a28da25ac8b900161c2c0f7862d0b0a2bdc63784b494eb199c4f348b980161c2c0f7862d0b0a2bdc114852118de2bfc45c8a750b8e17ac2f78cbb199f509c189815b001e0efc165838b1b721d3265dce49021a374a53aca7518fa29f47108cba9173282c4a389c713da25f417c83cb11723bec44a838f1976171c6514cbb8a4215dc53a8c7d0216509c1898d811c5e0b2c5fb4bfd91461cf254cc9c7153228a211cc909165a08e257fc3111f15264e43584f884731ce43338238910b2bfc4f744b58b12171c5c2890f113e12d44844805874e2aba2c4c5210ae615dc53a844317f912d65968607038226dc5d989c686570be484541ef8656264c0f784b513fe404451889dd100a272225ac99306560e6c2e391cd1216207c57a8fe7294508b62398471096a14020f7c9930656002c38585210b1207bc4ff92b514622774a0c905106a6313c1718219071e17f4399881d10422da43fa8a8926ca18941168b13086e07b4676923683df002c2c4899306560e6c2e3870b239a242c40f81ef06a61ccc4428af5a6ba27e2442c317239a242445b890b1992207c45086951976333c1e28b871cba00dc57a93370cc22a9c4428619039a095c7a68e2895eb14842fe8af4999f50b41bb8e5c95eb148457a8b8699771b1c4e64ca986a6373a637c3551b9d31869fa89089643306c4f04af5886e15e4083803b26ca0cea454c9a305e10cae00585850655156613c838886571dd4195800b25f62c8416d85590b8e2bd445445598e1614842b98577088611042ac8bfd935e2eae2dc91830b65156638581e30ab24c42590c77500161c2c4464aff85f22eaa558ca2913da28bc59089da900711c42098fac8ab30f2c2bb80f11006306c2ac834a90070dc46bd42b58d961b2417084c50902217c40182b5155a075c1a64a99879631ba53ac5210ae615dc20a89af0b710cae005870b0a420cac18585fd0e0e3a6c996942702b604ec59a85ef001e42a41398bf722220ecc2478a990cb10cae0058a7513260cac3078611265a4a945588d811c4229f2558c15b166a171c2f78b99001e0e3ca35432b80161c2c2c28ab115fe4cb4290832a95630c4c5584aff932629d466c865f1d7633d495285c715e923ce38588f295631484a13815b166a2ac42f78aff001d2ac60ad8b350a4215dc53e8ab11c423aec88480089733343c9894b41858e094259cc2a707792bfe13992e517ee0a9c54c4af58e7251ec47b4a75a946264e005870b0eea23ce2c2888d8c621cb2441c3550b121c2c6e3483b999e1d2a343cf25070918f67128f248a730be48bf45178a2e31ea064c5b10b72054c2e2400b8e22007c2ca863d062e002c50080c90a72284c3438a1125f6485450b921b1f7223f447f913f09ee13d445088d11176109c5a48c99229638f45538481039e372a343c5390e123b347df85b592ae3c1c91e45398e124762064c00b143203245088ead142e414c5f940c9801628645008969133224cc31e8711003e285c904811b0192274495086c704322f9c35186a50386242c484881f165a41548a886f701de1e8a0e1c3cb1c062e1452293df0efe240c0df83ab1075)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c0c88f6d0c1e17c43598bd8910f003c00980388fa307140bc817d0a950bc603f8f06849333ac4ad41919d9a4b344438f6d02b62cca09dc1f518a102ee2f8813b00f5014e05d805301521c242c7873306aa04ac3b8852d022a28e49c98b23269d02ee02980a902561dc4384851b0b2a02ec2c08b65245203c44d791df086e162497b827f032227f451789c706020f040e083471042207c54488370c4a489c60583fd0422276c4f682d71e99064631a87090b02092475d820b11fa23dc4818191167e228441387930182153421082f122e2185a178d16b07820e9c925932125aa06fc0e79240849344540248efd084244fc5ae40bb80a604ac3b887090a360bc44fe8a2f138e285c1e081c10e6a03e448a8823103e2d9c41b811d20c601044ed824901750bc609587711d6a014c05487090b16146c86988a91d7624d40318b9b077e1dbc68982f1128a111c280822d08d6010421083c113e626e407c81c10c2e1f4408e4d6d8782473a689c93500c6146c937937522ea4e549294b9b973646146bf4b41872e417448187931ee20fe48b589bd0c0639da49ac51b25ee480ca4548a98b16014c054812b0ee21c2428d80491ada24d488a85b10b761404968894485e3005c00c83151c4d02ee384876f01520d4405d807d24de0bc42fe822681771dbc05488a9128a13942dc80bb22e922a64548d13168137b61578dec9aff27cc4dc89df01f207046b242498152146c1a889a700fa069c17892f70492089a4d3d2d107c6269c7a0405382561dc438480531afe28e42c789ed011e4d3a6bfca390b1e0454296808f27262c8e8c28b23265e0e5c1e08e9d0ce2293c49189591caa35fc47e80a111421f7402b84070c2d1d3e06d854c80af0e5c02b895b1caa23f40b2874e9473163c28d911f01ce0d4c8f5858f06a628e4058873280a71c2409587710b8e17b402989fd138e285c0e087351e86208a029c51b1d6a434c5cd892b12c226444f989b90382014c4ef907d149e23f44818191167e228443f87930196030c60f81f50c2e3e8453240538b162d444e682190e7223f4596887f00a6395a5cdc58b072e2e6c74e89b51d763bea869c6711d69431e4fe83c11229424e60887349df7417447e819111420304777d0d30a993aee2c58b509d6b270c50989f915732ae461c4d6da5f635b4747d2fb034535b65ae93090d1e3f944e689b5173714bc82e4b5d938627e457a8b5d187104ae384888d0255082e9e5867104152cfe8c288fd1206204c3c990ff22d524564fe89c713da4cc450b4571841606468c288fd1206204c3c98d6d22d504ae29e812b0e12146c0c890c71d9a2bfc2b88915128a3f7c007943b00263db4898801a922b15c409581910e1214f448a87670d663aea48ac5f11d7515c6384812b0a36064457f8ecd218e14f41858e2703c615c43b489450d1a3bba2b8cecd218e24542b88766922b1a343598efa8ae30efc2f685f121da48f4007943b038203e400d82e30432479c1fe41918a7a04ac3848571167e02a42f981910be21da4a02891483231c242b8853d27264d3c8c2852d0b2a0efc2c5873122f62c8c1ab81150ce24d1404292f902ca026c0c88eb4967f1cb43978a9f8b1e0d5a2b8c53d0ae204ac384851b0bfa245454f9103167e01222b8cedf0bda15c43d649158ed61da44a285f30d6a3f7c007943b002624548e74a9f8a3604ac38485fd0a7a4b442c5872d015217cc3b283e305962a7c2a3854b12c64caa54fd2030b76169443d85010cb21c0c602846d00560a945cd432986764d6403c422385f23592105d05d1d1d04ae384851b025601fc04085f123563a5c3b38a9f09be13942d885b92406088c1bf837507021c1c1058e250652414e2c7904c86533e041944e2586a25132105c68505e60aa40ef820b0c26078c024858b1bcd088e09585f10e1246ac111412b8e1204ac29e86bb0ece1da42f98013001e004444583e30e12004c007801100361a3c2c5872d0c623bea6b2c34716ba492a638ca7916ba3dc2197c3e30eca069c2dc8d65175504ae29e870902561da41ef832f0b1e41345e09053230a4e4c060934f074e4222197c3df0e121a142c5872d0e62414c3188c7106ae0cb4197929124050ca62c5905282571c2434682d3059a1dac2f683290b1e414c07280db0e6204ac5e0872d209a146c849870725f61a1471280b10a8e16ec2d3850108da10dc7228019062a0e24855c38f18d21d0a849cc050d0a02c48de846d00c61402829c72d0a36424c2a643298e12146c85590530e0e162c39687310d0a02c492983290a9943fe1d3831ea1ef439c1c4505385a61c243b585ed111a301428d80490d0a162c11680b108da414c2a350ab8e1232d449c90ab111b162c44650b18a364f7483f50ab86ae162c39850a3906a30e2849c68501612cce2f88b32a0db149c24b9174996739a44fc44918b7216c40bb84908ab305641f085f300fa01fc9668fad0a4e0c2c2d98cb3221615627a6c3511e9905ee0bd81c4a0a712dc2805051903e306a823c07d00ee0c4c7d64d0f9a1e1d227f8cf250715015602a89ec9f5b46ec1c64f95943227bc8ae89c89f17228430e831d0fb9387e13686830cad1a260ad868914f932ce7108cb30f2b018470f46898d121e527c2c10f039206c20f7c013002207ba7a6c73308ae0942786caf328753bee1f083df25b2) (q (ReplayFast.packedGroup 6 0x1ce49878ee9276628bc50b89c71ec2181c21d8ec89ae70c2c8b447658fda0b343b2868d0bda14b48928d73085e3d348c5c5a724061d6c36b4d738a5a3d342d285a72406146c5cb91690eb61c0c03c87151ae6107a892c7ed059a1d942f6852d224a2e5c7a651259a8617b429691251e9945ee2668f10a24b1fb4166876521ef146c2a3907f0b1a3e0487b47eda5f61fb421092848fdb1fb497d85c726961c4c4738b2d0e722a523f6c7ed0be217cc2f6917b002a005c00786d7224945ee2f985f122f602ec00891839b523f7a8bdc7ed0bda317c892c52d1e9b4bec38988e7165a1ce44fe89ed05f64492774c8e711da2cb45448739250d317e2d385bb00a60f7c3bb91070ed11fb62f985f10a363d343f680bb001e004400d888b0cc21c4c4738b69116e185c210907f238e465a09dc13b1dd11fb662f87ed1a864d623f6cf4d25f6317c2f987ed085e4da4939807921920c3419c915d83da31ca3f6c51b18be3d342f6907f232e51dc23b80c1062e171c296871b11ce23bc45b8b671eaa4a0c95c915d0fd945be20a8e44a2bb198405589c28fdb1c6c477889f11ca2ad44738b690c2e3e843f6914f894a1812892c71311ce23645148a2f142e449428884f70e264c644738025165a2364203842b108a4cec538ca7112fa49544f650fd965a395a62fcc5f1a87108498c4c5f9e9a146c83f919708ee4bec38988e718be350a319c63321f93d362f985f11e9a02ec00780110036222c330871311ce17cc2f88d2d1fbd3d362f985f107be3d34185914f22223d041c2826524bd453e2f6851b28ee10cc83f80c122014496517868f1bcd440638988ef16ce239c87fd2af182e3d522a4c0db0b1a15227a6c05325f60f7c28d87770ed21bfc87f91011e9a403a880c15b02a643542108b00a1ab146c2a390d520fd43fe03080630866403c0ad91bc8fdb1c6c4778b6711da2a2446888e716d2185c639842b10961fb48698a1321a6314c4e150d38d1e29ac365828716c142c63388e54a15719c49a2507d9e52463a726ce1f198d124677c851b01021254248807b0cb2393407089b32591406667a85b10b66123c0a68e091cdd30be07c8fdd185d0fbe359849515520fba79ac51b1e69404e38b88e7165a31da7d8c659052a1bba7c5cfb1124246ca78ad33f1e2a31d27b8cc4f0e6a51644ec4f0587c64f12615c15b0d1230ac2dc84d90dde0a5414f8bf69bb727b44fe83c11bb63c1438b4b5d80222d727a6d0b10be2054c0bf85b70ea602ec24d4f4385da094c15286ee9e830c44008826f25b20e12786c8e711e22cb43c9947927e23c1e4fe8f8d13d93bf64f6902913b53bee9f694791d6b1cd450b4e77945e445c5144e5996da2cb41f68d889caf4174978495f946627644fd895f13d5379e3308ada9bb732f44fe4d7f81c20a5a677ccef17e6279a6b2c73d1a2727b49d38b148daf0f7c36b8078882736ec2094cef97e64c52675d18f1fbe4d345524bd9944e199c5194b8b946627ac684895a96bb3f7c7b683a71cb12cfe1e089b89667477c24d8bab00c245ba591c1bf07f10a5e18583e907660a5c1c54a7b9d6a28ba373c51b002e0c4c0ad86e7022229f4524c541017d25de1f081591f0924d63e891229103146c2a3925322d21b7a226c1c113710bc6440822c8257146c2a3854d0b7621ec06d860f217902ee2f885f30025014e09587710e12014c05d82f1089a17b42c08589011e3a3a226c12b00a602ec17887710e12146c2c58a17145e28a434789ad128e4beca2e8e8f1d76023c4f69253138e10849698d9b113a229421c843b156e29745b38623183a4abc06180bc85e31c2428d8ecd15fe0bc41f78fde8177014c09587710e12146c05d85ed0b022d949148cef086e24d42c489870882113400492fb18fa0f7c137831115c20e1434690aa926b1c2428d8ecd15fe0fbc00448b5874e351a3fdc3a7149a0be45c542b5984a0ad2209cc510f3d0ad607c9019017a459205dc58b00a604ac3b887090a360ad47668aff05e202ec45483a707de003c6db8013110e0be401f822d0c623c321f7c51b126902ee09580530e121dc415a851b15fe0bc4766830b14723aec3838e270176003c6db923d21da50ec4bb802f10ba20c407c82191fca2ccc1a5869906920f2437b8303060a2cfa15ac58b06be146c2ca92fb07de28e40478413056a275489889e6856b1a3c7f289cb056a09261d382f90491104e4f4900113ad0fbe28d945d0b160d7c2ca841324a610bc97d925308421fec30b8a7b11fe0ad452689e6856b185c5b488cd14f623fc44e8a5d116a2adc3478ddb18c634045358e3d0d963b945538f1d13c6249c1f784390876292415a47fb934a24fc4e18a1313d2006c0e080f9074e0be40e58d65149a256c1e383c911fa030c40f887f1f1630948b2850f203202f2209d2fb0a360c2c75d8707164601242c5851b16ba184c20c84131bce11c42a384ef0e4e16ec3fd9113119e07b45cdc8a116912d7602481cb03be2d744da89d113aa070407c8c170f9622ac46681191a021fec060843709de388c1f44b5d84323f9434c868f127625c44d089c1142203e4599834906961bdc18283c9167f30948094b33903e4f52591c9a5127e270c5098a2513ae03e410c8c17103a22ac1a4834b24f2189418283c90606309249ac5f10d6612545ec85b90c1e520a454c2f11d9a) (ReplayFast.packedGroup 6 0x28bc4a389ad13fa285c4e389ed185e3b94a494ae595ca1c4c5198c69271d0a860298571025629241f8851b02762b1445485bb0a0202a49019445088e01dc3198ef904020a843d98211186227ac5198a15138a4e3c07c91629887207c8b24c318e26239c4728b2d14ba082c47aca17138e3f344f648a9a31e004461843f180a604ec09585711492480c13f83ef12ae3ca487688a9231e3f7c009923d0e2e0be4418802f003603e447388e511de2cb452e889f075e29e47ee83bf1e56295c73a868d07e104860958571149204ec2dd920300a6146c2c68a71158a140447a812115b71c348754ac580fe12548ba48f58152140488e846b008e10dc2238c05092e23d43468ae712bf257c5164a7182760fbc4ab8f2915b5292609d85bb2406014c28d808100fa3b3435a85010152048453880171b2a1bec37f870d11ea044422385ab149211aa538c13b010201f4766812101521ad4029851b20da494c03c857f163e111c15282a10c6608843d9c35b04950486054851b0b1a1534235847501b604848368cf1088d15c6095813b00a6146c5298cf50b6216cc24791150ae251dc6119359168e41fc03280c10f6606f469780770c220c34102826b0152111c94f81eb08de084411d910f22ae1a3460780aa837b014c0ac81bd231d1ece03e8ecd02b915c60958246890f111c235412b8be217cc24387b3240616ec280812b269615c405d8011001e00fc5384571a69604ec2d292030be217b435a8fd110f600ac152860f180a33cc538412b8f6604ac02987b30b4a169c90184870bda04ec28d848b0d6a3f4443d865f0df61c0c307861100f2391c05f80c127720efc2b88914891717cc2f892f31b4904ae2dd813b0a3616342a680db09161ad443d861102551ece24385ed0276146c3d9947718464d6483f9197092e123c88a916f00ca29c62f985f10276014c3198a4b1b4a3f7c38988e7165a40ea525c07904ce18441868e188f6717b4243851b20fe03042a3858d00a608da2e0cb6d16ce063e8c2818f25063c5c95744878be617c409d80531d9a255c6d280bb1fbe003c6d44419818208de11b80ab93f6285405589c4846f1c4c4778b67250617040c7c9b718a6278a09dc053027628b456280530276289c11b818f269627144fd8a33182e428a11ec0c1015504ee6a18237031e4d2c97d813b0e1a1c4c47388e5165a297439c8efb13f904ee11e85bb046e04ec28d84870d1a49bc9ba917508ee1064584448780a6365211ec053046e04ec697823d090d137e5148e3d145d136e27084151755121e9378a5688334bec59688b70e7239da179d26f034e1dba123c51b28fa3cd211bc053046e289c51686610a5a16545384237831e04ec12384330d0a4bec11b854522ba0fa211bc433222210bc18580530a3616c49a98be10f66126c2728269040a365415491130df608dc1794247831e0c2c9a58685090e480c2dd878b048e10640ad8d7e848f0c2c1d98b9704d2081400882a922260fa417991a30a82091c26d4419831e0c2c243920307662e5c3c585bb00a604ec9a5851b1862261c525807b0df610643898d9511ce23bc26f8b670c66081c1f480c121fd30c60099182972f0f7ca3044878d0a014c09d818f26960c2c28d85b10b664d6488a81590e26239c45b848700c60ecc3d9912f28964de424d8269040a3654270911305521bec3198237846e4f3a3d9cd911885121e28d85b302b216c488a847720fe2d1c9ac92fb26960c2c02986b7090e51d431987b325b2004411082031b2207ac3bb86fb0ed51ece94c87b31c7a006a56dc01321791b9e2bf858d002a1b9a0c7c0530a5a16540c78a27145a1984538ca330d1e305c46686c909ea1e3489f88ff11763ba4552478b87c20564803418f9a861e2c97d852d17ca4bec5148a2f128e26b44be89ed138e1a3c38b8c0f15b6436447688e511de087c27a84f715122ad45b39287080610ac422884d14e21eac21e85110186063a3c5c58d19161e2a52bc7770ed91e2e5178a290d1e4bec3c584ef15b51e2e52b92fb1dfa315494347658e26239c5968cb128f1122e2f985f10176004485e41bda47a1e2c87641b7972e43da09dc0530eca28b4562813b00a61d946d282ab145a289c4bc89430b8e4d2c4e2848b240609fc5198bf31202227c3028607037a06dc73a448b82764d2c3b28053138a41fc060848b00a627ec2f680ab1429122e0298a27145a1a3c9ac8c230cc236941ef830b14661a1460b88cd0d9213bc245838d070a16bc26091108917099413780650916226209dc0530eca28b409d8ac5884244fc51947ed889e093209dc0530eca27ac51385ed0a5a1fb45198bf311fa23fc47b88a119922344562813b13f52b162d280531b4a146c1ef8c5f22d2462c3468703158a107a3f6c0530eca27ac51385ed0a5a1fb44fd8a3324b223f447f88f711423324468813b873a28b43308a1512f2250c63186190d1e3a248a1842b027621123f6c0530eca289c0298a2d1b4a0f7c3478053145a198451987ed1a12484c12a90f68fdb2e5c89a831302b6095423b83870c820e3c45d88ff18611d962f985f100a614b42ca87ed0d1a1d9405d800f0022006c4458de719d64d8c7a6c4f51dd32dcc5558f108ecb350c3b24ec9a2223d023b2c7650fda0aac97d868d0bda171c296934b0e26239c47688ef165a2344544889f1d42))) (q (q (ReplayFast.packedGroup 6 0x250c4bc8a2713d627ec5198a1517b22fcc17d94110a1e144447e881f05f61cd402b423785d21ac40db82f106b61c5c11b88e704222cb410583ed077e245218ace3106b204c2178c58d036e011c23884371c8a3014571801904220c54126870711b61d8c16a4255824204ac90182e90b4a169c35880530a360f7c132916923160e2416a870305ee107c1c7802b0422065421b86ef08a215340608ae313d628cc5ec895a84771cd44e242378e2e239c4728a5d165a0fb447a420b8496236c16a41b79cb22c2209dc71511ce206460b8d12825717b4029851b0a8e435483f858d0182439c0b982370a3616dc23b907f0182151c2c6805307be1d4c0db82f704aa04ac5ec8b8a82571c5c47388ef116e2d9c9578f550cce1902090c13b00a6146c09084330256082c11d830f01c2302405485710c66124403f815715ca16cc35e80bf0a7e042c178852f009112460078e1b0d6612449014633824210cc095823b0276082c2b880530d6a310c61745718a021a2a11dc0530242082c0958433085e04ec28d85710c6608ec34688a91e5201dc57286110bfa0c3402f826b040a1c343b081eb253e08440388f8514f604e460789fb216228ca454c1210256082c3198053027615c421088a884770484095820b0c6604ec21784330ae2108402988a91e5201dc572913901521844186805f04d608145378333067207ac94f854304760bc2454d18f15ba3512319c13b085e10cc2b8851b00fa3b3435a8079163e0c3434582a7054a390c19c85450b6516a619a833b84060d72105c12b024210cc09d851b0bda17c42f9820b061e038400786b5067643e472380bf0b5e05440328e670a030a9c1528cf28677480c2d28a571ccd082e2f985f1024210bc2108053041631046d2420b827604842178433025617cc2f880530d6a01e458f830d0d160a9c152910f1496485a095c33b025604ec029851b04161c344c3857f0aee042c319800e841716a402981210676108409d812b1812140405484330a36082c34686b3001e061c0ab8ae50b6609fc29f82f11152011c618803518a922a638a88e711da2da45968a891151082e2d48121067604ac4a480530242108419d813b025630241058500929310cc029891921f201944a48c438df636524a4c4330276014c8668949001e16ac08289ab0dfe36522d4c0530242108419d813b0256302428084330d6a365437d85a9185f4db49e492f698133b341f8433b8242108409d85f1025617cc0078ecd00a617b419d850114f62c0433890c68677014c090813b0be204ac2f9800f0d6a3b3421090f90b4e21ec37d87031356140407891850675257e38a907111c90cee3bb87690e2a0efc52f412b82760cec09585718a360fbc562412b80a6048419d842f084204ec28d812b1e5201dc280895f0ae215fc6ab913915b710dc3468ae692bf146c09d8121085e04ac03b8f290676014c2c68adb12bd14065168a330ce214022b8c43315ca09fc0c384210e26239c47688e516d22cb45b688d11512297455a85710d1a188c01a8c2e849f0d6c1274ae5a7b64bda4afc0a9086610842c6891905e20194023895f0e2a239c4768b69165a2a242b8868d1153505430d81fb274e2ec44eb457199ae3be2095c053024210bc210813b025650ac308801104e21ad42b886568c671ad46ca412b9d9a255c095918e891717cc2f8861100221ad443d433b80a604ec0908421085e0cec2f985f109161ad403c8b1f0ae3197c580850193d627ec51993c70c2d0cee2f985f11d9a255c6d2812b9fbe44ec00d41218276014c28d812b0ae2480c2dd812126960cec00b830f01c215342bf88a914ae14bc28086b30921140628084470c6514be1038cf3071e2b9438989fb14662714297873c95cb239c4728b2d14ba1cf4a3c8a719d6a27f252bc02b23f522a628d8ecd07de469a19dc121025604ec28d833b0e1a15fc58985fd18f90cee090934b027604ac2b885bb2406014c28d8a5701522b142808a7111522b943468c0908d6150419d4c09886e2b9c5168d3514650cee19d846f0c6601dc1038611061a09ac19b823b03d52b9690185bd288a01dc2238611061a0814135846b14de3022538c07d20da111c525863294af16ec09d80531d9a0fbc4ab8f2914e2004c8c78fdf0a82006c93a8a4983da0fa215acd1f0c49048609585711492146c09082b50e1a261c2bf923b0aed0ad609d812b0ae2048400b851b054229241f880a915ca295c15a4ae58a3615047c085b9092a44542434a5780a604ec09585710a3604841508a4907e2025c901827f0d1a1acc572800f006e061c62a8943135227ac5198a15138a4e3c21c843b11fa03e405e8c42856b014c09d812b0ae2146c09082a114920fc404b92030b7a461462f81870416250c4d48a2d13d628cc50a89c5271e19c447e88ff11ee235c157881f10fe316c28781f50569082e10583bf14ad317e09d83f1002a014c28d800f02224e3486680bf0df604e43b783bf041628b44f589fb215628ca105d1850e26239c4728b2d14ba082c50b8a79138d0fc61f78f29001d0a862c6874e824315c428d813b02560484929857f07e22b140298a49240609fc454818705421a345728037086e0cec03b81cb18aa250c4d48a2d13d628cc50a938f0ce223f46f688fe98ab1c4c47388ed11ca2cb45b688d114ba2ad4617c20b230a) (ReplayFast.packedGroup 6 0x16f40899369085e015c0298121032a146c05b804704c601fc27e8315282e11ca131c51b17562ccc18a819d21a104ee02980570a3616cc09c8571022700f421780570242014c28d8113272a1ac435785b90d1205645ae4113807a10cc21080530242015c0ca813b0b7a480c2a2864102260c54280826f00a60d6c2198641240610bc09081950a361b7c623876f0b561bfc131854909fa01ec2768269089e3d0c14d426386b601e431982630535044e090851b048e0f7c004898724fa044c1898db91855091e36f8ae1022504ee02b803d0842014c09081950a3616c42d98d9f09c205640a984fd130e49f409d8f81048e09be1df928b0e2e239c47288ef16d229745b392891c722b7c4f38f55063a4c6a123c51b17c24d4c134831102420e14153829f04dd04ee2c6831508e6030402392ab27420bc201ec13b007a02aa0dbc9eb13f628cc4e2938f12423e32055c05300ae16548c285010a5e02ac3ad82d5013605940c9814912f226a44f589fb146628543ea85d107a650442ab88e88277163401e813b00ae014c09081950a36091c35780b7036e011c23a86db05420cbc3b542a180a600f402b851b0e1a10fa123c58d048e16ec2de803d0276015c0298121032a146c150807f016e06dc23381a70923136c2dc446780a600f402b851b15c210fe22384150a9a16e4060813909220bc2150c58d0242146c63c8467054245d21accd091e2a271201ec13b00ae014c090819506b2091c2de850106c600f435789770a9100f60298121032a015c123836306b216ec09d864100790d8e090851b0dce1b5a01ec35b240616f40ca851b0a9213f41b1803d24a50d8e024846f087e00fc188826905370a6c4f58a3317b2342480f89d885371c5c4738b2d06c60e3c6778385077e385201ec4fd05da3d0c377845716720a9414d84ed049616ac897946900790d6609d805700a604840ca851b0b1a126c2dd86d706b205641f086410b72441c3b584db0db611aa36bc68902b6119c2dc435980ae048402981950276163424d85bd0a360d62320c15907c2441c3b743598b1a07142a484fd08ea11ac02384370c82261c1ac80c1022604c2320c2f10e2e239c5968cef105e27b22a4c01316b9126e28d85b10b6629f40ac912f08ce004424d803f110e13fc711446789fa3ada09dc05300ae146c040807d048e16f409d8467002e02d45d5813926460c54280852f85aa14ba280c70d0afe162218ac1c50b1a0c52233c05302420654123807d00ae146c09d91750b7a057426d80b7036e043456c82d50eb627ec5198bd907822d0216ac71711ce23945968a5d28f20fb453841b78b1a3f6205bc1b7016d04ee090824724060ba42de80570d62014c0ca851b07be09943b782d50dfe08445cb838f005637ec37784ef02760d6c440846704a60d8c4f58a3317b240fc4e243638e2e239c5968d64827716342a680c102760bc64f58a3317b21fea09dc13b008e40b4238424780ae091a05bcbd908c1015e029812100ae17c42f9800f0a921ac41b180b70a0219042f685c705e21d6a280c43324e644d443b815100ca0ba42808e5a85e3015c05b80e1061e014c09085f10be6003c35881950a3651dc90182e914ae1bb43aa8cb5127102de02980570be217cc00782f1002a005c36b85ed0b8e02dc3ad476385361bba05bc2f10b7a409c0908057002a17c42f9800f002e1b5c90182e90a9215143588053032a146c30988a901e202dc38387550ec61bb414d82d5042223d44f589fb14ce28ca47ad18512bd236e023824c915310cc03282e921a238c4232845f0dde197c40cc81908c327ac4fd8f0113b10bc609085f10be6015c0078549086649cc0a8806505d20bc41b186b110ee116c2308be90de5206638b8efd21fa239a2a4c0570bda146c2a4830f26b203849a585a70b53391c05f45498be217cc02b800f0a92005400b86d70bda171c029851b05421d6a2a4c5f100ae17cc00782f100a617b428d80570a9241fc06080aa85e3005c0ad913506260f7c1c387950935015e2f985f100a60bc42108a9305e210cc21780570be617c42f685c70242014c3588079061a3b249b485a90b7a480c1748a5701621bbc8138a8f08be43443ad45a98be217cc219842f00f23b249b4830d00a6146c9399477219216a472142f18be617c417880bb0022222c2f885f31fbe014c69d8da485e3015c9a585ed00a6171c17886410eb738ec35ec9fb146628544e2909307d919061ef8d7285e3015c83f934b0bda014c12a40ab81561c5c47388ef165a2d9c7aa92af1f964a0a12ac0c104774404095ca27146628544e28c53182e1f2a02bc5f30be2014c02b84211526015c2178053024217b403c812b0b7a480c2d3854505e2409c12a835b0c66396440e88e70e2e27ec11d8a148c670ba431782210402092a178c3df0eb504ae02b9273027210bc03c805302560bc42b8c4910a5f27ec5198bd91ca912469068dda85e349cc7c081210d6217cc2f8851b1e82054c59c83bd05d209be72d854a8257015c939842f00f20d8c2c6812b10ed09562c68a8f046f04c4868804706b104ae2c681210d6217cc2f885ed00a60f7c7a0815304de2ce41de902719b602c417482210dde0d6422f912280af17cc2f8805300ae369405d8fdf0022222c7b686671a7d015e28d81210256014c0ca85ed240617c42968255046e)) (q (ReplayFast.packedGroup 6 0xf435485bd1c123be4a2280ab00ae014c0ca87470a3602dc09580771cde041409d870d0afe042c2bb4105820a1dbc1df81a122ee055c0db410593f61bfc08283c1036d04ee09d876f077e06848bb8157206224520abc58d01b608da09dc6fb0dfe195c11389b3052a1c544738b2d020a0d6c1258cd2820b04144d5412b807a014c090819500ae02ac05980b70d52480c2de8e0902263be4809918e822713f424a8fb0816f480c09086a90b7a382477c805307de3934794826d0df61c0c4d188870cb21dbc2d58f5307160bb46fd824c8167146c01e805702421aa480c80ab14a60044029918f0e2e239c5968c770a3602cca3b803d00ae048435490190156386c529801119ea002401f8ad90b661d1c6638153037a030401d40b38a3600f452980ab00ae048435490191eda3f7c029918f0b6604e438b88e7105202cc8e78d6d25a902ce28d803d14a6014c055805702421aa480c918f1fbe3db41d38e1b19ea004417c80090e2e239c5b6832101820c7c0f68039134606542d98e4d02a61bec18a876f049e3d4a055c05700a604840ca803d0e8e1aa428d807d1d9a02ac2de92031c1207140959445251a099c17494490df61c0c2d586ef00f21dbc1df8113016e038405f8111269602cc8f88421252604ec4fd8a15281a3dc209dc71511ce2da4596861b03da32bc67940b7876e0aa40f680b6822715fc6ab857708924a6a05bc0b7135603c4089871513d627ec7af8a328227461452f40b7836e044438b80bf11ce23bc06085c08157015c090803d0d523b3403e874700a6146c67a85b3264602aca3b8d2f0a96044c0a8817500f217f4186859306760ce2055c0ab0a36015c2d98139007a33d40908ecd00fa014c4fd8a33078204ec1ac40ab8156048428d80570b6600f467a86a91d9a108403e93230e8e146c2a587170226239c0a88b6900f2335ca2440ab807a3b3403e851b1226015e2f985f10b8e014c28d8057015636940048011110e32c487680e70b1a1f4409740ab807a048405b803d1d9a015c0298121032a1d1c354851b28ee02ac0ab805f01d2308c2a5845b0dd61bcc6d5865f05ae0d744bf9293071e35344fd88eb13b102ae28d805728ee17b401e81210e8e1aa43aa85fd015610bc03c830f01c2152c08981510b51044e704806505d2396a055c51b0bfa3b342f6854f065245bc8cb4057807a048402b80ab016f480c2d2928c80af015c217842100a617cc2f885ed0b8e36947b6800f1fbe004491e82f9106200bc42e871716022b7c4738b5b0cf619f40fa841311b102ae0908053032a00f43a386a90226055c48c8121007a1aa43a38053032a044c0ab80ab076e015c21785f3038e0d6c05b80792892197c40c8dab05d6088422f825082af382403282e90dd904ae70493d282271d7409080ab076e015c21785f30be217b401e86a900a604ac09d81c7022627ec50a8157016e2264a2482711536197c2304157824210bc09d8053138a1aa428d8e091cb608f42a541138be6048401e8057085e04ec0e380ab076e04ac3ae85ed00a606543548157016e01e4308811282af048401e805701560edc21087471c12019413382a903da2b7a09dd0f9123251b403c412b8e8e1b8c174944900ca01e448c81c7016d02ae02b842f084217cc2f885ed0b8e014c090803d0c6a146c2ca87571d9a255c1f881911fbe48f4418802f10ba1c5c17c83a711ca23bc5808a91162a2ad444f867b0cfa3b2c79f81f50f3e21543bc8c510872121202bc5f30be2014c0908195007a1aa402b80ab0b7a480c24585a51c124a3432c8da513463f7c44389b3052a093461f411386b60edc38988e711de2cb45b68b67031e03040c285af0cba375c164865f0416395c94940b782a23df2055d47f00ae17b4029851b0832153a02bc5f30be2171c0298121032a00f43ab8ecd12ae0fc405d8887007e1c5c237847111de13bc2c6889f181a43b201ec057007a02ac2de92030b7602dc21785450076014c0898057007a02ac2de92030b7602dc21785450076014c090853f0a3604ac9ca86b10d5e16e48ef817112ce4344059844f252647841f688fd103e2d6c87087151ee227ea095c057007a02ac2de92030b7602dc21785450076014c0908195025613f4968876f0dfe295ca5586ee8257015c01e80ab0b7a480c2dd80b7085e151401d80530242065428d8bab025601f49b38157033a01dc3b780b3061a08149b7827b067104ae28d842f16662eac2a285bb240616f40e28d6f18f2434452b82e908be1bba01dc053061644441f482970f160cd4103820502b607141ae80390076434205bc053016e00f49a580570227140416a86bc816f00f49a580ab0b76480c02b80530242065418591110f162e5c1b18501016e1abc1859111172e02dc27e811307d2295c14e86ee822703042a0847500920bb4377865f02261c5c095411391ce23bc5968b670e724aba05bcec90026463c7ef8d3b111502ae01e805700a604840ca851b0b6216cca3b80ab1b3e01fc04080b726d2152c2318f0526d2367c03f84330242014c37f811306ba164c49290c88227367c040807f0226054499982031c85044e032815d040e0bb400a8c96816f014c28d803d28ee015c2d880ab1b3e261c219830b26a62f84888820504aa0ce2055c03d20fe030428d8b4728ee014c11d403d822602ac09d803d0a7e) (ReplayFast.packedGroup 6 0x2be45968a89156a227c9d98acf047a26849f58a29085214dc8128789085a21ac0df93e8847b1c4c4738c170a0a1c4c4728ab511da2a2456793b311ce2be459d8b6907be00f4358807d048e1b0415589ad036e1e2452287ab10d608dc4f6823b8e26239c5b48c3b135a2be459d88ef113e320406084f90c1a06cc0df81c10f3e271c74989db069e379211bcc3b0d723e443bf42218e26239c57c8b3b20ce1e7c148820b851a31ca0e9c1bd007a0f7c3bb876b0eda1bfc34682cd070a0e3c155871311da2a248a1850511ca2ad45678fab11ce2be459d88f10f2606dc40b91ad0f5d07165148fd3144906f67668121807604820dbc5d520e5064647388e5165a0fb4585418f8baa14142ad80ff0c4a02f4213848482e31c6c47688e5151229748a190ae82bb445493240b3940a281c3478a0912ca265438980b30cc223b44728b0111a22a2452e8fa2820b0e4c1fb828106c902ee293841522e900f601d800b0be617c401e80bb0bda48f42e38da500760c94008800f007e2174418802f00721c5c47388e511de2be455a889f192a3bdc7cc8ecb0c0a1084277846f032a006c07f843b0872040405e871311da2a244738af90a0a3a0c08281578d32188a07ec50519622fec38b8bed11ce23944778b5b15f22cb455a889f1b76325439e8f3f0c0a034c25283a91d4500f601d85c70bda00f4766801f01fa1654055413b8f02230a055c6350276044c36082ab02ae02ac01b843b08721c4c47388e511de2be452e889f16763a8485740ab81561c4a0abc96113221c5c47388ef01562be444f843b192a14dc3028789229e264a09dca01141627c41cb83c10e2e0c049dd88e711ca23c4596882914ba2ad43c9828506ce0da473481d31e6e3bfa07ec2ab02761c4c47388e511de02ac57c8b2d14ba227c01b8277087610e459d8ea1215e2cec4fc89fd1d96325429b8605229e39d407e8fae8277280450389f112ca265449783c106021c6c4728a5d156a39a41a3821d01fe040461291050aba1a5c28790ae807b00ec005803c81fb3b2c29b87ab07521e7a01ec5ed007a00ec36082ab0b8e03f44bc89a9144e28545048a330a0a2fcc47e890110e621fc44f8e831f32181429b843b14a903f62f680fd0257284469d8a1681fb00ec01e86c10b8e1c4c09085050556239c47288ef16d22be45968ab5113e2cec7cc8ef71f563a8407e8ecb270a4094a1e40fd855628a47658c3b087603fc0808a45184a1dfc33580fc8243281469d8a0a82272f8c13b40ab91ce23945968ab51f3209da01ec03b001600f42e3803b0bda28545048a2d144e02ac5968bf31465042e3c68a1680a71424790884f160a10f201ec5ed0076171c38988e711da23bc5b488d11512227c750803d126628045088a13242a21d47658d011bce3b94330842709ea1b2c21e82e1249d00f601d85c70e2623bc44f8ea111ca2ad44768a8911ce2be401e8317055602cc2828b3b1f323bdc7d58053144a3b2c5678e83020b10e408080ff0436309433a80fd83e631ca029c71311ce2cb40298bf3145d02de6a789f880a700ec38988e5156a171c01e831701663bdc7cc88e715f22cec28288ef113e3a844768a89159e014a059c71311da2a2446888e716d22814503866122be30a43478a6b1ec2326436581cd10960b8468b4053887233da01ec03b0bda014c51389eb003e0d7c516868f007628242e385ed142a2e8c28282ab0b2a350401e80ab8d1e14146a08439087626a44a18d50807b28b4330868f1352250c5b488b724861ae461d800100a21e9c42f880104ba00f2029c5950076171c2f6805280af0b5c6ef405385561c4c472805700a64e644fc40538e2623bc44f8ea111da2a2446888e716d2239402989e113ce257449390e5274a277c4f191610c463b948a18ecb05c2073493640538e2623bc44f8ea111ca2ad44768a8911ce2db457c8b6900a6281449d8971142227dc9c58f9107220bec85c8a9080a71c4c477889f1d42239452e88ed15122344029871311ce2db457c8b6911ca457c61480ab12d227cc6f182fb1d9d02ae55a85051f563bdc9f080ff14c5015e38988ef113e3a844728ab514ba23b454488e715f22da41558057140e25d449f92cb142628944f48f911d062b3c35c94910f3d015e38988ef113e3a844728ab511da2a2446888e716d2015c4f089e712ba249c87293a513c645843118ee522864414765843b1dee0b843d081cd0f3e03f43bc40578e2623bc44f8ea111ca2ad44738af916d2015c502893b12e228447c885051f323bdc811843b1d0610e43cf842d01fa3fac3bc40578e2623bc44f8ea111ca29744768a8911a2014c38988ef113e23b454488e716d2198461486b91876187c2138057242a34046f38ecb09ea1e7c426843c80af457c0fa871311ce2da4330861f18761ae4614835f11ca2ad445b8af90a0a3eac7cc8ef71bc63e44531879f01fa1fe442a8f0b04ba1a4c01e405392ca280486c868f1f4500f631f917b0c2d00ee0599203024200f435485bd1c123be4a2280ab00ae1d1c28d80b70076014c03b8e6f061e038405f81ab0ede1bec1dd8657136633ca029c03b024200f43548053032a02cc90185bd1c12044c05593d1231d00ee05b8121007a1aa402981950166480c2de8e0902263be4a2280ab0e8e3ca41f8803b110e00fc2a2854108e102de05992030242)))) (q (q (ReplayFast.packedGroup 6 0x23bc8a38b2d156a227c2149025017634e407e83c7148a1eac3bf82211d963f4c11e412191ca297473440fd8a0a24ac4b0899113fa1c5c47388e511e22fb457c8a5d0f26063c64a40b38156014c01e803b016641f4359849515524af499285b92216054c0ad806501fa2262059c0ab00a600f401d80b30b6a1acc24a8aa9257a4c942dc910b02a6056c03288d301fb183c65540b3815600f407e81210df61bf43b080b3092a4e6c32e4121815600f405986b3092a365455492bd06da16e4381815b186902ce07e805307c23f7c01d8f6f0e2e239c57c8c95077e23c43c9906911ca29742828bed001e0044009885d005e20c469c80b281fb02ac07e86fb0dfa1bfc09086b31c2e294c0158cab285d048607e803d0dbe02ac1cd803b00a6004c008810b0d52460a085c39b1fbe1bfc37e86fb19d209b4915845d1956171207ec03d0156031e3b7892d0ed502ae01d80ab14122854063887d017616545138a330a0a25e44a1817117e61a8447e88ff10e603bc45d8c9510b23c4455240c7974a28ca055c03b032200ec05580fd032a014c3a28595018e24cc4cc89691402285c508871711ce239447788f117f62cb402c8a5d113e1e4c4f1873d22a21ce4185838f0752197c33687a300a21e7c3e3888f021648f426186af02421eac2f483c7043e32c4081834a824306e460a90450c19042e0ac83e1070d031e01d80ab01fa065409085950e2e239455a810702161c5c4738af9167623c43c988ef113e239455a8a5d11da2a245968505159e32545f68c17134234e4741902523d2031c0c7d0690165031e38b88e715f232542138b2d204a141474189a117da239455a81b714ba23b454488ef078e3d5c21687af107e031c0c7410b8e2e239455a810711ce2be459d88f10f2623b45448b690a0a0d7c01d80fd007a26b451480bb036e30ec7a48a450f5608dc11089ed02161abc0de83bf20d20fdc77982870cd631ca0dec07f10c628a4123823a82170c2c029803d00763f7c2ac815907c2005400c8387071a2eac1da863d03c21bf47c2876f0ed61a3436e8c6b11b6276a07eca07134a25d449f8a13144a28bc38980fd18fe239c47688e50ba21754182830315f22cb45448a5d0e7a454439c83a9084619b43d1821f078e1a840e940b3965a2be42828e83204a109c3c387a30f8243c41a38a7901fe034a055c71311ce2cb4055810b142102ae01d871311de227c4728ab511da2a244738b2d16d21b0497d80b30156141456781bd1452071429b83ab07524e14157842c816702cc502424b82d646420e9c629227a0d1205dc43b017506f638988ed11a21a3c78e850511ca2ad45448acf14d6239c57c8b3b036e087c52287e70cc2457c77a90d282570b8433286ca824f3c7459d86cb0d9241ac3d040b38d8202cc3479450820f00dc0198c5712d104163d5877901fe42da05dc5d11f3102ae01b8033246a25a2029c03b0016014c01d8a33007a02ac6d080bb07be27ec59b89030f2623dc41388fd103e0e5c1698d95142a1eb41df852100fa0c041b48c39027227142d98105248e2f540548c4f13b2161c02388b908ea1b84a2441058a4216e41ef89fb00fa136c56c85730152313c0938129134e276205dc76b0ede1ac43bb40b5802e35f2029c71311ce2cb401e812b00a602ec0558113016a2cdc4728a5d11ce2da435a8ae101520b1416783bf0e1a14849498301068e03c456c857708ae11441268c01247102d6477889f11ce2cb401e86b515c202a438689fd1a420b14290807d28921bbc05a84ef17a21834083844c817700f402986b5025602ac6ca870d0225014e029812b0d6202ac0898ae1077e1c4c01d803d020a165405d870d0a42239c47688e5165a2a2452e83ed135a251c514830111b243cc1a380f115b215dc21b85870c42271c34f80f5240d041690689fc817724bc4ca8a0b13e228141cb87170602239c47293bb1a9a20a452e866d0cde3d741b440b580fa41b403c4053807a020409580530e1a1484155807d007602d45038975127e27e41e083010e26298447388e511e220a446c8a5d0f2632cc1a3821d01e23b9c56c8577100e02ec5d581390b0e04144e182e51f5102d60958053007a02a4386852100fa020401d80b5140a27dc18087130782298447288f113aa29743c98345068e08440788ad90aee02ec5d5858708ae2704981839907fa279c16b824d04064c5a05ac713016a014a05dc017017502d601e88ed15121c34290807d0102340421b8ad9016a4792029c12b015627cc5088a130076280438988ed15123404477889f11ce48541808cbf11b224cc4b48f21109e1024029412b81563b341ef81bd0d622b8409541bd87be3b34055803d239628445098713165e042a055c2ab0076154c055801f14123b340b8ca33144e14144d4897912862f645f9917f11fa0c14181887f01de06dc3d78c25129d02de7ad8104815706f42a9803b05561d142ca81d3016e1b040c88635015605c411ec71311ce2be464a84270852320428288e5156a3eac2ea85d1167623bc44f8a5d11da2a245968b37204a26449d187890f5e031c42f818fa1e2063ca2d4171935a251c4be89fd0ba2175488681708323064438940b7837a00ec11e871311ce154c69380b6847b154c5f541d3837a00ec84f41bd837a074c76686c10a0a154c155803b0e26239c47688e511de) (q (ReplayFast.packedGroup 6 0x22f45fb942704e60f9c1f542db8ae615e42f785eb135e00245eb875283bb11442c0870b146e0f2c0ee83571cba18ac39941dd88a21604385851905b615c41858aff1c4e077445e80e10b53153425d8da68ae3276c10c8cd91006171c4109229151228ea0eec5810e1614648888aff03ba22f219dc9ed05f20cea09bc4510b1e285c51b85d3026d0b8631881db8b1e011c0478def06aa1bf40ed4137826e0b84023808f0c6237bc1aa86fd0eea076e49a807f00fa44743748d3103b6094a170ca37120a0f5a09bca3701ce0d4c170854d026e1bf40238e8d28410b86170835301ce10bc21988bd061a408419b911104063362170c35301ce0c3c87c82e120420cdc25d81831f8111462288a168ab343cc18089fc8aaf3ce45c48bb28a93033429a453f8e163382297c0c101ce14d4506450188fa1a7c31c44db933a007c4d8431b965a2be4283873d0e7214c4148816d09521e1c3e084db01a60c6c46c44db813a2362001c00301364ec47e7849b899e120a245c5190e16163c11b8a3924ce447c242c4bb0b85116e4ff830108b5119e1e8801f07850776185801501c2147c0ee854d0a9642fc25d846180be170a0eec1dd19e5117651b85cd1441114622889c688b70fbc51b8a19139231c44ff4451946e4aa45c2890b103e21fc6f88d66889b2ba486e42d985b20ff2224c90b1212243c4888873165a227c3c987cf22a21ce4303860d27e60ff42538d370b9a175c2ec879f12da21844e9443f938e28dc510841f838210662e68c9f21b9104e0bb8ff08813174c5c08acd1f310fc6789801f04a90e4e1c58385034e42a212ac39304aa28021f7c3cb20210f467208a36878728843338a1a873325ec507439384aa370a1b6cca31379047e4c5811e86cb18b457b432585f20c921b1cfef28ee039c1a985190aa21ccc232819e86b728dc699874886b3401c8598386869b44442199266863b2e141e59051121508e611c85c716ca03c49f8831d11f90cee51b89c713da27f41948f8e865f27bc8068a36865320cc5748837103e2e1477191f4863b207c18e432587222dd4605431da30a47d218ac75307d50bc68fb8c1b13d10ba640d8b8485c3163c28f874e85ab406c51141378b1e04dc099855102fa4102166c6730e450b263ba8ede85533fbc4e442a1880610f214ec6190d960734143822b241d0a6e21b8e4e850b06b4137428184c6282213dc7030e0a107a13bca1717962882137c5fb003e1802134c5f51aad099e00f828a84c714d412ac5070a0a283a127c5c9049d09469048a18849f239c47288ef15f22ad444f8c95212218142109032848f02740b68a64847b288c735823b8a1a329a0e2c50d038908de07483530b1e47fc09b422184322a5c63541ef8a0e288a0f0c35106aa27bc17c89c9141a422c51b41d38dee0c141818561036e30920e2c5531cd6329a0decf951392207c41b8c7483230e9c1e58bb3210e4284481418f903e421a0c6c50d211d02164fd808513d5060678981b7143105c60c6818b068d04868d888dc820f1a0c4b586ec81570c143bc40a9802648b2029c4ef1abd00ee009800f0022222a00fc03b0016007a01eca0b13e2281c52189ce803f007c01e81070156014c3868521007601fc4a286b3092a2cd45298ac502a2442c2e288fb2389014e02980a9231e28cc05589fb003e1c34290803d166e240c0828793022730e44e241078156007c01e8107003e014c054918f146602ac4fd811315b2042480a89c4822702a405589fb0602007c01e8a330a422cdc1cb83c111ee209c1b48139092102ae054801f0e1a014c01d80ab20fa1acc24a8b35128a3efc554815302b60e0409088988157007c3868521007a02ac03f8443016a479400a8112816f05645d540a9807a007c05481070152007c386803b016e1acc24a8b35128a3efc554815302b60e0403d81219c1229a2089c053007a00ec03d8a7d221609e47f18e2117ed041e8e883c2816f02a403f801f0e1a148401e9360815302dc01e8053003e148438680b3018e06ac56c84370e2e23b45448c910076007c290803d00a61c3405980b7018e069c2d985b9091e17140b08f2903562b640828717086e44e436080a9020e2b9a054c01f0e1a00f42908053016602dc06381ab0aee3ca456c810500761c5c0d385b311ce2cb4a3c85b9091e17140c088f10f260efc22b910b0152044c59b92930242080c783412191e21e4c09081c10422432c1fe4113834e06ac97e9247077e14848e186572706197c82e8f06820f23bc5b3879111ce2cb4a3c889f12c226444fe88851a522b8c81284d7057a4e8a082c10920c902de00f803d00a6148438680b3016e2b843b586bb0db602ac054810523c22c649ca80f102121c5c23788e711de01045968b67180e51e2082c03d003e014c290870d016602dc56d8ae0816f14840d581a709222b62059c00f03dd02ae00f870d0a42014c01e803b0d1207bc0ac855900322eaa00fc03b0166007c05b80ab007a02cc35992d1128a1db437d86fd06da1dda07ec301197e450c62881050ef2087c1e880ff069902de01d80b3015618d40298595016d02ee34c9450816f044c84f80fd0a0a1c5c47388e511e22be44148a5d156a1e4c59d8107017606dc18083c11b624b748348347043e087452280ff0faa02dc21140fd925625844c889fd239e1c5c0c388e711ca) (ReplayFast.packedGroup 6 0x37e06f80768c7f33d453e80768c7b277462789fe8a4f149c588463384ea51a2313cfc30e711806217846a8b47168c51945fb854a08222f9c70521bd17c639c8a368a5328646878a1680f714a4293807680f306bc6d1407780ee01ec03c80088bdb12b432a414d829a16da2f4c5dd1441171652293b50efd159e17c85668b83287450989e9138628bc2e481c11cf116d646d87b28b5f2bec4eb4571860227ca2adc5470a9610cc0748064889f0c0c182878108fe166a21fc50722f90a2e6fb8acd1ef508ee9019476832f12ec0c185c2827707d40009099063e05b47a5410b905a23da083c5f70bea0022075c985131237bc4d440a9897a151a01fc9c10476286a01dc5470a9612f435b402f8616057c3a983eb1699004e5018c81141d00460238bba801f398c11640098036463c01d943b0152492438d88e514ba2ba44768a8911ce2be40088013001e00fc42e8831005e002410c83cb04260d2c82a86f7060a2e14059874b0c4a171c2ad81970d4a48f452285750efa100c2bf8531118902ce5c986a309a6189a054c009003e267c00d918f00260044007871911ce02a4286923d0a0e2314386803f158102a600d918f15a6004c008800f1fbe23645b48745007650ec418802f0fea2a240548a590c362d2410c8c6b060a0c0c787862509aa100c09d86a68153004c008800f0036007c4cf8fdf11b20be47b682f716d200eca1d8f69165a2be442e8831005e07b40f880a9118a32bc90c40a9804e4e1429884270c2a091c3a0403b9fbe006c8c7871311ce2cb439c80a90036463c7ef87130076492400f899f2776003c008801317f623c43c988e514ba23b454488e704522174418802f0cf6179433386710f461e7c0598303205502ce46087e9107a07fc7708adf11b20c143bc8403080a1894310859b043e135c35340a98076492400f899f0036463c0098011001e2174418802f077e3f7c38988e715f22cb441e80a9118a141c39e915117f6510c39c8531071e0ea47b684a9169a1e7c1e383c902721eac7e784cf276102a600d918f00764924054923d0e1a0044009800f007e002467e8b27265202ca054c0130022003c45e8d6d077e0f1c1e4801b231e00ec924871311ca2ad4473883d165a007c4cf850d0022004c007885d106200bc2ed87ab17663db4054838f07520eac5a6879f0272168425187388153006c598918e8077006c8c7871301d62394574868d0036463c3a280130022003c7ef8773198a171c2e985cd247a21a4290828b07d602cc60c86fb0d2a2cc401d80a9072e041c085886c81d70f2c00d8aed231d03462838afc81730d241a583050606446a029cf7b0bba3b0201cc5c90475006e008800f002602e400d803f00723f7c068822d0c6236dca1d8739227e23fc21088d100a611b2068c0eb003e004c008800f01a248f44cf85c90b22162c96290ec81d702e481c40d18b0a03440088013001e00fc00485750e163924290899f087e23142e3870500723f7c07586070366070409a90ec81d722544498873165a009c39e8bb301820e3c19a8f6c81a30044009800f007e02e401c80d10e4e08b2068c0110026003c01f80090aea1c2c724843f118a171c28180d1209a0d448768bcf1ed903460088013001e50ec45e8011001e004c05c801b05c61c2c724803f001215d42278521133e10fc46285c710ba20c401780d11eda14fc87681c10c0e2254449889b10e62cb441e8793004e1ce47da9151166e3f3c60a80c51a6e4972068c2e305f203ac5d983a7077e0f241e388fd11fe42243b4881311a203443468954889f004400780130e163924290803f001217fc2ba40b98026004400780b9087e16ba05cc0110026003c01f80390c5648f413785710b1614f4238924907d610cc05c88690a361f442da844f26a116d60098011001e00e4004854521a23634876444f8a362f742a580c1264650c42278fde8173004c008800f0ae218ac01c803f0b1614f4924847309de02e491e4571a47a0044009800f118a14142da859121da15c4924801f08f2267a2dac0110026003c01f80390c5611cc277800b1b16267c92480b9817243722d7c62b0022004c007803f0012161400585751b1617fa2b8c0f922b61ffa21fc70b087d11e62e48ca6887f160421f444f916a3db221fc5191c910f5e40f883707f9042e37e810b240648aa16dc2db0e6104de2278055087e242c40f8a37026e18ac4418ca907ad10fe2278055146e4374510851b026e18ac441843f195220744f693a705f23b6221fc4b50e1628e41eb405580aa0776005843e80ab0774228870b00aa0d441b29304889f16042c7845080ab0154385813680ab015419dc355209a0b6e5cf873280ab27b417c8a370796271c22881c10a320cec1af80550422087410f84790ae228a454c945d1dae2c6c1c7925312222da416d840d26ca1e4c45e83fd0622113c16b870703be093223cc2f9146e0f2c4d6897d128e288422e90dd1636236418e8aaf107a029477080f507460e943eb87af0f46051c23c859e8ae3146457f89ed05f20f2c2d78571071e1e548fe83f9106e2284409881f0642306c06080f10a9a49ec2bc9365089e019414f824c8b5f0f9c2f7839a8ae3146416d844315fe3f7c1398bf719750156228833b0a32271c51b83cb00aa207c41b890b18ea437476b838f144228a457f82db0882))) (q (q (ReplayFast.packedGroup 6 0x127444d838f066a0ccc461c0d91e4a488a44dc2190e7a23f448188a119921e4c7b48c6b0c4a0fe41fb84d5037e3d421b1c59106a60c2c80b80e706c60e3c888891d066e12fc25881ed16f63af20c7c18f21d100be8fb8a2f1462275c10c88a9134a25d449f86c70d461a9444c89e906160d4c461889b143a2304904834d218623141c78335066615ec06c8f25005e234e03e86d6918b141c5cc873d0bc623f407787ae869b0c2c1a690169187164443a48c19bee449c4858303060a207c664834b276e189245ed037064d22e62ce859b02ca101453248a995ea207459693e5145d226ea00800a9023333453b41f783ee204482f413b8276314244cc3a705f23472434c86f10e620b447e859b0b3a1cf424f814707523aba430cb91063d0c7618e8a308ff3211442587f90f561de40288aad0b9e14547c446b78a36480c2a3854b24e610cc35b4237846e163c42ec0e72085156e2c586c8826f002c2c5801f04524afc2ca813706aa0d4402a918d0ab6136c515898107a221844e486a10d3e240c0e082f9074e1e4c42e8c7507fe07f41e48dbd05c9156e8c6869d26060f2c92592ed106904de00f800b110218b4399870b026e3ab4434888f0ab61a7444c455b8016223c00f8a2b13922fcc47e890310fe1e4c2ad48698e16002c44082e1003e1c2c7568869113228aa434c00b1102007c8c681370e1608a495f85950d3a1a8434f866709b62604434886113920f2448181c105f20e9c037879310ba20341ff81fd05c922666c689c0911f0d4428d8a390b1e039c88f86ff25d6452419b488b8e1616041b248818c62007c445835114da0d5441f800b25f614b4164845104a203e4440488b8016007c2c5887489bf4bec26f4881874e3fe444048878796348a441c77520a5220639d88ff117623f4450801f0b2a28ac5188e3f0d1e185c7a68dbe90eb1dd439b44df803e28dc296859509be21d495444df945e28a45a28fbd121624244868cc9116e23442da84de90eb28bc00f8a371f0e28a429685950b8e4d1c9148437170e366c45588b709bf3ba426f486d879627ba434c9ef146e0e9c0de486193de0f44526485d949a0e9c68d485b8a36513a18eca13254603e418e484d87c20022305c60b1a7a3222167c2cf0449064617c8190908727248d08b8917e920fe75889c890631cb48468730905f17d435787ac84e31494138871a90371acc35a80089033052c1c648038a46006400b870b0b0a11042b98579035a32ea3ffc47d24411be63fb86f88fcf0f0437947d18b9a280a3d9c9d30a0e273a3c5c7cb02391db650c850d14451d861f789f3137a278c49e8b848eb7279428389e08d7f01fc03e86be8eaf1bf416f40bf817e01da358c00904de1ac454e41ef83de28323a8c9f1185a2802267c4cf04ba200442d806f0bc641e23a7c66713a91d1e46c81d50c491d0e4f18e7d0ba6007c4f7422d81c63d8a007c00f045a15cc2ba807f23e51d0648592f48e530bbc377430f861a0c3c03b40dd81ba01da275c4eb04dd15ee1a9857a83cf392c3a981e706270c4c03b46c98e661cc43158774838b0714511455b8b160d4475d8dc90dfa286461c818d13fe288c71292030ab51aae35586ad001116d634b94390d910a2e4e18a1301f20a2a294c70b0b0a14942bb44258efa10943bf44638c5e16d2169ce090cbe0efc34686ad0c8e1aac36886d30daa19143548009034e0b4c231872913da0f94319838b044e372c37f83130e8201dc4ed852908ae1cb23a0c2f919ce2edc53b472987ca1c8e185838a88c71aa423183e50d5a191c36886d30daa1aa43558009034e382432282d30cbe18cc1c5822705ee0c2c1898dcb13de01dc1d38af313ba16d422b8aa088c71a3432f83bf2561115e126845708c609ea379c301197114a651b8aed14650b4e36986d10d1a197c01592e7071e0efc37987230e520efc16985288e530ed41f24723946e28842e6875112121c8c46c830105f227f41da89ec8e4714342838a171dbe282a379c38f077e1bcc9bf873a8de728dc5108d55146514a66bb89ef144628341dcc2f9087d0b4e1df83e71cd604dc6bb87430a5227bc47e82f905a90496379870b061602041398753070a0b4c4d783b906720cd438d8aff0e0e049410485fb0c1e16040318e670016126238dc7010a461484259c6570cba12cc24c412581020c2c57f87070af208242fd860f024a018c24c8e6687730c2c3a98273070a26bc1ef870b015e03b428c85811c4e2d9457f83b88de70c2c38d8333066a3c941c2838b034e1bcc004471b8e160c2c38d8f2504ea0ce429287070c1e01dc05680af070e1c8c00481af1e3d1c8e385807f07d617d47ff87290aed1c6e385838507161b5c0d389af001217d43598fff0e5215dc2ba870109c21972379c70b015e05cc076815f0b0217ac8ee45258a4a148c03b46e996922dfc82546e78aba15842e4897a865b1c04888832d0a961b7e25d854c8dbb03940c1854a847b08f450c44478b22011c31892cf1bc2005c862807f088e08b22d6c42708520094664850717061a545c387dd27661d240ea8909121a20f445b88d11f9e166c78e80a7099a1e043fe8859090619842d68aa717be2ab214ed0230cea0a7236bc38b070a069c1f546bd8a6e18140a384c510851aee3f08d5c8d130f841ef80088cdf1ad408346658b9a3432320c5bd0015) (ReplayFast.packedGroup 6 0x19ec4fc8bb316620fb44d38cfd14ea0e3c1858a5f23a6499c3a984bb02ee170a52fc70d020e1474082800894ab292c1e8801f078632c42e78a4b07a2007c1e18a53178e19ec71b86c1038232c438b85cb11de23c4216889f0f2601a43068d371e6521761a7885c94971c4c4728ae92232239c596867b1fda380c5254a5387562cc2300c4410c01292e8a8842c9487189415e862094730f2c00649058ee20dec417890488cf174c2e4846693f3172447388e511de2cb455a889f0e7a0a4441e850d0abe361430393f311b216740c580a30f3e0d8492d49f785ca0ff2273c4e709c216c24f9c5ef0bd600224d5c30311b110b6333867d0859179e2f39154934f199c508498b8cce28124bdcaf904c525de33389c090af215c0d2801490af4f8c0d28016825b181430384a70259027e04f8f1a86872e4c35183428bc71c4c59783ae8917178c68c431996d22cb446c8b4906321cea11cc5fd00ed067e2c7915880b7016c42b853d033e016c384885712f63aec4ef419f80b6067c29e8856833f08e44dc89f9139a016c384885713fa25ec5d8932f043223f41a987f3091632b4020819e847327e44e68115043227f45d891710dd223fc0fc82af12ed016e11c8d8113fe215c4d389cd00b608644f989ff0ba624ac4c8881f1992085c4c58213020203fc612862483a7074c1a449a78c5627cc0ed8d8d1371016e4ff823900b627ca4c5c21913fe0fbc4d3423990ae36044ff8239139a08642c085190e160fbc4c58625086e48a42bc85c701e2269ea388b84931722cc5448825121a259e1a588859dc62e1211cc5810e1627f44ff83650471215e00589f5110a27fc4b389f10a0e24ac4c88961131627f442b873922a2409433d87a30efe03bc4858fd5170a2f0c2f18b0e931726e44ff89f10a0e24ac4c8896113f21a545e1890b121224344508873199201644688b83197e14d429880cd009e40d24b3c00b110a27fc4f889f50a0e259c38585cd1316159c4e689df283e32a431589f892cf27cc4f8800b13ea22144ff85dd170a27f44ff892b1322148a048c5c901222ec2442c00b13ea27c44fe87090a0e24ac4c88961110a259c4d3877113f245c47c9913f11fa23fc4808903084e228466488d1113e1e4c30c89ab16a227349c882e303e21a6434b8219182a52945648624935716442c289b91a2a27ca4d3c7310e5e16442c2862b137227cc7c981c10b923d12442c00b13ea27c44b38351110a27324b3c9fd001627d44ef93f110ae25ea442c9fd0a0e24ac4c8896106a626e410c89a3112a23f444289671f25268e43987f301de3a0c29a905f019a1e8a4cfc58f0e65262e4c583551d19262e6bd89ff130f1c247f7497f911e002a4bdc9f913fa45c497083a7149e44c438493e711fa23fc48189cd1142204c66488d10f263fbc81183a7062e24ac4c88961137231d47ed9185079237fc2da82cd148925560fa89551fd5122e2c2873313be27e45a889cd043227f48b886e91fca07e434c897709161194933497785c624ac4b089b9176223fc481896b91a21e4c036cd5f1fea3372001c5070b3a166c001814700da120a42bc9f10a0e1b0447e88f7120221cc416889f004e14c421489670b3a166c04d816520c218140a384c509f2215c3ec49678b9a17244ff8db513e5259606080be92bf4ed4a1249578bb2514a18dcaf90636009a4aac6f71d090b3630c861703ea1092125c2e3182a05ac12587ab059a357a4a7c0e10e0d047e08f853490d30234434421ba766086a45cc02111710a767768b4a809f013c14e47618e8a1d824a4c745173125163a293128a473f9c8d242478042091a0e2cd8d03890bce0d482f285eb0c3c17a40b58a4602d249ec155208d147e2928cec81cb146c072423b8a3608ea28ec519130d057e6a4831281c314740af407781c201da0a7c14f00ed05560aa807681b7036c03b40d981b201da0adc15b00ed057e28f8076815f02bc03b4097812e01da00bc01702bd043e00b810e802b00540af410d802a043249cc70d0aea15e42fb85f504e124d651b8d3312261d2a496cd330e1a1a349dc471f8bbe1c7a492cca31375248651085c9142d170601785c086b711741ad447988f226da48cc02f1385245639c8c1114ed244e1e58a36920b1c240839085003523ee0e089c691eb231450948eb8b16153246dc3c1005a26d2464ca2f13f240544e148c5942e34444f948c3941627c401689ba915324e47138076851728c41458a1c8d0f28dc6998aec889f0e745ed415182a201da189c31106250b462a985c905a24a8a072c0e50b7a152a168c01f143908be17c8edc831f0864117402f831e2874017804706aa28bc22789e91b923fbc50986fb0dfe1c2451891f7224e1774180919917324b8432f8e37071e4424912822705a1113e517818f143a00bc1148975127e0e9c17c8bb31a8e218447e8903018207f40fa87dd0f2645e477081b306c7202c4c7418f805e37bc00f8774805f275c517818f078e0f241df802f003e28744548709043222644f4835306160d8c5038507089e1cf41c786870665113e1df801f143a1d144d28975127e23f447b8cc90fba20b431186250d1a13543b787890f5e171c464844f0d4d063e51789d70432230c0c789e8918728bc017801f1152275c4d28975127e0d4c18588c52222444c19a857b11852316185801f00c2)) (q (ReplayFast.packedGroup 6 0x3c407f8869036614bc09841f981ce405c2a684332221074e1a9800b0476039c5d7901680db28644ee82191362252c4c080491392070407c823d0016162c51b845b00da28c40e984ef09fe13f488881f9077e0d2c5bb882283f350bc1c283870d6e09940ac800883a718ac005851b0b16400c88e84730866020494a84e709d244446e986d70ec6480a036c0f904320b8c33881d30dd23f94465883303f21a64036423d847a272225bc4b708d9225e5cd88fc83a72adc52e8ab50176074a426c21903f608bc78c47b781b6152a29cc1a7002913961858611065a01dc19c42d5861622a413a8a6f0c650aa632b865b09ca126203ac07500b50a0e09089ef0f6e23dc42689dd0c620a0c164888105f21db446b4283909a277409089ef0f6e23f44398a0d050622045118f3905510a0e5068a2b146228dc331812113de1c2c29c8a188243048442689dc82430d446e48881144628c40908a191d763fbc5068a3701222722090c7b711fe22ec47e8cc91142252c4c08a2b146208c43858a1918da277451b92fb11022a9431d8b4914460b5423f8283039e0c1409047b794561edc518484d945608c45ca8a308f6f1e3451b471d871e3b120dac0f90f461e7c3df87ab1fe606d418280d7212d1b0e03b833484631ecc3db868f257e1c2411886c321ca21344e0871d133e0d5489889d48e3b1edc95f801f0d8643943478709109a27047f7871c8d871edc95f868f0e1208c436189c106a62ed2361c7b7257e1c2444b81c10d1a183430386c50d86171c39c876f12060efc3c983fc912f1edc442c893165a2ec2426c9e717662404481889f0f261a341d381c124960ffc1df86c50ede171c30447b786e228c43db868d145e27a43848919074e07045d9800d12020efc44f899a8f6f0dc4518868d144a28bc38487b7077e1dbc2e3882b182e224a415cca312311ede48c83711462007c50e8a25145e1edc4d2893f12ea20ac37b830525f6070439c89030f260fe41fe83a907560acc42685cb08fa189a426c7391202227c47b882d038221342e78606909b1e943ff87d9028e1682415c91906e228c400f8a1d046228bc01c8a130e1220ac2838a0716520d4497d891513ad20ae1b88a31123207045128a2f10560ff415983f907560ea400f8a1d134a24fc4ba884d0b96173c3d5879f0cda45f2426c919145e07043038893165a4c2a415ca25145e305c41a47b786020f041cb8c39106a2cb441493490e7d1c9648c8a1d1426245c0c6424b93ca0fb44db423786a608da118c63106e21ecc97d8231005e289451889d700921a8434f801f143a086448c89a512ea1ce40e088fd1202228443f8cc9113e185c0c686250842284c21b8403087a1614236885309de1e242e7860884634bec3d983710d1a1a3c51586990d2e18c44ea8bb111fa22847b489030f2623fc4688cc90fe644fc2108709134224ec4b882190c4a10dc6af82e3049608c427783bf00821da4392846c8f6728bc3478a288eb70b6408d83bf173a18fa34dcaab09051786213861a8b8b037405f431d863a1d4c2d985b709c6002218ec15914fd0bc6843881f0016007c51883a7062e246417891f7063a2abc44244799f020d62211cf6521490b7634d85e116d50b6628d94310236123c34085bb0b6e0b9c0ad41178b923a646ae40b98e1a1eb43b483df020d02ce4f689cb08f227ac10c89b7131a249c4ae871711ce23b447288f115122ba452e87930172279400f89ef10da02cc88c93bb05ba0d2c07a85c48173239455a8a5d13d608644c68927022e278c07c850d194201a405c411793d6459c4f588ed1512239452e875b01ea03cc07888f10f26239c57c8219131a249c4ae87b327760d14181862518d610dc26a811713c214642be870d1c3a27ba08bc2dd004e108c08b82d88f670efc436870d0ede1a34311475b84320d2c1df886d0e1a459c6ec8c6a88f30d5c4db89cb08f2278c38585850f6511e63db800b0eb611e44f247b793960d5c4db858b0f661c2438589ef1b1a278a3d9c219124e2574399862b13d20b8c4f68bb10dd219c447f890303f20abc4b5474f8432085c460471d8e3a28141d38a1b0e7a23dc2838cb68e3b198c49487b318991bce5398b588ccf149406c860f0e39177e17c83cb1f3e29322c4c17f0711119e34c87b6885b14343da441f9c56276a1f6c50d2251097e7c586f311b21f7446b821f043a20d441588fd101e302c1b38a4d064205a412f8677235d03de357884d1d2d01ae0338bd907da01ac4bb8e3701ee29d444c874f07a312d417040f781ee0f441e5806717b20fb403589770cce26844b885911c6e18ac5e3867b01ce0d4c654873305c2164c3a7838f11350fb607b83d100ce2f6403589770cce268471b862b178e262c00583c30a0e0f2c3ac8a751952269c2918df681ef019c5ec806b12ee21c471b406b80ce2f6471b806b131614f41e88115038203dc1f685cd0786171c2c5870b0b110fb60338bd91c6e14f444b83d081ef019c5ec8e3700d6262c29e83d11b1a269a035c06717b201ac1e8852d0016107c1e1406b80ce2f6471b87710a5a002c1e18507164a269c2338ca680cf295403340698a1a177c07b855e80cf294c033871511ce292c1e8801f07862f1c4bb831b07da262a033c67b00ce01a4035842c94bf0ffc16b86f087db1c544738b2d14960f4400f83c3178e) (ReplayFast.packedGroup 6 0x22e5bc93f2810f022c0438ea9042a2b544d4423d8d2a3c744658ae90b9a1d2210ac9ad042a269444293f2842b07bc4c68215102e4b741c78397077e264418583cb13621c2448287710ed61da470684ea842b20dc3f993d683df0e9c856881683c310bc2a3418181e202fa072c42f0a9902ae5108dfd142d02467d282150c4a135421e40298052181a036c73d0e720eac33d87a68023004451880e5012214b44a58981146e19c40368a230eda39ac11d862722fa44fc2028b7303a202ac422406d802228c451b867101ca0244203806d0376146c2a384210c2e22945b3912d0122101c2a580c11432314c4e440e5802201b4048863105910246036809106aa101c00880e510e902464e48181002228c40488a3683030394385840700da078439940e58c6201b2008c40700da0394506800b03de004442189ef06ca1c2c11e401181ca101c036862d001607bc51181e1141a28dc4a589b1022a0bb44f78ca91cd6004418d8b3703010bb6072806d0c5a078451b8bb31b9e0046480889f11fa21cc203806d01ca002c5118a1909a2324c21084ef00210396036862d064a0392173c35501ce405c88f888f0403153436e848481cb03940368407146e272417383511116080450c8ab90d6e51344ff42e7880e03944f782e70376216a173c06d13920be451b8407074e07040728a2b0d8208a44a589811362288c17382ed28de07140068861019624044818a19078e0f243c9851907fe307c2a682e50ffe108440388090f561dfc278866d095503960368a370d8208a44a5898101ca288c19789c9040207044f783a71766003447b8903078e0be43c9886107fe307c172880b03ea3b8465b432f87a201b2192cc6f03b50b9e51b80c105da039c17342ed946e0804173c8b513dd0806036888b0479039603684070376146c2a580c105ce27fc43b848f092e03944e481c1064a27bc074806506a20802072c88f01ca036c1db8e0900ca0bb4a2342e7880e06ec28d854b00da0cbc4e4835501ca0b6c70486fb0dfe0b9c4a9905701b6006c13a8159260e0e32197c1bb080e146c2a580c100da28dc19786fb0e16286462987cb16da40344f780e91c4a0b646638e011ca10cbe0368407022a03040dd8a3706ca2bfc4f78f810c7e0e9c2db832f092e2db4090883507ea35e2203c58b0b0a1644005823c81232864506800b01210ade9f1857c84ff19c4503424992f2250c52342238ffa0ada0f2c40711b106ee00f806d037628c4005851b146e19c40f2888f0b1e27bc11188a10492185a111c01f037628c4036800b03ca223c4f79005146d079600f81bb0016480c2ca84db1462272451b806d0eea07944798a1883cb0704338827f00da08a44c080f9157227fc71289ef149a1fec81e822311fa23fc06584f509ee0f24450881f11a238120ddc00b003e16f4901851b146e01b42c5820106aa0d444e489ef03820e9c12981bb143207941f7800c83cb0e9c18981bd077e00320ded20322d2401c4d78b648377146c2de858b003e01b4901820106aa0d441298a3713de0e9c4e481c103760bb4316855301f22ae40de89ff077e0c4c383900702b618440ef81e51456093460b80410f15094e21791590a99080600f806d0b160bb428d8a370c5a1ccc6e886fb1432076c4e480f9157207044ff8e2513de088c1df900f1f021534217815b040237a41298211008230dc8b241bb80da0d440dd46e982b60e2a364c4f50b961812349c58704ce11d225bc0e10afe499c5a3854d12de012403b8065088212da31ec63d146e2f9451a463d946219c451b456b9d8e10aa29fc5cf20c114be21e84cd09a6166a274c6931bcd139e3c387a30fb21e042029082829b01ec0c1817f029a125c05f444981b615321b8c0190c220aa2145c06d0eea002c14585850a7e0154161845b107e4c4c1e581c108910a2e0058e6b00da0944145942109ce36341b88949018220fc185838f06a60cd21b8c8a31f250a2e036802f145e3dd402d84e906e20a2c092838f12910a2e005802f051513a603686c713ad085e10b86a5079a22b222dc45b1fce1172273ce6b168a09544848b2d121621cc29a8bb11415116e2e68a1c851747dc14542839c222802132cc95084218142b58f9880db01b44f782650b160a0c3158a37031f0e9c4ee81fb0ada402c40a84210fea2a24804818e850709942c589dd00da27bc518828305c6116c45388b319ce197c273805b18d6213434687011fae0382273c06d0525116e4ee806d13de28c40fd904884cb277403689ef146e28344d8894b130207e211dc897176107e60fd83a71766400443088fd0cfa0bfc17e8813117a43d2090c3130e0d02460488a2280db277403686ff061618f410c88210fea2a243128c6b09aa048422d859103f1048621b830f08021bfc38285530b0a37342bc843d035a214c5eb879d022a0d4c0218e8d195a28c2036c06d047604846678a36824309944ee821900da08ec02485850e161b24090832d8a321c2c092832d041d048651b8585024201ac919862b1a5a10844558a3b08e109964ee821900da08ec4e489b112962604506800b03de1f9c02d8a37134623f45f9873d14560e3c092423b8b0a1c2c0fcc3530d9101b64ee806d03a61db47358a2306a6164451b86c90dfa238c02d81f9141a0c240c0ca0d1432252c43e889303023bdc6498ecb0c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1db61ee813a8ec70dbc09d442d942e22d44f14151944210b44f64087a2121b5a018c03102a101b6043806c8493021c12444e78062021c273412d8062021c096474f810e1d3a0fcc087006207e20dac087006206d212fc08704bd119e018808708cd1d6e01880870ff10b36043803105991d5e043803112bd1cfe018808711711cde043803111350c6e043831a899f00c404384ce809f021c0274425810e00c421242478062021c12347058062021c81a46f1810e483a07ec031010e03f2093c031024d1b760188c508db700c45f7421b810e086a35bc087117d070e0188087038503be01880ee8cdb00c404387a08127021c01880928c83021c0188de28c17021c98645e98062021c9d545ab810e00c49ef43d3810e00c41e94523810e148a0a2c087006205121d8c0870761158e0188ee08a8b00c40438c3c89f7021c01890b489e300c45be44df810e3eda26dc0871849135e0188f2089a300c4773429d810e00c414e44ab8062021c7844487806239d2242c031010e3a42235c0310f09001e0188006888f00c43c1440780621df20a1c031010e050a1fac0310f010f760188778877700c40438a44872700c404387ae86df021c01887aa863b00c4043878885a700c404387a480df00c4043806e8533021c3c3426b810e1e9a028c08700a1094e04387a283a7021c3bf413b810e1e7a09bc087182502f604380bc803b1c2c00e870900221bfc0e9813703b604ec228826b137a27447bf82530d8d09ae385801d0e12004437f81d3026e076c09d8451040e26d42e986c71eea094e346831d00b5081e3848d8d0021076e1b7825082771c2c005858b026e007438486ff0df618c41a887370eea04ec320920318ca382471293c1040e0eec14c83370db629a42a284868277002c2c58631003a0d4439b8709026e094c3ba80110dfe1bf437d85470a9610bc074807700ca3824135811b1df24f3c02d83ef0d1a0844180883a803b0b4c3858709002200743ba82511bde0dba00ec70b0e12002c16983930c62076c22883a70e1200441e5852d0e1604ec00e89bc8277021c01883a707960be45dc85d31b1a242c4848ddd123e204c596867b0cfa1d641d7813b0f3d0e4e318801113c629b40ed82f19b1a26da169c70900220b4ca108a6d1fce0bc2169c70b00160f7490181370e120a4c02d826d0c82004437f86fd0df6382470f82d320ae29a434686ab072616942d5822524fe0e3c6fd839b1bd20efc05f80db1aee11421eec00b0b161c2400886fd0a9603041ee8a6d116a50821eec6fd0016162c2a581370e121bfc149805b063a1aac0ac930706b1094e37e85bb16bd04de37f82530e16002c1fa806b0b161adc384801107ba0d449e0838f0e7e23dc574813717850f760358a731772508a129c70b00160fd41ee862b0e12004412981db065f01ac39c8cd1065d094e00583f500d60f74315858b0e12004437e873911fa23dc4508ae9170a171c77786b700be1bf41298f8117ba16e45d584910a8a136423543f587ba18ac385800b0b161c2400886ff0dfa4aa47c3874912120fd44f6822f13b6076c22843f583a611421eec00b09be1c24008870b04a2174c97d83dd110e29b21eec70900221c2c12886ff03a60dba1dbc29300b50c7600586ff0dfa1bec7268e1f10f639440a9831d02fe1d5a1b7cd8d107d0b4e37f86fb0cb6197470482d310321aaa197c9e313a2064450b432596f612c41b842ef8de2493417742e79c1e0e340d484ea85b327ec47189d885930c044fd42b58cba138c259406780ce2f9214dc8570af107be06c93010261039604380310602294471a83d51d660f7426b8e91014a236201bc36706de059c7ad4033861e1c142c68032806b0c3c382803381ce0392018c1ef12d20a6c01b88f3276622cc4ac81ef12d20a6c41287f7006a00c4019834906960c0402d8cad079625d44828980806f00dc14dc9790e2a23b454493b2806f0ad414d8981006a00dc5458624856b0a6c4c08035006e257415a897505921a744b88625130200d401988b31512209448682d9233e258216cc1ef12d20b6429285211d4e17344b642d9861607bc4b4870b15fe1c1c30782d921ba25b216cc00b0eb6056c03b85bb052e480a164c97d006a00dc31488ab15122434528874b0e92016c1df85cd12da002c60b82d912e10ad614d89811fce25f214dc035006e1dc44be8975056a2ec211eca6f04ea0eea0f7c1ef12da143401a8033006e17246b4856483df007c4c0915b003e26042e98033006e158a0a8c30309f5052e03d8151017d03ae13a826d02aa052c2468064811b17a450b408b90be120a044ca21138e00e450b40878112136c04381ef1b1a2662044c08703de2664044808d0a1a0b24305408783de266404589a9130a08f4005899d01d626c42ee8995010e26240468c93112a21cc43f86310b22011c64a829b1f3103ae4c2823d132a022c4d4800b133a021c4c4835503de266404687090592324c44a80eb10fe16445a88771064908f604589a9010e262411e8987136108f61db808b1352163c043898906aa08f44d2862d133e1bf437f82e7065e26321dbc08b1352021c4c4899d12fe263426d832f935a0e9c0448a38864b3e6c22341ef935a021c4c4808b13520c941a881ef13190c9604589a9010e37244c442ed829e0192164c5c90ba6136a10ac60f041d) (q (ReplayFast.packedGroup 6 0x7cc8c389d2838700440f98568832306445078e6b0022288449b8523170906460088a2103e6274c49b83cb0322279495082170d8e2f9c34e86a30e6e286c0e1838f072e0eac485890900b6094c439881f00b204943df8a7704261c1408a80d3174114ce439887f0a6517466c68a0e8aeb1d3482d83cf06dd15be3cd839283e705440f98a03111a15bc4f281f3140615d43168771144200441d38bb312061e4c2c98ed5137d164e0a88355133d15d65108a1d0ce215bc4f281f3140605443888937074e293447e88ff120622844098cc911a21e4c8118b490c2e15840fa8d9d011e26fc8068fdb18ea032c21283c90b6a0eea2b7c1f314060cae0a88eba83e707cc4df830982a23fba0f9ca2106562794296815116a21614507825506120ac450e92630ce2070449b85d503e6225446788fd0c1a15847e990250756121a0f9c5d10baa19c408a8937114221cc43f8cc90c2e18649c28c81084e0314066821b0dce07cc05d84da86130cac4f2815116a21614735852d04aa0d441848ca486570cac51045698d2a1b1c4e9452ba3aa1d2a1bdc1c11a0d03de0a8805b06f603dc3b3451da44e1de441944919b3a280a230c27b062510b629585fc84031bdc55b8ab50401107610c815114ee41541df856900210cee6cb85fe865f17d428e418f8432063a15cc51905710bc604086af0e510b6e031846085a301dc2a542a385a2284a14fc2f113c5099e0a8826f00124dec74b41db93d20f04392413381ce0d3c2c6804728ee480409941ad9386284c01c8a1c831f437466690548253362c02a40b7835a2f5a00ec51b003e01f40ac80b70032076c00e830b1f5a06bc0d58bdd25ee16e424885bb083a0a5c383854101ce05442ba845100d6019c51a8265233100760ed80b70032056403e851b003e063c00e82670252171c0d78fad05ee0a8c4848b2d029a10bc14f412980fa05640ed818f04ce007c008801d016e006403f851b17ba16e42de8d9f083a253c17b8129053e053447b82db0b1e07240d883bf25d10b6e00f814d11ee2ba4008851b0a9a030421642a3803e2e14008429f80224aa44f6845112261d342c7890b0a9a204c060832306764e9a094c011021e163c09482db065e4aa42b742678a3627cc2489228831f007c0ed80b70032056403e851b0ee6063c4f98bdd25ee12442dd82a30dfe371c1df86bf04ce0a7c1c58e07052a164a14fc1db031e007c0ac851b00fa27cc2488bdd0546099c35f85bb1b8e0efc97b8773053e0a9c2c9c6ed25f64cf45f293408547007c58c80f105461c5c47388e5165a29740a689ed1226306a151ca3313d64bfc47441db816e146c06484970c1e3e0c901826d273e0a9c6cb418f803e063c0ed80672551076e0c782a300d6076a151c91315d628da0edc18f160e2e14977418f946a09945198bd925fe34246ee41298252048c2a6414d80d61ce205bc159029a2f7497b801f0626401c05b826d11a60a8c015838f077e164c0ed86fb0cae1a340c781eb042219346bb8c0f146519366078a34831f02dc0ac814d25ee09b45ee801f0626401c469802b03b61bec32b868d0b260ecc14f82a3071e06ac1df807d0a3602fc2a080db04ce089c90e8463016638546bb818e83b705640a68bdd06264bdc803801f0b261dcc05b826d11a60a7c01581ab0a3616e457f8707017e19342a080db04ce1bb42bb81db0c79164e0ac814d17ba4bdc00f8313200e02dc13688d307660e3c0d5851b003a00441f38aff017e03042a080db00aa1cf447b8ae9085b2ee4216414d816e0c4c28d81af035a45a40a68f82816f0c4c0ac807f0a3602dc0d7838d127a07a42c9801d0e0d164e28d831300fe02dc0d78159071a24f40f48707003e17bc387414d82b20e1c803848f167a053403245618d321dea1a0c211017a025c13a938685c301ec0ad85b684fb046c888826d02b61c8a13bc2c911ad099650a92970b92007c50f420791ca2ad44768a8904030d042b041518e161c24008801d1cd609f410382e11772242c487887310fe227c2c881511416265c13b8c8104ca03c40d980c10e4204c20a8c2e104fa007438480111772242c10081508a67227c13242e1840e09f438480110e160f2c5dc890b1212332459685330402164c5d98783124e0b843a789ca8b27080400e8bb313c90806103858f003a1bfc37e82008a671c24008827d17722424596890b10e6081c00e870b1cd63dd48cc873d17660e3c1d483ab0a662794501835328ca164a299c709003a2424596873d071e016c3858255107a242c4398207022a39ac37f859d0b3604e425183870ea60fac0c38787028e1f5c3ec87bf0532034c01285328f0f0074385825512120c1446c4207840e1c24385845104fa007473580110df626fc48f850d07962ee44848b2d107a16742cd8d6108ee40945f9914d224e3dd439e803f0cbe19ec18283ab0caa04ec35587d3030e051a103c20704fb1c2400e870b1cd600445c2890f113e0db43858a170e1200747358011170a24245968bb313c61bfc37e81150f0e3cec100d02101ce080413e47878e16285c384801d1cd600445c28909165a2ecc4f18353107a283c37f8255166e1cf42ce805b071e04e41c3875307160ccc1f581ab034237847924785845e2072045c05101151e0e3848a6c8f03111c3ec477f874a2c8a3bec9e30a1a27923bccab718d5) (ReplayFast.packedGroup 6 0x22cc66487e10fee1e4c46788e120c630540f54215803e004c0688a170a1a248431889db0c5628bc171868d0d6a1acc6358009116222cc66481870fc21fdc3c988cf11c2418c0f5c6cd0f2e0f1c27a836e81a3047c31889db0c5628bc171801f002605442c280d1036a07dc185834d03d6282c346850718d63f9411088ab0c2a07b457c8c3283ef086402d940f0ab107ae00f8a85061605ec0fb80190c2209d472f8aa90966195c167848913064b7c0f541f78a4a08540f741b593b628bc1718219128e27b49d382f90442412c0fb86970fe21fbc3fa92ab16d22db455b8a5d1072339c67c83230c4a459460a8673074a100c04c821a81a3161408f863113b618ac51782e30432007c00989c711f6078c346825f036a27b49d382f9209603443f88a0b0a3208ba12fc05b0ab20f041eb41b582a204941858a85071e0ed41ff81b5106e149448e8cc923b62c0c31241e3938e276c1718c6b083e088445989fd274e1e4c38e8124823f18c44ed862b145e0b8c10c81510e4e047c12f81e3138e23ec143868d0d6a14740838474850f1da405c83bf07ae156212fc9db145e0b8c4f693a7269e088434680b8823f18c44ed862b043228bc00f8013142e1434044835313da4e9c17c86f92095033e00f83df04e6436c32c84b10b850116114801f0026282c2838bcf019e3ce42e585cf023e21e402287930f2e464c1b7415f82be39ac133847304be1dc415182e302a2171c338873911fe240c46887931932357c346876f077e09f630183fc84cf057c009825f1cd61dc413385c10e8619c452783a711fa23fc9f388a111a22d245c68d7503ea173c1c985630f69099e0af80130b920c5c0af80130b96173c12f8e6b0ee2284c33881a511fe23442b083930fd2240c3c988fd1992207c450823b045205442e382670d1a1dbc1df827d07520a1c367860307f509f646e8b610689099e311914b16c1057e12f801f0eea099c316815f00b6002c2c9827d0e8634e441a844519a909f6133832b0015099e0af805b27f611ca0afc01f00220f2c0a8825f0eea002c0af84911dae305c484415f8a3600742e38cc70d562bfc0318683288a057c13e815b0e86401c5d983bf11fa207c60d88b501e2259212fc1510b8e107412f826709222ef47358ad10015099e12f85c704ce0d5473584750786016c1808397002611cc627881d10520da42cc88e2878705441e14475877e3a5a1aac26708e6007c8c3801084cf099c00f801104be05446d7800b20a60f2c76b83cb088a1d0c40289bc84cf097c0a885c71cd6099c1e1805a84cf054420e83c10e5e0d54222802d1379097e12f8267003e18d4118847509c911ce22289d084cf097c31a823104ce016c23a83a10021097e2228251088a24cc151826700b60e5c23a841d02a2171c00f876b00260efc462857119061d0c9a2859904bd099e23a841d04ce002c0a88ad084cf05442e38e6b08e61dac3b383e104ce1acc24884e580260a8c22285cf126605447f2814513a222345004491888a284223ac671054511162e985c90022007c009441d883a18ac8608010883b171c00f80130b92107402d84450c5a2ef44e893f90299111620e801f00261724222447382a2321a222c63111e9107600f80130b9205442e3876b0ece0f8434682670d5e1acc1518a110cc618c47f289d087871dac3b383e10d5e099a196cf4909b50a4e2228dc4847b1c042a5422d8c5e13fc23a4217808e0d3c116885c83e709ac40641a59be6285a0cec4fd08e504d60ce81a50269077e0fa81c396e603de003884a81c71a3c71e863b1dca1b2c3ad8b7280eb0ea469b8d4c806b3aac009ca2101ee28740f989d305c619c449b873911fe240448188d1113e1e4c64c8d5f09ee00d44df8591002500d665183c31fea3ea41d481d3057e13c2009c0f7143a19c439c89030f2623f445081f313a644c44f2815106a62f043998b4903da004c199830b00e9004e0f989d301ee287489889e5071e004c1858e9d00b5004e07b8a1d0ce200d439c88fd114207cc4e9913113ca0d4c5a481ed11fe234464c868d10e6070c19b80c101c6004c33381b58c2208f201ac1f313a603dc50e913113ca070c0a881b5046e039c1a9858f133e00d42329021066e24742a88f2503be2aca0dac52d03e6274c07b8a1d2262279417181c30ce205443888937137e085c34682931abe13dc27a8d9d07860e3c1cb83a90756016c092832d141e227445288a714ba2d9c3c98fa9057e06d21e1c5550e750cb61858e27071e18640f6833306721394074807705aa14e46ea429385c619c40a888cd11aa2cb43c990750e763ea402d838f077e0c2c72f83851c4e01dc109421785c6054491f8c991b82016c46a838f06161e4c7138fa9077e0e1c1c28dd5015e084e13690be838703dc50e867103e6274c1188fe9193103de0f989d3144203dc4f2821703e6274c07b89e503f6288417c856d101e297420e40f78c5628840c8877103e6274c0a88711177e1cb44df81c300b603dc48285c7141e498c24841c3a92a30e200bc30b066a0ccc792872311a603b40b98015002e03620c8c1f30322016c14981c3143a054410989bf06a63a32109c0111442064402d81f3292e274a0c8ca210322084c4f2421787864002109c1f31132274a0c8c0110322280c1098a1b03e605442c5855b06a60cb42e889be8427))) (q (q (ReplayFast.packedGroup 6 0x29ea022c02f035900fe02280490462057c07d808d003e004c2838151029a23f4480887310fe332444f882b007e16441a9808f0db203b66ae85350c0e03c406081b3026100fe0a68901113e23f4439836d0f9e14fc0a2803e808b011402480fb011a0c2c0af801f0026141c29681510c6a10b40bc80ed021e14d429880c108420cd485f83392206018c13682a50cb244548df872b02b9043e024815f15f221cc44988fd176220aa022c08d024e1ad4359800907c20544296801f01f610b431a830b02be004c0bc80ed1c1a0e14022821281db0d7c283838f22221cf424e88fd11ee2404439887f105a227c29a85310b3616741b68ecb1e7e101435e4045808a03b40d8810f015905e60a8852d011a007c07d842d0c6a0c2c0248591005e0d4c047891d018203642008049011a0d7c0af801f0026141c29a886f15f221cc55a882d112623f46dd859b0b3a06947da8f370d79049e02480fb011a0c2c0af801f0026141c29685bf02a249bc093859106a61a140a6806b0e6605ec47e917d0c4e448c439847708ca11a42609111150d049e34681790092057c046801f0026053403588ff1202234444f882b0a7e1b24765812706d905e6024815f15f221cc44988fd1056181c3c69302809303ec04681510ee20ac4438862b164a01240c5830b078636b40bc8e0d035e44441d9876905ce13fc16386a904f212f400c8e4508dd062e07d808d0ee22c940af82b1062e016ca4d881f060e43820bcc1510ee236b41e1862b0d6213ac27e924482831f142e585cf0776040c7ee40fb81f60be4046801f0026141c75240fb81f6154c046801f0026249c0948db513d104a62838bb10ce208ec47e88ff165a45f489f81d1199223441578305084e10a400384070b6a07ac42f83bb0d1e173c241862681f7023400f80130a0e057c07d86c1025205044938bb10ce2460447e88ff11ee189c43f80ef055e080426681b7072505062838bb311fa23dc480887310fe20b444f87cf0a6a32547988d5d0b3a181c7d0818b0fba3c9c06882fd0f0104a64f18d99034903ee07d802f10e2023207dc15f01f604a493189e2825303ec046801f0aae004a07dc08d003e004c2838759136d034604d8165028d005e1a98016815703bc1c9408d802214b400580130b9a01565c2804f921624244878873113e2b0c30381c1063501160bc81c8801f01140468a170016003c22e804f0c5628dc02a891317010236022800b001e117450581910a0e28dc04687dd1216244c3a6408d85f2013c31589ed19520342027c0451416003c51b8a2f00160d6c22d804f0322242c14593a7114216b430d404f809e16140a88b5113da0114505800f0016064428382f91d1624d2027c0450016013a02ac90f113e242c0228a0b00aa181c2c88cc3138d01564858533121d013e50b804f001e064451b8d3321ad013e50b800f146e242c43f80ab087601145058a17001e0644485887302024e2451b808d01f6243446888a100aa28bc51b89471a66013c21141018852325207dc909107a242c439853502ca167202aca17001e064451b890b10fe3dec4888793011a01149c48a2f128e244c080866d1c52159c1d883f6808b011407d8581001e0152022c0fb0089047e5b7836f286503ee07d800f0b2618b40a8888281f703ec0078a370c56508208ec09b0b3903ee0a8899f06a627b417c858f001e244c4ed8a37031e288428d878514ed034600781290b020772044cae912690116228800f801e1dc44388b2501f6271a007c1b5138e070c0da89c7145e047434b868d023e034400f8013128e054447d800f15ee27b402282f90112050402d8c0b106e20d440f88291da6182c2ac4141803e05444018519065e2a141898aff00120f7c1398141214d003e0a880d10e6606d44e38a2f023e007c4ed804901120d5c10c800f03ee10dc0928625071e337c45941b581a205440da411d81a2054408e89c7036b16447f7873306a606d20a0c385015e053c3ca85c31b4d047651780fb022a047c47d81e301a237441a889ed008a146400f8013128e054408e84370c4222ac45888b319922da45b3889f0f26233c8119193181627f43038ee515fe171c2e585cf0a520eec0788c2703a504762c2811502a2354c560800f0bee041c07889af17ae0104853811d00b61f2452e8c5c823f047c4e381410387161407dc0fb142d050608f89c71452034400f8013128e05446c58733145e08c497d88fb02820d444f6804505f214b40d185130a2a070c2868a16838714b417c8a2f25f628a44a385530a3207ac5b488b71db24b4c71e8aa7039e070a0f5c8ab119a188465f85b5080e3daa0d1c8d90fb63cbc3ef8fbb1156233445d82af08061f8c65f85b50256038a0a0c0d11b163a3a08fc0d102a216444388fef0e6608c41a98ab081f7007c01c801281a318ac06892fb0c62068a068c01f01a2022400f801301a2285c2868921023e18c44ed862b145e0b8c10c8947036a07dc18581eb0d2e1a6410d86250872085441b88330fe621fc82588e103da07c43cb8799066e101c1b780c101f60c140a087a8842b18ac517863113b6007c0688921142e004c28681b503d61a6434b821503ee0c2c08a811f05c608648318c15077e0dbc72f8797123a010c06080e7195a282c4bd87f0843722c445987e10fee1e4c4708c150add07ae1718c6b1162) (ReplayFast.packedGroup 6 0x4c50f871311ce2cb40d481ef0a12141428586f711ca297408a89370322085412987c707ea040c10e834883df454451041a9806a004c50f8a030e2623c43c988ef113e239c000893711b2016418181ef078e08540d481bf1d962f143068427080e13c210ac67d144107be1fc85e5037e06a63828bc4800300d40d480011441024e57c8b690a6214ec28580d30f820a6414682910c39000608a8013143e280c49b871707520eac4738af9165a1ce433d82530f7e00042988df90a7500064f281150026287c693871711ce2cb439c809313a60d3c1d48937075619ec028886b04a61efc09d88ef113e2be450e8421084e00a4023862f036608540e5800101a6098c2c381ef088211c210acb2d0e7219ec26888d9048e2fb2049c3a9126e0eac33d805110d6094c3cd8013143e1c5c477889f11da1fd402181f10429010e014804307e608ca01ac013143e06a44f282031442024c01a871511ce2da414380e705160e3c1cb89f506160ce40f682090c360b6c624428b8026287c5988a20850f004c50f8075944226fc5988a210026287c49b83ab0e2a23c43c981c100ea23bc44f8d27196234a4105c60d00a213244c940359442004c50f81a913ca24dc01a88e711de2cb444f820b13ea0c2c69387390e7a409433d838f07560144435825f137e09e60e0802884bf039c975420b9ece00d2101c09301c1078e8a7842a835306a4510408f811e12020f0c2ff07e906a60098bfb143d05a605a930081fb1844307865309c6138415b87228127004c50f8a210e2e239c596814d0026287c38b8a2111ca297447380fd01260efc308816913ea3d1c4f2830d012a283c1808e81068e274c1cc820300e105a64738b2d01fa024c308827525b21acc90f40fd81260efc3088013143e24dc51180fd04ea28845778a1d006a239c47688e5165a2a24574874b1d4e2bc434685d91ca6195c0b0865f0e76082c3ab40fd87ca024e0098a1f126e288438a88e711da23945968a8915d2024c5118fed01fa27d41cf83d91f661d5a07eca231b0e397a049c0930dfe004c50f8a210e2a23b454488e716d2006449b870d141e03f472f868d10361aa431186212286061c50e843b1da20d0207ec0930026287c3868a0f0dfe1c544728a5d13ea05a474089e513a6080c0388735137d024e51080fd01261dbc35481e31439024e0098a1f14421c544728ae911ce2cb449b8a23276a3fb40d489e50bfa33f47d38b811d4e024c4fa41a98026287c38a88e515d23fb44768a8911ce2cb449b83ad1e8e0ebc4fa87570bb23a9a07ec0fd1baa2cf40d48175002903f613c868d13ea078450e8e33103619bc5078a21030e004c50f89370e2e239c47688e5165a2a2452e8ab501fa137a0f0c25f13ea1aa42fc85190bfa078212fc9f50ebe097c2fc42798c22072c00c8e5f13ea09e4510825f0bf20a1c3aa865509c61264258828f0515097e2e3870d14460f5412f428f8026287c4fa8a0f0e2e0a1c47388ed11ca19545448a5d09c61264180824d0dd618bc4a889d28517004c50f86fd13ea171c49b8a1d0e2a239c4728b2d1e8e2ba455a84df13ca0a2c50786dd0abe51dc1cc428b8e1a473451142878cbe27d40098a1f236a288213cce5f13ea0c044fa8013143e288438b88e71e8e27948f185fc83c305a44f241c381c207840e141bd81c207840de405786020e5c6d98e6106ce084402b425f80262bac50f413da79a0aa2079ceb3210203cc05e40eb84e609b40758009091204f4176424d897217b2117c67b03a508ae22184ec84430f6410bc3430ead04ce2c682170265086e1e483ba83130734181834482d30f041c88013143e00d4478879307f20bec4738b6d064205a410d83f7158e300c414893706ce32f40e7818901360ab477f81490fb20a6416984f309d1086e50e8013143e0e4418b83c10e2e239c47288f116da29743c98c031b660fdc0f6821104560b5c23189d2842b24dc147813b0026287c30a82138e2e239c57c84d10a6107de213803111ad078e0098d27143d07761888e72839323f447b881f15d21d347ca41c381c2151c2a5843301be01920dec0e105a106d671e850108fe038a0d8c70d105e36b40048107210906b64e9801f13b9065e55f8562832323c43c988e514ba0f240b883f8831f086458b418b823618fa0bdc47b0b3505e6477889f11ca2ba44ab415d8bca24c46394127837e341a087c4790a96049c2a6407380220e9c01f810f00e63e9c692410f8022054408785c702be15dc07888ae80e7002c4dd87d100e5051600485ff0aee476c4d7854b0a9a065c3a9413190060c4c0a886310e5a1dd457f81311b1e4a541f380090d560bac13981450c6205448fe922f049a1bbc229845f0a3e15320a2c6e90ea60cec9f185768263146423c854b0a9a06f4093c4bb0b8605dc540410f9a4a004207dc2751baa02ae3ca8370811f0fd442c408d8062219a024c099068d00fe0a8808d003e004c28380fb009200fc047893f005e270c2c28b5113ae232410c81c101da04941c7873d001a341c47e83c9078e172c05540ed84621a440a6408f807e154c046801f00262ec447e88a1171a04a201fc15f007e016c04780ed06da341459b40ed809200fc087949d00b5023e046801f002603ec024815f007e043c283815106a616440478f93118a23f4480887310fe227c076410f805e)) (q (ReplayFast.packedGroup 6 0xba084c68d0022143456540af8c1e0e2432d8ab3081e151a00ec01d14d102ae01d81511c4e0c2c4f188b5001d02a62c5815100a6006c05581308077006c02981510a322bfc01d80a9029e04c2054c5190b0202aa01dc03b02a2146457f801b00a602a403282ad015e0424098c31319c60482084c1510a3200ec0548065055a006c3468e270c1e10c4246830b08c20a4c6eb9159086e00240848b650b8e19bc1748010815f02bc713860f091a413a054c03b02a2146457f858100a609b405485471b4e058c091c7030626103c9cf40a980a600ec13680630152401c1898a690b8502a60a880530a32160401d80a904da018c57f83790262170a054c26d070a0e243818313273e29a420a829a8077054428c8aff0b02006c02986430152191c322922f129e083c0908389007601947048123028a110423041458b0214640a8840d0ae6169c16d41238b0214640a885471b4e10347c085790ae6048c33793048077017c86d803a815710bc4b740a9897e02a200dc0ab00360c4c38180531cbe09b407081450caa28f424680650b1625ba0a2c01b0626060c20680ab0e0605440298e5f003a03842c58144834f466400841838156192c00d8313085e09ea0a2c54712e612fc25886548037014c72f80ab04da006c2c581c28037014c0a28387071e054472f80e11c4e02ac00e800104e609b40c18065001e069c00d81c9017e0ab4078919d050a057c3b7801105161cf20e4c15100a6397c0a280e11c4e07220d3c15100a6397c055826d028a0e1c0c1806501c2389c03f81a7039308e41ac41a781c20adc05f4145815605440298e5f01c2389c136814f015e01940a284bb11d505160a880531cbe253c71380af02890076139826d003a331c901800909c640bc17083831d3502ae0298e5f02a202ac09887031fc20c4a098ce2702b60e32055c0531cbe0544055813102c7389c057838c826304c405580531cbe0384381830b0626197420785470b1e45647c085888263014c86d81630b8502ae09880ab02c712fc25886588157014c09890db015504c60298e5f01c20b7a055c0531cbe03840a880650156048470f89630b86153a055c5c30289014e0298381015605441bf8e27015e253c0d3826f028a053c0ad81310b8612248fc8658828b162c11e413180a60e040a8837f1c4e02ac070815b015e053c0d3826f0262003c4a78375022200440a286590cbe47e403282a5067229b422d88868263382432c8131028b12645f884b10a9d04c694a84e3153902ae029838102a22bfc28d837f1c4e184429c80610552069c13784b3056a058c94a40538262079c02982750c6602ac02986330cbe0e3c0a88aff0a3209d4308801903ce04c41df8b39028a4b6435982b502c72ef44c14145801e057c6ee801081bf09d4015832480a704c40a880df1c4e183c1be805307ce09bc32e8415092648a408885fe80a7054406f8e2706fa183c0988001001e014c32e865b0d1a09bc32f83e10cca0042029c15101be389c1be860f01c2079c0988001077e12342078493022225cc008800f06be163c0af874d0392243c39c889f0cbe195c14f868d06da0eb4029411187c20f7c00d40df81c2079c09881510626048406f8653071605143ca83e10932138c5de811081bf0c4c0f38131028a0f841ef800901be1dc43ae8111801e044406080ad01b622d45b289e30e861df465389b68223003c07080bf065e1704088858f2282112206fc131028a003c1f083df00120af40a880e102420c4c0f380b90ece1374163838b04da192406f8163017e04442c78449209a1084177913f005d058e0a880db0a821cc4446835681bf003c070815102c6044405f80df00ca13042108543106244fc2e042c7828a0f8415e831301c2079c1b98659167200ac06f8163022202fa0a2d29502a2038418981e702620efc00782c7059616041f38144859700440af81c917660a7a163c31301c2036c0b180bf05b606ac1478314857b0544070812106260efc346864f04de0e2c1f0838f002235dc00742b781c20ab4088858f0dbe058a156c5810b51079e0988001001e05441df81e70e02140c07085190c660e3c1da82d50d1a09bc1f080110e962424596883d055a2dec23b815f0b350ab65c7800e83cf05441858e2715fe083c11c80bf0356079c13782ad04da0dcc85f42ad8e4619648fc911084df206c85441e78ca61c8c88884b1095e153a098c01f003a0fac09882cb0e46444424790ce8263054428d8aff003a007c1df929507d642a40f38bdd0b6e125c0b181510a36007400f826f0b0204c20f3c01f0022054428d8aff001e480ca2281e7071e00ac39e8e6711ee1694574874d02be16045b29301026304c41ab855a851f060c1de40fb967203ea0b1c0e10b1e1eda029c5cd0a1a435c48787e30b36167444f890b0f9a014c3c886070c0a058c74a849f0fa604ea145c8fd120221fc44f8f7b06d90a1e3078649029e0e2a131c1b9079e0fe2011c02100460c9a123c547033e153a119c66d07fe464c1d18762842b016c4fd41ef802228d20d4c47f08f61db20c8c1d3228902963088fd6813b12a435b4075814a121201ac0350f760124069816d1645012604e8048806b1f0c1b78a83057a0d2a009cbed2266142c24240018026287c03a8013143e000401a8d4d144100d601a867b144100d601a8a030002) (ReplayFast.packedGroup 6 0x438200ac0a9003a011400a8a05125e002c0008255001e01ac0578231140e39ec03f8d2d0c4e068c89f80ed11fe23dc41a88cd08fa11fc181833d043e22ec41691b301c502be00a800f00d6011450280af0016007406f801127fe0a0c0b740df801e00740058255056231344f040af808a002c000801d002a02bc0548a0106ee003c01c80ed10e226ea057c045002a0044054941c808b0074022800f02be0054035853d034d02ae0358d2c808b007406f8933002a28440558881008a02bc00082310a5a003c0d28d2d11fa23fc47b80ed227e233445088bb055e20b40e6914b0369037e00a80ab110201140578001046214b40a8800f1d76143439c88fd11fe23dc4508cc90fba234445d82af105a2e3430b9143197e0be48a585b501c6279a022c01d008902be00a92fa8157005497d8015046200740558a130546275c48c8c5918d603e400f80010d7622c2055c52d002a00747f2847313a22754491800f1fce06b42868bb11a5a189c0d188ff11ee233423e847f227e0c0c45d82af105a452c071401d803a005405589050022037c83780af001e01ac10c83cb1a5a2074484896681bf02ac007801500d6241400883cb256102be00a80ab001e00fc4828011003a5072055c00f002a02ac00e806b1a5a2334057801f0b02146411881510e7223f44508617084243ec2a682db018222d419781111c5e007c1858095096e07a406f40af802a01ac379801081570054118801d0152281c4e78deb1fc90076055800f015e0054440800104620074035852d0e7223f447f88f71142332446888bb105a038449389e713d202ec30b914b197e06d2070c0ab0b0205445a840df871a0bcc87740af803a02ac00a800f00d616040a88365120a4634008886d25610076055800f0b0200741e8890500e5007600a8881000202ac00782f9062e01ac2c08519074e00744ad80c10a9a02ac2c0851902a20cbc7f7842f02220c4c08740ab81520054502892f001600042a98151015608c45038deb0b0a2d444f082f90346144c28a81eb16d222dc30b861903be4942055c015120a003c008806b229902a601f800e80ff1e34503401d8022160428c801502a2177c8c68664802f26d40c689d0802b02a41c7807f06160054007803f002e00744828a07047607b419992ad06a60492054c00f007e005400b801d0e7a23fc4688905140e23f466486710b6a228430b823b017624bc0548303060a02ac1e4833d07261894201803081571cf44818793001a24c40dc81bf084a0eea054c01500160004007803f0e7a23fc46888fd1992207c00b801d120a281c2a9892f2136010433887dd0b6a144c28a8393017a360a03fc015001e00fc00b801d120a281c2a9892f001600040a889e105f22ecc1d388b511fa23dc4808903103e3324416889f0f26426c0208053077e01fc2e385cb0ede0e4c34687dd197e065a03fc07f0a2a047203fc0a900fe30340e084f709ea08ca03fc07f01a902a60df81650c120ffc2ce84f50d8a144c05e862280ff1eec364836e80a72784590877f009231d406a91c9020501060b883c900190076007803f002a002c12a801d0eb2278200ec015001e00fc005825502be280465389bb02a20c2c2168353003a03647f7891c803b005400582550002003c0af801d071e1cf447b882d0b3611dc47f88d111fa1fcc88883b5002e16fc0a8860f041e105c208803f02be280465389bb00821954260868d0d5213bc7e2802e8083054470484b9140e16447f7846d139e0ddc0208cac803b0054007803f001609540af8a01194e26ec1a98151085a0c2c00b80010af60cd419980d90c1e083c20b841b00a623dc416859d02720e2c1c3826d02220074032824d0caa13b42fd875d22d9014e00b800f007e005439c865f0caa1aa40294017801e00fc00a892f0016000431a835f02a200443e8914d170a242c484887f165a20f439e8bb3071e0ea41d589e10616005c12a842d140216742cd81c50272128c4dd83870ea604ec1a983eb0fa6215419a818701b2051c20080ff090613342b24017801e00fc00a800b00221f445c28909165a2ecc4f0873d071e243c44f807f002e12d44924017802a002c00b812480ff003c01f80539762281a01dc40509421af200ec6b30221006e3818286802b014c00d80e10a360074029801b01c2375401d800f02be146c1018b3d02720e3c28180150cbe1cec47b882d0b3900562c580530036038459e851b16f637540ba801500fe2fc438080df00fa05442a8833103ba2d44112401d967a37540ba80fa803700ec00d868d00a6054457f80a9003a0c4c090815b02aa193c40d8385071e00447358d0f001d0076054805302a2389c30783830156196c207801d21b63de200ec0a902a2389c1c1860f0156196c207848d15fe007418585c3048d02ae05481511c4e0e0c01d801b0d1a014c32f80ab21b612fc007815f0b8634340dd40ab82a2389c18580a9085e153c2a38173033d02a60a88aff0036014c0988e27061602a4323864507120a9c01580ab08620194345820d02fe1ab436986d50da2152c113872f08ae2a7a055c54f0a8e05fc0cf40a982a2014c00d81311c4e02a405588eb0862048c03240ab82a22bfc029801b0262007400080a91c4e0c2c17b803b0d1a03048ac858f001e057c05580af04da1944032843108c210dc08486a91a6a)))) (q (q (q (ReplayFast.packedGroup 6 0x27ec04c810b166d006e00d865f003e000402980fb17ca27f450b850d198103ee0058a33142a0b24053c50d22f9014e005801b1c12058432f801f00021b0402980a7146627ec39c88fd11ee240c409881f0f26313c13b89d90a0e03b40998a08814f04540b0801f00022f944a389fd014e33043898b010a5a145428988e708420c045b6926713da0e4436d40a793fa282c2838cc080a71c3400d865f0d5200b6005801f000200b41df876f0b8e2cfc80e8d2d196220d461c89fa805b00b438b88e711ca23bc4788b2d14ba2d9c3c987390f2227f447d855902ba08741808c0b020631ca016c00b146627ec01689c48037197c0538be501f606c43548e09014e0584340865f0d82006c4a3870d0aa60d7c00f80010e2a239c47288f116d229743c986190c2e03fc4f6830b222203ac3b783bf031224c408183050e0a014a081c8d91da629dc28a83dd0fc903fe38a88e716d2185c30c88f10f26239452e883d05f240a40fa81fd11b23b4c84d85150ac6101c3eb880b04a60b9469484a1182a05040a3859e8037002c07d81b10dc6382405386810cbe1c0c308860f0c92006c0a7838d222247f46c784631df903ee0538e0902c2197c00f800117ca251c50b892116021434389820718e628fc47288ef11e210e40e88305156a227c3c983dd1aba453c19f815d0275029e0058e090d02197c3608a330e7223f448188130f26029c0b0801f0002140c2868da101f603b418585fd00361c1a076c00b0a26145428386f71286342407640fb8016144c28a85070dee250c1c7911101db27ac44c856d0db607d40fe81c10ac60d8a053c00b1466007c000865f0e7223dc41686811c121aa48be82f7014e1c340d886e105f227ac88880eb0ede1a24076864b045503b61c581390b4211dc554801b0cb903ae083875d1be9029e0058a330cbe007c8be80010e7223dc41682650b3a029c04c8901113e23f4450835f1c12058431a800b142a099401d861681c7005c8e940e18322181206fc67b13f1033641e859d165a1cf41b088d8817f290c35340b7830a04f2058c59b015f2d4c44440a9966e39fa04cc00b003e000450a850d04ca166a039c00b264d01c600f80010e2e239455a8e7117f6278a02dc01f00023f3c5054053812a282a022c65701d61952020cd5d142d00fe30794451c5900f603d81af035616e490880be806701ec4f98b351996183c0ad402f801628cc50b92a914b5008e2988535019a1c1200bd2670976097c038911123dd005600a8f0d0e2e002c4e2802d146500564ef89fd17f60852008c71503dd003e31e800b8016003c08a8010801f002c017801500b600f41c883c1137a31d441a8f47001d002e00a80230e22002c0f7801f0002143400b93a88047005401e805b072223f439e800e802300bc4de83090065002e00a805b078200bc0058741005e00cc0088267001d00460178011002e005401981511fde1d82008c03d002a016c1e0800b07222f2448887931026008c6c981fd103e307400b918520aa246c00889190efe121c2228e6c807b005c01789e3002a016c1e08033230a0544388803d03de007c7f7824a807b005c017803302a23fbc14f4033807a002c00b802f002a016c00f81db000200fc296800f118a2ae400b801500b60f048c2800b0e224fbc39e90e311d2003445a88fd0f1e02640df88132752144c36d402f802e00cc02080150a3216148c2800b001e038c9c993ef211200bc06091410a990106019803f808a003a019c01500b6154c00b9185001e00fc9f7873d11fa240c409881f0f2600cc1e089e1064201040294033802a005c00793ef0e7a240c3c988fd103e204c3188585230a016c0a885190b2645ac55d832103da0f048748c4b1cc2030410880f105ae15343f68ac080230f1475f400b802a003c00b800b0066004405483d1230a02bc2c0832900e645aa057c017002a016c0af80af053d02a6019803d802e00541db40338a7a002e007803f002e005402d871113c2002c59b800111fa204c7bb81ef01c216443b8800f007e005402d8c8d254d005e0198016803b007c0004017802e0004054803c802f007400a805b02a2007c005851b00223aec2c5800f00d60fbc00b830123122c6a01ec595002a054401e83511d7637244dd82551cf61d4201ec01500b60c042ca801d007a248c4e789b513aa0f04058823113ae1984546821d07da068c2898515000e07ac4258b69116e185c5b99116816314f4058403d802a016c1e0801500b60c0453b881d165a2cdc007401d8066038401981511d7600f400bc015001e007400f80010a7a005c47e8f92802f005402d881f10fe313c00b401d82be007201ec58b02a2005402d8519007a0c0429e800f00220fbc6478b1a816300541f78011001e016c18080010b9a2e1440888da807b0544019858b007a0c3c6e68441016e2b0201ec58b02a214642fe81bd0066389c11c854d007a0b6c52b801f0162037a01ec01523da42fa00ec011002a0fbc630801c806700f4073858f06a605444cf8237002a00cc2329017066e47bc2a8403d86a600540a88e8d1fde00bc007803f0ce200f2071c00f002a016c4648ffd11b50386007803f002a016c1e088c281bf003c01f801500b600443ba8edf1efe26ea057cf4f1c6901fe7969074808b00fc00a805b27f6273a00ec01500b60c0453b8eb31de2) (ReplayFast.packedGroup 6 0x7c00080150d820104054800b14660994684837b138901060058229005a007c00086c1008201f451940418e26239455a802d003e005400d86a90c5e011c2c6807100ee195430880db008101de3178077095e08b203bc499237e0672038c7011ee61954219849909b24daa020c58d008e007c000854b0a9a10cc2e1817d025e03c40208bfb0e8601c2016c01500361aa4360802d0266007c00086a900360054360802d015201da059c4db017a0f1c1a540af803e000428689211936271a054c0a912422a52054c0a9126626f438981c119622cc44778d290b960eac1d4889f021d02a628685c91962247c03cc7130102239c4fc8d2c80ef002c50a813300722712016c00b003e0004296802d1466285413289d9001614344a18079012e01dc052887d019a27ea03cc50d01024a84050813b0fa601e421c909110fa21fc596883d112a2cdc2ce8537028d01e612988490a8a10ac03c861b2256176a050c3ab024d020633d8d2d0c4e224c7ac40798a8a094c0c888490c0a10ac87a889480ef39c428680a31e6e1f7c3f1859c80c310e405f9142805b1c4c4738b69171a23bc44f88e5156a23b454487f5107a007c000802d142e24844ed86070a1a42445678d5d0a6e18140df859b0b3a10e4050849f09f500b6005830f003e0004598838f005a018405280770469018638988e7165a02a43b2402d861e358c79286570e02184410482db28ed005605980810d52006c01680a50a4a06c403c8061002a183c610829280c30c2c542870d0d1200243b790a70b8e04e403080af00b5005627e86a9003600b40528525002a110c13440158bea007c2df8015005a020416086a90036029405a806501ba444418583e9066a090c11f86ee816b1224260844b09d902ce01680810d52006c54280a50afe0cbc0de80cf00110206354802d03620d7c03c80150452154c00f80010c6a1b040408b09165a1ce439e8b2d16d21c3400f80010e8a18d41c783a707560ea4493867b00da094c46380ad05ee0c0c01880eb0de21dbc30d8689084e0cbc4f040ad8e2a239452e88ed1512236484d8563043a32fc57184d50d4d02064a389ed05f21c5447388e511e22da45b6883d11b23b4c52e8793240a145484d8081074a03fc35b8d29094612a430d81f50ac6101c3eb880b02820b942cf8c15028d020628a850705f22c540fa85631016263c0df81c10db500b603c801f000218d401691852062251c4fe901d13da0e4438a8b1511ce23940fa882911b229742b1836721364ef2016c0ad002a01e4360801f00021c4c4738b69171a23c43c988e514ba08a438686a913fa4074180834511b2426c10e85070ac6282c4058081005a23ec2f289f6815b01e4360801f00021c4c4738b69165a2e34477889f0e721cf433e867b166e0eac0e98865015a27c413c831a815b01e4360871311ce2da45968b8d0e7219ec39e83ab0cfa074c4328b3711de227c040827913710206099801480f3002c00a8229003e00043608a3300f201f66848b2b106a002c684873d11fa204c4f5894305f233e43ee81f503fa03b42b181bf06c501e600f8015000201e40058a3313f62cdc481879300fa04cc089407d801627ec59b88f71412141c13b4079802a1c3400d86a9003e029454282c10a4a01e42e3876f0d12110c8dc84fd016a01f42be85bf09da071c05693e309120194888818480f3002c354801b1466007c0d8830b00c20294386876f0d12149418b8943002a000436080810e7a1ce4812838f075619ec12987bf016614b44548e270472097c03c80fd012e271444a865901ae07043e6838103020462059c00b1286094c2618a090a0e064430280ef112902060058901113e328c4e2807d8886161c6ab40798016097c6b54061803e000408380eb04e6429c1c7865902721cf423b810b0b3d0056005870d00361aa400f800100c200543b785c700f209cc5d386570cb20e3c3818477214e04e42cf88890fc62d6c48087150e7a28ca03cc70d0d5200543b785c700c2002c155929300f2356c38a8be512562734477867d0432227c5718c0f09aa04b203cc00b11f227ea00ac00b00c2020400d86a900fa2c7c138870d003e0efc1ef92e5058a4d5c381860f0932102c256924d0dde1d7499a9301015a0d7419a801480c3002c38686a9020e1dbc1df806108861a2400481ab03424a4c03c845508b24cd428185190e363c94059812f018202dc00582d8816f356c5f689f08167002c1ae85f3002901e638686a9020e1dbc0308443001206ac00d801f00f246fc03184ad0e5101e638686a90ede1a2400d86550cb24714380829517a21bba030c00b0e1a1aa4083876f077e006c05b8061014a1a24292857d01e201e4381860f015a4c0411a80b311d2385203cc01b0d52195470f811080c31c3435481070ede006c1f1917725a201e4732871b0e023c94030865482231364178410f8322183205bc6a9020e1eb400d86e5016e006430880a50cae19544d980618e1a041c3b783bf003e0f8c8bb92d100f224e424c858700c2102c67d8014816f1c34083876f077e007c29293351aae01e407885870afe071c00485bf09da124c9f180ad07c6043c05b818f13b502de249848917f62cc405b80b2821f002c2498489146627644e281c1113200344f580b7871e03f405b410981b2379207dcb6d27ea3622029c00b1466)) (q (ReplayFast.packedGroup 6 0x5ce1fe828907f105c6045874a82d300c41c9416385fa07820b0c39105f62db44148ed311b2300c1908cbd06ce14542cc813f039e32c422387c1226d027e0df809e82bf07d40da411d83ea2b7a06ac71711ca2ad42ae843911e21e4c477889f11ce2da408e80d503722eb20aec1bf1795036e6c6801a8003036c0008145828a03b4355415b889a2392081c3010782040a0acc60502ab17242e68a1882a733c47758d5682a314642c140d58332454a024c04901a9053e2e783ba81c30f1c10d40b781c202da0a5cb0d0079052638186110c1e1b0a0a3c0db0cb5051607881451ca6041a0a2c0dd0c1e19520a0c3db0d4a087c295413d8e06183c083838a82633e741d7412f8caa387c06d8064814f029c0164127805a02c476141058a4a15dc082816881d72ba45a1857481bf03ac06f8008824b327400f4123837e06e43b14121818a02fa08ec467108e078c67f41038e2a239c46c85150a0e3b4c478879311ca29745b48345043a0f7442281030c32186c339842a82070d1410e89310205046e08d801513d227b4693801e8237007c03389ec82271c544738b2d0225046648d9276822700540a6403b8dee00ea088c5950b8500062db8000821716cc000410782b6000207ec5bb000103ee2de800081e3054c00040ed82b20002075c5ef0001038624a800081bf17ac00040dd892e000206dc48f000101ee03d800081b3148400040d78a360002069c02109cd02460028090819f1a1c01e40cd998200f2064c5af0081031e30f82cc80e301c402740c18a0e05ea05fc0250e09018e0318296817b15fc30040b78b62000205ac5b90001002e0058f3c8163002c13240af801609da056c00b059102a600582488137002c49640858016021204bc00b018d024e0058bd88117002c97f407d8016342203cc00b267901de005929280b7002c90c405780160d7202ac00b13b1013e0058942808b002c5134041801628b201fc00b0ee500f60058a328067002c3bb402d80162852015c00b1411007e00589ea8037002c4e2401980160064519801503de1dcc00d85c70b9a0004290801f0d1a1aac2d1839b02b20efc2dc85b31aee123c328910b2242342200fc00b002a1dcc5198a090032006c0f785cd000214842ec85d70b8e250c00f88fd11ee240c4398813103e209c3c9802b13f6168c1e28397005a00f409c85b90b6600cc247910b039601940b0803f0d4a0eea01fc7d509ae052404d8534807b002c4fd82c906d100ce00581ef13f60f142908a33166a16e429385b3091e0c3c885806501ba052c8d4800907ca015a016c00b146627ec1cb801503de0f142e6829d13d500ae290803d005618fc019802d22160a3c2938313070d00ae30880a51ca609d41888e1f02a60e2c015922a805b18fc019910b051e149c189802c807b1484185818b0236442c01985b9091e50c4888802c8067054c01f815a805b2cd43a98527007a002200fc00b002a07bc2e680010b8e0064519894317662cdc39e89eb042a0ea4185818b0236442c83d85ab055600cc004839b02b2032401e401b802a07bc5c2800b141200540f78f75042a02844a186c112162424487804f0fe62cb444f800117661ce439e8ca30c0e18144f5865f075227140d984ef094e046c0e980930f32219430a84210086065458985870d26276437a80d9048a384a00cc00b1466282400a81ef12861b0450a82650a0a02847ba8215003200045fe83a90036127409d8b570a4615d200dc00b128634241d49431077e1d34204890b121e21cc44f8c95229e181426381908033005402a81ee802b002c31a86c10e8a007c00086a90036005401683f10032016c4a18a33142a099450480450142020421080411929016e3a283f1003e0004360807100b6285c50580af0e2618bc023824e80e3009449791471265016e02d8e7b00f2280202dc05b0b961c4c5988bc511ce23bc1d583a908520c6c44f81911a55016e658805386362c22022c00b0e8a0fc400f80010d82250c5198a1504ca282404080a10c5e01049388427008a2254449887f165a20f42ed902501160262022c00b1286181465184ef138a0c6c023887d08de10dc848404190de2be44398ab5112623f42ed8605204a064200cc00b0e8a0fc400f80010c6a01044a18a33142a099400c8a0913b2020405081f9254204ec12983070fa621543df8215014a025c022886f15f22adc55a8893159e0382022c00b14120994140927101a6109c6518f970005010600f80010e8a1c4c47388ed11ca23bc5b48af9107a1fd45448ab5113e2e340208a171242282c02d89db0a7e42442ed81011d963cdc21c84fa80832cc41d483ab071e1c4c4738b69171a01c45968b370e7220f41f8867b027628fc3e982f7007611dc32a86590c22183c792833901b202a201dc59b0b42064c8ca402d802a006c35486c1005a1004307865508ee006400f80010076285c490850d016100ee00f80010e8a18d43898b3111ce0eac1d48b69165a2e3439c806d0cf6231c129803101590066005860f0caa124c23b8019003e00045198a150132014c28688890fc6011434487dd12020bdc83b402d8016005400d86a9005a01041b5801f000218d438988e711de2da441e80fb113e2e341af80a5012e01c450b8921274e181c286859b0b3a186c0df803a80e3239c59687391766037c4f14041805a) (ReplayFast.packedGroup 6 0x1d8a039cb2d1f660882024cbb9142d00fe07d8064805f064c2cd401f805e00fc00e803d009201045d88901113e23fc46888fd114223dc338801f009e02fc296814500fa316c0fa8073008a0be465b86170f72256c28a851307ba101c3dd8845029e027c30484f7085501ce01980410c6a007401e8bb111ee20b441388ff11a223f466488a10ce2013c9f386170b6a01cc10a807501321284202869b16e501d63868fff01721a24337809680e70bec8be85630286088a024c02f007a00fc05f8015029a23f4481879311420054049801f19ce007401e82f922fa144c28a86c1009e14b40a2861903ea158c1ee880b0f7601f44ad809f131d00fe0178079005e00f403e81ef003e013c01f80b1005a2e1448589091222332459687932786021413183bb079a1a9448d91d6807f00fc017803d00fa07bc00f80bf0a5a01d41af8049012601140058073149a25345208aa3242623f447b81f519922ba415d84cf18f5012601e807d003e013c29680ab121624244888813103e2cb43c983ad20f60ebc14c87c10116049463a80488157146436081ef007a3fb470180ab200229344a688fd120607f4664879305760dbc40382e501164272055c6c103de00f4027867d0cf602ac2e385cd000203b408580b501f603745d98065062623f4481900719921e4c1df82bb01be049a055c67b0cfa197c7018fed20b61d242ba812307761a3409d80850262240c277879314bd02161d6907b075e074a03ac01f007a085403a869d089d01d600f803d009e085417d8f47073a22ac484834305760f641c9806f07761efc400807501561cec042894d11fa23dc7e387dd104e49a40b2913681570e7417d867d013a0ebc47b908910c2209c0b2945680eb00f400f8215073a013c03a809d0e7602144a688fd018607f445080c6813b19f41174075873a0bec0659088809b35745e58e95175100be017811b003a02fc296804d0e2a239c47688e511de2da459688d1156a227c5c68075145e408c04e8033015606940ae90910a1a172421c88d901aa0bfc77280f081570074296870d0a3215fc0a9866f017227f480e8160813b1c544738b69145e408c5c688ed11a222dc41e92fb25a628a4157815f18e501d6026871511ce2da45c6802f015618d408d801d0e2a239c59683af16d205d47a388e514ba23b4544819704a609ac40081890dee158c0fa821d197e0d140ec82bf04c1013601780150d82046c00e871511ce23b44788b6916da2a243c98b8d015628a496086b90dee01341d281bf02320c7c1ff81fb03ea05c4172404d803a1c5400a92c10a1a1bdc4738b6914521ae4478879311da2a2445b883d16da2394360804d01fe19a4129856303ea087465f86370f6101361c88c03023207d405b85630a0219a4129402f823a02fc38a88e716d22cb45c6802f086a28da017c71511ca2ba44768a8911ce2cb45b4802f13da05d4025ce03031500be38a88e515d223b454482bb06862ad44738b6d16d21b045fd8e030776012c03a8a17005e32142878511013a101a025c71511ca2ba44768a8905760d0c701836f100e0eec420839311e21e4c4738b6d16d2012c02683a5037e263c0fd8ce70c360c7c33f81630806319a03ac71511ca2ba44768a8905760d0c70183bb0f7a23c43c988e716da2da4296807503fa481484a8d0305fe3c6c69b40758e2a239457488ed15120aec1a18e030776074c69485530e2a239457488ed15120d0c52e88e71d3e1bdc1e5874b00ea306a0cbc67b17c9000607e8681000100be46c8feb05fe28dc4a38a17005e179c26d4189831219c418c41958e2a239457488ed15120aec47393b516d22cb40ba88f10f26062c4a083cf2776063e0f981728317294c10b41758cfa1cec146861882db1a34552409d928e0bf40fa909920b20c7c30c861b02da02720b8c5631015034633b8be4817f034405f8079008200f40158671003e44fc39c88fd114221cc5a48641003a009c015414583fa316a08eca6d0e2a2d6c84380898e2a022447240d1817e00f400f802b0032024c06883b90039034605f803d003e2ecc47b8ae90032034205fcfc9028a1c5c47380bf003a141c74f40bf8e2e239c5b68145017e1c5c4728ae911ce2db457c8947146e44647018170817f047456b80be823b1c5c47386f70239051608d89ed124e27bc5f2871702f219f447388ed11ca23bc5968a8915d2227c39e8f0307561d5a08ecb6915f22cb44aa88d9075a0ebc0ba40f180a204ec42583dd08560472076c0f11c12051205fc71911ce255438988e7165a0eb45b485e3270a04ec2688a3f05fe02fc5e68ade81bf226401e40d98636239a05bc5130a2a101c0a181a9029e167a004c0d901be02dc08580ed0011062674f89e8830f141c70540a38146053e2e5814e82f707dc1c941218a9204820b8c17b0e2e239457488ed1512239c5b4834312aa05c41c984ab02c607f42f0417f837e0e541fc41718e2e239457488e71fda255451f84d70775049e2eb85d902fd017637b805d006103460f7800b02e1028e2838af901a1023e027802d0162049c28b8c8516ae028c485890910e621fc45b8e831f3218ec31c843903ae023a0c2c8f10f26239c5b4818083070ec41359256830319ac60f861881a320f429a80d11f9d05fe0378123101a05ca0bec035002505eea4693e082eb0bfc05f94550c35))) (q (q (ReplayFast.packedGroup 6 0x40949c2915116620704129826b071e0174406838721360efc0b9401397ca19c40358635001e004c3a2801d002a270c49f867d006a284c389850d11ce23b447288d9165a2a2452e8ab50bb601a403688c700c203e418183050166080201ac0370067005404b40138e2a239c5b48b8d00261c54477889f001e056c4e4867b16620eac04e886504f1004e03582290022339449f81948023035c01b800f0146038c00080ed01aa01941c380d101f63a1a007c00f00221c544738b6911ca2ba447887930026276c0238a2f11da23446af82410d1a132c0198a1714ba2a244a382190c3200d44a8862503e20f24182806e8067003c0088a2f05c600dc02c8053006602e201ac8df0c2e129401a4059803a28dc489827d1709011e007801313b6004438a88f10f26239452e88ed1512239c51789470ce619d401a83bf078e0f2410c804718d6189450b8697087205a44a84047813631aa01ac00f002228bc1718947006e0d7c75c816b01b1004e0238013006a08a4008800f0e2a23c43c988ed1512234447288e7145e251c01b80a30186282c283804d96d216d430c861711ae0164213830308d6101c3f580e11262032a009c013008f00d40078a170a1a004438a88e5156a23b45448a2f128e02ec46b8303060a03a4505871f09b60802009c65f00224bec0078715006a011c01b80a30186282c2838a2f0cea19cc473883d15f2239402c88d706062f1429a873f0b0e171c009404791ca2ba40078052806b00440078a2f003a28dc4898aee80632da403b8b2d25f618d44eb8a13019219f433d806d12a20864463862509aa10e4353803105660afc0b58252804319f43ab40138e1a017c0238105014a1acc40d8689026a2cf2007c035001e004c389807111ce23944778b2d107a2ad444f8020801f004c008801d001e1c5c4728ae91e4500d601b801100261c5c472806311de227c55a88e7107a2cb45b480770043004401b835f034a1ce45d4804d0e7a172428681670fb20a442cd84a30531004e0088033006e020c009802100ea019a010c011022a003c16185cd161a1c4c57580a1017e05e45f28021079a19e403e4013810600442a9801d001e0b0c389817911ce239447788f115f22ba452e889f0f263c0c08a83cb0e9600d40094083802200cc01b80a3019a030c15c808317ca12ec32f92fb0e2a035406f807511ca3c940078ae9010e4374308813c815702ac0c1401f8292007a078c151003d005e00b801e806b02ac01a40e98266007a073c723003d039617a801e81c70b0400f40df87d2007a02dc05b003d0376933801e81b302ac1d840d5a222007a068c0e9003d0336073801e819702ac0ff40a38616007a02fc34f003d00460088015003a017c4a38a290146285c38b850d11ce23b447288d913562a2455a8305212206dc19640a380be004400a8a29003a251c01b835f0e2a239c47688ef16d22be4544889f1e92032c505850700b22f1451f89ab0a7e109c02e84070fae028a065c01f006e039c15c8083084212ec524861a80bf044c008c0ab0022017c505871511e21e4c4728a5d15d2239c57c8a37022a380c48980d080bf00dc03180110e2a23945748053946e244c58e40438916032a008c0530d82045401b80cd1296277400888e711da23bc0cb8b2d107a1fd444f804300c6017c50c8155204a0564286815d0b3613140c84043832e252c50685f1204a2cc48a8809d02761e6443280430c2a07c410940cd9ab2031a065c3ab042d017e00f80e70572499c219814d222204441f4805f02ee18cc1044063803e039c06b858d28ee153407d80fd085e01941f48205020e018a029c053146e03344898e1c80a7007c06681150266014c4a58a0d01b20042029c6c1022a032c2838052819b033400f80ab146e045401b830b0e26239c47288f115f22ba452e87931c06244c5758b810e962bc495480350186004c50540d197021d2c578817c818f019c01b807b016b007c07680d080f7007c38988e515d200dc076830b00f62fe43918753169a0efc5a783eb0e9602d40d5868d0ca6037432580c7025d033638988e7165a053400f803701da0334068c2750c6618448888681028d033600f803701da0d3c185807b17f21d4c5a68b4f07d6068405a81ab01ba0422065c01f026608a4497819480ef01dc49f4053978a009402940c78b8a007a061c0e3003d01de338861e80df10e426d813702ad00de0558077006e01bc4fe8a2f128e040c00e40bf927e014c50340779ff601be05f806f00ed02fe03780bf11f6271c1148037002a28a4360871711da23c4694818515121e4c4fe8947203a3d240bf818e817f01bc01b89fd003a007c0998a0b0a0e0332039c053137501be089803680973e1c6b84037806e012c4fe8a370e2a239457492a91c6900de2a98037009702fc38a88e716d22e344728a5d11da2a24596804b00de27746228301032e3ecc7b48c6b14ee074c26a83d280df1c544738b69171a239457488ed15122cb41cf807280971c544738b69171a239457488ed151227fc4e68f69009500de4a389fd146e4ebc18081410e2a239c472882915d2297458e8af11dae0f644838eb300de0b4c07280f310021f640f280371f8e2b7a05fc2291ab6360449589ff0d820652055c317003d027e34786630c763d2465f825c812f00cc03a40858936000a03ec2dd01a2) (ReplayFast.packedGroup 6 0xac00e8507008a1ce447f88bb0a0223f466488a111ee1b042a9800d0b9e3d240bd8e38801b000c004843f060a0c0c283873911fe22ec2808901113e23dc41688fd1992189c060847f080e213c2f4843d0d42087c314400b800600240008005002a024c00e80450e7223fc45d85011202227c47b882d11fa3324360800b005a02c404c80a7007211ec23f8303060a006c20380e90bd249e402a400b80060004002801d002a0114049800b01461ce447f88bb0a0223f466488a10d82004402a8a5904323d2471c81ed03e21894210805b080603741c7801b001e070428a800d079202a2008c0010006001400e8015008a024c00580a300261ce447e881f0d82003c37b909b0a26145400d870d11fe22ec197862f0d1200442e3859702da1dba008c0030012000419786890382028c04a8093003a011439c88ff11761404480889f11ee303427780bd0c26072c0f4840701520e3407080f50272066a007c003003a002c39c88ff1176140447e87dd0006000400d85190e1a028c00e873911fe22ec2bf832f0d12003c2e38cf10ede26bc3468d0b0719003e00180090e72240444f8627181a11ec23f808d09f1002e000800300121ce447f88bb0a0223dc4168827042a02b40578397078239541b3813f04ae096c12c80b6800b0014005800103de1b040008003001200b42ee850d01022d5c050800f079a1a9482d8d77121e0ea40c89172801f000c2868b570bba02040078d2d1126242429b811f2175003e00180090cfa04b409d80eb1121002e00081ef000a003c00880450126002c000802d00561414047401180020062007c00103de0044002802d00c6036a002c001001e006c0e081ef08320004008808b002e001400c40178002000c00b81ee801f000400880a303de007c2e6800f0032033407880dd002612ec06a81110826037a00fc001002207bc00f805500460064010402380020154002802180161b1a00fc0010006004405181ef0116004c00c80178126002c9584013802e03c2008c001042a004c00c801100020854000800327f60152009c001000607bc049800b0741004600081ef01d20004001801b1efe0852007c001000607bc022800b02dd0026000804e800700f4000c0030002282c38988f10f2623b454488d111ca239c0088a2f001200742838947001e28a497d8edb0099003e0078003138e0004505871311de227c4728ab50012007401b80330296045c50b4011801e000c4e380011416002400a871911e21e4c00e85071452239c4d58af916d223ec0a5818102422ffa004c0030012244c06740098d82000c51b80011416003c4e3871911de227c4728ae911f62dc470188f10f2623b454488e715f22da44a382bb00920dbc18e83bb0aa6201c429800913b6024426b85491d0604ec69b88de801308a448981728003000c00080890e2a239455a800900060004044801d145e1c544768a8911a2239c45b883d16d214b44a38a2925f61ecc969812b14d61ee40e681b48013007400789c7006e00cc0c68a168003000c0008a29001e00dc0088009003e285c67e870d11f61c4c009818511da276c02b8a89043231ac571868d0d3e10dc54280210b8e15f4086943501c90086477889f001e000c4e38d29128e00dc1af8ff703a603640708b54803f000c00789c7128e143438c8a3f11da23941818201060a2a2455a80690659004e001803700020044514800f138e1c544768a891e9223c43c988ef113e08a4360894706be23ec694818501563fdc2e785cb06de218c014400980060022008c00300020074004c04b146d0006001871511ca2ba400a8053006e0044000400380ce007c004801d0c6a000c38a88e7165a1ce4009827e800700dc001871311ce2da459680210e760e3c6a580a300b500860018009006a1c4c47388f10f26239452e88ed1512007c3a286710061007e089800980ce011c00f86350e2a239c47688e516d22a245748b8d00122f9459882910026010c50640098006003c38a88e716d22e34477889f165a1b0406389dd13924a8465881c11a52454410540018146035c00080ed01aa0024073401f8006003c02b803701462f94598865f071e007c88486d700133c9402d40058a32028c00080ed01aa1d4c073800904da00fa001c0670006007431a80050027141c01b835f0e262cc45e288e707560ea40128af9165a20f401387390952014414c885f0fb2420c2028084800b004c00180151a4e281a001c0670026008c001825105861c4c4738b2d15f24ddc2828b69171a239457488ed15121ce46728b6316860082001c00f0026008c38988e716d22e34477889f11ca2ad45968af90c6a08a401b86c100b2000c05a807b07e2272450c81c117a615248128e83021d000e007871311ce2da45c688ed151220f45968af9006e0d7c0c380270e7a01cc8a883a90a621ce406284a901a6014414c80050e8e236442f87d90006134c01d40238046011e38a88e716d22e344728ae911da2a245968739165a33944a291510bb2175c01040238aa6004c11486c1008e1c5c47388ed16d22be4596883d15122e3402c85070e7a1ce4148831b004e2ffc8a880c50952008c12988d9084e0754428852f0c4901660ca8a0c8077120c01d40478d8200dc0098229001e028c07680b50e26239c47288f116d22be45968a5d0f262e3403d8a0d1392)) (q (ReplayFast.packedGroup 3 0x74338800c802300042968011002a015400280010006002c0048079003a00b42868671016208ec31381f1014e44fc5b98405060a03da00ac011002700140008079003a00b428680b101d2329c00d40118002001403c8033001f001400080030016002403c801d0ce208540569075072e0f0472a807f11fa23fc47b93e71142332446888270c3216d41b381cf028500360048003001604a47dc8d35227e13d427b82a1080615aa005c00500020102002c00300020024002801d002a011404986c10e7223f447f890110e622ec44f8501001600ac283800d005a040464980ef1579003600080030012001400a80930016) (ReplayFast.packedGroup 2 0x280090002000c00580790ce20074007835f001a00ac21f913f0e720c141818427085223f447f88f708d6001c66488d111760abc416880110be16d4054801109061a3c095809e8023141c01793b0801b000400580030ce20044022868f1fca01540098001002201142a980050002000c005868f00f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464787 : (runProg 6 (evenMask 217) (s2464787,get4 s2464787 0) p2464787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h50 h51 h52 h58 h59 h61 h64 h91 h100 h115 h122 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2464787 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z4113,Z872,Z872⟩,Z1640,(R Z2433 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3721,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1060 6),(R Z1874 u5 5),Z2782⟩,⟨⟨(R u27 Z493 27),Z3878,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2061 u112 112),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z677 70),Z3977,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,Z2252,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3577,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,(R Z4138 u126 126),Z925,Z925⟩,Z1693,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3778,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),(R u6 Z1912 6),(R u51 Z2819 51)⟩,⟨⟨Z555,Z3904,Z555,Z555⟩,(R (R Z1292 u28 28) u58 58),(R u121 Z2102 121),Z3087⟩,⟨⟨(R u71 Z720 71),Z4005,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1491,(R (R Z2301 u46 46) u61 61),Z3373⟩⟩,⟨⟨⟨Z141,Z3627,Z141,Z141⟩,Z989,(R u100 Z1774 100),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z421,Z3818,Z421,Z421⟩,(R u71 Z1139 71),Z1952,Z2859⟩,⟨⟨Z593,Z3932,Z593,Z593⟩,(R u27 Z1336 27),Z2156,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4027,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 (R u27 Z1535 27) 32),(R (R Z2378 u112 112) u126 126),Z3417⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3677,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1028 u5 5),(R u100 Z1839 100),(R u50 Z2754 50)⟩,⟨⟨Z457,Z3841,Z457,Z457⟩,(R u32 Z1178 32),(R u71 Z1997 71),Z2899⟩,⟨⟨Z633,Z3951,Z633,Z633⟩,Z1434,(R (R Z2194 u44 44) u59 59),Z3255⟩,⟨⟨(R u65 Z830 65),Z4052,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1576,Z2396,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z894 u114 114),Z4120,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u1 Z1655 1),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3737,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1071 6),Z1881,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z507,Z3882,Z507,Z507⟩,(R u57 Z1235 57),(R u57 Z2072 57),(R u121 Z3026 121)⟩,⟨⟨(R u7 Z688 7),Z3981,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1478 u125 125),Z2259,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3591,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,(R Z4160 u126 126),Z951,Z951⟩,(R u50 Z1710 50),(R (R u51 (R Z2620 u49 49) 51) u59 59)⟩,⟨⟨(R u1 Z386 1),Z3784,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1105,(R u6 Z1924 6),Z2834⟩,⟨⟨Z563,Z3908,Z563,Z563⟩,Z1298,(R u121 Z2109 121),Z3097⟩,⟨⟨(R u71 Z727 71),Z4009,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1496 32),Z2309,Z3380⟩⟩,⟨⟨⟨Z188,Z3635,Z188,Z188⟩,Z998,(R u100 Z1826 100),Z2733⟩,⟨⟨Z431,Z3825,Z431,Z431⟩,(R u71 Z1148 71),(R u7 Z1967 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z602 u5 5),(R Z3936 u126 126),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2165,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4031,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 (R u27 Z1540 27) 32),(R u48 Z2383 48),Z3432⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3692,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1035,(R u100 Z1844 100),(R u50 Z2759 50)⟩,⟨⟨Z466,Z3860,Z466,Z466⟩,Z1193,(R u71 Z2003 71),Z2905⟩,⟨⟨(R u6 Z644 6),Z3959,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1451 u61 61),Z2202,(R Z3259 u125 125)⟩,⟨⟨(R u65 Z837 65),Z4059,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1584 u96 96),Z2408,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z4127,Z898,Z898⟩,(R u65 Z1675 65),(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3758,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1077 6),Z1889,Z2808⟩,⟨⟨(R Z525 u91 91),Z3886,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u121 Z1260 121),(R u57 Z2080 57),Z3052⟩,⟨⟨(R u7 Z697 7),Z3987,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1482 32),(R u100 Z2269 100),Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z976 u28 28) u52 52),Z4164,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1724,(R u100 Z2693 100)⟩,⟨⟨(R u65 Z402 65),Z3791,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1118 7),(R u70 Z1940 70),Z2841⟩,⟨⟨Z576,Z3918,Z576,Z576⟩,Z1312,(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z3101 u122 122)⟩,⟨⟨Z735,Z4013,Z735,Z735⟩,Z1506,(R Z2323 u125 125),Z3386⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3645,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1002,(R u100 Z1830 100),Z2742⟩,⟨⟨Z440,Z3829,Z440,Z440⟩,(R u71 Z1155 71),(R u7 Z1974 7),Z2886⟩,⟨⟨Z613,Z3941,Z613,Z613⟩,Z1416,(R Z2169 u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z800 1),Z4038,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1545 27),(R u48 Z2387 48),Z3439⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3708,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1043,(R u100 Z1849 100),(R u50 Z2764 50)⟩,⟨⟨Z474,Z3864,Z474,Z474⟩,(R Z1213 u96 96),(R u48 Z2013 48),Z2909⟩,⟨⟨(R u70 Z661 70),Z3969,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,Z2215,Z3295⟩,⟨⟨(R u50 Z849 50),Z4079,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u32 Z1595 32),Z2422,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4131,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u65 Z1682 65),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3763,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1091 70),(R Z1900 u69 69),(R u51 Z2813 51)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3900,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1274,(R u121 Z2093 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z706 7),Z3995,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2289,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3617,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z984,(R u51 Z1760 51),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u65 Z409 65),Z3805,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1126 7),(R u70 Z1947 70),(R Z2854 u115 115)⟩,⟨⟨Z580,Z3922,Z580,Z580⟩,(R Z1320 u122 122),(R (R Z2142 u46 46) u58 58),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4018,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R Z1530 u96 96) u126 126),(R Z2328 u125 125),Z3410⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3665,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1019,(R u100 Z1835 100),(R Z2750 u125 125)⟩,⟨⟨Z450,Z3835,Z450,Z450⟩,(R u32 Z1168 32),(R u71 Z1988 71),Z2892⟩,⟨⟨Z622,Z3945,Z622,Z622⟩,(R (R Z1423 u91 91) u96 96),Z2185,Z3245⟩,⟨⟨(R Z814 u49 49),Z4045,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1550,(R u48 Z2392 48),Z3446⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3715,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1053 u69 69),Z1854,Z2768⟩,⟨⟨(R u27 Z484 27),Z3874,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 (R u27 Z1220 27) 57),(R Z2034 u36 36),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z670 70),Z3973,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,Z2220,Z3317⟩,⟨⟨(R u50 Z858 50),Z4086,(R u50 Z858 50),(R u50 Z858 50)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2429 u112 112),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3525,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z4114,Z873,Z873⟩,(R u1 Z1644 1),(R u48 Z2444 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3722,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1063 6),(R Z1875 u5 5),Z2783⟩,⟨⟨Z496,Z3879,Z496,Z496⟩,(R u57 (R u27 Z1231 27) 57),Z2064,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z679 70),Z3978,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1471,Z2253,Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3578,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z4139,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1698,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z382 1),Z3780,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1100 70),(R u6 Z1915 6),(R u51 Z2823 51)⟩,⟨⟨Z556,Z3905,Z556,Z556⟩,(R (R Z1293 u28 28) u58 58),(R u121 Z2104 121),Z3088⟩,⟨⟨(R u71 Z721 71),Z4006,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1492 32),Z2303,Z3375⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3629,(R Z163 u36 36),(R Z163 u36 36)⟩,Z992,(R u100 Z1777 100),Z2727⟩,⟨⟨Z424,Z3821,Z424,Z424⟩,(R u71 Z1142 71),Z1958,Z2862⟩,⟨⟨Z596,Z3933,Z596,Z596⟩,(R (R u27 Z1343 27) u28 28),Z2158,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z766,Z4028,Z766,Z766⟩,(R u32 Z1537 32),(R (R Z2379 u112 112) u126 126),Z3422⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3689,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1031,(R u100 Z1840 100),Z2755⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,(R u32 Z1181 32),(R u71 Z1999 71),Z2900⟩,⟨⟨(R u6 Z635 6),Z3952,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1445,(R (R Z2195 u44 44) u59 59),Z3256⟩,⟨⟨(R u65 Z832 65),Z4053,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1581 u91 91) u96 96),Z2398,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z895 u114 114),(R Z4121 u126 126),(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1661 u49 49),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3739,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1073 6),Z1883,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z513,Z3883,Z513,Z513⟩,(R u121 Z1249 121),(R u57 Z2074 57),(R u121 Z3028 121)⟩,⟨⟨(R u7 Z691 7),Z3982,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1479 u125 125),(R u100 Z2263 100),Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3593,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z4161,Z952,Z952⟩,(R Z1715 u36 36),(R u100 Z2690 100)⟩,⟨⟨Z391,Z3786,Z391,Z391⟩,Z1110,(R Z1926 u46 46),Z2835⟩,⟨⟨Z567,Z3911,Z567,Z567⟩,Z1303,Z2112,Z3098⟩,⟨⟨(R u71 Z729 71),Z4010,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1497 32),Z2311,Z3382⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3641,(R u6 Z261 6),(R u6 Z261 6)⟩,Z999,(R u100 Z1827 100),Z2736⟩,⟨⟨Z433,Z3826,Z433,Z433⟩,(R u71 Z1150 71),(R u7 Z1968 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z609,Z3937,Z609,Z609⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2166 u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z792,Z4032,Z792,Z792⟩,(R u32 (R u27 Z1541 27) 32),(R u48 Z2384 48),Z3433⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3696,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1037,(R u100 Z1846 100),(R u50 Z2760 50)⟩,⟨⟨Z468,Z3861,Z468,Z468⟩,Z1196,(R u71 Z2004 71),Z2906⟩,⟨⟨(R u6 Z647 6),Z3960,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1452 u61 61),Z2209,(R Z3260 u125 125)⟩,⟨⟨Z840,Z4060,Z840,Z840⟩,(R (R Z1585 u91 91) u96 96),Z2419,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z900 27),Z4128,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1676 65),(R (R Z2537 u114 114) u115 115)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3759,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1079,Z1890,Z2809⟩,⟨⟨(R Z526 u91 91),Z3896,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u121 Z1261 121),(R u57 Z2081 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3988,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1483 32),(R Z2272 u112 112),Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3614,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z4165 u126 126),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u100 Z1730 100),(R (R Z2695 u114 114) u115 115)⟩,⟨⟨(R u65 Z403 65),Z3792,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1120 7),(R u70 Z1941 70),Z2846⟩,⟨⟨Z577,Z3919,Z577,Z577⟩,(R Z1317 u122 122),(R (R Z2139 u44 44) u46 46),(R Z3102 u122 122)⟩,⟨⟨Z739,Z4014,Z739,Z739⟩,Z1512,(R Z2325 u125 125),Z3388⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3651,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1003,(R u100 Z1832 100),Z2745⟩,⟨⟨Z442,Z3830,Z442,Z442⟩,(R u71 Z1156 71),(R u7 Z1976 7),Z2887⟩,⟨⟨Z616,Z3942,Z616,Z616⟩,Z1417,Z2170,Z3242⟩,⟨⟨(R u1 Z804 1),Z4039,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1546 27),(R u48 Z2388 48),Z3441⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3710,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1045,(R u100 Z1850 100),(R u50 Z2765 50)⟩,⟨⟨(R u27 Z477 27),Z3866,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1214 u96 96),Z2014,Z2910⟩,⟨⟨(R u70 Z664 70),Z3970,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,Z2217,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨(R u50 Z852 50),Z4080,(R u50 Z852 50),(R u50 Z852 50)⟩,(R u32 Z1601 32),Z2424,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3572,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z911 51),Z4135,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u65 Z1684 65),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z373 1),Z3764,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),(R Z1901 u69 69),Z2814⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3901,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1275,(R u121 Z2096 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z709,Z3996,Z709,Z709⟩,Z1487,(R (R Z2297 u46 46) u61 61),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3619,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z985,(R u51 Z1763 51),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u65 Z411 65),Z3806,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1127 7),(R u70 Z1949 70),(R Z2855 u115 115)⟩,⟨⟨Z583,Z3929,Z583,Z583⟩,(R Z1321 u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z751 32),Z4021,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1531 u96 96) u126 126),Z2360,Z3412⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3666,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1022,(R u100 Z1836 100),(R Z2751 u125 125)⟩,⟨⟨Z451,Z3837,Z451,Z451⟩,(R u32 Z1172 32),(R u71 Z1991 71),Z2893⟩,⟨⟨Z625,Z3946,Z625,Z625⟩,(R (R Z1424 u91 91) u96 96),Z2188,Z3246⟩,⟨⟨(R u65 Z821 65),(R Z4046 u126 126),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1552 27),Z2393,Z3456⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3716,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1054 u69 69),Z1860,(R u50 Z2770 50)⟩,⟨⟨(R u27 Z486 27),Z3875,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 Z1223 57),Z2040,(R u121 Z2936 121)⟩,⟨⟨(R u70 Z673 70),Z3974,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2221,Z3318⟩,⟨⟨(R u50 Z860 50),Z4087,(R u50 Z860 50),(R u50 Z860 50)⟩,(R (R u32 Z1611 32) u64 64),(R Z2430 u112 112),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3531,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z4118,Z876,Z876⟩,(R u1 Z1647 1),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z315,Z3733,Z315,Z315⟩,(R u6 Z1067 6),(R Z1876 u5 5),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨Z682,Z3979,Z682,Z682⟩,(R Z1476 u125 125),(R u100 Z2257 100),Z3325⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3579,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z4158,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u50 Z1699 50),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z383 1),Z3782,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1102 70),(R u6 Z1918 6),(R u51 Z2824 51)⟩,⟨⟨Z561,Z3906,Z561,Z561⟩,(R Z1294 u58 58),(R u121 Z2106 121),Z3095⟩,⟨⟨(R u71 Z723 71),Z4007,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1493 32),Z2304,Z3376⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3632,(R Z164 u36 36),(R Z164 u36 36)⟩,Z994,Z1783,Z2729⟩,⟨⟨Z425,Z3823,Z425,Z425⟩,(R u71 Z1144 71),(R u7 Z1962 7),Z2869⟩,⟨⟨Z599,Z3934,Z599,Z599⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2161,Z3211⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4029,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1538 32),(R (R Z2381 u112 112) u126 126),Z3424⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3690,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1032,(R u100 Z1841 100),Z2757⟩,⟨⟨Z460,Z3858,Z460,Z460⟩,Z1186,(R u71 Z2000 71),Z2902⟩,⟨⟨(R u6 Z638 6),Z3957,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1449,(R Z2196 u59 59),Z3257⟩,⟨⟨(R u65 Z834 65),Z4054,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1582 u91 91) u96 96),Z2399,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z896 u114 114),Z4122,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u65 Z1670 65),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3756,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1074 6),Z1884,Z2806⟩,⟨⟨(R Z521 u91 91),Z3884,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u121 Z1251 121),(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z694 7),Z3983,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1480 u125 125),(R u100 Z2264 100),Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3596,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z4162,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u100 Z1720 100),Z2691⟩,⟨⟨(R u65 Z396 65),Z3787,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),(R u70 Z1935 70),Z2836⟩,⟨⟨Z574,Z3912,Z574,Z574⟩,Z1307,Z2117,(R Z3099 u122 122)⟩,⟨⟨(R u71 Z730 71),(R Z4011 u126 126),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1499,Z2315,Z3384⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3642,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1000,(R u100 Z1828 100),Z2738⟩,⟨⟨Z434,Z3827,Z434,Z434⟩,(R u71 Z1152 71),(R u7 Z1971 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z610,Z3938,Z610,Z610⟩,(R (R u27 Z1348 27) u59 59),(R Z2167 u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4034,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1543 32),(R u48 Z2385 48),Z3434⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3697,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1039,(R u100 Z1847 100),Z2761⟩,⟨⟨Z469,Z3862,Z469,Z469⟩,Z1202,Z2005,Z2907⟩,⟨⟨(R u6 Z650 6),Z3961,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),Z2211,(R Z3261 u125 125)⟩,⟨⟨Z845,(R Z4061 u126 126),Z845,Z845⟩,(R Z1586 u91 91),Z2420,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3568,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z902 51),Z4129,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u65 Z1679 65),(R u50 Z2560 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3760,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1086 70),Z1892,(R u51 Z2811 51)⟩,⟨⟨Z527,Z3897,Z527,Z527⟩,(R Z1263 u91 91),(R u57 Z2083 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3993,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1484 32),Z2276,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3615,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,Z4166,Z981,Z981⟩,(R Z1744 u114 114),Z2700⟩,⟨⟨(R u65 Z405 65),Z3801,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),(R u70 Z1944 70),Z2847⟩,⟨⟨Z578,Z3920,Z578,Z578⟩,(R Z1318 u122 122),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3103⟩,⟨⟨(R u32 Z745 32),Z4015,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1513,(R Z2326 u125 125),Z3390⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3661,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1004,(R u100 Z1833 100),(R Z2747 u125 125)⟩,⟨⟨Z443,Z3832,Z443,Z443⟩,Z1158,(R u7 Z1977 7),Z2889⟩,⟨⟨Z618,Z3943,Z618,Z618⟩,Z1421,Z2181,Z3243⟩,⟨⟨(R u1 Z806 1),Z4043,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1547 27),(R u48 Z2389 48),Z3443⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3712,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1048,(R u100 Z1851 100),(R u50 Z2766 50)⟩,⟨⟨(R u27 Z480 27),Z3868,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1215 u96 96),(R u48 Z2019 48),Z2911⟩,⟨⟨(R u70 Z667 70),Z3971,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2218,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨(R u50 Z854 50),Z4081,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u32 (R Z1608 u28 28) 32),Z2425,Z3512⟩⟩⟩,⟨⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨(R u51 (R u27 Z913 27) 51),Z4136,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u65 Z1685 65),(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨(R u1 Z376 1),Z3775,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1095 70),Z1905,(R u51 Z2817 51)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3902,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1277,(R u121 Z2098 121),Z3083⟩,⟨⟨(R u71 Z714 71),Z3997,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1488,(R (R Z2299 u46 46) u61 61),Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3620,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z986,(R Z1768 u36 36),(R Z2723 u49 49)⟩,⟨⟨(R u65 Z412 65),Z3811,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1129 7),(R u70 Z1950 70),(R Z2857 u115 115)⟩,⟨⟨Z586,Z3930,Z586,Z586⟩,(R u27 Z1333 27),Z2147,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u48 Z752 48),Z4022,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R Z1533 u96 96) u126 126),Z2362,Z3413⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3668,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1025 u5 5),(R u100 Z1837 100),(R Z2752 u125 125)⟩,⟨⟨Z453,Z3839,Z453,Z453⟩,(R u32 Z1174 32),(R u71 Z1993 71),Z2894⟩,⟨⟨(R Z627 u69 69),Z3947,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2191 u44 44) u59 59),Z3247⟩,⟨⟨(R u65 Z824 65),Z4047,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1553 27),Z2394,Z3460⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3718,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1055 u69 69),Z1866,(R u50 Z2771 50)⟩,⟨⟨Z487,Z3876,Z487,Z487⟩,(R u57 Z1225 57),(R u100 Z2043 100),(R u121 Z2937 121)⟩,⟨⟨(R u70 Z674 70),(R Z3975 u126 126),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1465,Z2222,Z3319⟩,⟨⟨(R u50 Z863 50),(R Z4088 u126 126),(R u50 Z863 50),(R u50 Z863 50)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2431 u112 112),Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3545,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4119,Z882,Z882⟩,(R u1 Z1649 1),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3735,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1069 6),Z1880,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z504,Z3881,Z504,Z504⟩,(R u57 Z1234 57),(R u57 Z2070 57),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z686,Z3980,Z686,Z686⟩,(R Z1477 u125 125),(R u100 Z2258 100),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3589,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z950 u91 91) u115 115),Z4159,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u50 Z1701 50),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z385 1),Z3783,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1103 70),(R u6 Z1921 6),Z2830⟩,⟨⟨Z562,Z3907,Z562,Z562⟩,(R (R Z1295 u28 28) u58 58),(R u121 Z2107 121),Z3096⟩,⟨⟨(R u71 Z726 71),Z4008,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1494 32),Z2306,Z3378⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3633,(R u100 Z187 100),(R u100 Z187 100)⟩,Z995,(R Z1798 u115 115),Z2730⟩,⟨⟨Z428,Z3824,Z428,Z428⟩,(R u71 Z1146 71),(R u7 Z1965 7),Z2875⟩,⟨⟨(R Z601 u5 5),(R Z3935 u126 126),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z2164 u122 122),Z3231⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z4030 u126 126),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 (R u27 Z1539 27) 32),Z2382,Z3425⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3691,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1034,(R u100 Z1843 100),(R u50 Z2758 50)⟩,⟨⟨Z463,Z3859,Z463,Z463⟩,Z1190,(R u71 Z2002 71),Z2903⟩,⟨⟨(R u6 Z641 6),Z3958,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u61 61),Z2197,(R Z3258 u125 125)⟩,⟨⟨(R u65 Z835 65),Z4058,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R Z1583 u91 91) u96 96),Z2401,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z897 u114 114),Z4123,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u65 Z1673 65),(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3757,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1076 6),Z1886,(R u51 Z2807 51)⟩,⟨⟨(R Z524 u91 91),Z3885,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u121 Z1252 121),(R u57 Z2078 57),(R (R Z3050 u91 91) u115 115)⟩,⟨⟨(R u7 Z695 7),Z3984,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,Z2265,Z3335⟩⟩,⟨⟨⟨Z88,Z3602,Z88,Z88⟩,⟨(R (R Z975 u28 28) u52 52),(R Z4163 u126 126),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u100 Z1721 100),(R u100 Z2692 100)⟩,⟨⟨(R u65 Z399 65),Z3789,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),(R u70 Z1938 70),Z2840⟩,⟨⟨Z575,Z3917,Z575,Z575⟩,Z1309,Z2126,(R Z3100 u122 122)⟩,⟨⟨(R u71 Z732 71),(R Z4012 u126 126),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1500,Z2317,Z3385⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3644,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1001,(R u100 Z1829 100),Z2739⟩,⟨⟨Z437,Z3828,Z437,Z437⟩,(R u71 Z1153 71),(R u7 Z1973 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z612,Z3940,Z612,Z612⟩,Z1415,(R Z2168 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4037,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1544 32),(R u48 Z2386 48),Z3437⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3707,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1041,(R u100 Z1848 100),Z2762⟩,⟨⟨Z472,Z3863,Z472,Z472⟩,(R Z1210 u96 96),Z2011,Z2908⟩,⟨⟨(R Z656 u46 46),Z3962,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1454 u61 61),Z2214,(R Z3263 u125 125)⟩,⟨⟨Z847,Z4062,Z847,Z847⟩,(R u32 Z1589 32),Z2421,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3569,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z905 51),(R Z4130 u126 126),(R u51 Z905 51),(R u51 Z905 51)⟩,(R u65 Z1681 65),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58)⟩,⟨⟨Z368,Z3762,Z368,Z368⟩,(R u70 Z1089 70),Z1895,(R u51 Z2812 51)⟩,⟨⟨Z528,Z3898,Z528,Z528⟩,Z1269,Z2086,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3994,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1485 32),Z2287,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3616,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R Z4167 u126 126),Z982,Z982⟩,Z1746,Z2704⟩,⟨⟨(R u65 Z408 65),Z3803,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1124 7),(R u70 Z1946 70),(R Z2853 u115 115)⟩,⟨⟨Z579,Z3921,Z579,Z579⟩,(R Z1319 u122 122),(R (R Z2141 u44 44) u58 58),(R Z3104 u122 122)⟩,⟨⟨(R u48 Z746 48),Z4016,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1529 u96 96) u126 126),(R Z2327 u125 125),Z3401⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3663,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1013,(R u100 Z1834 100),(R Z2748 u125 125)⟩,⟨⟨Z446,Z3833,Z446,Z446⟩,Z1163,(R u7 Z1978 7),Z2890⟩,⟨⟨Z619,Z3944,Z619,Z619⟩,(R (R Z1422 u91 91) u96 96),Z2183,Z3244⟩,⟨⟨(R u1 Z809 1),Z4044,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1549,(R u48 Z2390 48),Z3445⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3713,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1051 u69 69),Z1852,Z2767⟩,⟨⟨Z481,Z3873,Z481,Z481⟩,Z1216,(R u48 Z2025 48),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z668 70),Z3972,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1459,Z2219,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨Z856,Z4085,Z856,Z856⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2427,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3575,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4137,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1687,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z377 1),Z3776,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1097 70),(R u6 Z1909 6),(R u51 Z2818 51)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3903,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),(R u121 Z2100 121),Z3085⟩,⟨⟨(R u71 Z717 71),Z3998,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1490,(R (R Z2300 u46 46) u61 61),Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3625,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z988,(R u100 Z1773 100),(R Z2724 u61 61)⟩,⟨⟨Z417,Z3817,Z417,Z417⟩,(R u7 Z1130 7),(R u70 Z1951 70),(R Z2858 u115 115)⟩,⟨⟨Z590,Z3931,Z590,Z590⟩,(R u27 Z1334 27),Z2154,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4023,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1534,(R (R Z2376 u112 112) u126 126),Z3415⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3670,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1027 u5 5),(R u100 Z1838 100),Z2753⟩,⟨⟨Z454,Z3840,Z454,Z454⟩,Z1176,(R u71 Z1994 71),Z2896⟩,⟨⟨(R Z628 u69 69),Z3948,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,(R (R Z2193 u44 44) u59 59),Z3254⟩,⟨⟨(R u65 Z828 65),Z4049,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1575,Z2395,Z3477⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3719,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1057,Z1869,Z2777⟩,⟨⟨(R u27 Z490 27),Z3877,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1226 57),(R u100 Z2049 100),(R u121 Z2938 121)⟩,⟨⟨(R u70 Z676 70),(R Z3976 u126 126),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,(R u100 Z2251 100),Z3320⟩,⟨⟨Z866,Z4089,Z866,Z866⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2432 u112 112),Z3522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464787 ok2464787)
