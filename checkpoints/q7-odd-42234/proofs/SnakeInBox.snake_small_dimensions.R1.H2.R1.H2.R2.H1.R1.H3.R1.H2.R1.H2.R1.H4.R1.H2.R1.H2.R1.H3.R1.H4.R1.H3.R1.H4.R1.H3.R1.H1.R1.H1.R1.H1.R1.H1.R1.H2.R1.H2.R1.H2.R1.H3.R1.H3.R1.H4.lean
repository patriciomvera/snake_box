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
private def s2108816 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195157) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 16644186232) (lf 15235080355) (lf 15235080355)) (lf 8523341871) (lf 8523604059)) (node (node (lf 1695919) (lf 3473723) (lf 1695919) (lf 1695919)) (lf 58827831877675) (lf 15638077637) (lf 131407546245347)) (node (node (lf 2080563219) (lf 3490145) (lf 2080563219) (lf 2080563219)) (lf 3288719401) (lf 7449862223) (lf 62129856946225)) (node (node (lf 2214830101) (lf 11275378728) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 52232641470487) (lf 15839494332))) (node (node (node (lf 73733) (lf 3244315) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 117659019165736) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969645944864) (lf 140202699612375)) (node (node (lf 1812127763) (lf 3490115) (lf 1812127763) (lf 1812127763)) (lf 837765199746654370) (lf 43435877294147) (lf 7584194667)) (node (node (lf 1261025489527685140) (lf 3391851) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 434227) (lf 7583965261) (lf 9445818464107210014928)) (node (node (lf 2214846491) (lf 16644087928) (lf 2214846491) (lf 2214846491)) (lf 11584834533905444192282) (lf 9076770979996205891734) (lf 140204310388959))) (node (node (node (lf 1630343) (lf 3408169) (lf 1630343) (lf 1630343)) (node (lf 385063) (lf 119859250413626) (lf 385063) (lf 385063)) (lf 15235342531) (lf 193520355377184)) (node (node (lf 1220629) (lf 3391821) (lf 1220629) (lf 1220629)) (lf 11611234469) (lf 129207314768067) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 3391859) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834789) (lf 102157552558725185994768402) (lf 16712130775)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 52232909840411) (lf 3227907))) (node (node (node (lf 1679493) (lf 3309873) (lf 1679493) (lf 1679493)) (node (lf 128105521160359) (lf 128657491050586) (lf 128105521160359) (lf 128105521160359)) (lf 5302181955) (lf 196819963920422)) (node (node (lf 117108525670547) (lf 3408215) (lf 117108525670547) (lf 117108525670547)) (lf 4228243499) (lf 14027432133) (lf 8523735087)) (node (node (lf 102814874558611) (lf 3359103) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 1531270608053633044) (lf 141303956185273)) (node (node (lf 88521290481808) (lf 11275477032) (lf 88521290481808) (lf 88521290481808)) (lf 851282596235411612) (lf 999920078253867210) (lf 3326217)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (lf 105015844126878) (lf 6376054815)) (node (node (lf 270353) (lf 3277117) (lf 270353) (lf 270353)) (lf 10994736874783114616866) (lf 15637979273) (lf 130307900334251)) (node (node (lf 84023517438318590189256710) (lf 3391845) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7583703085) (lf 16040730831) (lf 1657386792662171696)) (node (node (lf 10805813403) (lf 12483338298) (lf 10805813403) (lf 10805813403)) (lf 136351858458776) (lf 1540278906820018198) (lf 210015244632158))) (node (node (node (lf 1122437) (lf 3440927) (lf 1122437) (lf 1122437)) (node (lf 810740302977712260) (lf 136350717116456) (lf 810740302977712260) (lf 810740302977712260)) (lf 4765294659) (lf 140202699579599)) (node (node (lf 5570256915) (lf 3342661) (lf 5570256915) (lf 5570256915)) (lf 1053944579064422562) (lf 58829979607107) (lf 7315742765)) (node (node (lf 84122774184073) (lf 3178861) (lf 84122774184073) (lf 84122774184073)) (lf 483379) (lf 16174948557) (lf 9445818464106941382832)) (node (node (lf 2080595991) (lf 1187847) (lf 2080595991) (lf 2080595991)) (lf 103916399648939) (lf 136903762043093) (lf 1153061708849987774))) (node (node (node (lf 11342651529) (lf 3162411) (lf 11342651529) (lf 11342651529)) (node (lf 95668720124038) (lf 139650460008506) (lf 95668720124038) (lf 95668720124038)) (lf 1613893) (lf 128658095751330)) (node (node (lf 46731190509587) (lf 3260753) (lf 46731190509587) (lf 46731190509587)) (lf 12685025453) (lf 1679437) (lf 62129856929839)) (node (node (lf 32437673631771) (lf 3539315) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136125476) (lf 14295916691) (lf 3080313)) (node (node (lf 14966841503) (lf 14630838362) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 1558297154224275482) (lf 3326211))) (node (node (node (lf 918828892453732484) (lf 3473717) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222793) (lf 131957099724906) (lf 101716705222793) (lf 101716705222793)) (lf 13893165251) (lf 16175145129)) (node (node (lf 117110136316053) (lf 3539287) (lf 117110136316053) (lf 117110136316053)) (lf 7449600047) (lf 15906480325) (lf 132507192090799)) (node (node (lf 120407194820755) (lf 3473791) (lf 120407194820755) (lf 120407194820755)) (lf 846776247694688404) (lf 121510330785941) (lf 1153058410315186360)) (node (node (lf 2885984291) (lf 12483436602) (lf 2885984291) (lf 2885984291)) (lf 4228341791) (lf 999919527894007962) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 3020202019) (lf 119856968712216) (lf 3020202019) (lf 3020202019)) (lf 139650795946142) (lf 69825364451415)) (node (node (lf 1319057) (lf 3408193) (lf 1319057) (lf 1319057)) (lf 129204361732267) (lf 15638143113) (lf 131407411765419)) (node (node (lf 118208171532435) (lf 3539301) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849709) (lf 14966972615) (lf 132507192107185)) (node (node (lf 10805813397) (lf 14362386518) (lf 10805813397) (lf 10805813397)) (lf 33539064487963) (lf 135804653084887) (lf 1720444884026638398))) (node (node (node (lf 1105927) (lf 3457315) (lf 1105927) (lf 1105927)) (node (lf 2751782947) (lf 117659824472116) (lf 2751782947) (lf 2751782947)) (lf 5570617411) (lf 1144036915530088606)) (node (node (lf 12013707411) (lf 3293511) (lf 12013707411) (lf 12013707411)) (lf 3288703013) (lf 120410416455883) (lf 16175177963)) (node (node (lf 101715094446217) (lf 3285391) (lf 101715094446217) (lf 101715094446217)) (lf 3959840787) (lf 6107603027) (lf 2023651)) (node (node (lf 6375596055) (lf 10201653272) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 136903762043033) (lf 17249067249))) (node (node (node (lf 630813) (lf 3309867) (lf 630813) (lf 630813)) (node (lf 26940786663433) (lf 131955623329876) (lf 26940786663433) (lf 26940786663433)) (lf 5704884293) (lf 23891312676)) (node (node (lf 46732801155093) (lf 3342675) (lf 46732801155093) (lf 46732801155093)) (lf 15906349229) (lf 5436448837) (lf 69826572574799)) (node (node (lf 50029859659795) (lf 3424633) (lf 50029859659795) (lf 50029859659795)) (lf 1387141674136010772) (lf 14698569923) (lf 3080313)) (node (node (lf 2214846489) (lf 16107233392) (lf 2214846489) (lf 2214846489)) (lf 11658617006051033448476) (lf 122610379350227) (lf 3482023))) (node (node (node (lf 1302673) (lf 3408183) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 139654083887216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 963883583311200390) (lf 61030211084363)) (node (node (lf 7822230220957683957892) (lf 3490139) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040468655) (lf 5436465227) (lf 140203773485231)) (node (node (lf 981871590655615122) (lf 1089543) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228177943) (lf 121510330671253) (lf 1153058409375531192)) (node (node (lf 3422904355) (lf 14362484822) (lf 3422904355) (lf 3422904355)) (lf 1040447) (lf 14832853197) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3490073) (lf 1597587) (lf 1597587)) (node (lf 3557105701) (lf 139648178307096) (lf 3557105701) (lf 3557105701)) (lf 4094042145) (lf 69825364418639)) (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (lf 102816082649251) (lf 1044953874094915720) (lf 1071986469458493610)) (node (node (lf 963857191810515078) (lf 3457383) (lf 963857191810515078) (lf 963857191810515078)) (lf 1080961229026328720) (lf 1712209) (lf 132507057660081)) (node (node (lf 14832345237) (lf 15704563818) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051498) (lf 122609976533143) (lf 141304358953151))) (node (node (node (lf 581639) (lf 3227941) (lf 581639) (lf 581639)) (node (lf 335911) (lf 136351522422836) (lf 335911) (lf 335911)) (lf 14161584323) (lf 23623090256)) (node (node (lf 14161207443) (lf 3244363) (lf 14161207443) (lf 14161207443)) (lf 7315234853) (lf 129207314784459) (lf 15906726061)) (node (node (lf 6789122479188201341064) (lf 3441009) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 5839151171) (lf 1859763)) (node (node (lf 10805829783) (lf 12080701492) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 16711884953) (lf 3162371))) (node (node (node (lf 1417361) (lf 3178801) (lf 1417361) (lf 1417361)) (node (lf 1333091880732508168) (lf 128657222615126) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 117111747289283) (lf 24025874502)) (node (node (lf 83418980840616371454885892) (lf 3473749) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288719399) (lf 14027432139) (lf 7449960495)) (node (node (lf 10404368998033204142098) (lf 3539321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996995733) (lf 46734814781461) (lf 136905775456473)) (node (node (lf 2214830105) (lf 17046757502) (lf 2214830105) (lf 2214830105)) (lf 12685107373) (lf 121510733439131) (lf 3178761))) (node (node (node (lf 1433735) (lf 3522871) (lf 1433735) (lf 1433735)) (lf 8560118009301034107016) (lf 15638143175) (lf 13355938164705535279146)) (node (node (lf 47830433718291) (lf 3375457) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 5302214727) (lf 1144046262788145326)) (node (node (lf 1286173) (lf 1187973) (lf 1286173) (lf 1286173)) (lf 170428463366166) (lf 990909030104334484) (lf 15906611389)) (node (node (lf 12013838499) (lf 15704662122) (lf 12013838499) (lf 12013838499)) (lf 4228341791) (lf 995415378645057692) (lf 3326223))))) (node (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 17046683665) (lf 12013887651) (lf 12013887651)) (lf 8523341855) (lf 6376087583)) (node (node (lf 927837191354318982) (lf 3522875) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831894059) (lf 14027366537) (lf 131407546245323)) (node (node (lf 47830836371475) (lf 3514795) (lf 47830836371475) (lf 47830836371475)) (lf 7583703087) (lf 14027448523) (lf 62129856716849)) (node (node (lf 4093911069) (lf 12080021509) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 52232641372183) (lf 140753327849660))) (node (node (node (lf 172037) (lf 3277083) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 119858042454056) (lf 99517413499043) (lf 99517413499043)) (lf 175926021586976) (lf 122610245099679)) (node (node (lf 3422740499) (lf 3178821) (lf 3422740499) (lf 3422740499)) (lf 1053937981860438178) (lf 58829979623499) (lf 62129722712141)) (node (node (lf 1261021641035644936) (lf 3441003) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3959857203) (lf 12396716465226540220432) (lf 9445818464107210014896)) (node (node (lf 2214846487) (lf 17046683653) (lf 2214846487) (lf 2214846487)) (lf 105016045559987) (lf 9076798002144061472918) (lf 140204310257855))) (node (node (node (lf 1122313) (lf 3424553) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 128655343566906) (lf 96218610196643) (lf 96218610196643)) (lf 14161633475) (lf 23622975520)) (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (lf 12684992683) (lf 981897982156300482) (lf 7584211051)) (node (node (lf 7969822190145161560200) (lf 3424627) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834773) (lf 14430150867) (lf 17114783959)) (node (node (lf 14966579355) (lf 14362001415) (lf 14966579355) (lf 14966579355)) (lf 4094124085) (lf 50033349713947) (lf 3260675))) (node (node (node (lf 1417373) (lf 3375413) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 131956025983066) (lf 97318121808009) (lf 97318121808009)) (lf 5839052867) (lf 196819963920422)) (node (node (lf 117110136283283) (lf 3424599) (lf 117110136283283) (lf 117110136283283)) (lf 7449468971) (lf 14832771277) (lf 110621361578709332567638062)) (node (node (lf 120407060603027) (lf 3383707) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571364) (lf 186922681532436) (lf 141303956054201)) (node (node (lf 88521156264080) (lf 12080021521) (lf 88521156264080) (lf 88521156264080)) (lf 1564735) (lf 999920078253867162) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 102264782405656) (lf 29139809902627) (lf 29139809902627)) (lf 139650796044462) (lf 8523604047)) (node (node (lf 401425) (lf 3309885) (lf 401425) (lf 401425)) (lf 10994736881380318609451) (lf 15638143185) (lf 130307900137643)) (node (node (lf 87421443301523) (lf 3424613) (lf 87421443301523) (lf 87421443301523)) (lf 7583703081) (lf 13893198023) (lf 1657386792661942320)) (node (node (lf 10537361557) (lf 14227767301) (lf 10537361557) (lf 10537361557)) (lf 136351858360472) (lf 1540282755446259734) (lf 210015244632126))) (node (node (node (lf 1220741) (lf 3490079) (lf 1220741) (lf 1220741)) (node (lf 810742502000967812) (lf 139649252048936) (lf 810742502000967812) (lf 810742502000967812)) (lf 5033730115) (lf 140202699579551)) (node (node (lf 82814444134824463330082835) (lf 3162439) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1417261) (lf 12175256455500821782594) (lf 7584194637)) (node (node (lf 101715094462613) (lf 3195245) (lf 101715094462613) (lf 101715094462613)) (lf 417827) (lf 1080978823360118928) (lf 9445818463007429755056)) (node (node (lf 4228112411) (lf 1105937) (lf 4228112411) (lf 4228112411)) (lf 103916399648923) (lf 119311441764505) (lf 1153061708313116862))) (node (node (node (lf 6198790635083801870468) (lf 3195179) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 117661971955796) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 7315431461)) (node (node (lf 46732801122323) (lf 3342673) (lf 46732801122323) (lf 46732801122323)) (lf 15906250925) (lf 5436448843) (lf 8523751535)) (node (node (lf 32437539397651) (lf 3252619) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136125460) (lf 14698602707) (lf 3080313)) (node (node (lf 8191210140627843104918) (lf 15704342535) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 1558297154224209946) (lf 3350935))) (node (node (node (lf 385055) (lf 3506485) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 136355146301546) (lf 128105521225897) (lf 128105521225897)) (lf 14430036163) (lf 16712016041)) (node (node (lf 117110136348821) (lf 3359067) (lf 117110136348821) (lf 117110136348821)) (lf 11879702699) (lf 15906611405) (lf 140203907735759)) (node (node (lf 120409073901723) (lf 3506559) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 117112149942421) (lf 1153058410315055288)) (node (node (lf 3422855203) (lf 14227767313) (lf 3422855203) (lf 3422855203)) (lf 8523341883) (lf 121510733455565) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1335431) (lf 1335431)) (node (lf 3557072931) (lf 128653061865496) (lf 3557072931) (lf 3557072931)) (lf 4228358193) (lf 52232909938719)) (node (node (lf 1450129) (lf 3440961) (lf 1450129) (lf 1450129)) (lf 102815948431523) (lf 1044953874766020804) (lf 129207851638955)) (node (node (lf 711652314142883974) (lf 3359079) (lf 711652314142883974) (lf 711652314142883974)) (lf 132503030849705) (lf 16040714439) (lf 141303419363561)) (node (node (lf 12684894365) (lf 14630469637) (lf 12684894365) (lf 12684894365)) (lf 34638576050203) (lf 122610110881943) (lf 1720444884026638398))) (node (node (node (lf 73735) (lf 3522851) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 119858847760436) (lf 2751782947) (lf 2751782947)) (lf 11880072519325024026691) (lf 1144036915530023070)) (node (node (lf 14161191059) (lf 3342663) (lf 14161191059) (lf 14161191059)) (lf 4094042157) (lf 129206509478091) (lf 132507057873101)) (node (node (lf 119307280490633) (lf 3342703) (lf 119307280490633) (lf 119307280490633)) (lf 12550840499) (lf 5704933443) (lf 2023635)) (node (node (lf 6375858207) (lf 11274616839) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 16711885013) (lf 141304358969585))) (node (node (node (lf 630829) (lf 3326251) (lf 630829) (lf 630829)) (node (lf 26940786647049) (lf 136353669906516) (lf 26940786647049) (lf 26940786647049)) (lf 11953868503918561476612) (lf 195720318058532)) (node (node (lf 46732801187861) (lf 3375445) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488486564) (lf 7315529805) (lf 69826572574767)) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447603) (lf 14698569875) (lf 141303956300009)) (node (node (lf 2214846489) (lf 16643981319) (lf 2214846489) (lf 2214846489)) (lf 103916399665325) (lf 122610379350219) (lf 3514795))) (node (node (node (lf 1433745) (lf 3424567) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 139654620758136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15637995717) (lf 59930564976683)) (node (node (lf 7822230220957885309060) (lf 3277151) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226795) (lf 5436465223) (lf 1144046262788374734)) (node (node (lf 981886983952629915) (lf 1106053) (lf 981886983952629915) (lf 981886983952629915)) (lf 170428463464486) (lf 990910679573217476) (lf 17248919773)) (node (node (lf 10699336765825203077155) (lf 14630469649) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 8523341871) (lf 14832853149) (lf 3244303)))) (node (node (node (node (lf 1597603) (lf 3522841) (lf 1597603) (lf 1597603)) (node (lf 3557138469) (lf 98967321215016) (lf 3557138469) (lf 3557138469)) (lf 1441185969645944864) (lf 69825364418591)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (lf 129204361715875) (lf 1044953874766020744) (lf 1062978719843958954)) (node (node (lf 1253401) (lf 3506535) (lf 1253401) (lf 1253401)) (lf 1080961229026295952) (lf 5436465229) (lf 141303419314385)) (node (node (lf 14832607389) (lf 16107044869) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051482) (lf 9076798002144061571270) (lf 141304358887647))) (node (node (node (lf 1122439) (lf 3309861) (lf 1122439) (lf 1122439)) (node (lf 3154436131) (lf 139650057355316) (lf 3154436131) (lf 3154436131)) (lf 15235326147) (lf 193520355377184)) (node (node (lf 12013756563) (lf 3260747) (lf 12013756563) (lf 12013756563)) (lf 7315365933) (lf 120410416439491) (lf 16175177933)) (node (node (lf 7969714099905612644488) (lf 3457393) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824083) (lf 5839151123) (lf 1728691)) (node (node (lf 12819112095) (lf 12482723847) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 1117012018962530456) (lf 3187075))) (node (node (node (lf 1679505) (lf 3211569) (lf 1679505) (lf 1679505)) (node (lf 1333091880732491784) (lf 131955757547606) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14295867589) (lf 24025874470)) (node (node (lf 99516071190675) (lf 3490133) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 13758980293) (lf 69826438324303)) (node (node (lf 10404369013426501156891) (lf 3187075) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 99517816152213) (lf 186922681647172) (lf 136905775456441)) (node (node (lf 270365) (lf 10200743953) (lf 270365) (lf 270365)) (lf 12685107357) (lf 121510733373595) (lf 3211529))) (node (node (node (lf 1695879) (lf 3359035) (lf 1695879) (lf 1695879)) (lf 1400875) (lf 14564253833) (lf 13355938164705535279146)) (node (node (lf 2080579607) (lf 3408225) (lf 2080579607) (lf 2080579607)) (lf 16040583343) (lf 6375989323) (lf 1144045712696787118)) (node (node (lf 2214830107) (lf 10200743941) (lf 2214830107) (lf 2214830107)) (lf 1396149972701069334) (lf 990910679573102740) (lf 17181802716)) (node (node (lf 15235063971) (lf 16107044881) (lf 15235063971) (lf 15235063971)) (lf 8523341883) (lf 1826911) (lf 3391763))))) (node (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 17046839422) (lf 15235113123) (lf 15235113123)) (lf 140200551866543) (lf 6376054863)) (node (node (lf 1187857) (lf 3178813) (lf 1187857) (lf 1187857)) (lf 58827831861283) (lf 15638143173) (lf 131407546245291)) (node (node (lf 5838659603) (lf 3539297) (lf 5838659603) (lf 5838659603)) (lf 3288703017) (lf 14027448519) (lf 62129722499121)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 101716906541208) (lf 1540282755446358086) (lf 2089087))) (node (node (node (lf 303109) (lf 3440925) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 128654135607336) (lf 99517413531813) (lf 99517413531813)) (lf 175925887369248) (lf 140202699612367)) (node (node (lf 5570224147) (lf 3195205) (lf 5570224147) (lf 5570224147)) (lf 1053944579064430763) (lf 58829174300739) (lf 62129722712109)) (node (node (lf 1261025489527685128) (lf 3457387) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3557187619) (lf 14027448525) (lf 8892402629997261095088)) (node (node (lf 4228128799) (lf 17046741118) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 9076798001593970114710) (lf 1153061708850118878))) (node (node (node (lf 9739988966106397196292) (lf 3457321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92370185240710) (lf 131953878499386) (lf 92370185240710) (lf 92370185240710)) (lf 15235375299) (lf 15772442819)) (node (node (lf 46730922074131) (lf 3211601) (lf 46730922074131) (lf 46730922074131)) (lf 15906218155) (lf 1053955576194228418) (lf 69826572574827)) (node (node (lf 1269787) (lf 3473779) (lf 1269787) (lf 1269787)) (lf 29140480991253) (lf 14698586323) (lf 139654621749462)) (node (node (lf 12819095703) (lf 14362402902) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 1558297154224275530) (lf 3293443))) (node (node (node (lf 1679517) (lf 3391797) (lf 1679517) (lf 1679517)) (node (lf 101716168319113) (lf 136354072559706) (lf 101716168319113) (lf 101716168319113)) (lf 5839118407) (lf 16712081641)) (node (node (lf 99516339658901) (lf 3473751) (lf 99516339658901) (lf 99516339658901)) (lf 4228243495) (lf 15906513101) (lf 140203907735787)) (node (node (lf 120409073885339) (lf 3408255) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571348) (lf 119311307530389) (lf 136904835801273)) (node (node (lf 1335331) (lf 12080783412) (lf 1335331) (lf 1335331)) (lf 516155) (lf 999920078253801626) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 1335429) (lf 1335429)) (node (lf 2751766563) (lf 116558433779736) (lf 2751766563) (lf 2751766563)) (lf 139650796044446) (lf 8523603999)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (lf 96218878664867) (lf 14564335753) (lf 131407411962059)) (node (node (lf 118207768879251) (lf 3457381) (lf 118207768879251) (lf 118207768879251)) (lf 91882494582086001678942224) (lf 14966972619) (lf 1657386792527724592)) (node (node (lf 12684861595) (lf 14228168788) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 12617996332616565440534) (lf 210015244501054))) (node (node (node (lf 1351813) (lf 3522847) (lf 1351813) (lf 1351813)) (node (lf 810742502202318980) (lf 102266661453876) (lf 810742502202318980) (lf 810742502202318980)) (lf 5570601027) (lf 1144036915530088654)) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (lf 3288703019) (lf 12175328513094859710530) (lf 7584194605)) (node (node (lf 101715094462601) (lf 3309933) (lf 101715094462601) (lf 101715094462601)) (lf 417811) (lf 1728595) (lf 679987)) (node (node (lf 6375596059) (lf 1187975) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 16711885015) (lf 1148553160883421374))) (node (node (node (lf 368645) (lf 3244331) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 119860995244116) (lf 26940786663461) (lf 26940786663461)) (lf 5167947843) (lf 23891640388)) (node (node (lf 29139004497941) (lf 3162451) (lf 29139004497941) (lf 29139004497941)) (lf 12684992677) (lf 5167996997) (lf 7584211023)) (node (node (lf 50029725442067) (lf 3375481) (lf 50029725442067) (lf 50029725442067)) (lf 1387137825643986964) (lf 14430134467) (lf 3080313)) (node (node (lf 1318945) (lf 15704580202) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 1558295504352788506) (lf 3416479))) (node (node (node (lf 647215) (lf 3522869) (lf 647215) (lf 647215)) (node (lf 128105521160329) (lf 139653681234026) (lf 128105521160329) (lf 128105521160329)) (lf 14430101703) (lf 136355549880488)) (node (node (lf 6641530511650192507012) (lf 3391835) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702695) (lf 8707854109071898132676) (lf 140203907735727)) (node (node (lf 120409073868947) (lf 3539327) (lf 120409073868947) (lf 120409073868947)) (lf 4228276247) (lf 121510599237829) (lf 1121531562716496056)) (node (node (lf 2886000675) (lf 14228267092) (lf 2886000675) (lf 2886000675)) (lf 516143) (lf 14832853205) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 131951596797976) (lf 29140078370853) (lf 29140078370853)) (lf 4228358177) (lf 69825364451407)) (node (node (lf 1712273) (lf 3473729) (lf 1712273) (lf 1712273)) (lf 129204227498147) (lf 972891882010476680) (lf 1071986469458690250)) (node (node (lf 963853893275631750) (lf 3408231) (lf 963853893275631750) (lf 963853893275631750)) (lf 132503030833321) (lf 16040845519) (lf 141303419347177)) (node (node (lf 14832378013) (lf 14630821978) (lf 14832378013) (lf 14832378013)) (lf 32439015923739) (lf 122609976631495) (lf 141304358953199))) (node (node (node (lf 188423) (lf 3178789) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 128654940913716) (lf 3154452519) (lf 3154452519)) (lf 13356277955) (lf 1144036915261587614)) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (lf 7315267629) (lf 120410282221763) (lf 132507057873069)) (node (node (lf 119309428007061) (lf 3375473) (lf 119309428007061) (lf 119309428007061)) (lf 12148170915) (lf 5704933395) (lf 2023603)) (node (node (lf 86441664369572614550798358) (lf 11275395112) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 102816351084699) (lf 14564368537) (lf 17249018097))) (node (node (node (lf 9887797121271134814212) (lf 3391789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1333091880732508196) (lf 139652204838996) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 13758931139) (lf 195720318058532)) (node (node (lf 83417800140907063963435012) (lf 3391829) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1433647) (lf 7315497029) (lf 8523735147)) (node (node (lf 50031738707987) (lf 3473785) (lf 50031738707987) (lf 50031738707987)) (lf 101716973740197) (lf 8043744303020015894674) (lf 141303956299993)) (node (node (lf 270367) (lf 16644104312) (lf 270367) (lf 270367)) (lf 103916399665309) (lf 122610379350171) (lf 3547567))) (node (node (node (lf 1695889) (lf 3473719) (lf 1695889) (lf 1695889)) (lf 8560118005452542083208) (lf 13356277897) (lf 1630363545496281162)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 6376005711) (lf 1144046262788374702)) (node (node (lf 981886983818403986) (lf 1187845) (lf 981886983818403986) (lf 981886983818403986)) (lf 170428463464470) (lf 990910679573217428) (lf 17248919741)) (node (node (lf 11208532131) (lf 14630920282) (lf 11208532131) (lf 11208532131)) (lf 8523341855) (lf 14832804045) (lf 3260687)))) (node (node (node (node (lf 873787397950718084) (lf 3162395) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 102265856147496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 175926021685296) (lf 105785658223678075989245982)) (node (node (lf 3422724115) (lf 3424579) (lf 3422724115) (lf 3422724115)) (lf 129205167055019) (lf 1044953874766004360) (lf 1071985919098699946)) (node (node (lf 18143619768341) (lf 3539303) (lf 18143619768341) (lf 18143619768341)) (lf 1080961228892078224) (lf 62127843434573) (lf 141303419314353)) (node (node (lf 8117414157133615939732) (lf 16107217008) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455803985946) (lf 8191327264458147414166) (lf 141304358887615))) (node (node (node (lf 1237127) (lf 3326245) (lf 1237127) (lf 1237127)) (node (lf 3154436131) (lf 116560715481146) (lf 3154436131) (lf 3154436131)) (lf 13624729795) (lf 23623090208)) (node (node (lf 14161240211) (lf 3293515) (lf 14161240211) (lf 14161240211)) (lf 90673421238059478307651620) (lf 129206509461699) (lf 16175177901)) (node (node (lf 7969822190145161576596) (lf 3482023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 837768498751226002) (lf 6107586627) (lf 135255098540210)) (node (node (lf 14966595743) (lf 12483354682) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 1794139) (lf 3195139))) (node (node (node (lf 1286277) (lf 3244337) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 136353804124246) (lf 128104447402149) (lf 128104447402149)) (lf 954875284410613892) (lf 196819963920422)) (node (node (lf 117108257235091) (lf 3539285) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 14832738507) (lf 69826438324271)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 186922681647124) (lf 136905775325369)) (node (node (lf 270361) (lf 10201735192) (lf 270361) (lf 270361)) (lf 12685058221) (lf 122610245066907) (lf 3227913))) (node (node (node (lf 1433759) (lf 3391803) (lf 1433759) (lf 1433759)) (lf 25841543503907) (lf 15637995657) (lf 1630362445917274154)) (node (node (lf 47830836387863) (lf 3440993) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651750) (lf 6375989319) (lf 1974385)) (node (node (lf 1946378261) (lf 10201636888) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 1761367) (lf 17181802684)) (node (node (lf 11476983971) (lf 16107315312) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 6376087639) (lf 3522835))))) (node (node (node (node (node (lf 548899) (lf 3326229) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 92369177608216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866527) (lf 8523604055)) (node (node (lf 139273) (lf 3244349) (lf 139273) (lf 139273)) (lf 10994520702001000833058) (lf 14564237449) (lf 130307900334283)) (node (node (lf 5838725143) (lf 3375461) (lf 5838725143) (lf 5838725143)) (lf 62125695672361) (lf 14966989007) (lf 1657386792662171728)) (node (node (lf 10478020867438799962132) (lf 12482723845) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136351858458792) (lf 1540282755446358038) (lf 69826438225983))) (node (node (node (lf 565253) (lf 3490077) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 131952670539816) (lf 774711505958748292) (lf 774711505958748292)) (lf 1597507) (lf 140202699612319)) (node (node (lf 3422773267) (lf 3293509) (lf 3422773267) (lf 3422773267)) (lf 1053944578930204834) (lf 58829979639883) (lf 7315742797)) (node (node (lf 1261025489527668744) (lf 3506539) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3557187603) (lf 16174948559) (lf 9445818464107209818288)) (node (node (lf 6375612447) (lf 139271) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 14564384981) (lf 1153061708850118846))) (node (node (node (lf 9740061023700435124228) (lf 3522857) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95668787273862) (lf 136351925076026) (lf 95668787273862) (lf 95668787273862)) (lf 8338874188302428700867) (lf 15772442787)) (node (node (lf 29139004465171) (lf 3244369) (lf 29139004465171) (lf 29139004465171)) (lf 11879686309) (lf 1053962173398221003) (lf 62129856929871)) (node (node (lf 17044376608787) (lf 3506547) (lf 17044376608787) (lf 17044376608787)) (lf 33538661720085) (lf 14295916739) (lf 2039929)) (node (node (lf 14966579351) (lf 14630469639) (lf 14966579351) (lf 14966579351)) (lf 4094124061) (lf 12765570287405265141786) (lf 3318163))) (node (node (node (lf 1679533) (lf 3424565) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 139652607492186) (lf 128105521160357) (lf 128105521160357)) (lf 12027664488512300269574) (lf 136905372803241)) (node (node (lf 117108525703317) (lf 3490135) (lf 117108525703317) (lf 117108525703317)) (lf 7449468967) (lf 14832738501) (lf 132507192090831)) (node (node (lf 102815008776339) (lf 3441023) (lf 102815008776339) (lf 102815008776339)) (lf 828761849185206420) (lf 121510330785989) (lf 1153058410315186392)) (node (node (lf 2617548835) (lf 12482723857) (lf 2617548835) (lf 2617548835)) (lf 4228341807) (lf 990912328639266970) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 117657945423896) (lf 29140078338083) (lf 29140078338083)) (lf 1144019321196232862) (lf 52232909938767)) (node (node (lf 1187977) (lf 3375425) (lf 1187977) (lf 1187977)) (lf 102816082665643) (lf 15638077577) (lf 131407411962027)) (node (node (lf 118208171548823) (lf 3506533) (lf 118208171548823) (lf 118208171548823)) (lf 97318524526761) (lf 16040714443) (lf 132507192107241)) (node (node (lf 14832345243) (lf 14362001413) (lf 14832345243) (lf 14832345243)) (lf 34638710399027) (lf 122610110882003) (lf 1720444884026638398))) (node (node (node (lf 1613957) (lf 3391779) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 1004422578034032798)) (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (lf 3020251173) (lf 12175328519692063703115) (lf 13429734148749316948012)) (node (node (lf 119307817394325) (lf 3342701) (lf 119307817394325) (lf 119307817394325)) (lf 3959840803) (lf 5839167571) (lf 24830951474)) (node (node (lf 4228112407) (lf 10200743943) (lf 4228112407) (lf 4228112407)) (lf 105015911276715) (lf 14564384921) (lf 17249067257))) (node (node (node (lf 368669) (lf 3260715) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 128657088397396) (lf 22542605918217) (lf 22542605918217)) (lf 5704818755) (lf 23891640356)) (node (node (lf 46731190542357) (lf 3195219) (lf 46731190542357) (lf 46731190542357)) (lf 15906218149) (lf 7315497035) (lf 7584210991)) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (lf 11363464594523139899412) (lf 14430134419) (lf 3080313)) (node (node (lf 2214846493) (lf 16107044871) (lf 2214846493) (lf 2214846493)) (lf 4094074909) (lf 12765570287405265141786) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 3359031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 136355548954736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393151171) (lf 1925227)) (node (node (lf 7822122132367603810436) (lf 3440987) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819243183) (lf 1695823) (lf 140203773485263)) (node (node (lf 837756402579759250) (lf 1105925) (lf 837756402579759250) (lf 837756402579759250)) (lf 3422871575) (lf 121510599237781) (lf 9445854497302006923448)) (node (node (lf 3422871587) (lf 14362001425) (lf 3422871587) (lf 3422871587)) (lf 516127) (lf 121510733455517) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3473689) (lf 1335443) (lf 1335443)) (node (lf 3020234789) (lf 136349643374616) (lf 3020234789) (lf 3020234789)) (lf 4228259873) (lf 69825364451359)) (node (node (lf 1204243) (lf 3506497) (lf 1204243) (lf 1204243)) (lf 129205167038635) (lf 1044949476048404616) (lf 1071986469458690218)) (node (node (lf 963857191877664902) (lf 3424615) (lf 963857191877664902) (lf 963857191877664902)) (lf 797232803100295312) (lf 8781650092566125297862) (lf 141303419347153)) (node (node (lf 12684861589) (lf 15704342533) (lf 12684861589) (lf 12684861589)) (lf 94902964506261946789871642) (lf 122609976631447) (lf 141304358953183))) (node (node (node (lf 319495) (lf 3195173) (lf 319495) (lf 319495)) (node (lf 3154452519) (lf 131953475846196) (lf 3154452519) (lf 3154452519)) (lf 13624713411) (lf 6376005665)) (node (node (lf 12013723795) (lf 3195211) (lf 12013723795) (lf 12013723795)) (lf 4094009381) (lf 129206375243971) (lf 15906726093)) (node (node (lf 119309428007049) (lf 3408241) (lf 119309428007049) (lf 119309428007049)) (lf 12148170899) (lf 6107619411) (lf 1859795)) (node (node (lf 10805829787) (lf 12080021511) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 136903762026649) (lf 141304291852528))) (node (node (node (lf 1286289) (lf 3457325) (lf 1286289) (lf 1286289)) (node (lf 1333088032240467976) (lf 119861129461846) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 14295802051) (lf 7449665575)) (node (node (lf 83418980732527781374738436) (lf 3424597) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719403) (lf 12249124497688531386436) (lf 7449960527)) (node (node (lf 10404224882845128286226) (lf 3506553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973740181) (lf 1744981) (lf 141303956299961)) (node (node (lf 2214830105) (lf 17046683655) (lf 2214830105) (lf 2214830105)) (lf 12685107381) (lf 121510733439179) (lf 3383707))) (node (node (node (lf 1302663) (lf 3506487) (lf 1302663) (lf 1302663)) (lf 8560118009301034123400) (lf 14564335815) (lf 1630363545496281130)) (node (node (lf 1677910035) (lf 3342687) (lf 1677910035) (lf 1677910035)) (lf 12819226791) (lf 7449747535) (lf 1080995317913600174)) (node (node (lf 981886983952621714) (lf 1089553) (lf 981886983952621714) (lf 981886983952621714)) (lf 170427658059798) (lf 972894631594852500) (lf 17248788669)) (node (node (lf 11476967587) (lf 15704342545) (lf 11476967587) (lf 11476967587)) (lf 4228341807) (lf 14832803997) (lf 3293455)))) (node (node (node (node (lf 1089541) (lf 3195163) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 116559507521576) (lf 95119098552483) (lf 95119098552483)) (lf 175926021685280) (lf 122610245099727)) (node (node (lf 5570207763) (lf 3457347) (lf 5570207763) (lf 5570207763)) (lf 129205167022243) (lf 1663051) (lf 1941613)) (node (node (lf 13745439023113) (lf 3359083) (lf 13745439023113) (lf 13745439023113)) (lf 1466419) (lf 7583965263) (lf 141303419117745)) (node (node (lf 1302559) (lf 16643981317) (lf 1302559) (lf 1302559)) (lf 11584825526706189451290) (lf 9076798002144061571222) (lf 141304358756543))) (node (node (node (lf 1368199) (lf 3375401) (lf 1368199) (lf 1368199)) (node (lf 319523) (lf 117660227125306) (lf 319523) (lf 319523)) (lf 14161600707) (lf 193520355377184)) (node (node (lf 7748434236364146507923) (lf 3342667) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686315) (lf 129207314800843) (lf 1080994218401956012)) (node (node (lf 7969822186296669536392) (lf 3359091) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 6107586579) (lf 17114800375)) (node (node (lf 10671579287) (lf 14227767303) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 52232909905947) (lf 3219847))) (node (node (node (lf 1417349) (lf 3260721) (lf 1417349) (lf 1417349)) (node (lf 101716168335497) (lf 139652339056726) (lf 101716168335497) (lf 101716168335497)) (lf 1630279) (lf 24025546790)) (node (node (lf 99516339626131) (lf 3359063) (lf 99516339626131) (lf 99516339626131)) (lf 3154468903) (lf 15906480331) (lf 8523735119)) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (lf 101716973625493) (lf 1531270608053633044) (lf 141303956185305)) (node (node (lf 88521290514576) (lf 11274616849) (lf 88521290514576) (lf 88521290514576)) (lf 12685058205) (lf 122610245001371) (lf 3293449))) (node (node (node (lf 1695903) (lf 3440955) (lf 1695903) (lf 1695903)) (lf 58827026571307) (lf 14564335813) (lf 1630363545428901930)) (node (node (lf 5838675991) (lf 3473761) (lf 5838675991) (lf 5838675991)) (lf 1450033) (lf 7449731143) (lf 62129856946257)) (node (node (lf 4093878299) (lf 11274616837) (lf 4093878299) (lf 4093878299)) (lf 136901614280873) (lf 52232641470535) (lf 17181671612)) (node (node (lf 12013854883) (lf 16643981329) (lf 12013854883) (lf 12013854883)) (lf 69823216705567) (lf 6376087631) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p2108816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f455987f912f62fbc3a6894f0f9a23545c385b5131530961fd8bd497df1fe44bd898f0b56262c559802700462fb63a68bed129d2dbe5a5894e827b30943fc897b01ea2acc3a6894f0f9a23544a687d712c225443e788fd027a2e1c4c580e9027e01245b7413d81ea009c011898f027a262c2af8b170a5a264c2cf86210bf6302c4d1413d8ff225ec07a80e90a8604f42cf81cd17dd309e1f8878a984b2acc3fc897b06fa2dba611c7d3121d30861c0876a983f0e043b44c1d8fae237c2c24ab3933e2acc60dc983183300940118321069a21a43e8890d17b9305e3728af6982b257c4204c138c0e302a608c963120d302e1f8878c980b2c842c24bd992a6238a55fcabf0b092c264b188de956730143fc897b07022acc58489a30e7e2e2e2dc876a96131fe44bd83f107022f5460589610ed61f5c5848bd89567301455987530ebe2e944bf823917152ace3fc897b07022acc4d1873f181f16e43b64ab38ff225ec1c083f118161db45848ab2981b1f5c4b08bd4981716dc559c98b170e2acc5ea4c098472095a584c73512ea007c0748b0906ca301e1668366980b263c3a087f912f60e042d8876b180a1ebc4d14c05931e1d043fc897b070216c43b587b5133630141b886cb16ee2f725f3cb0b120d2e2e5f38b8a980b2f74365890d0f161f444b44c0382da02fa600c02500460c845ad4bc389ea2f0a5b7c97f04722dba5f8c5a70b3d1fe65f887f897ff0fc45d447f9933e008c010874d12ae1f4c40c8be88f9701bc3e587f897fb108c381864097e303fc5f84bd991a62f625fdc53717f317f42e44bf78e721a5a5fac8d512be23ea5f9c72d0abd2fc64c7874101ea009c011802103ba049c40988150f9a1f3c46a88fd17de2c142b1898a97df17ec31e4bed8f9a23542b14beb8bf61e325f4c1dd024d2f9e5e98bdc97cb05b41df48478faa211a421c95310852f8e59e890697c31b7c3c44bdf8c161e425eec027004a19425ddc6bb17752f6e365865897b32e1c4c54bd78d96196a5eac6070f192f4e5de884097a31e245e7cb3d11f12f365e0881297970bdc0414bc98f9e23f2559cab312c12f1e5e08890978b20643e989570e992f0e27b878897170094010866b17152f064af8864977f2d743c44bbd92be24225ddc6bd00d12ee64818818976f1d045824bb58cca1d9a331c6d50cc52ece22d8572976321bc5d7c963111d2eb63e78950903b256c40e4bab8782107a5d4c6cb0f152e9e44987cf12a21d2a5d2c66b16912e8e0e4841097430f043bf4b9f86660ee25cec06f02b21fc440fc95d103d2e6e5c8886297331f5c4b08b978d961e225cac74d167e1e325c9c58509fe1e225c8c7d7171f25843c64b8d87ae0ee25c5c25712fd2e264b087d7126a1c225c3c02700462e16297855e908b1f444224b838c3e12fc2f44b818fae25843c44b7f8b521daa58bc02700462c5a5bec5430b412dee2d6876696f32a444314b779212196c5bac7cd12292dce300878c96e317ec2cf4b6f804a0084592825696db188c2d24b6b951a21ba5b4cb1306912d9e3eb8b6592c21e2a436c7d510d92d8e46a8b618f9a2d7e4a7874c96bb2cfc3a64b5b8e9e253c5acc95f10ca0d325abc7d311b52d562af8b53921a24f446c4b51869a2d3e46d8b4d920621aa5a5c95f11a92d261bf876c968f19445a2cac910d12d0e36f878a96831d443c58b3f929a2cf64b1896096771d4459cc659166f2c2c4a64b358ca22cce570874e966325444a98938965f18842d2487b8fae21ea596c31f0e5d2cae1918b29804a008c1a64b25908a1f445924b2788be2c52592c9550e9d2c8e23285850a021962590c8e3163f254c4b348af929622ba58ec5370c1e2c6e23285849633117c32c4b178a62157a58ac5430b4e1682589c74f15bf2b7c4324b119046213e498884e961f0c8411c834d0cbe2c364318b0b92c6244a584c7350e6615d42bb836503362c1e273806895d713745754b058a8616a42cf4b03864225844b387d70f9e218c44788730696107c08e837496030b5c1434aff916a256c4514af98a262be257ec29f0d392bee3508676923f258c48f4af985f6020a57bc73f0f661e9257ac4df058a01a2579c22f040d2bc614c83be95df09544898aed92c620fa575c4df0ef52ba639d83ab0bc52b9e14783ba95cb156c22f8449088d2b8e37587b10f492b864848adf92be253a56ec107020a2a0256dc3730cb62b6643a8ad7927a246256ac0c10ab92b4e3a184070c561eb2568c3ed00dd2b3e060834c959b0ee40e485e2959705b42f14ac98fa22432563c0ff06e92b1611c837295870344560c5870aba2afe55988de957b1df43ca873c95770ee439a87a695731f34432834a956f1cc434a4ab58f7a0022559c7d711a52a5e004821b152d2ac62f88068955f0f6c5434aad86720cec00e4aab8d2e1a7416884df00d12aa639f8aa78f5e1ea2552c7f1154701543df87e495431b0c32d4a9f8f72002254ec64509821a6a54dc6450c8e007254cc009152f01543dc895b0fc52a563a7837315272534548c96310dd2a2654487ee951f237c546c7d7151725343a44a8992b6230a543c6b90d6e01a2542c4bf0c4a1782541c3fb0f152a0611f824114ff002403787bd12ba1fc253ec7f100dd29ee397874b127e258c4a64a79887610dc34a4a7781d215da53ac02b015e062c0b7807100d1) (q (ReplayFast.packedGroup 6 0xd6400b801901663366324873c99af25b420f87d58faa2262666c11b199933564b087d7120e193a669c6fb0e51333606c89f9199a193c48387d7122619ac33289e113fa33463618ccf8472196a666c57d012a023c03a89ad00b6015c4bc85b301de0064665c45d08e2125a664c6d50cb1331e1e080c106ba0d444f24ca78d8a106a648c7cf1216193a20dc6070f1103664fc820901b21f344098871112224545b08a01194e32444f0821913ca106c1998367018216b44f885b9196a277220dc2091922278410c89e5083616e44ee4cc58fae24fc643441b93c227a420d80c10b5a32d44f8441b84120244047836706d60c7c1e083e506ea0dcc07a824d0272106c65ec1dd13b9329e5b08a0101b21f344388ca713ca0dfc4f08cbd13d2330e1f28cc186522b1265ecb61140203643e68871194e27941c089dd102608241998cbd13e203fc65480c1197f0f5c1b44cbd96c232ee2d68a00994f1d941048093011e08644f0838304e62774117832106ee03fc2d689f099430ca41ba4c918126023c1378279045e199c55089fc96c32d8406c465d8daa196a06cc9410cba27846488a01194203641c5874f12a21f3c449894d0fae21bc10c89e506a60f041048c8907ae1cb44f483e518db0dcc126841c81b3329c06c88198b6a277206ccc91140231b432e89e10e9e255c3e98819129a1f5c4378ca70aae08644f2820d128208244d4897519760da418f8b2d0a7214ec07f8377001232a412787b9024a1eec0c080d8997731b46488a0119731d3c4ab87d3103232de0608cb581fe32a2659c539153d32c62fd85e0995307740904ca1994e32445008c6d0afa19744f0821913ca082465489dd0e9e25344ab87d70fa621bc40c8ca106c60dac18f80c101fe0ddc1278122995f0c7c656c0ff19570f941ba4ca18782082432e89e104322794636857d194e32a44ee8c9119422802654c091011e01c44d680e906ce04e419b8118994f3244636865d13c208644f2894111aa27b42978b2d0afa08242dd855d01820d9c644c13519120da2636c9f10b5e324432e89f1071631b2652c69f0f01328e11c865e98db31b42d789dc992b14cc29a8a9895271d3c549837498db19744f08c91140208644f28909041227e464a8c6d078232861eb89e903ba1d444a887cf07ca224c20f4c6d93f2016c02c836b0ade1dfc3c08c6d0d7d2d963eb86d507e22d9264ac11b043227941068217041227b464983c1193a32544d689790182323c1b38427193f0cd419b801c993b1a9c64bc4510c9932560ee875112a2255c3e787d3112620642128253024d324e02b897906c60dac19b80ee992319744f0821913ca083410b89411212235410489f91922324c64a89f10b6216a44ee89ed0c9a1a9c2b1855b0a66323a64acc95192e27b264dc375024a326643789631021325e4fc864d0d3e1a844fe8c8b0bda15bc4fa83670a6e2cb264ac52f165a157c0608366992727e43b187650c9a310604a80930d3e1a846204c918cba2784106821711aa16b44f885b30b7227b44ee8451089e14bc2ae8c8f935225d404280c5019e2a62646c23906ed322e3da877a99130f5c4f48c8786521cba642c7af0ef5320e350864c9903075c066812098ff25743de4ab58f7e113c55a4c7d83b62a96552806e98f70adc158842481b31ffc06c47c781fe0dda32ec9f90cba27f435086c30f8d31de2f6862e8f8f092c4848209135225d4049808f010a193462f8a010e9225344a889570fae1f3c3e989131272206432d86590e0e1c2411781e70852134427982b104de31dc4f2821d06fa20d441b883b13ba1eec3df87c718c21ee43ed88a70012011c2298c79818a048a62fc449012a024c047807500e626b42d6866b04e6317c24b4c7791aa26a44ba80850e9225344a887d70f9e21bc48989390cb619643838709085213442798c770f7e1ef43f288a50012015422980c90a6a157263bc2d9135202143f888ad00de119c63ac3ef020e31be19083748cbb0824637865c899f19fc33b84cf095531be4fc8c6f0ec62804636c749129a1f5c4b08c6d18e71b546134c7183aa0fbc2114c6f8126023c1378279045e1d7c5008749129a1f5c489865b0daa31b63d88a048cbb0254049865d0d3e19a43954c6b819a0d2a5c2c0d11709197648482090c9a112432e4c698cb62a36546891298cf07743204c658786107a631c1dd024931864d48975010a03dc07d8a808cbb0254049808f00ea01cc4d686690e5209cc24b86c1045e117c32e89130fae25343a78a010b5a317e124801b08e1317619183c30691316e04a808f0c9e1944350844913fa19a424b4c598d3e193a62bc6fb0e4d31563f18054988f17ec3008c4698a709cc4f04c518e922802627c5ad0b7227c44ee8c4d8a5e312e068855c98932ccc3264c478bc227d2622c327153d2d565aa864c953f1eec54f4c438e92034461fcc3f12ad310639589fc987f2d5c2ae4c3d81a20d2a5c1c54b170530ee14082850b9217140a781550952128c54c478f87d61e3a45ac95b116930e621b84db08b930de2a285e2986b1dfc3be85f7177530ce3eb8961150530c605b8112985f2bac2614c2d89ce1172615c54b0bd217842d280b50be605ba558c5f3156130a628785030e51305660a886496fb16ac5be4c0191aa1f3447d863c827b2acc09e8c0113052fbe2fe863c827b) (ReplayFast.packedGroup 6 0x26b44bc862f1582174c2ea87650e621cd439f8a010b761efc3a6894d129e2b943eb87cd11be23542c38c8b01ea03043dd80bf03ca00723ddc33f023614bc4d48975129a253c4a887d70f9a1f3c46f88d511fa161c2c2855b1916026421480090f721eec3ff80d5030218f23dfca010a5e17ec4d48975010a26b44bc89e506421d344a6894f15ca1f5c3e6886f11be23542c385850ab6322c07a8099020e10a423280c1150202fc1b9801d03ca1ef600487bd0f7e1fc4568476580e201d431785d313da27c45608d270bf61d946578a010e7217ec4d689790e9a2b945568d3c95cb14bc4a6894f0fae1f3446f88d515ca161269eca010a5e27a4690c74d198b33144a64d19847e196a689c3c3073532be2dc89ed13e214bc4ee8d1313ca0ccc4f48cf719f232ba689c52f1a26313a67cc8e7120621da3b2cd2700e201d431785d5158217ec3b24ccb990e0dcc4a0895f10e1316e190893f8fae24fc3974897802e006432447d391c2257c4a047658e7a316c50089ed13e216e466589dd0eca19ac33281dd13c227f4185863d11f624043e687d311aa225c645842507823482665c095011e3224220843b092d322604a808f00ea26b402d89791995316e4f689f10e8e16ec3a487470a5e024404789ad00b225e44a6894f12a21f5c3e687cf11be24fc46a890911fa161c2c28c8b0ab618e431e80f50132117c060842909a2076c05f8139153627e467c8b6118b6089c644838699f327e44d48975010a079400487b916c21eec32787e30d520152560c9ed13e234645008ac10bf602440478d3b13ba04ec0608cf89a7707743a6863d17932f244a84d1980ea01c468c87af0c69346668c876b00ea01c439f8634957f2afc6454d3984320d4269bc45f012a023c24a84491a6b08643284d3386160962698c45f0929346656089ed13e214bc2fd8d1913ca0e04697c9dd1a5b03fc0ee8d2b8b0e237c3eb88f90c7934664f68091011e32344ee813b070603044f08c8b0642236c3e9886b04320d32646c0d1191623543e688fb1587077431e4ac181ea27b44f8852f0bf62b0468c8a00958327b42fd8ac113ca03d44f8852f191a2b0c4ee4c8d93ca03d44f689f10a5e02440478071135a046419080ad02860e0c4f08c8d10ee1f4c4738586958302440478071135a2b046958a01022e0e040a14d2b81ea27c4694c52f1a312b0607a89f1018214bc5604d2780b6015c2e885f89a4b2c244a64d2384123162690c0c101a20d944f24d1f8a5e33da68ec07100ae02f40b84d1b86420d2a68cca8f0b0d34463eb80f51a21345e048808f00e226b409d80b90231345602b8979016603c2689c8d301fe1f5c688c8df0b0d340e681834a9a1f01cc0388cd387ae1022620c09501261b943588726965b313c68689e48eb327e406c87591882193c48387d7127e244c669873f012a024c047805b12f21ecc39486c10cb2117c2d9849713da117421c852f08762cb439e4c418d4231044fe4d0d86fe2784678c30b0e11334e50289f90eb2036404a809300ea01cc3038cf113fa1ed4669475981b227e43ac8a050c0e33c4685475981b227e43ac864f0d42342e33289fc8eb319943ac4d098a5e156a3acc75f00b2016c35f877b0eb216cc4f647d18bfa18e23acc90d0fa2236448387d7127e1d943ac875f18ae01d4039805b00b2015c4bc85570a5e17e43358c4f0dee27943d28b2d06ce174411381fb0e79341e36086589a0b2de41ba4d039612218a680c6c50f1133fe22f849699fb17b42f04cf18d4233c267bc0ff0b0d33a636087a498831ed46204c5798ae27742dc8c5713ba33a467b8a0099f7258c4314cf793f2036462b89dd19ee03044f68cf98e92253c3e688d5191533de2db85ab0ade28044f88749129a253c3eb87cd12c22424327869f0d4227f46708a0519eb181c6764cf387821e02674c5af13e132ee1bf8768991714bc2ae4c5798ae322c08d80d9197633a46668a0099d714bc53d4ce980ae25e439f87af0efe15bc07980ef002e0064059833719b132ee6758c8b19761dfc02d805719e532ee08d8c8b19d601d4038805b00ae25e43bf856f01de006405980af098a17a431a8ce9197533c63628cd50f1133ae5028c8b13f2016c02c805719d627d43008cf10d7e1e04679c56f0bf133c63da8a0119df1d344a687d712c233b636a878899d727e45028c8b023601d4039805b00b2015c4bc8ce914021ed44fe86bf0d8a1e040ee856f01e603bc00b801901660cdc05782a3098a0ef42f489e90bf618f45e7878e99d32ccc62b80d90c9d315e645811b13f201d402d805712f21a7c35089fd18ae1ed450081dd0e9a25443e788fd0f0215bc2fc863d01de16ec2a585fb003202bc673c4c50bd1337e1f58b7298af322c34f89f90d4227f466e8095012601d40398c5699bb1ec43be4c8b823603044fc80950126015c4bc83c11916280466e869f0d4227f466f83d713d21d3c4a6894f12a21f5c3e687cf122623544498ce5140a1ec467087270ade1b044f680ef0aba02cc05686590a5e14c422f89f113ea2cbe3a18b2e99cb0fac671c1dd083d33863d8877a99bf322c50083c1018203644f28b1306a133766458a0119b70364666cb330c9d322e08d805712f2322c4f887410b52336a645c11b13f20254049805712f2333434f86a113fa1ed43958c8b0eb215bc66dc0f301de))) (q (q (ReplayFast.packedGroup 6 0x27d43b287af0f6a28144fe8601197a27c42a1874107e2166c22f8dda997b27d43d78a050c021ed44fe8d2f0a6e37744b3896112a6258c471888f07e2372404a8091011e125424d85710cd6278418584230ec2050c65e4ddd93ea18045cb4ddb8f1a37666e989669baf117c5ed4dd581ea04ec4ee4dd392a6245c5ed4dd18f62373e5028dcd8c021eea6e5ca0517ff1d244a8895312ce2ffa6e4c45f0b09371e185870a9b8b24f449d4dc3955a0a825b7c74916de156a6e0c7430b3536fe261869a9b7b18045df4dbb8a86166a5a6c8db169a0d2a6dcc4490ab536de3a187a49b6b01bc3f8895d06121f9402a4db381fe33dc1f88cf906e9155600b801b0aa936c61ba8a9111a536be1e0877c96c32d844fc4dad86ea2b741b947f38fe601ba6d3c0c101ea04e2697c9f500ae016c2fc85b51b4e28042d489f10a6e17f42d48d2f13e136ae2c288e51b5324f448c86589b4f27743a68da30b4e27c26d1c95112a623f42fe8ac29b432f3c31e4d17995e0dd23ebc90312011f361f187650e9625344a787d70f9a21bc46f89091a2e36844f8859f01ea0dd418f832113ca368c2bb83690892369610486509b4701c44d680e901c6044a6d0c0950122023c29b85fd1a76161c2c289dd10cb03d422f88649a2f15a42a18d1713e227746cec5fd1a75366e00c816d19cd360e3d787b11b051f3e3e780c110ce0d2a6c1ca010eee0254047807500e626b402c89fd1b061cc439a87950e860edc1dc89f11b3636744fc82a3003611c42f689ed0a5e1d244a787cd11aa24242ad8449092a2d865b08d9f8d42193a6cecd830eee1cd41dc87310f2a0edc6cd85db1b2d366e03a807300e2016c02c805702e2005c00c82a30986365e3b986949b071ddc3b2807300e2016402b87ad1b2e0edc1dc8d9102e2347400b8d830e7936462ec816d1b221cf26cbca0106760ce44d68979155a1cec39c87650f5a1b043bb807300e2016c02c80570ee6365c2fc817107760a8c348874b129a1f5c489865908be366622b84469b2f26b44bc8aad0eca01d40398d930ded365607a83749b271cec2608a9d076a17a26c8c07500e626b44bc8a9b0ded363e3a1859e9b071a3c1514d818412193a697c5b71a5d31de1d4869a90cb360409d476590ca1d9403a807118ed2dfe3a08b7e90cb21946c14d8d8e0e362e4b08d8992c624d26c3c6cb177d3616423825a9b071d9403a80710bda18ca6c0c5710929336e361865895db193437f863890cb1d942d385fb19b61d945768a0110ca35fe69d89dc90cb336c4fe876515da28043a5894f0f9a24244a687d710de1d0c2a18095011e26b44bc8865162a125407a810d0892115c00e8c8313f2191c39e831f155a35f61ba8d7b87ca27a2432ca010e96253c3e68865129a1f5c48986210122023c03a89ad00b625e422f859908d604ec26180c101d203744f2801d06420d2c4fe86590d821b0c1e189f913d22bf63238afc95db1d0c3d785a90ece2bb4686c66b13c12bb63a185a90a861ebc4fe8d0d13ca08645764d7986420d22576c30b04720c8412a8aed1ae934363d7876b13fa30844ee81dd04720c2c6bc87a70d82196c48987d7111e24d42128d0d07821a7c3be4d798f5e01cc03889ad00b601644bc83e31a1e1024211877d0666224435f873d0f9a2a6c4848d231acd35de22f8d069abf03046af4d7187c635c43844d7590de244c1b9865b1ae70f8c6b8c6c10f4d35a642188fc9acf038c1b44cdb812a024c3d88cdb0e561c9c3608d670e9225343eb89130cb6351611c866913c1336e3b287b118821a7c6a28a0119b617ec048808f1ad234ec4ee8141028603d406080e913ca0c843a6894d129e25443eb87cd0f9e21bc43288fd06ea0d2c20a863c9ad335145008765012a023c6b48d610d821d2c4a687d7122619646b7c45f093535a6500869f0a861d2c4a787cd1212193422485770cd2358e1c380e9071535163d887650b5235126afc4490aed35163a18bb49823225c39e4b8f8432193a5c0cc1110dd1d9602d80570eca2e0431085f897031d942fd805b00ae28142fc85d30baa35144fe8d5f171e024c04a86b10e4e1b046b18b811ad135b61f887909ad71a3c1df4d69929a1d246b3c665140135962d88c20971f358c358807300b21ddc38987b50d321a5450082050e721d24150894d07721f5c1f18b8e9ac71ac404a80931ac21b0439587b5177e28026afc9f9140a357c6764d61812a024c39487730e49357e4b087d7129a1d245008d5d8f6a356e3328d569ab3352c3934d578e822dea6a2cd450ec9355636087889aa7245c3e78d5192ce1e225cccb9911f1351650289ed0bf635126a7c6f90d29353604a808f00b625e424a849b08923504489845d0fae29e44838d4b8d3e19325e4cbc90e913516365878912c2259c3eb87cf129a245c6a2874914021d046a08d498b5a1db26a2c6cb0f1225843eb88f9129a35144f28c511a8f0e0456189dc9a8b1b2c3c489670f9e245c4b087d7129a218c049808f06421d2c5008d411a7a08bc11c89e1070609cc4ee82091a8703441a64d418cd634fe66789e096eb08e4397865b16ea250269ec3f11816349e1b98caf92ce21ce4a98872987f259c572c953122d2b4635886fa958330fc3a747bf8d9627f23b2c07500e21d9431a47bb8e9a25343eb896118151d9669389ed13e214bc2fd807500e2) (ReplayFast.packedGroup 6 0x25844a9896311ae238c47c855d0b0e18f46a380c1023a03d409c89dc95a31ebc6be490b86aa1ed45688c410eb2242a568c7b50cca2b42485c9f90e7e19944854df78c0e37d60ee863d12032404481896b181537ce39f87b30ecd37c64b18961182537be34f8ded86161c32698c095011e34c26ecc70b0832190a6e5c2390cc1364636086cb140a35f639f87a4993f245432c4ba992f226b464f4aad92a6235a485c3550f9a025404785ed13da1d9c29787af0f6a28144fe86c50c0e1e244b3895311c635bc2c247bf92a6242a1aac9f106aa28042d6835514021f344f887410a961d94039807112f226b42cd87bf0f5e1ea42048ba90e7a0ec46be8aac975301cc1aa8a010f7e1ebc3e689f10e821d943d4854b00e201d46db84090ece1ce43328d910dee1a342f4481592a620523dfca050eca1f344f883551402152c3a0859b08be01cc038841107e21efc3da89fd1bb22ea26d4cda912d135f621e85e88f7f1d943e689f10a960d5450087410b3e166c1f8876b0ece117c07a8071135a35f40898381070627944f0832104720dd443a893d123219846f187be9afb117c07a807500b602dc05a8d7d13d2199419489fd06ea2b645ed4d83883e2ec41ba4d7d9b360efc39e8d618d2617a2697c6d5199d2dae5b58378953721cc1ba435593e235f4502835513fa1f3403980710bda27b454d87310e6a1d344a78951129a257c4a9896310fa25044b3886f08220fc463989f90d6234bc3bb8d6106ea1e2c19083290d8227944f486950bb62e326b0c7cd135202144ba878b0d821b7c34a86970bb609ec1dc89e906520e843c68373035a028454085330e5d34be50283f11b952a6e4f8835513fa35f450287cd0a961d946b085a501ea0fc4039807100b225e44d68dcb0eee1dcc208874d12a225344a9896312ce21bc639878b06ea27e436083291b0627a454d810d1a5d372e5028de3168121e644d88789ac335f41aa89fd140a35843608d869b87259c3c54d619ac21d244aa893d1232351622f8d450cbd360e39e86950d2e13041018dc29afb0d544fe87cd0a961d9403a805b0e861ec46208db70d821d244aa893d1232196422f859b0b4a219403889ad0b5e044a601c45f01ea1692432c019016a339a1aac3550e86372a1aac8650e92253c4af890916c235f443283550e92255449e891900e601c42088647135a01cc124897915361ce43a387cd0a961d94049808f00e2360c2d2845f0cbe16bc23c823913c209dc139838906be300c2044d8392f226b454d87390f9a1d940398071016a17a4204868d0d261e943bb83bc9afb21943e683550e9225444a9896712aa24f448c894f12be24246be876500e22ea450287ad1b061b045b0868d163230aa6f5c693077d35f66f483e31b0635ea1aac7cd0a960d5439e87650f9a152c2d280f5063e1d244a6896310de35f41ba83e31b0637a61f88a049b071d946c187a89afb152c2d280f5063e35f26f3c0bb02dd0d563e688650a961d244aa893d12321cf422f87470b5e11e4049808f0cbe08bc11c89e104ee09cc1aa83889ba31c0c2114da38d821a5a6c3c7491a7f25444a98967184d21964328dca9a5f01c44d681131862245e05a83b890cb1d943e6854b0bda27b43a4895112a623f44a6896310de224c4aa893d1232253c4af88d50e8637042cf80f510ca043448b837507c60f943d48cfb9b0627a248bc979135a0c7c3968321065215744f289e901820f5c39e8369088207ec00e48658a9601c44d6807500b627740898c31003202d42f484c508be1d0c0ee86430e7a1a3432c87ad0e060f8c21147cd80ae016c2fc8d2f13ea0254048808f122e28043e689f10a6e17f43a48da3129a27744b188df0b0a21942c347cd8eca34bc4fa8917140233ec4fe8d3f140a150c6e0845f0e861d2c4aa893d1232196436087ad0f4a1ddc3e64d3f8c02361a67dcd2f19f634fc6ba4dcf95ae23926bac095011e26b403a849b093a115c2384d3f99f635843608917140234bc3b285431a7e370422f8b3a9a7f245c5008dcf13e933ee48b8a011a5e27d469f8cfb1aea27c43a18dce9aeb024404785370bfa1d3c4a7894d1a76257c4b189dd1282237c3978587064203d44f280e902752cfe59f87889a7f245c5008dd113e933ee48b8a0113ea1d9467d8d3f140a1e943608d749bbf0cf439e4d75922e280469789f50eca0254048808f0e92255449e89190cb2117c6dd89f11b46277424a8571028534fe3008de3177d33ee48b8a0113ea1d9403980711b9a28143d487a519f61c3c669877c99f7245c65ec669070d245e6978765197a34fc502873f0f521d9c3d289170cce1c3c4f0877d0782343c4f28219064208e41a48cfb1ae9245e39f87a50f521dac3b389fd0d820f8c6f2869f0efa0f046ef889312a6245a6f2c9fd0e7e1d9c3358ddd93c2245c4a9893919e1245e48b8d409a7f27d43008785197a34bc6ee89fd1bc61e244b38953122e34fc568c095012601cc03a8d6115a21caa69fc6671a7d378e04a80930d821c9c35886d513f137863658b1f8e5e1e2458f89429bbb27d43008ddd07820fc4605896712c2254c4b18917111e377c3b886cb1a81377e20f841d03ba0c2c4ee838313c1226644c889b120a18f26eec9f50c021df434f83f1012a023c3658ddb0f1a117c4b4893d12761c241858dc993c219ac24d4cbd9a5e)) (q (ReplayFast.packedGroup 6 0x8c06a4e1f8582387a206c7410819397e0498e5e98831ec46204c2d805e30b2618c03d186111c602084708a57025429540ed805603b2077c02b01dd03c601580f0862f024c18b431b81260c6a18ec0930639078604881e0809700ec02541e38122078a580c2ad16012be60208af8822700f40894117807a045a08ac03d0229091e01f8246823300f408c40f3805603ca18cc093063108b6016822c83bf02440ef4245807e0912124c03f04911176017845c845700b41154227805a089a114c02d04511f9626d87e4987300bc61c4e63844208941514e61865608743274e5f857e0c6272ec6011729396e6c5878a9283257c4a04e598d621df272bc5150a0e1ca272ac7230a121caa729c54b0b35249649e89249ca301240a14e4f8d16179a433c95310cd24864af89209c9b1cfc3d34e4b831e0ee2724c1c30771391e06181209c8b1acc35a80689c872a1c3be4e41852e0eda3f7c7ef00dd38fe365870a9c7b0b141514e3b85d20b9c1b94e39880638de306878c8fd7015447a87ea9c6b1844719c5370b0924ee49d893d11fd38c63658a5098ff31fc00448a791ea229a5fbcbf7076d38be16d82d906e538b614e83b69c570f041db4e29878203041a54e278e5a33da452c95d1149389633585b90ee1388e33587689c431a845274e1f83ee08aa70ec049027135be28c8d6e9c370a8c1db4e19809216e40a04e1781fe283270ac22f04e1384e5908cf69c230b041db476f8e8219ac2d6876e9c1f18046764a898a462a240374e0d852e0eea705c29f076d38262fd8bbe8b3b1ccc2ce4e078bf61e22702c333076d380e3a0876c922f0cec48b4e0188d6166a6ffc6210f5937f62a5873c9a931d046a44dfb88be36226fcc4491b13146424a49139b12244a6a4c66b1a913796335876c9bab12f42234d918a6e29326bec3bf076e06345554d4d80de1fbc3ec4d478d3e1c32608c0bd182122ae4ad88aa9a830ca41fd839a9a6f019403186be975f15142f6877f186e2c162f082d1031a2bac034440d838a0724582440b881a01f420548df83ba33dc20f8baf11bd343e2fb85f500d109961338265093933ee3028641197713cc2c24c9380ca019c1f04b378e962cdc32f4c878f66356a62fc32918470f941b94bd38cce32ea4a0c9410e5d238e11c88e30cb12f2e01f8bca979b1bb420287a6965b00ac0178576951f0b241f04961979a0d2a4a8c5430b5215d248cc4e30ef51fc610c87f1171d24264ea808291b707142d248d78e7e1d0c52e48d58bc6179422184c48fa7321c3e98cf690df2f4c12b47ef92b61fba3f8cb4506911f9621b84c48fc716cc53247cd8cb22f9c32647b98056065c5dd47658e5e1f4c2c24355805600bc2bc427d86aa1f342f689ed0a5e047450089a9010a25d413e874916de25544a6844f127a258c46b427d823a2804547835508be1f342f6811d0afa280446d85bb13da14bc04a8093011e1d245b7894f12aa1124228895f127a125c48488d51232157413e8a050eca1ec4620866901b22784327869f0e4e1b04667476586aa04743e685ed0afa27b42978a0111b616ec22f8b6f08a2023c04a8449092e1d244a7895f11aa157413e8a05129a258c437895112a623f44aa893d12322424231846513fa19b43b285870c121ee432d87e50fc626a4042897506fa27940658a808fc708bc4d48093011e02144ba826f0412193c35680550fc6256c3f7824100dd1f964d4808512ea032454047b98e9225444a988fd1126255449e893b129e257c48489a9010a25d4367806f0fe225743f287b90c861bfc381864f18f601540c284248f7302144ba863703b6015435683090e191d96060835508c611943b289a90122023c042897501ea160c04c81390c7a0df40ea89e506422a0432d83730d820f8c1f28cfb0f5509f6500874912a2254c47e8955127a24644a7895f105e118c232811b135202144ba86070b0e18e431e809903aa076c13e89fd0d962b7432d427d935202144ba86fd0cd2148c4f088c3118a256c4ae87b90fde1f94400800900de015406a823304260c9413e81f2921b0c8c1a4490b8ab62d4c32848db93da14bc4d4808512ea1d245b78955129a1124227893d12c634c446bc91911be2c8c32f8add0b11047648589fd11ae0d543e685ed13da14bc3b2807300ea236c4f2890d140a1be430386cb1b56047422f8d011a9a27e2486c9fd0f5e1cfc3d48d911a1e1df434f8de491b727b42978091011e01c402b897900b6236c50287af0e7e1ea46c8890d1a62196448a891912be24f446a88e50aba162406080d11ba9243622e8c39003210ec2a885e90e7a0ec40b748db8a5e025404786070d9636ac22f8d3109361124335855b13c2236c6118d3691c72b641b948d791ae1ebc3e6873f0eca1ea41f1890b13fa36442f689ed11c62454489895f12c6242446a8935111e16e462789dd13ca338c1e0877d0d3e2cb432782091925238e48589fd11ae1ebc39f87650f520f8c6c888e311aa23644af893d112224dc48685b913ba338c1e0877d0d3e193c326870904120c2c62f89e091c7242c4fe87cd11ae1ebc3b28d9106aa17b44f6852f012a023c32c855b08be11246a0849691af0d543e685ed13da242c502860713fa1b2c47189e50f12259c4a988d7189d238e1aa87cd0bda27b4502890b0c0e27f43658789023b14bc048808f12ce) (ReplayFast.packedGroup 6 0x1aa421683cb105e3152794c2191abd3c9675d8a3b14563c94539896f07862f0444889630616356c5384f278d8633c26afcbbd178219446af834c9e4b3bb45154f238a7a2502790c237046629fa78fc3c306953c7628c86389e37076c31e4f198792085610a83489e2f196456b896915053c5629f853d02a629fa60ecc1d12993c4e43f88ef1e2330ec1cc4f0f833617e2786cb210f113c2e5818bd49e131f544b64f0792ce21cc6604f0586161072781c96712ca25b4433887d0faa3c061a5839b19c6107c0bd809b0342056406b8eff9006208277ec3fb06e92c7e36a8b1e9df725943c44ef9829e3baa77bc6d51b793bd636a8a589de71d2c5324ef18d4a2a8a777c53714f53bb6589896e9dab1d2c1f58c0d981a253275dce9b1d76297c5108b9b14613aee75d8ed49dd7035c3e188049d97085c1e2830505023b2a75dc5371d7628ec1f58bd51dd3259c773c32910653b160aa8a989d7714dc1918ebb1d893b9640187e69dc7023404486409dc30c844a049f593ea00540088013119d3b7e7538a649dbb0f0c76dc30b12a53aee29b8eba9db314bc2ad8ed7889e36b276aca6714462e6c5194ebd9d7a28aa769c73f0f513b462c381a91282055c1928ecf8f822082766c1a3014205ec0ab4ecb8d520af2764c6a912913a7631c8e9d11f13b1e40687f29d8b28ac761c94112ca39ba760c94112c93afe575844709d2139c3bd4ebd8a623aee1918eb98e5e21b44b74eb78646250275ac4510ab53ace2988a7a9d631f0445c4eaf946617f45184ead949a17f45254eab8a622502754c52f12813a9e3a483231d452e6e1f58b9b12dd3a9640f8a7c9d4725044a74ea18a6e161a74fc74d129a3a7659e8e6e92df0f0c4b74e9b9d3618043038a569d37297c2fe8a669d330ca41b94e9785221a6274ac577086a1682288c5070a22126a6bec29f1af93a4e290851f15493a461f2839a9d1f296452d86c30ced3a3623f84850e493a2e07f858a9d13070c0b84e8785ea0be41034e85853e391434b4e839c8a1a52740c0810a1a39fe34e895d054139f6288850d088d39ee03b807b0c5d39e6020803d0b4139de0e381169ceb29b45388e738d8619d2738c1c302dd39be1fd878c9cdb328c5154e6b8a2a18cc734c07d0df1399e28a86f91ccb01f431a4e61805a00ac1b346318c8e0cd439e462d8c6201fc3164e5f80f601dc31a4e1f8e261c5434a49d98a8e191439e49d588ae12524e8c1c70231273619a873d03f60d8a4e4c36506d60cd411349c58a8a15d42b980eb0fca05bc2f349c18016003419e49bd81fe28424dcc01b0406130c34e49b58aee06642b949b1866e152439e4995802e0cdc4ca49ad80ca05ba4d5c02d00560daa4cac0e312e70d9c1b282cd044d25be19182190691258e1f2841c92bf1304223495d8d2a0b1434e495b83ba10924a9c32907ca08e41b98bb10839252e11c825919ee01124a4c2170c9d251e31f893b0e1925161908e60803b267400e4931932224c2495c98d1255240e4d0890291eb269447a48f1933223c2476c98511d923ae4be88ea91cf260447348d193122342467c995119d020e4bc8082919b25e446648c992ee232201dc029007500c64b88030911b007c4464943805a387a49ec2eb1cbd012e014804a808b021c0224047810e011a022c0330089011e0198046810725cc0414015802a020a009c013010500460088082803b274400e4931938a0072495c9c10039240e4ea801c91eb276400e48f1939a0072476c9b9003923ae4d8801c91cf26d400e48d1937a0072467c9c9003923364d6801c919326ac00e407980f2007203bc07700390106020801c807f00fc00e403b80760072018c031003922364b7801c80f701ec00e403d807a007202ac88d00a90026446800890a72234429483d911a20f23f0c88d0fc1201e446880680df23d403747c591ea1f1245ec8f5117922c647a88b08fbf23d43ef47e992621fa23e4c9310f911f0e49887c2918324c446448bb926222ea42fc93110bd1f064a587c09073252c41c480d92962032401c94b10051f764a587dc8a8325742a048b792ba24aa450c95d116d212e4ae884a906f257441b480192ba2002417c95b105d21264ad88489013256c404483392a620ca415c9531055135e4af84d6904f257c413482592be2092055c95f0155227e4af88ec90fb257c43e489b92c623aa3fec89b0ff906d644d81b48fdb226c3f648839136220a40dc89b103520a648188288ff7240c3fd41879206061a44ec90311e1215e48188e6886724f421942bd927a0af20f9c93d03e51cbe4a4872e90ab251c397483392861cba418c9450e5d15064678540905f23342a0482d91a2150226bc8c109ad10ce44f8432905722742194829914210ca15ec8570579209e42a82bc83e720c40f94825905e07ca3fec83303e506d641681b48ff720ac0da47f7905206d20c3c827030d1fd6412818681571fec05547ed8ffa02aa037c7f700dd1fa63fa806e80ab1fb402a47e78fce01523e4c7e900a900263e480088f8b1f1400447c38f8600223e0c7c100112b7601a8adc950300dc5404c1181763042432c55310c9366e2a98d9a9c4b0e0c7124e19870638625c6c3331719042601a8108861b022c18640d78046035a10ec0250439119e01c846688a7009c229404580420112291c08d0a45011e010804681ab)))) (q (q (q (ReplayFast.packedGroup 6 0x312c7c9c5330a6a31fa7c8c5ad0b3d3e3e3f787f30f82112c62a4b7190e225941ba878d01ea2dc27c6c84104a93de63a6894f17820fac5d7cf7918b90f265d783c905793e2e06980cb18aa1f9c54f8f878fba08cc022825687930f247c34f8987863d827c3c3e514560c8c4b78f8590c62a445624f838a5e297a7c0cb4d19153dfe043808b04b53df6297893e9ef70b7417382549edb1d344a78b4b1ed93de63a6894d167a1e34305860d0f16253c5e08f5110fa082c012832318da3de429989409ef31f0c3e088230fe6056417183a09eef1d344a78b4b1582158c79c845118a93dd61e0814507353dce3f78c5508a2158a7b6c7ef0fe6315422587c118db14d40658ac0889714cc225855a89432eb443f43c986460fac1e18f610b7a12847b4878b1eda181c305860d0792243443689591ee50f262de84a107923db4306860b0c0e0fac7b4878b06460f0c7b08c6d1ee71d347b8c32313a627fc7b88863152221ec1ba8ec701420e6a7b8c3231ea20d2c0658f7098db25344ac8a910faa31b27b8c9d313fe3b1c7b888709d8f0dd471d8ec702113dc643e839b173a0e627b6c5bd1ed239ba5e1cbc30c713da64b388671ea20c8c594896d0faa259443e8bad07d60f0c75e839b073224341a581e901961d240ac89d31ecf20847b187c087930c8c2de89df136628a41f583c307921d343c5878d129e18343058bc110fa3d441a5839b0732032c5ce4d119a2204e2250c4a11ece08647b685fb0c0e1e1c7b4869f06463dae1e187f09ed30e347b586c10efa1dec1e08c930be624341f08bc1059222447b886c119c610741858f689ee319943914f6f8a5a24fa7b6cb9b09413dae02b8059023a0f843bf4b1182b22c441444f6980be28547ae8a5a9ecf3d9c541896710ce31727b3c21909413d962d6849c9ec714cc41944a193c226047ab85fb0c0e28842a58b05156217cc2f88323071a1284360878707863d745038f6181a2338c7afcbc706953d763a0854b0b62167c2cd810f021a05bc2f4850b087a131473c8f5b950e3d6632382950d2d12864f089811eae17ec3038a210a962c1455882ab0c1a26cc4bf89df0b7a0fac250878a9eaf0fac3c683c992da1f544b2887d12ce219c1e183eb136625fc4ef85bd121a3af41e484a09eab14bc2c34ebd8786217e0ea841e87930f2419182af07d60e6226bc0ff140d12864b388671ea225b43ea896510fa0c8c1f583c31d7a10741cd8399121a0d2c036809b03d2056441088230f82217c3e4844f061a1284355852109ad3d4e29788329ea30c8c1e58f4f81a60d2a75ec96d0faa259443e896710ce0c8c1f583c307360e641a5841d0136056416b8ea4975f0af475e8bae9e9b0054008803e9e07207c4258289073e026c0ac4baf975e28ac52a8a730bda1dfc1e08f46975f2ebc7818a529e971aac29087069e07287c4df89eb1e0618343058f498e96253c4ac8bc110fa1f54180c32307d60f0c1804f359002035a5d7cf350bda1dfc3bd83c10a8a0d547a18e6f0bf62ebc5008f4784322c4c4864f45843219527a1c5bd1e013cd65148b5d0bda15141aa89e1160a17ec7374ebd9d7a0af2780c96d0faa259443e896710ce0c8c1f583c31e013af61c68ebd140a20bc52a4ebd9d7a3cd450f4b9d85c62e72180c34b07361074671841f013605ec18080d710061fca79ac9ed131a3c0c2fd86071496152c58285f31e6a224c49c8f430d3e2a1c5dd8a4f14a21b146784f438efa0f041f5841d0616356c5284b058efe1dec58285e29e6b08643df8867121a0f0462c877c9e070c8c2de83eb07863c0c3c64ebd871a3af44174edf8a1a1f9275ec5ed0efe1dec168838d00ae0f82682cebb073520be2f6877f0ef60b442a28355175e0e540cb806915d6179c0578e70872b15142f683078b6615d215ec82f1a0a28ec50d8a2f146618044f189b713063af47378331065e14c44b3896512d225ac556889f0fae156c2e485c50c72113c2288395029e0e442788a9f1186315429182170d5a0c1c15e4ebd8c0239bc2988ec09d77220c4b64d05905e34145338ebd14a934164178ebb1e6a341474f86011dbe293278cc3231e313b7e3a6894f17822ef43a3832304323b7c7a0c34d1e7f15643284f3b8c022e6a682cf3b1cde18045268d0514c93ae63658a829a0b0c8c75c87410c0217ec191852d1e7e28442d88d050b3d2de65bc896e9e7f08643a080d1069a21a456b85ad1ab6166c6eb8a6296a303445a88c4a9e7b14c44194f3b92ce219c4b74f398a6614d454f4f378b5a1daa79aca23143e14c43008ec386463b0a799cec10f193cc608483749e4b1b543c5482f9e4a20bc50d8a330c023cbe1f58f079e0e1e3277bc53f0f8120be7928ebb105e3bb477b4f2d8c023a7a497c6af00aa24ba77bcb9b064617ec3008a65176e341607a83eb1a0a25ba417c82f06463c942ab8a230c020fac1e1878d12ce25944b6886710e621f43ea839b0732338c0a7815507860c8c20e890d06960ac4717821301ae213e144884f100920be7928ebb105e288c3008ef714521d042d483230a861b543c4896710e62b9432c845f0b4203d477e482f9e4a3aec1918543105e2e6c2fd860114ca08642d487410b36117c6af891519913cae2d487410ecd20be19185570afa33bc300899313e608643a5894f177a2f044a0864f0ca20d241a6809f0d4e) (ReplayFast.packedGroup 6 0xaf477687b51dba29c27fac0f519553fce18589629fdb3fb44b74ff18fba1f9a7f7c1dd01ad3fb65e0889112c53fae3ea89049fd30c8c49f4fe78c72069c3214fe58a4213543834eed841628ac7768a729fc7320c5364fe18a6e24fa7efc5430b4e15ca7eec09902112b3e1048ace9fb716ac2ba4fd18a8a17b42ba4fa38b4e15d27abc0691e87136c2f34f3b8a86151474d4f198a721612781c08b0e150c060468e9284170c04191820b13be26cc1f583c31e06287c78c85fb0c02182c3038a2314421d042a58f89140e16c42cf80f516e20dd45e0887d10f23d445ce896d0f153c661f583230f1a259c7ab8f3d14453c0e180820b071a3c0c2fd86010c0e288c51085450bda16a45db85e30aea06fc05a8baf01ce05ba781c55704160fac4d9897f0f1a259c4b2896d10ce1f547ea8f4314460c8c1e183eb10fa0e6c0aa814f073234f41a581ed1f45365629b894084170c0415e8d950415380e2d88e029e0303d47aa4c058a5e1612105c3230f6a301478083eb07860c2c20e88931122223c433887d167a0d2c4868f1907361e343c58b4302fa082c0d686010da61b144e389f31e0629f2780cf3b14c530162de8f011fa2259c4b2896d10fa1f547ed8c049ecf22b42334c0590ce0c8c52889cf13360fac1e18ebd069624341cd809b04163d9c6024fd18b7a0c8c7e88b970c1a0fac1e1830b0f16107436986c511262244433887d1e320d2c486839b0732026c0be820b16213f462de832314a2273c4fd8a1507d60f0c3c68bd50f162d0c52d87410a9616c45b88bc110fa3d445ce4f019e023f5c75c4fc38d2a3d6e3b985e09e033f0c5284d959e02155c18082bd0f6a3d6c6ca896712ca25b443387d51fa23f6e1f583c31e093f4643e832314c6273c4cd83eb0786107c1a5890d0736076c04d820b1f47035c3ff8f23153d365615e83010f6a0c8c7d183eb07860c2c3c6841d0bf63a6c4498bb710e636527d1ccdf14c53d6e15e83011fae3d6a7c2c5050a553d6e3da83eb06461e343c58b430c0218344e389f314c60f0c7ea8f850da6224c3f48867104631ac1a580c302b13c061f585bd0aae3d6c780878a9eb70c042de8557071a1b047e88f010a8a17b41aa878d17aa17ec7d185e1186e15d42b984db086e2ebc07380dd14ea05bc02c807f00ee3d6c3f24fd99ce2179a7e8c5ed0b7a155c7808f850f1a05142fd8c369f9f25445d78c369e933d242f04f699006035a1bdc0d319150c06180837b16ba294c4b283231ed23aac5324f6986f60c045ae8a530b7a3da2427c5210c710c061bd8fcf1fa228a45328fd713fe274c2ab896d0faa259443e896715ca219c1918f1907d60f0c75e830107360e6420e890d069601b40a781550416093406b865d109d3f5e4b687d51fab0fac7e9c3c319c53f465ae837a9f9f0dec7a1c5571e853f36323873c9f9709ec1cc4fc9829e17221bdc37b1cdd3f1e44f85ce9f832ebc2f34f498386179a5d7c18b015e03b21bdc37b06460e342fd8601175e28a453285ed186e05141f58f491f0b0c8c1e18ce307363de643e88909e931804532860714ba17ec50b85ab1f0a3d227b8c23904b13d262a285ed06aa15cc2ba8c370bc203040c580af02de10dc26d834b00fe01c41e084c5150e1e025d7c37b0c022ebc7de8a22975f17ec2f68c37028a1d344a7887d078635025cec32306960e6c1cc80cb035a2e721bdc37b1cde18044e389f3144629347bc8a6486f739bc191860d0c16181c1bd89df12fe26cc5148a1f0e9a0fec5418c6d129e25345a58bc115223b1c74c8e3b01a2312c53e834d03ce3e4a1bdc60b0c1a3d241bd8fbd14a50dee7e086070c1618342de837b07f62a0c1e18f7086f70c8c3a5894d15220fac5d78035006e0dea5d7c74b129e2f045d74fc58e9a03444a78bc11e3d3d267e189eb137e3d245294c6b86460f2c6354fc387d63e261918f889f83023404489ff1792190a77ec3291df93efe7df8a3a873b0e641ce833102b13efe51c8a1b1f7b0ca41fd8a9584722a527ddc9e50022005400988ec9f732b0c50c4fb78a8615da7dac1950285269e25688bf00aa269c0044fb3835202840ac4fb18366181453e4faf96260d2a7d6c01311cd3eae00989029f5321f41cd4ee59dca035a7d3c0990a76161a7d2c6d514d53e8e2d485b7141d1fe601180210ff2048a7d0c86b1772048a7aec53b0142161a783c82302b10d3e069834e980b0c8c7a8834b019605625e1c535019615725c9cad71061186630c8b9296cf13fc2c24ab58c3230145f043c98c162f0a15ec38d057a0f2451d898513ca2ad451785450bda20bc5828a390bf63a7a55aca1b156a28e41f58f0713ca26142fd86071462152c58285f31eba28240ee8fa3111e3e845b34fa393ca2614211841f06160f0451b8bbb0ef93e866ad8f9c9ebb27944c2854b160a2ac42f985f10e820e342d88f5d0b3e1b041948a8301ea345a7cfc0cf024d3e763658a36956b278c4db898314360fac3a4894f12aa25344ac8b4b108a2cf43ea878b0f1a14043068ab5041a085c3708c098fde29f47c98ac10ab611442278c55019231fa55acb4b177a278c4db89831ef61fbc53e87d9181228240ee841f078e0f147b980c51e7e2ad2604c11b008a30227cdc2171f331fbc53e8f991f262b027ccc0cf018a31542258c7e956b24fc328832f15693e5e3038f549f2b)) (q (ReplayFast.packedGroup 6 0x360c1aa805d005600a460b8b8b066623b44e890ab131a32344be8e61210d42ae39d90a697170d5460b873b00ba01845c58627215542a611c88e6971726441aa8c170f5e1cd485487a70a2a360c31789890f5e0c7c02f800f001a002c4e08b8b11d60f9484650a993220d54005800d001e305c3d78d83063e017c1f181c9215218bc4e08b8b211a23aa854c1c90102102260bd0a90e7601740308c172157429c2fc50a98e6a1ebc3d48ad105f6017c03084070746020c3be86eb0dde1afa6c1c7350e76003c006800b0bf6181c2fe89a5119e1ebc56887a905f6305c20383b10106143c2f44c178e6a1ebc3d48ad105f6305c39d84091b0601fc0e0877d0dee1a0c2f450a78b662cb260bc7b30e6a1cec007806115ee305c3d486ed0dd6131404181c10bd142962dc8766a1472f0c10d821301a64286228844f1531425e18588e686ab425c4d289910e760d5484fc98d063e14bc7608c12a13b073431e509b8a1a179a84bc7af0efe264439d8355131a14bc39a805d001e0034005909b1b060e8c3d489d11cc2427447580ff03ba33dc84b88e8a13b00ac01490878b7204ea6c1c73500ba003c006800b13820d4c8438d8311d5426e3d7877f0e6a1cec007800d001617ec2fe8ad10f52233c1d182fb0bc642660e08408a12f0c7c007800d0016206c43c812106ea03441f29095930a424e19988d0a12317ec3d7873500ba01843108c870c5618a4041908f0bf21dfc3bd83c100be01840ee863d120a1f5420f83e30f4e1bc435f508f8e7616a4596508d92f2003c006800b01fe0dd443b885719ee3d5429b892b105e233a6c1c9c1135626241f283c10e6a1ebc3b5831f001e00340058d83211716b44984d8383ba03fc6c1508983761ea2843c7af0ed600ac014800b210e16c44e89085827239860de81de97170e0484283df0be204740348e610e6a2e2a843cad10f520bec20481c5037604e2842c9ab0efe047455850838436193a840c38120ff03a41b2507d87820da283dc5891b9f373c32f50798cca1272282c43f0a0a11c2838c46308ca29fa7c5c3dd07be01a2583c77d0ef60f741ef8b069ed71d0452f8f6b089241c450c83831f1541de5a58d08a0e33dac3a08a5f0eae03fc224832120e2295429780d120be157c46988dd1522206c1ba8415024141c62248a05134a41bc533853720ea2924838877d0d3e411a838c3d907b641c283ac3e520e73efc1ba50719a1e01a4274877aa0df20bc2f6877f0ef60f641ed84e900d141b64a088e0a0d70f8c1dc50698a62312a833c1650bcd417e29780d1169a157a82cc43508e1404629b88329f7f25044384b4786422d1c1a44f8b8642280c4eb8a2b04720864328890712222c2c54888471cda196c1bb825708ca38ec08380ff1f7d3dae190875b0eae1d7482c8a2b1f162924808869f1ed54046515821904720c843be83c1069221a44228ad704ae417c7364f8ba0b228ac10c823906420cfc3a08a5f0eae281450189d7134a268c808877d0ef60f041ec83db070a0d246878069023621a44358a55099221145ab8d0904aa322c22783051f15404682c8a2b06421a7c80883c10fe1404682c87330eba0cfc3a08a5f0eae1cd450289a50efe419c52a89b5186a41a47218a71202229b282cc74114be1d6c3ab875d0e6a1ccc1c19058a0cf1a7c2978321145641868058b8ea0bb063c1de505986420cfc50289a5143203fc82c9067149241ac409887106ea0f8c82e8a5520c2048420a834aa0d7286482c833f140a26945a58bc106960f043be877f20d2313452a50698aee343c5d782c50779419e19083e5078641961ba8ab9957221c2831c3e514914186297886310d62c245dc85890246417e22f8043093141762bb8573175e343c82dc3b905860efa82cc0c101a215dc52a4b318e0e2cc43a550118d860e041c18a3b14562dde808823916ed415e16f81ed050d41565cf83bd05e638f2829c73720a340bc326504f8d8a1934826ccf1177a24da825c37520720fbc3f7478f8f1e362e6c58cf0a09313342295047a0161932822c32510652a5e1098a96a0870c944a0504180722a8c81e491392261c225a7c34b169e157281fc1bf022540f627e903b836629f281cc37505ca0dda81bc0c3064e0d2a73fc7391cfd40d622d8fdea067004c00a803ca06300ac017857aa05f11242b9502d8a621722815c0ad01d940a63608bbea04f03047d75025a0420e62811c0d11f5d2b7e56f834aa04307a415782889f43053c0c34021804600845598b291f4225ea80fc81b11d1407640e8fb2983b1d2c2978c1ca0372d5c42a50198a5e287a80bc2d107c140564348ac92021404e760878aa02308646cf500f990640365f18d00a0172b244184f03811a3c0a369c6d30f153dfe10c8f7ea01300e401a8588a00b1b143c54fbf8fde1f640224f4580aa232a1a7c32307960d3a776c4510d563d126e5c74b129a2cf475c42bd9dda28ec50d82bd1f7e1ed451b83eb200a17ec3008607146628c42a587410b5a166c22f86cb0f16259c5728dcaa00f0cc41cd500587d61e344b687d514360c2c21181d5083a0f141e3900312d237144b3884313c626dc4c186cb0e1614847498aa30fb6011411b8258a0070774211500186520dd47638fff8a6a02645604ffd8d5a1c227fdc2330cb53fe62f18baf0af13fde7ce87889f7f3efc776c20b1456) (ReplayFast.packedGroup 6 0x24ac2d58b2c9c8f003c006800b06aa240c7ff8b7b96f6263418f800f001a002c1aa890321722534548837518da261419983e513112dee18f800f001a002c1aa890321722534548837512ae2ee4584873b005e00ac59685790bda233c1f2853f11a20ccc4768b7b0bfa24c42d588eb03ba391a5bdc00f001a002c69d8587135725f42d589308b27003c006800b06aa240c18f8593134a1d344a68a91135626341f88375216e2dec7ff8e5896f7164c4d2800b001a003c1f8835512062dec3a650b793562634007800d00160d54481874d129a0c7c299893e9cb3164c4d2800b001a003c1f8835512061d344a68a91167a0c7c4bb8971003e31fc71c878b168638ec53e4cbd84360f341a44b7b929a2a4418f823f06e526ae007800d00160d54481874d129a2cf42c989ab1349270614e86968b271ec485c894d0b262dec39a8cbd134a1e9c3d281c90bf6003c006800b06aa240c39d805d00c23964310862901062f344e083530efe17e469d8b2d0b5625f272ccb7b0e6a32f44d287a707c60c7c548837306ea2c243d285fb12ee25c400f8991020a041c69f8585048208fc8384d3f8e7600bc015800f001a002c29b852f119e24ac2f68578997b003c006800b217225345488b3d063e25dc4b88d3f07e20dd465e83331312302c5418b43036238ec53e8e59216e24aa72cca9106e625c400f823f1f2624fa65ec59306aa32f269fc00f0016003485c894d152234fc4ac87d5167a0c7c014802d07e231cc1b988f10472260413982ff083a0f0472c4d9583ba23aa69fc31f045e34461f8837296f7003c006800b06aa240c3a58b7b134a1b0469f4b7b8d82003c006800b06aa240c39a831f0e7625dc4b8801f0dda1bac041819f0e96253c4aa894d15ae2a4432d865908be2dec3d483e3038a169468c824106ea2644082907096f7003c006800b0c56189c4c88d95119d238e0ec86428b27003c006800b0b2624ac47189a5001e0034005835512061d344a68b3d135742dc60548e391c61cd486089ab16f600ac005800f001a0d54481873500ba00a437587a50bf618a43128e611322233c29b874d1a762534688897ca183002c007800d06aa240c39a831f0f4e1ea437686eb010618ac31389911dde233a85cc00f001a002c1aa89998e92240a2c9c557001e003400583551206238c476859307820f0c468877d0d62266485c89a516cb1d2c5b2894ca17f086466650bd839242f285cc77d0d621dfc39a805f001a2f3415190b90106101c3d490bd83860eea85cc05d00c22b8c31285f896f7020c5e689c09357101c4e04593801a002c00788e311da0d54481831f0b26408c4754593801a002c00788e311da26ac4d2873500ba00ac0148b7b217224c42c981392113398484481de8b271cd42c9810f17161e9285cc00f001a002c1aa89030e6a0c7c02e802b00521d344a6895915222c243ea90b9027203d47aa85fb0f5242ee1f18374a1731cd40e6841f07c639843d44b7b80ba00ac0148d829357003c006800b06aa240c18f902312fa003c006800b06aa240c18f802b00520fc43a6894d12b22a443ea8375083e03d40e6813891c70ccc4d5898907822dec47189a5152642dc4c6800f001a002c1aa8903063e25dc4b8801f0e9a253c4a68959169621f459e8a910faa35041cc878b16863a641ba841f083a06b417181ed014205ec1568f8ea16f1cec017802b001e003400585790bda18044674a93801e003400583550f76240a471cb7b13560f0402e802b00522a4c4718e61215e25f409c8593216942be007800d00160d54481909183ba42165d3841e91c72a4c5bd800f001a002c39a831f0e7600a401687a90f4a1b0437686eb0492020c0e2859f0b4a117c23c827511c6239a549cb7b001e003400589ab07820ccc4c48735063e1cec4bb8971005600a400f806113222a4c3d487a50dda1bac3728083133213140cf81bb038a07042f48139119e23ac29b80ff06ea21c443b887d10ae0e641cd8589050a0a0c0aa9070952726445bd805d005600a400589d1152642144be4b8b8dda1bac0414a93801e0034005835512060c7c07f8a9296f70ccc4c4800f001a002c39a802b00520f8c1fd89a50f4e1ea437686eb0bf6020c3158627037a071c4c888cf027214dc3e988ea86ab2dec3da8b7b1ab60d525bdcb8b001e0034005801d16f6260433590aea11f3ce460bc83504392dee5bd8985171626ac199898907823b6a5c5c3550b5a0d545c58761182e356c4ce4c1796f62614007800d00160dfc4738b8b0ec20ccc4c483e5070223ac1aa8735063e08e41b9887515ae2f5c32d89a50d8242443d24b8b8e6a1d9c3da8b8a96f70d545bd87b5211e25f42d88c17216b01740158029028604fc08781dea11f0d542d68b7b0f6a2e2c1aa908f131a0344005800d001e2dec3da801d063e19ac473821906160d344348845214d42be02f8029005a09d413c82ed06312dee1aa8735215e2dea489c30b0472244c32d50b38b6242c61c1876aa15f002c006800f063e19ac33288e7003a08648558911171e1a7c3be83c1069221a411c8845215b0c2c12a50ab908e0c2c853c23904a9340e29780d11a0633da84fc21906163244449841c9f0b0f0c82f4d83828604fc0dc81de86ab26441aa89a50e76429c84f4c178ec22e2e017802900c212647c2849c86ab2644005800d001e))) (q (q (ReplayFast.packedGroup 6 0x20444be805d03be0184041802f005600a409d857701ea26340308bdf0016003c00683210e5e250443c894f06ea43444cc4083805600a42c7859702750186408897d211a1d0c02e81df12f2018420b83c10106425c4d085b10f5e2b443d4877f15f2394c2fc5097902225f4190802b00521d344a68a9121ba0dd2846c5ab2119105e3a1805d03be20444be832112e2003c006801f0016425c1f183ed07de434404187a90f5a240c3bb87b10d8200743a5894f12aa2f046e28ad7069234642d79031131a3d3c20b87090e160ae418044178e96255c3eb895515ae25dc4b8801f082e0c247498f6d0c8213f432c5097902225f4190909721be0dd284bc00f001a002c43988791126256420e8999001e003400585b1190e42d400e8383212d437e408897d005600a486ec0f50b5e04ea041c35300be003c006800b07c60f9446883b701061eb26e1c8731b85436e17d8410a1b30a7420283bea1af1b843c950d5827604644e881c50f51434e1f6824106e53d3e1e78f4ea19f073409d4c6587ca3192041c2f501061bbc15150958afa0c841a9800f001a002c07a8119037e0dd40e283e51e270ee446841b9805600a4005813f028606e408c4811801e0034005881112060cfc08d8389064200a401681dd0e9a25344ac8a910faa42541b98423045e0bfc7895095801600340078811120634ec84a892b2182233c2fe89310a86169c596509587da25dc4b883ef001e00340058811120634ec0ee874d12ae1f5c32184f50fd223cc1f8894f1696433c62585310c3934ae2fe8cf69023002c007800d1a5624c42d6800b001e00346958931212a2634868832121a63d841e783cd0f5e26943da801d01a21d040ee881101ea03ec07b90d50c7a17ec300859f0a96233a86ac32112ee25c400f88fd11f22414556886710e62cf43ea834d06e61b4421181e706063e3a869c00b001e003469589310e82046c19f876b0ece19ac1c250d18e820d4c02e800f001a002c1f183e507e223444d287af0f4e1ea431086290c563a2404182f5077d2046005800f001a34ac4989095131a03443a081dd06420d4c02e80610242204c4088bc115220d2c1ba83c107860f8c1f888d1134a0ee43d7877f0f5217542fc4d2b83ba003c006800b01fe433c49590c1119e14dc2fe8d2aa19f03fc0ee80d1024243364098b4b18992d360688b4d1899432e36d87eea193100c1ba81b10f19431e04d8156a18b100c07d83749a4b1d346928588a18300bc01590b98bda42de2a2857891131f24444500187f625dc4b8874d129a2cf45488bd507fe1e2c5a19000a12b16a4846c543165926264c483fb0652181c8464f1384de42a275ec8331e25396621584aa9c6f1ccc3d24d3f820e161a5efc00f001a002c298852f1cb12a4e1f48ebc87ff0ffc71b46d18da22f7a0c1c423030610724d5c4d11a11164e1aa841f0302322a1aac18519150d4e69f831f001e003400590b9129a2a44549837501ea0dcc1a98593003a1cd439d8971003e0d5412089ab0602041c07d893112fa2dee2d7859e93572a4c007800d001642e44ac87d503b6107c1e383cf21290d56007800d00160d5448190b912ae1f5c4d5898d1a7e0c7c4a68a9115260dd407a8373129e2f045a58b7b0b2600744bb8971005600a400f86430c7207340d381dd03b625f409c90c11c5e0c2c20c898106fa23b41a481e71f1e14043028b31021242dc40550c1801e003400590b9129a2a444aa8dc50b26007418f897712e2007c385870d1c76140453e90b78d562a8a69fca93001e003400590b912b21f542c9801d0612430420e49ab8e7600bc015800f001a002c59685790bda233c321863903ba17f44d54a93801a002c00783e511a20ccc47683ef07da42e44a78bc1177a25342c9801d1a7e263485b851f152542de1f889a506a61cd41f187ad0d82003c006800b2172164c85b801c952725dc4b88a7d0fde2a4a85bc9570fae25546e2870b082e190a69fc00f001a002c85c894d063e1cec596893f1a7e169c4984a93801e00340058593003a0c7c4bb8971003e2a4c35686ab127e31547c980d304260d32857c6d10c161e22549c31f12e2007c49f864f04263e4a1a9c353134a17ec5494353801e00340058593003a1ce402f90b70d3e1a8447890c506a61dec85786950d361bc4861c3a9054142be007806121850d4e86283c1001e0034005873900ba00ac01480610f36398434b8695075214342618989067a189c31083e506a60464857813912f9431639c800f00c21df43c0879b0d2a430e28685d3098542de85c89570fae17ec78d831f001e00340058593003a42e44aa8dc5129a2a44723805d1cc225643ea8b09129e227c5e08b4b0bf62dec4bb8971003e42dc184870d0a3e430420e842507ca234419990c307de077447688cf14fa1fcc1a58349103e200406b820f02ae14c43e085c70856156a861c00b0bf62dec18f897712e200ac014801f0c4e18844c881191a7e33dc2c3858512fa041c09d8a7d0fe616d4400898d0aba156c06a8429069208443e050c1801e003400583c5079a425285bc31f001e00340058593003a42e44aa8dc5129a2a4472389570fae17ec31c800f001a002c85c89570fae17ec2c9801d12e2007c1808fff83aa18f272cc9310c42233a723c3031c761c225bdc73b001e00340058b7b020a03dc498897d1c8e) (ReplayFast.packedGroup 6 0x11442278a969c5317b42a287811c5215e27bdcb2308c612bc4144f139ca637c47548f129e7f162427e85869be3193c4a48df09e273c8453e8255056a2a8a754c2371ef6196a730c0fd0b0e069c0904e53842e37c61068a9897bf14bc2af82191716113c1a68351064e0d5432787c105761f9a5d0c611172d2e2e109832506992cb607f8120954f1ec43d349d1879a086c1a849a58a6e17f42c241b582a60fa40da4305860a085c12a49998a6e26624d0cba1069526761178274933318442c3499195ca2f5a4c4c30306012616308878c93031ec43d449778a6e17f42c349718bc2165e28a8694805f1bbc31287ac805b06940d3878c80571eb438987a880530c9c4a0400f85ca003a00fc1ef03ce0d22007c2d90839003619685351281002e007800b001a165c01789030e9a25643ea802b083a0bfc4b8899d003e08bc8548029005a0d4e3348272803f003c006800b005e240c3a6894d1522165c00f89851d3225da015c01f130a0d4c015802d20f925f632184f50a4525c6007800d001600bc4818597003e26140158029005a1d344a6895915221f544b883c1083a107c17f830b039a07744c0897d06fa04e413780f5045e0de22cbc00b001e00341f288d1003e165c4c249798c86017e3828424805f00bc00f898506a600ac007800d001600b41b3836906fe0e043ae87630782239c475805f003a0c2c4bc83e307e226940ee87a9084a17ec44c4979801e0034005802f12f2422a02fc00f0016003400f898506a600ac0168367070223ac017876306d2017c4d283d7133226244c849998b5a00ba02fc02f06a600ac016801f130a0d9c3b1875d00be003c006800b13320f8c1f288d11c9a2f343d48b8b0dca0a8c0e183be9333003c005800d12f2321c4984979801e002c006801f130a0d4c015802d06ce0dfc4738239070223ac07f837910e6224c1b483c119c500be005800d001e007c4c2802f065225de2cb88d092e3007c4c28353005600b41b4459786a600ac0168cbe8107113c2ad402f803e26141a9802b001e0034005802d005e0f9465f88d0805f007c4c283530056003c006800b005a00bc4398879112625643a589a106ce0da41c083c119c623aa017c00f001a002c0418893175a2664017837281070dd407a801f130a0d4c0158029001e0034005802d06d20f0420f81cd0276365202ec5310ab900be00f898506a600ac007800d001600b41b3837f2151007e00f89a507e20174017808312da1f542cb402f805e264400f89a510e620464b38c12810700bc4c8801f1826269202ec02f1322007c4d2800f001a002c02e89030e9a37c44a6405d902216e44be401f803e0174015881112fa00a4843801f0e7e002c017811913a20714553405d8e7e01743d79088803f002c007800d005e2644408897d005600a4481874d12ae1f5c4bb801f1256020c09d81cd12f218f2041c9770016003c006801f125640c4481802f13221d344a68a9112b21f542cb83e313a242543bb87a90e662cb200fc00b001e003404189030e9a253454889590faa25dc2cb8bdf003e00bc4c8800b001e0034481874d129a2a444ac87d512ee165c4ab87d7102225f4015802901ea0dc409d89712139165e408897d06420174015802906ea03d42cb813a97bf20444be8321005600a41f68e2f2072108c07a90ce842b0f3410a4bab880a0eda58dc3cd06922636158841c92ef00bc58d83211322003c006800b12061d344a78ea913190a2e3fe83cd051525c63a6895515ae160c32f401f864200bc4c8874d129e2f047a7852f129a2a4463a895916122d2c4bb8971003e0ddc7aa85890bfa3ec4302881f02b62ce4684842915012ce606587ec963720442da897c92f317f486088ce8b2f07340ef81bb036e25e20dcc3cf03b64212041c81112fa003c006800b010624ac2da800b001e00340dc8597120506e6017881112fa0174015802900161cfc3d7908921a9020e007800d001620444be802f010606e42cb89a10706239c39f83c30f5e1d9c3328edb0039165e19f805f00ba0e341f083c307ca00bc4c8881112fa00ac014874d210a25340e68a91212a04ea041c81112fa020c3a685b91341020e408897d0b720f0c4a78bc1121a00bc4c883e5129a2a4474c81e718ea0c847a789590faa2c24297897712e2003c006801f0016240c20e82b11c5e3db43028b1a805f20444be85af102225f4017810f00ba00ac014813b1cc206ec04185a308be165c4d287a90f5a1b0459c800f001a002c3d7899892f30d4c007800d0016107c63283c11e25165e408897d005e043c005800f001a0174014802b02763984041859f0a96233c296858f8642180420bcec11815020e408897d005e043c014802b027606dc0dd81cd211a26341a9800f001a002c3a18741134a240c1f890010e9a23444ac83b90faa2eaa030c5ab1f6d00be408897d001e0034005802f211a24aa017c02f134a0fc4408806100160034007802f134a0fc402e81df102225f4190802b005204ec07a837510e221cc43c896712b21e342fd8601119e152c4cc8bbd102225f485a8321001e003400587410706166c473845f1282086479f8b0e80c315f44be832112ee25c4007800d001616c4481874d18da253459e8a911c721e2c5a18ec6805f20444be80610016003c0068321005e16c42d58903131a1d345ef8ea2805f)) (q (ReplayFast.packedGroup 6 0x3a160058e849afb002c6be4079801601e272fc00b1cbd3a0e0058e8280ef002c03b403d801600f203dc00b00f539e60058e788083002c0204d0f8016343a722c00b1c8930d60058c349777002c5dd4ab180162ac257ac00b15e901a600580689557002c5554a8780162a1a557c00b155d3df63a6894d1d7b0c847be4d95935225d46c5c0d103ba2e2c0938f950fb6011a38bc19b031e0eea1acd0a3191500fe005873b008200ec4668d950d3e362c1ac8ebd0b66240c01f801d0e92253c5de8e7b0af2125c3dc87170efd00fe00580411d7a0d642d989031b2a1a7c01d803f0e92253c5de8e7b092e139484a4ebd86b216cc0058735007a010475e835912061d244ab8bb91b161cec2da848511d632dc2bc43598016362c6ca869f0e76010401d88cd0aea15cc22484e9213a2eec543801d06b223c43bf90950936424c48190b59666320a849c00b0e6a1cec73c893100ee00f401d87af0cd61d840ef88f511ce050436586070f1e424c076509d8016365439d8d8b0ae613a422485750d3e010401d80e7032e23ac3bf909509361c5400e864d12222b243ea89550e92240c3d7866b11ea239c18583f1200542560058d9500f61c5c295508b8c221e227abc5b501d93c465de864c9cf71124326403f80161bf46c58d950e7600fc03c803b119a1dfc1e082d106b20d5c5438aaf11da08ac84b819711a242542bc8f47090a09cc473435985a21cec35f8d3708b615cc2bc85b506b203b26c5c00b0e6a0c7c01e80410bda233c58a89310a6e362c53d89029b17002c6ca8773119a1de461a801d0bda00f40208735162a39ec46789310bfa17dc72188f10d3e01e403d85b30ece19ac37b88e70d862b4447a8d8b172d36560058735007a01046ca8ebd962a24c26cac00b1e22240c75e8f570e92255c3eb807b0bea14ac2f688cf007a010401d85fd0c7a07348458d951fb316d409d4f119e223f644984f1180161cd439d8f109fb3002c7ab85f700ee17d40ef807b1d7a14ac2f688cf003a00f4020803b0bfa422c2d9849b0cd6239c185813b11d6077431e89050faa109480183c107e21df43d788f49eaf1dec3c08f570f5e002c47a873b00ee00f446685b30aea15cc0cb835908b601a40ef88ed01da0f6470c820b11a13d5e00580790f0242747ab8ebd003a1cec39c807b12063f642bc84490e92253c5de90a90d36320c47850a989b6130a84ec2c32185425e1648318a12b1cec2ba8fd9962642727abc00b00ee1e0484a877b1d7a1cec46690970f5e240c3a4894f178242742bc8f57067a3e2c1ef84db1fb13d5e005873b07b20eac1ed8f56a13b0f0418f80c106b20d2c476509780161cd439d807700f61edc31a8f118b5239e275ec00b0e6a01dc01e804100f63af43bd878119c21ed41e088f512060fc478890950c6a2df484888eaa12b1cec2f18ae9211b06340b74f1191ea0fc472e88ce9d7b002c46687350e7601dc01e804100f600c4464888d1a1e17b415588cf1d7a30d466e87b511ea18cc48186010b4a24c429b874d129e25344ab889f167a1f5c2e485c50f1a0f2431c863d0356132c1f9817b15493af6005807b0bea17b426188cf119a343c39a831f0e761ce403b803d008200c4464888d07820f6416188d10d3623c475e88f50c6618041f585a5126214dc5ea896510fa227c7884ebd801601ec2fa85ed09861ce44668d0f05861a6c47883d911a20f0439a873b007a010475e8c870b4a2df448185fb1a7623aa75ec00b119e1cd418f8031119222344988e7b0a6e17f44c083e31d79422e0cc85f90ae215bc24a508985820a82843c6bd0ef941f60c7817096d30c845b4503b89ea40ea73fc5310c022c7a1abc35712061d44005894d152225546e2894f177a1ac400e83571206233454381790d3e00c4464888d1cfe2cc43848cf11e96147c181830918aa1fac83e883b128a412a73fc00b1cfe0d5c48186b1003a2334543869f0e9625643ea89571772253c5a58bbd07be05e401888c9111a193c366820906d2030407280eb11d624ac0ee8c7b0d9e048407d8f729cff002c1ab8903119a2a1c358801d0d6e1a7c19988d11cfe372c47a4e7f80160ccc4688735063e01dc03c807b00622324446840907ca1d2c4a78955129a2ef46e28a911612391c1b9837520fa1b0473f87ad098617ec31086cd0cae24c43268585085a36b283ec00b0e9625546e28179007a00ec018888d16621c24678830911ce0c0407d810711d624c41be80e50b5e04fa1abc00b119a2a1c1ef86b10d6e1ae40208079007601ec1ab87af0efe17dc55881991256117429588cf185e14c4818831f066639fc3608941122a125c32d866b215140c61b2836906fe089a1abc00b007e233454383df0d621adc35c807900760c641ab907d06c640c4113507d80160f7c020803b00f60dfc113836901d6066422e877f0ec60d6e295849486af002c34f86b1003a1ae44668a8711ea0f7c03c807b0e760c7c39a833306b623441ab838106fe23ac473907d0efe2ac44678c2f0c0239fc360878ea0fb002c3b987631cf215d4498892b0c0e14bc6d9435b801623d418f803f07e21ac400e86b900f20c644668a8707be1a7c01d907d018203941ad88eb04de0774473830b2006224c3df881510e6049c1b9824f0c9d41f6005803f00762724818c66b04ed400630d83f50f213ede3038638952f) (ReplayFast.packedGroup 6 0x38a6038807300ea38a44fa827d0e6e15e42b98c570c8e191446680e31f7603744ee8681140203043a4894f17822e2c4ab8bb9129a2c244aa8ad7015a025c4d4808512ea44b42d389f10a6e39842fe858520e2118c54f87d9225e310489186e1140944be3408a010e92255c5dc866d0496011c5f4512d9c5209f403880751fbe18ba714c27d0e6e15e42b98c570c8e191446680dd13ba1a04500807500e601c40718fbb0e9225643ea894f178202bc39c85e70d0e1a4c714878106460f044f483bf22570f8c671512782da0ef25b1cb6300b944962248095011e110424a51238e6e1cc44d4808512ea196432d845f0b4a27c429b8b1d08c639843348f2113c1448639b8aca9e8b09241374dc98302367e7a28522991323142914bb58bf617f48934681976a16cc34089fd176a0254047805b1bae16b43328c890882125a627c68d0bc11a0662789e50dfa0474398807300e2016402d8d9f0ef61dfc35f868107ae372450284090f4d372662789e5023a367c3bf83d713d21dec34f8093011e1b2c541896712d22b946e28bd719e208bc4f0866b06fe09da6cfcd9f13e22ed404a808f00b61d7c3d78a050c0e2e5c4b38ae517b6117c2d98dd7092d367e2d68bb4989f2ed46278d9f0b5a37226cfc9f901b2367a6e4cc4f0c8a2ed408e85b3191219ac3af89e1171e1a7c3bd4c4f976a243c5ab85b3189e27b269cc3c106a12ed639b811d1a7227b42b9843b224227f42ba8449176a0254047807300e201d48918647119a038c7dd87af140a311c5cb89670f7e2b943288bdb04323722891cbb513f2377489089fd0d861a8408e8095011e311c680896712d22b946e28bdb19e2372622f8dc8a2431ed45da51198c66167a69cc095011e016c2ab8dd71a7241e44fe505383ba368269cc05b0aae375c5da811d1a7237763d78a049a73311c69c8ad712d22e5a6ebc43b08b934e604a808f1bae1252623c7370e6201cc038807500b617ec30389f10b36167c3008c47088227d426285e30c8e02d44664c478e6e311a686c16d0bcd342e5728cce976b342c50287310ed61d9c08e873700e601c403a8bb513fa1b2c3bf877b07821a7c6ee8fbb1a1a27b42ba905301822444335886d1a722782686c07500e601c439887670ed62ed44fe811d0ef61a7c6858a050d96016402d86bf1bba3eec3228095011e155c22e866b092a278422f8b8f17ce2f6a5dac7311769342e39887671a1a342a817c72d0ab937761bf8ddc9a1b1bf4398811d00e601c402c805b0efe1dec35f86810f4e334c08e877f0e621dec02c86fd00b61d9c35f86810f4e0f8c34f83c100e601c403a8fbb213e34326dccc870eb227c26bac329172535664a08871158d261629b8ec1130902e605c81189a630244047807114eb050c0a080ad023115ae13e86070e922534584895515ae253c5e08b4b177a15f403a8071010a01cc4ba874714ea27746dc856b205e15d406080e91f7635645c5912308c6119469884491aea194410c89e115ba44626acc749129a2c244a78bbd012a024c2c58bbf1a621b0436584491ab227f22b5c091011e14b484a85871a6203d42b58fd8a05f40bc32891210f0a15f410c89e11aea19a43db512396122cf44d4808512ea16142c5865f220e14ec29c82e70dbe2f543e081af0fe529d63a4894d1612253c5a587850afa01c403a86351b72448c892902f02361d244a78bbd00e601c403a864d0ca21a7c07c8a7513e944a6291864094eb016402d8781186e29d41eb8bae81f31d244a68b09167a253c4d4808512ea14dc4c289991b7a25042c282e901fa03e40f590709b7327b429785851b7234c2893c5e113e944962ba91238e9225345848b3d13520214039807112ea01d429685490a8a151c84a8587119a27d407e80f903ca26146de82e920e144864f2911f81d215d288ec49b20b2127288dc471088210f434a51198e96255456b8bd70cd227f2702c3d71c09445e3508674a22b29246978a42a2270a7c34d510d86ce0d8c0cb910ca2230ccc1b1910f87a60f54034510d85a201a2499c7cb1265442e14e83b705f61a5a369c2db0da5442639a83b9077e066c1618068a20f2c2c32c510586fe0e040255103864e2a62880c04b092d43fe81690fd913a25aa87dc5430b5215ca87cc4eb033601a277bc53d1ded43de199907ea1eb06240b850f3865e2502878c6010e92253c4a689571b7a2dbc44f8b3d0fae1144816878d079218e40d582e9151143be1ec877ca1db1dfc3bd83db177543ae54383df0efd43a63df8650a1cf1e2c5a1802d05ba29f2872c027004a1952871c00d06561f02870c7350e761eb42d281c50225437e07180eb02e1426e2a2909b186d43760698f1b17ea322a45dc4ad1176208a475c9dd0026005400888eaa1ab0c843b250d186420dca867c5211f6d141624e85050931430e0cb80eca1831b0c51a50a3943628dc76d8a2c9983330451f509d84fa07743a889590faa33cc20f4cb9889232e42bc4f1988523c6284ac07300e201d429685450b0a17f44fa4d9d889201cc0388075212a03042bc85451b3a27d284ac75112ae2ee40ee81210b0634ea849c4491fbd3df634f87010f020f042124b078ea2255c5dc894f17822d2c1258d9513ba16bc7be89f08017002c583506f801641ba7c5c00b1f1540ce00590329c87002c7214b0580162c127a6c00b1e99))))) (q (q (q (ReplayFast.packedGroup 6 0x23c24e849508be166432c865f045e01743c083c1189e31e411c89e104de19a410489fd199a2da438089e507820f5c4b189e898f327741e0868103ba107c1f289e907ae0e22627c3c101f227b44d48091011e0214039807100ae25d403a814102760304663835d1f7603c478d834b012e1cb454b855e80bb1a0450080f913da1d244aa8ad700b6375c04a808f092a117c32f8659188e1ca42cc8441093a253c5e08bbd13520244042807300e225d403a869f0c9a193c22781e700ba27740a0813b189e192446686b1012e036c3368a9f1f76092c41a821b152e25147a74c4f81f209f402c805700b6005c32380f10d7e0d7438a877e80bb1a0450080f913da1d244a78bbd0d3e193c0f3864d089e11445a5872900e601c402c807500b6313c32389f90d7e1b543348a0513c2188410b89f5191e0172627c681140203e44f68749129e2ef434f864f03ce193422782e712ae2ee44d4808512ea192446686b1012e27f43368c7f0d9a092c3ed8a7d008e03ec0e98124988f313c6234c6183a618f2627c68114021cc439487370b36117c07c80950e92255456b865f0cb2016c6eb808f093a11042cf810d119a08e432389e113f219a436189fc988f27743408a011a76238e6278681140203e44f68749129a2a444aa8ad7129e2ef463c88e30c9a113c6308c471f36079c0f58376988f140436080f913da113c2fd805b1bae09f43988095011e0214039807112ea01d424a8c47224a117c502865f0f4a1eb43d889fd0d8627e43238409119a448404b89f50c062a027cdc95515ae318428089590faa17ec394857d04fa1cdc4d4808500e601c44ba807501b2191c32288cd012e31fc3e088ad08ce197c17387f30c063e6c4fa86870bc131862fd87290afa1cdc39889a912ea196432d845f09fa119c0f3859b115a036463f86470c8a025c46648e398f21a0450080f913da1d244ac87d512aa2b5c4a78b4b0bf61ca439b8731135202144ba869f0572238c32c865b08be13f40f3859b0b5e27747cd82411f31238e13e869f18f20ae43258681140203e44f68749129e2d2c4d48095012602144ba86c10a02238c02886ab13fa156c3928ce10cd214d450289e10c1a1b841068f8e91c7140463c864b0d02280407c89ed0e9225643ea89570fae255456b894f169617ec394857d0e6e1cc4630865f08be166c47188ad08ce10c42ad4c798d02280407c89ed0e9225643ea89570fae255456b85fb0e5215f439b8731166a3334228844f18f2197c32d845f09fa119c2cd88e3115931e63408a01199a1a7c07c89ed166a113c2288c4f0e9225643ea89570fae2ee44aa8ad70bf61ca42be87370e6226a4042897518c2196422f84fd08ce166c45988af0b5e1f844ee8f9b0fe608f411b8009008e31e27cdc27d0f020f040d981a7083d31861738c610366069c7cd860d14093e6e13e869f0f020f0467089fd1c531c042104c618a021b0413e869f0f020f042fd87311352021453e88e3188e281467087ad13fa0f8c380841c91c709f434f8781078216bc4ee88e313fa3384502878719c5238e04289750dfe1ab44718aa2989f1a0450080f913da1d244aa8ad7129e2d2c2fd87290e6e1cc407a81b10b3e169422f84790cb2197c2d7850105ce27746278b35089e3182627c22f01f227b43408a011352024c047808512ea08240f382731f362782394c075151a03e402d8dd7012a023c24b872909292a3622084708e531a0450080f913da27c43a4894f16961ca45468c4f13ca38a468450f383ce0872714ca8d04fa1a7c3c083c10d02280407c89ed13e21d244ac87d507ae27a41f2841d056a253c5a585930a5e38a419889409c5303e44f6844f08a209f434f878107ae27a43408a0113e21d244a7852f135202144ba87e721e61f02627c27d0d3e1e041e086811402313c5b44de9856a1072627c681140203e44f68749129e2d2c3258d08951b1a0450080f913da27c43a4894f16962ef44d4808500e601c44ba80750c9a193c228844f151a0d647dd4a8d81b2191c32288cd012e08243408a0101f227b44f8874912b21f544a78b4b135202144ba8a8d13c219b47298c411bd2164a546c68101f2024c047826f06fa16ea394c073040209222b5c69f0e021e041e0841c81f31a04500827d0e6e01cc03880751c52112421d80f90aea03042b58647119a038c7dd874b129e2ef45e0864d0d3e1e041e08d1a8ad727e407c8e2908920254047856b0936117c39489fd0d86271635087cc8e531a0450080f9012a023c24d845f151a02540498cc90cb2281436087b10e5115ae2b589f113f21cdc13e80f90aea38a4224868114021cc42398b150b3602b4627866913c22ccc07c8e29089209f403880750c9a194434f82190f0233844f2863307ae27122b5c9f901f238a42248681140209f42b58a05189e3384629c69f1891313e3408a01216a27f207cce2908921a0450080f901b22cd207cc681140238a42d389f10b6a2774242844904fa1cdc04a809300e601c403a8749129e25345de8b3d0c9a194434f8c53140a18d43038b9701f227f44fa8c4f0e49314e13e8681140238a42248749129e2ef4326869f0f020f04328820912b21f544aa8ad70b6a27742428093011e31044fe81dd1efa109432d830b045e314a714c27d0e6e025404780750af215cc62b86451c52125c730cfdf08e1) (q (ReplayFast.packedGroup 6 0x11247308494849f09f44f681d313fa1c94502876f14021d3c4ab8bb912aa2b5c62089f9193a025404789630c9e193406c8449089e127424a866908be278432f8949041a093c6478be892c71c94502869f19c11dbe3928a05188236e42cac6651be510fe1bf8e2283a71c94502827d03a628043d7877b087e1a7c3928a0500e601c403a8fbb171e193c32689e1041216543b78093011e19ac139476f88921c94502873f012a023c03980750492098400d87670b5a11c424b45958e7e388a21fc1dd0e4a281413e87af0ef61dfc1e0869f0e7e01cc03883d713d2334c19483e50f4e107c3608893112a21cc6e28ac719e227c44f0837f0edd074e3a489590faa255456b827d03a610fc0ee85950cb2258c34f878107820f5c6bd841e92c72d84326459583a61d244ac87d5129a2c2413e81dd1efa19342248b610b2910fe3a489590faa09f4039807100ea3eec21f896303ba3df24b1c07500e601c47dd843f03a61d244a68b0912aa2b5c13e864d12c6197c5b0cd9d212627c24b1c44904fa195c2cad0951fbe32e44f8443f83a6155c3a489571772255456b8dc5135202144ba865b0cb23d2c21f864f0c9a1c1c3849147043610a428f82d908a6228c4548a9f0fde01540808c80887f1d244aa8dc51e962b5c32c865b12b21f544ab87d7177209f404289750d3e1ab43c083c103ba16640078ce320820dc464041d380e601c403a89ed087e1b042ca8fbb03a61a7c4b141d38e92255456b865b1b8a1c1c384851f05b2074a4b1c749129e2f045a5827d19e6034407c864b06a116563a4843f0d8225643ea89570fae09f419f85950d3e1e041e081dd12f1233638286428b2b1d244aa8ad70cb2117c32d89ed1b8a1d1c08d8095011e193c32687070e12451c224844f0a3e0ac4126821d092a20d42dd88ab0afa119a21fc74912b21f543a38725140a09f408d805d012a023c02b843f0b2a2794466864f0c9a082422484950b762d843a18963175231e439e833721c217ec69d4ba987821dd489587a692c70174039805900ea016c3c086970d2a0f5c150801b0c62152c26148cd84fa1a7c3c083d713d20f9484e45958e92253c5e089ed087e255c5dc8b4b0b2a2e3c6ca459593da1d244ab8bb9129e2f045a587470dfa017404a808f0d3e1a844fc86951872125c336824b1b2910fe4f68749129a2c244aa8ad70e4a281413e805d00e601c403a805b08be197c32c82e70d9a1b0c4fc843f08d616547dd81d30d3e1a5c34a84c30c42152c89041d38e92253c5e080d11716255c5dc8b4b135202144ba8b8f0c9e086c7ca8f990fb6074c4b145958e4a1654502443f93e214bc21f459580ba01cc038807500b61d0c2358ba90e7a152c2a78595098623343d68afd081110fe22f807300e201d44f884710b0a10fc21e8bb4a297151c22b914aa29b0c841bb514b8ae6315c2bc51498c5e38da84ac543212a27c2890d1210bc5451e0f3864ea28b1a8438451438d4233328a0c60b17c144fe1908ac6a27b0064076513b987e1e4289cc2b50576109289bc4d30c8544d6159830ca2670fd43c651318fb601126f1c22d040d1c9639289e11bc62b3a72dc6ad18a92b3e1f88ace9bc7396c4b38bad0e96280436589fd0f6a378a72dc07100e601d47cd89f50d821c944f083f10f0a104402e86cb0daa08e44fe89f91bc61ac43da86950d2e2804260874b2242253454890d11d3227945c689e897ff1b1472d8cf0959f1e2c68589668e4b2ffc4fe8acf0d821b544fc86690e49448603880572242005c14f816ea24301cc02c88cd02da0a827cdc60118151c9604a80930d621c92567cacf1b0e2802567c3f1159e1e2a698c6b10ef52b3e5ff89fd0cce0fc4049808f00e6259c56789e506fe09e413b822104912b3e4398867023a024c047832121a234c47cd822f13da27c41398acf12a13e6e049808f06424344563822f13ba0e0c13b4d3190e6219c049808f06424344117827304ee08241c18d4313b92ffe1f880950126023c5ff86cb1b0e28043a089f10c0e1e444b38ae517b62f5c22f822f0cd6126c3ae827697ff34c45ff8a009a6344c46988f9b13ba0e0c2d88ba522413e6e698913113da0fc44d4808512ea07747cd860d226a224c47e841f08460acc18186431d260f3c899513590ce2054556824b1b2a44ce33585ad169227927cdc1dd04960fc40428975172e259c4b5896d0f7e21cc3eb87d51e36190420f84230a42147c15987051f361f9c8628839128934c689889ed13e2181c2978d3113ba33dc408cbd9102134c61c185b91a6144c608e83f100ba0254047807300e2015c03a85b3174a19ac7dd849b0eda0c8422f838313ba44c44f8854312a203b4058873ca263181c5638cf91d1544be060834b01d22792896c07500b615142a4854709862bf446651258f1a448e0d78586a243024404780570286050405680f09f3726a404289751b6b0c0c6da4d7f8a5e2dba6b8c5510e79331e873841e96cf14045b3461996122cf430c4acb8aa62b2a652c3f30dc21e2a63cc73b0a9e03bc1b44c4f89ea14043834c4787e22b1a5f9c4c10bc1258e023812691c70c2c394cd7108391a061eb8ca48b33017c320405d8d02280402e88e30e5216bc6bf40f9a04603445f9405d8d02280407c874912b21f544ab87d712aa2b5c4a78bc11696311c471872900b6375c13e80950126) (ReplayFast.packedGroup 6 0x422240cc0b5207d1fc602b8bca8eb3004c7a647258242159640d88dc8aab0fec74c41d383ba03fc5e28120823b075463e40b9979e3eda04ac7430123150c39e408f802e03b2042c0f51f2d01d62aa873c80e70fc45818c0a80e303a41be836680bb25440568bb680b70fc486840598706379202bc725140a016c3d78725140a016c39f81d313ba016462080571b72308202bc05b0e4a281402c8c8713e2310402b873f00ba1cf40e989dd0122023c03880730eb202e409d407380b61c945028059190e310408e877b00ae1cfc02e873d00e201d462b8d150ece1514387914880b3016c3928a05023a1dfc1e080570e7e017439e805903a62774039807100ea27f404a8fbb0aca345404285450a861dac31783830f5227841f1909e8acb01d4039807113fa02547dd805b0e4a281408e877f0782016439f856513c2086464888931272238a2b2c725140a016c02b873f00ba1cf40e989dd0122023c03883830ed604e42d880b8812b1c94502805b0e7e074c4ee80938b72308202cc05b023a1a7c3bd805b0e4a377202bc0570e4a281402d873f03a6277402c87af184101660e989dd0b72016a02bc05b023a1c9450287af0efe0f043bd869f00ea01cc0388fbb063e016402b83e1067208ac04987f113c1024e02d81d313ba024c047807307063d12042c5651a29016e02d8059103202141f183e513d202544f283d71c0a0ccc1b1827d83ee089a04ac725140a02543d889fd103227841858a010e9225544228219214d021640c89e11402016c3a4894d1522253c5e081d313ba0244047807300e201d40428fbb064208641ba8da7069902163928a05012a28043a489590faa1ec44fe881913c20c2c20e83c118e2016c4a68a9112aa37144a78b4b04fa074c4ee89a9010a01644e48781018203a434f89ed1bda33c427b855d19161cb429a8ec69033280402d8749129a2a444a78bbd103227a458c822f11120dcc868831f13f2279410483d706c5222640c89e900b625d44f283d7066622241b149758e4a281404a83ef07da2c641178a0100b61d244a68a9112aa37144a78bc10f6227f413e81d313ba26a4048808f010a25d4190837701ea04e406089d106960f041e784131d26351c3c04b19903227a402d8a010e92253c5de8093011e01cc038805900ea09bc10489f916320f8c4448fbb0456250c5b483391c5522261048a010e92253c5de827d111127e613e832113f12ea61eb87809633023c049805b04de082440c89e914021d244a68a91129e2f045de827d03a62774048837501ea04e4060834d13f32794444c3d704b12066500805b0e922534548894f17822ef413e81d313ba024c048808f07ca0ca41b98375045e03d41378139041231744f2836104b331643c0405b94021c9450280950e922534548894f17821ec44fe827d03a62774048808f00e601c403a805b13d20ca41f2837306ea03d412c89e106fa3eec1e1834b018204ec40c81d313ba16d44f6425992b21f544aa8dc5135202144ba8ff3061608d41e083c5078e31c43c08e931bdd016e1c68a010e4a281404a874912b21f544aa88451b8a1ec44fe827d03a627744d4808500b627941be83d713c21e04185869f0e1a1c2427b852118e222243f782390fb2011412c48898e4a281404a87b113fa0c2c4ac87d512aa2114042897507da08d420e8183060a0e1e44483d080b728043a4894f17820c8402d89ed1e9e0e1c4fc8bb4960f2c6424a49f986421c94502809514021d244a78bc11e9e2534548895515ae1ec44fe81d313ba26a4048808f010a25d435586ad13f21f9c62a80c1019604ec07a8377209608fc36687c108c3118432c4387867e0e1c40ccb071401016e1908a010e92253c5e0827d03a6277402d83c1225e16d4048808f00e22ea202dca010e92253c5de805b03a6206202dc059012a1c9450287b100b609f43c086bf03a6277402e8c810f321e7489685730aea1cf406e8339075e00fc21b869c990309f43c08c810e76151468e83b899031a7c13e905098a316d42ba4b2f853e1a5a4d0c0e906d103662a58b2e812b280403a807300e203647dd827d03a62774048808f06421d2c4a78bc1134202544f685b517533f642ba85490a86046204ac07500e601c47dd809513fa1d2c4a78bc1064209f44d4808512ea3d3c628878307822da41a5821b04262ea43558c551e722502628c3210e96253c5e08f4f0d3e2ed64fc8ba9935202144ba80cb1e222a5c66649f99e9e26a40428975171627447bb49a180ea01cc0388fbb04fa03044d040d9812a27f413e877f07820f5c4f480d913c2074c4ee837d13d2024c0478751129a2a444fc836104de2d861178c5e93f302440e989dd06fa38744b1c0f50edf0f9465040d98e9625643ea8ff2812b1c945028c4104fa02540478749129e25545de8ad70ef61a7c326864f0892036424a8d450939074e13e876f03a624443ea877f0782077420f896307ae35ea4b1c76f0e4a28140e98ac912aa1d24500873f12221f540ee827d0efe0f0420f83e30f5217ec21282db10da01cc03880751f7635e40e9891110da40dc4838b09135202144ba821306420fbc1a580c101a227b44a889f120e23a2a3b7c1d3159225543928a050f5e3142127c41f084a0b6c18641d3849e074c4fe827d0e4a2814620914b0f621dec34f8095011e01d4327864d01b2))) (q (q (ReplayFast.packedGroup 6 0x309a77ac4a3154939a603f8e689d133a243a6894d167a3bd28c2cf3b0f193bd62a18a5f0a8a295c2a4854712621cec39b8e9b16e61e241f186c11afa3bd2744ce8922ff1ec48c18c3522f70f646874e898a8645ec3a6895515ae15242a389310a8a1cec39b8a5b1d121a7c3508a590d2e26a436086ef185e196c3ce822f076e381410383c1146208245b44e898a86296c8bd873b0e9a25546e28bad0a8a270c4c785490e6645fc1db83bf1c0a0f041ed83d9028a28c40348e8902e2343c3d6819f0d821c1c384830906060c0422d81db0fea0304066857b0b6a283a8bfc54314b645ec3a689590faa253454889551b8a253c44f8bc1177a15242a3893113de270c4c783e3080e101400984ef22fe0f041ed83d707b2107c20e806914620c2c18484c906420d2c1ba818103463c828bfc5430a92151c49884070e76151452b852d22de0ef43c0877f028a05c469b879d15fa127c2e6517b8a8645ec52f85490a8e24c414f8a59052609ec3a6894f1242343c8c18a5b22fe2bea8c1c7b121d945fe2a185490a8e24c414f8a590e9a25342a28a570a5a24fc1498d0f22f6297c13d894f12421d1c0f289ef1386263c8bf8321065a28c41eb8ba923061dfc34f85010f6219f452d84a90d92180c53f51838a8628842a48547126207dc39d83d706c60df469d8a0ea2ff150c2a4854712620a7c52c81f70e76092c8bf83a5064228c48c0c3631ac60da28bfc6c10e661e9c3d8917d8d86296a8bdc5430a92151c498829f14b21d344a68b3d0daa1e1479d87889bd30aec6f4498d856e2632842c32b0462344205ec5b50ae6116c2ba86f5055602f422b88ed01ce11240a28a2d02ea05bc7388b0500fe01f42f087e50c8e2a1c14a87810d2e0f048428a390f6a1ebc37c50858d8207944f1898322f628ec3728a370e922cd476d83e512aa08748428dc51076076c7a587eaa2f72a0c8bcc96510fa35028bbc17100d207048bac3d905260eda05ec0bd21f145ce37386e9002145c68b886450c8e239a8b8c6950d360bd43738faca1f30374628405780ae43e2882c0572209442602b9108a21b015c886511180ae4442880c057220143b602b90ec8017015c005506f80ae41ba7c5c0571f15390e02b8e42960b015c582482f80ae20ba742c0571d0935f602b8d7c9d07015c741401380ae004a008c0570021005602b80149a1f015c6874e4580ae39123dcc0570f7130d602b8c349777015c5dd4ab180ae2ac257ac05715e9012e02b804a95f3015c57c406980ae01a2555c05715552a1e02b8a86955f015c557516f877a0edc8b6c1c120f945ae2998535150145a610d864f05760d228b3c6b10d31459602b85ef0bd601a28b1c73b0a8e15241b3822100794586166822aa2bf015c7c5877d22bb0b3c1b44fab80ae00547d5490980ae18943138908a2b717ec2fe88d70f51456663f8aa3064a08528abc73709d213ac2bc515587e229c28a9c3f106e9454666d8ad906e9453e2a78112a21f015c887514b85a20b3c1b54d9f8c723c6c6cf514980ae2a1c34b513b8b3616942d78112a25f015c2a88069156212d42f0512d80ae0f6c1ec83a700d22ac425c85e49f5b015c00a8faca243143c889c54b0bd203642f090f3831e3472878d0eb0b3e150c2a780eea1d702b408950e1880a0edc17a87ac9c93072472450c790de1942860c2390432194448389111522211c436837304aa104c1a4509d8f22425661f865aa1271b2c89d8bd6a113015c008801506ad41c634d869505ea0a827fec3091ff9414602b80130022005446850498d2a412434c504f87ca36b2825c8011015412632382f3054140fe02b85f10be63e2c721503d80ae43ac3bd503b8a1610f426147ed803612f4151414b954631fc064814b0fd940de19d833911d92c8607a811114623e5c5908a82a06736f429886cb21e134760df8d1c9eef07247bb4f9982ca0ef27bec46d0b350e461c885c8979719a45e54f778382178a7b5cb231b593d7628f87069d630a147584f4d847243ca790cc550fce1fbc41c89451c8d3b4602485ba9d2b17342e281ad218d3a4e37587a49d1709ec169431186221c9a740c52f19893986088807684d3015c134804a9ca703fc504410b821601da715c1d50601388e4a089650f2537be51d8ddd8daa28d26dcc6d5159d369e21a8c2c9b3b0ca45164d9589ba13126bdc2191439351e0e284089a8b17a42f0818f02dd347605a816e9883015c3d48c410f49345602b80112065340e8608a3689b3140c26c852a99a7073470c4cb99726336a600c1dd1802312a650c0d11951323e0ef81e10322012409f428b864214bc86a872f10622504640846508c621b456b88e107ca0fb41f78f550fe601bc0828add0f82214432d82130d860a2c1a44c818a5e1d94397846508c621e46d64c7d85f61bda63cc32101fe03440ee8ac71932048255ccab9158d316624c849b09c2117262bc2ef04ed31060e28af8979f112424c4bcb809209da5e2c2f90eb3015c3ac4a01a01228025dac6a1209d082e19f820a9633150c63c4a978642340a502c6a921051bd602b818b00d11bce37980810de928067ae8ed093fb009472949f9804a2a5a4f8c03920e1082e3c2820a93db00dc79049b98e7226e24f4c5471d29279628a8e8093c3023481d49dd807240f24d4c647222525d6215904891c71cfc7b5488983ee) (ReplayFast.packedGroup 6 0x17a42058551003600643cf87a30efa377e7c58ddea46b243c5648b5712aa3d0e3a48a531a122972258c18f038205ba207d10f06d10e9e258840f0a8a1e041ec83db074e3d0c03452298cca1be28fbc1c100ee154c2f149e58a8a178c8fd9228896312c48fb89e5249a1514242857523f648d461b5279949228ec56fc74b06462b7a4f2cc39246249dc4d692550bc2279428a8dd700ce41224d6cc39135a00542f3845d0e6e019c838527785f63a5c8244c3f987e3c9293acacb24bb49742f0527380221434686c5531a1949c68de8d7f1255359e19b8d66a4df16942cd85b11031445688a8a1ca4db2924194923aa4d7406c6845269948e28e4191839a8ff31fe44bd5267a43628fc67b8a0a9f533ea44a74d138646344a932c2bd1491498e5958986a4bf089490651f7881e47dc25891e302da49741d8924d24be104422b8078a4c31b543c9525f8a8a178420292570f46005466c525d8fca10dc03d4d7b9af628b292dcc1100f149665218a47216a2912925c37d06c947de20791e3038247ec2a29228881f103c61c91f70ef61e7c92592310821494e008801ca497103c61c84b123ea492a91bc7530e79103e61c92310962494c2078c392462495c4d69236a4af18942f092558aa2154c03d49ad802a00444d6845ca4a730e425891f50bc248d691a840aa4a342343c0524f94d6320c537523994da320c53851fb815e48ba8fac5510aa601e23c1c5a10c6912c62588783249a004c91c91fb0f0647d48f151fb89621e0c92691fb002549360e481c1186d47ee8fd92398c8e48f28fdc07d0f06151400b91e3245e48a26f1c405080e004a3c1d239067212c400d844908ba30e40328067090a12248fb81c900261fc414c87830cd62ea49268de28f070724009840505321fc42fd89a90672005c5d480f1249a081c104822d04ce19a43c18119027e47ec8f7924f24a21d3452e8a170a5e0c846d95251929e2ef432847838a96179c3db83a70f05493e9248a72a49b1cdc925c781074e179a924ca6d216a29c2923cc3f1a5d49165278a51143e1b145675243857a1d2c52352418f1a1e2c365920aa47f291c51e9023141548f617d82f30d2d48ee5158a9514e548e600d845d187248c4032840b002e05bc91bc5e5246b1e7c3bd52338d420ca48235231839207042f2522f831605ba916cb3d1e4948ae1108206a45312142ba522783fe1cf2258c4b1244b020403f8408828304fc0a0819101e1488e7c48a38a443291451b8f891429487e528852f14b52e165288a37170a285290ec54b1b81486e51f852f1479486624284730b35485e31285e4a42b28d410c8a24a42729cc5b78a54a42328ec5398a2b241f086459a4e9f86fe3a7a906c37f06c5430619090c0a41729c43038a5aa41329c46a98a68a40f091c10344b18962480a902c60714b9480e040807f082148063db877aa3ff1d1439e51fd86c60da41be80eea3f72954527900f14a147e652d8c8314b112c631291f7096246328fbc5e523eb0e9c3c051f386422a528f8c871129e1d2450b913f14b947be51c8a37216a28d28f6c3db00d147ae54083729f33443c7cc51e9837e02d408c4bf38432095a1fcc55117e50fde1fb83f914f9479e11b91e58db2196a8e0c0132381421e1ee9086997f0ccc65f51e38a8a426c3f285e6a3c346c41b45027a04e15e28efcd090ab614c452b51dd80fa01fc37b51db866224fa8ecc73906cd475e12c91d58b56447a1b5c22506d5474e07480609c5738ac2114ec5829e3b128e8cc39092d473e3d8919ea39b2d2c2ad4aa78dda2a9a7bec5a71ef9472e430824ea39315dc4da80eca38f081471e51c5915e1f9a8e1c2ef0e4d4706008801511e93e7e0eb8f9ea37f20e43f351bd802a00440098930a3770f1c18051b98fde1f640234ba7974e3a9a8dbc27704ea0b1c18c51b58dde1eb20c4c18903bd2f465e8863ea36707fc0fc8272a3630cdc19a88f4a35f1a6434a82050541432e36e90ca9a4b14bc69245a38ef2168a8d6c0e506c946ae1eb8ba90b470d940728bba8b3b16742d151a98e3a1c5416951a792a243ec0cb84e900d1468e8d185e2a34b151461b91a38bc2059425c8068978f10745e38348a3431d042d48dba9c830f64720519f986a372c7f945958b6616527f9c77d0ef617d47c54f2d98e20c026a9c6d51aa61972753c30b20053a7e11083629d131dfc3bd8dcb8d763e2a660ccc114412d8614d801284b3150c7448a3f04b2297c74f8dcb14b509662a18e89147e09647538a310e96253c4a6887d15222d842a18a3f0a92151c49885450e761ccc39b82071e5a0f048ca83690ad21e041628a87054a020403e8e8705e618bc3d64f2d8a8615242a389310e6e1cec103827b07ca2c4e194839884b3150c7448a3f041209645188b1318b909662a185490a8e24c41108a210446343c74f8a5b1d1228fc3a58209129e25645de87d504b20f047f94e9f8a8615147448a3f1e5a1aec5dd85f7233e28c47c5877f0f623a6c74f8a5ea33f150c7448a3f1d4f14b4753519d8e662a9a796c5431d1228fc2a48547126214b47968d0f0ad2466c7538a30a3371cec11183dd06d13cb62a1854514ae3a2451f8ce11e5a297a8ccc3bd038205c28cbc0810821465639d80eb06d1464e37b87aca3230edc1de840702e1463e1e08d78a31b1e048c5c3db23130f6403451878d8a)) (q (ReplayFast.packedGroup 6 0x34742f152f3948a082c51b52f19486082c51a52ef816a00f25b6c54b16d9484e7c19212a5d7071c97552eda40a29ca975c1bf0bc93e0e7c18a54a58f4b1c3c452e99a022912973c0e70ae925c625f89708b2f12fc2cb52e58c0e28fa971c5e30bce18943f252e1873e0e640d58158a5bf3b6c51452dd94b233dc50952db948e28a476d8a6ea5b31eb43c185e485c30e7c1cd82e105111a4634882950bca057c03452d78022058c95f80689e0f1f2478352d39652260a748c3291d2148ce51f83e519813a1e6688a1e935b1cec74391f4854b0a944d687370a8a30e4919807f00fa4b4c34a92d70df148fe91f8a2ca5af48cc03e89ad0e6e151461c92d30d3622242a9807703fa09ec93e845d09121e041e0854b054a112431385e50cda324c84b814504de0df496b8a4714ba285c19483e5072e2b1c439887ea5af128493652d5966a193435691bfa37e0872969d27d135a48cc39982a5240201f403f83a70c4e464a919c9ad0a8a117403380651872154c39b927d24661a5434d92cb20e148ce4d68545187249f42a9845d00ca05bc2f285fb091212143c0854b0a5a0a9422481df192648cc96980ef06ba29d2919ca4714d648cc53752d38e92253c4a68bbd161247e42c380f50276499c7d4c329128126b693e82a50ef61edc93e89ad1e9230e42428fd101821dec03f87e509721e041e08f8b08e6067c313921d0bc63ea40b48baf0d821a343ca8077017a1cf40f2831f1f5e267c4ff8a4714ba0d2c434886315ae2a4432d865919560904921c10513e126b6921927d054a0e9c242848908e626b43c0845b1fa21dec4f283c11f1603048fd81970f6e0f8484d86210f360b2416192a9054e4b4c5238a39120643e41f2834b178247c2969d2d321f2004417e8751045e253c4a68bc115220d2c1bb8e539ca628c2969cfaf11d94b16056803c935b49f422e8c3900ca17842f391ff02de34742fd92c5028a005c3128621135a1bc434c878104f60f040ef813b25a6291c52e8a53142e14bc1f288dea5a71d244a68b09129e21f4933832907ca0e5a2ccc1dd0b314b461c58972a48749f494d82a5090a4acc22e8c3900ca179c900924302dd4b3e54b8a16a59b42d45275243a4861dea965c16f16c214542f252c98d2a0bd434d52c78d9639bc52252c5985a117461c806500ce179c7a48d1d1ce2005c83887310b42399c31a869901020a82961c6f11d2d4b060ef8fd8a57f1bc41488696a57b05a403b52bb844a0d8a3c1c50f0fc90a96152927d235e19a43c144a18e920ca425051af8e6e15146988c391c3d1e0e1528473090a49f467084491a621e04389878308b63f447c5819707c23d6416191490e624adc9088c0d87e230323c1d27d08ba30e403280670bc2179c7a48695235e39c405a873101021e0a95ccebb07314ade2d080ad1cf14aa63238b610d2d4a9e32382950d3536760af81691b3a01a28ffc5e12562179a7d4c5e313ca1bd40578d9d9eb201da38ed1fb06d10a9e1908d9c854b112495382a70e6e14b439d85450a96154c616845d1872019403386690f020f0415285e50bf6484c38e8c0b12ce2eb43a491fe854b05140b7807d00ee0a947d482470e3a081c1048b3523ff08e4514471d8e3a29ac52e86071aa51c763a48955129a2b5c59e865d14b24aa45ea42a7a4fa4a6c24292b308ba019c61c85e700ca39c400b82a7112e02ec9538669074e09148ff81c30c3e4a743bd87130e394ad650189a313ae29245398a2b14aa0ca411c874f129e25544a68bbd12822b5c54886510a6639b432d8373041a31fc27f83f6a567478c7e892b1838647ea957c4630b093ea65248a730e9e0ca41f28fa8a55b1e343c486d525514a6e2f0929b18714aa61f58a42a54f49f4670529d802205ba94dc5e113ca493603f87e48e3b1c7417e44a189420e7a921c79718211e8e36586d514d10e9e3d1929b24861544926843b086e4a741d3866b0aa24a9c55883d908221df49558229246d4a9e2a892a90e7e4a9a93ec4e724f908a61998228a5570bcc17782d2970b2e1452d529d8f464a6c92184572539490e21d84370aa21a6c91e8a79076617a40e49242a53b0e9c242929d253610d43d1844925562ac41ec87b70ef94aae90e924fa46a493c5288c83149d493e91a91f91afe493a954c4050c4a0052953c5e907621cf294ed29b087610dc3d183a715624a74952c2970d354a763d183a7156219a4240929b086a10dc2a88449249a0f6494e841105e60bbc1698209166a4a8e53992a194d636e4514529f8a2e005294ec405080e005431286eb0a2d49360e4924c84530ce4114527f8e72191c93f529b874e17b494d51f380223eec7d691f312054876310921c881f0ccc207529b985a0e9a94cd23d052e1a5c34d84bf0df14a5e03d86f8a52b071468a52938ba61a5428a86f88837106c51f529197623a9a258c55109614a3e39e8631066e01da258c019098212c2946ca551476300450c528b8e6a0cd419b8e789e872ab45d68f42a513294c5238a5d147214bc684832320354a1e0cc819b06d14a1651f80ff14154a0e17d87a4a5030af4936ca3d24362dba921c5150029303615e926d2486303451f527f817e01da93ec5ed08b9470e17d91c2a4f7167468e85e88f470e9c2f687a2896312c42f4524d80fe07043f285e88f470e9c2738c39185a375c00c85510962) (ReplayFast.packedGroup 6 0x484c7c582d30412485452f8a5514564bec5245215a48a4c046dc5213a5964992907c5fb20b62e3418f91d9248a36e42978b1f242a242a5c9c0f90baa0e9c152925120b60cec72f45978cca0c462cb8b930c420c4422485fb241e1d245da8a72a41f253c4a68bbd167a2e1491c4fbd967e29c25c9d2cf0622165c224924e8623165c18883a701f2175455892cd1726483c57392cf0cd24a8c2fd84491f7a29545b7853525693d0e0ea8a7c9aa31d24982894c95cf0f645734b93862203e455892cf0b2e17541d38b92862303e455892cd0c4a189c3d88481002a1bb41884b938bf611243348d511e862e4c5394f438e92253459e92ad25f135461ec8b9f1aa1165e966843b01f2174c2248a790b2e4b24360920f002a4b3c7a14e1f9c3e1df27a1c6270bf6484c3c48f4312cd4b3e22b92cda4fa03e2928c33905260efa907c61f0c460052642ca5114b62a5c50a471da11a1c7207cc0f9086e154400c8c850bce3d2492847c78f8e28328d7ca2f0432287a5daca6b14de1a845da4b3f967e1d228c4c78108b24622642c0f908aa03e421b85510bce0594642500d81fe4532114c2292351384688783b6845308a41db4bb594d629bc806864c92e329446bf8a5a84bb0a3c12e82d28a0f141c28a8726875715447a48971259200520a1c321208d03e60a182a50f0203e41ec905e81f31e045da80f902860a9470883a70bf63b7c68685e71e9205941d583ad07b21dec3d787530ebe1ed491b902904021bcc8d7861f00260bf4335831ca35f0f64034844908b619ac8ec87a3248a36e4297878912ce2f6457288331eaa0dbc32d51758e7e1ecc5e64bb5976a1e0407c8143054a0e9c90783db07b21dec03487af0ea61d7c26d8d0d205339e472f4267876a1a6a07cc0f902860a941d391af241e099c3c091751bd634342f3807900f60eb434c86f90f361dea133c66920520e9c15280f9235e483c0a18e1104cd483e4d485df242d099e1e091751bd6343448188ed04ce239a6f5c7390bbe37aa8bad2cd09b6462a814c0f9054a0e9c70586692051382e19c8e0aa05346bc07c82a51c220e9c22490290e720edc1dc8e490d2605b48b88903241e23b2814d1af01f20a9470883a7089240a48f49174a05317ec22490290bbe0ee419d9174a053343434a8903205223d2966c5e724eb0eb434d521786724bc28f4c627067605b486c9272a35f2ed407c5175920623b490788e681f346bc33480f8a1d3076c1274ddd84860bf207cd0e901f238442fd84491aa348446ee8a3914d635445144ddd8e96253c5de8bbf1bba194410c86d5144943a615290e90672050c1d39174967f1e8c59f51af81f248025c2c7a30f1103e667082a502864b8c0b2816b21d20ce400b8e11074e1124242848908e648748d785fb0c4a004c14c83b707820f6403481df08b603c48f491ef027603e452992cf14b903e63a5894f16962e1496680f9216a284a8d7c33922eb45d482f50e982860a9493a85fb1dbe343448188f126360a940a18ce124ea3b7c686890311e2112485a801ca0bf17842f184db02ca01a2642cb8900d12ed60a182a523462e261ec878084cf08645b4422d9a021b145c44143854a384422485450aa6099c61c866b028626a487441438a8a11740338e1104ce19ac1168665091212140328c390aa6152c39d8737089232143bd8761235e050c97581411769050e07881df02862ed68ec8bb5146a43045124bb58f46485c1178207176a09ec3c4896712ca2ab4490905ea42f2ed46a951d99456430451d51af8aa643a647690c111cd32166428266a0bf2bec5c242678a9615142968e110892099c67091af0cd248449749211145228e453592ed1aa3086436a90e91aa1099e15287810ef6151461c85530e6e099c34a869b23b21e6c986426784ce480212ec25d05f9099e2248e110e661cec2a9854b054a4c7c33687810782151422e806501e2121461c8737074e485c96c81df077e17743d686c12642081c10482671ca247bc5b4905ea64319b411782611ca247bc634905f94a6297450b832120bd4c7e481801d216a23c298ecee1129d1c9607f8724a61b0eb42f252f1853e0efa708c2a5074e0ccc98692f109ce15c48b2910f1c22103a98dccef11e94c3661692f0a6130da409a8362a5e32ea415252d982d6189c96c52e996de4ba26dcca211b722962974ca1f1b72293a90bc3ad05324b6490b8627002547664d4807b20e31a5496486f8854b1124152930b24fa1dec3c087b5078241c433590a3057a44568608a1ca0e349f4152878107be3e2c26d92fd07ba0f043bd87b50ec24c2c224866b20e248dc8ff930923b141c633593190e6e14b42a59071176a4ba44b38ae510660ca488a52cb857a4bc49798a1d145a1b145bb4bb5a416181c5108bb514b139960408e64a4531b2c56750718cca4b24986869520e21a6c2a9922900fe4b2a98cca4914e23b6c5155317999e286a98ac54523fe478c3f2931380fe47ea988ccc314354c3e76d8a24a61b4b244b88d4ea6170a943d7882f185a1dea984c1fb12e54c1e43193059522330a981c219260314bc48552ff86d20d8c1c080eea5fb1cec2f38f491bcd4bee661907710e134166828a82a5f329546bf8a5e9f7b33bc5218fbd14492e4e5238a6b1452294c52e83291a5e14bc5c952f78bca05bc2a985e0a5d339bc9748a42a5eb)))) (q (q (q (ReplayFast.packedGroup 6 0x2ef445b898d1bd2193a45bc60d0c1629f440089590faa253459e894f169622dc990805100064c9c06a8f7291cf1ac48d1829707b22a746bf88e70c8e0ce4239910b077a05ac7d648b78f161b8453e87ef154621641868182856b1d2c15a89eb0cde1bf41f8895b116e181c52585fb264e28342d79322a64f255c3eb894f177a077489b864309a2193245bc60d12aa2b5c11b932b0c1629f445b88a5129e2ef45ee89590faa1abc551864d0c9e076c22984290cb2197c3c3824d08450ad64ab87d7265e4c9c4a78bbd1292255456b932b17ba25643ea884516960ad46f453318a46190a4afc64512bd4c9e4aa8ad7046e4cac4a78bbd17ba2d2c303860b0c1a4c8499387f2a65f02340448642846f08dc370865a92b725643ea894f177a256a996c29700d14cae01c80370cbd468e55891a2a65312e42765327915e34e2014c0290f754c962248d4b01f1217e551838710be29f213ec2c104f900a65b28a25132e272c4fb80290e9225544a6895712b2211456b8b3d15922d5c3ea860714b24c9c9928a4ea64f17b48cf8fdf0e2a03e2992c60d0c16181c15a878b0dc21fcc4578d391812256e6f48948856b1834305878707e63fec99087f31292085c15a82bb0fba096c4ad8044a6472534548895515ae08e432f837908be03d42ce53218c1a302269cc0070466119c32f4bbf83b6190a496c4fb1cb1135627e857f0862119a014c6fd16ca27dc4e58997146a289485f82190d3e1d2c07c894f178234e452782190e96253c5de8651089e42fc26a895515ae211475489590faa253459e8bc100521b7c5df83f512592efe3f789290d5e013c8b483271e2524b66f486af125224b43f787eb005a0f3c20f402984321d2c4a78bbd0ca2113c4aa8ad7108a3aa43a5895515ae3fec32c865b129a2cf44a78bbf0f1613f40d989dd13da3e4c0144d398bda42dc3c080c11a714c7e06983cf06a14c6e85b85b5175d4c3636a8a42a617038c85b5305950628f2981c3291a2632ac0d480a115014ba65418a44a59f2a0c97452b5924a25a2940c5b514ed49ee90a806894ef151453b5273989e13f449c8ae5199111e62d284790b3d2af62a280eb157948560b185e29b4721fc4b383990f1609ec6d151a9903e3eca893ca351a5e286a838c78d0f121b2c8aa4fc58f461e2a7d5c3f114e53e168b28c369d2749cc5654e1f8c4a3a4a6ebc2391a5e36c61908ad91a2135fe19d912698d71a5c5c9d23d0df12af68b28578955311ac2234a798aa2178c2f08165096a01a24e0c7a31b0d25c62a291650af23d5c2b946f380223eaa25dc73b077d120637489c088e712fc3738694874f416c8b2439f859a4592154c4bb00290a965cf83bd05e60a8a12eccc914d508a62a8801502d617a207cc2a5074e08a45548229054a4b3c07c84e708ba154497d866b0cca30e42f485f31562006c00c8dd7089209740b7807f00fa41c418d82a92426002c7c5923705a60c7c1048651120e24fc90a8f8284bb0a9496780f909ce11742a8822925f619943358c391562375c22483d9254a1df491b831f0666476492292b51b7108a69678c3901f2139c22e8551054a17a40a28ab1055617cc00d8019091212146eb8473074e1124114921d04ba34740b7807d036e1204336924f14f22a7413d82c3057e0b0455e831f0d82092c4b886f3067e0924137837d073e294c52e8a17148e0f9468480ff1b610e7e4b892350d8249b43a6894f12aa2f743268c6910fa371432886ab03ce3c0c96a83c7073d1bce91a80f102761bcc5298a3914ba285c7c28a468de749b43a4894f12aa25645e08dc515ae1f547818f4b17ba196432d86f31afe28bc50683c31a76338c635800f20811bce5258a311f8a283a240c4490f6219a43d5800b0d822e4a12ec3d9254a33749274229a59e30e407c84e708ba154415285e90be600642428dd708e61124114927b02de01fc12e9071249d09769678c3901f2139c22e8551054a17a400c85f3045205bc03e8473090a49ec5588dd704ba2a741618e1e84bb19a422e801b08920aa491a825d00163e2c6d291a884bb4a049444229a59e30e407c84e708ba154415285e9156212046eb8473074e0f64952816b045219b43798517002a0c3c12e4229a59e30e407c84e708ba154415285e902d62ac41ec848108e60e9c33482290ef934d68608a28972748d45c9874912aa2b5c96c8d7f235e19425c9ca291a6a28e2114c713172608a297dc74124314be63a085a4a5e30f9463c52eb87d6418a974ca4318e62922971cf8b26114b666678a20a59b01e437b497192e229ba94fd10f06664bfa938cfab002649c2708c239143d33be2078333058238425c9c28f253d1746020803d0b39165e3038cee86230b0c34d42a5862203e42ea85d30ba217ec27383a70892165c5c987410c42187c31182a5090a11cc33585a11bae345483892cd20524b2c81487a31816259c3df8ae50c9a196c350823914494b365738ab0a59728ac5368a4919a22b646615029944e08e490442a597261884188874101f217542e883a70ada459422b82a520b6494419d902897270c4407c85d109ce2e4c39f8ab10f5e1df41ec930b0032006c21d8ddea56b3424297901aa547287c5278b77145d483e5138a51260628da5c9c597062203e42ea84e7074e112455885ed1726399400d843b0cd64a4c90782a90636) (ReplayFast.packedGroup 6 0x65c85b8cc6a66312e48c5532184c200a49084cc7946e331c1e18a44a59f1b2c4a78955177a371456b8e4f8e0e1464583c6cb264a2c1a45eca870f01098612e80290bda2ac415588bd07820f64663874b054e253c4aa894d16962f046e28ad7167a4b4c7278260932326444b34e4f8d96331e4fd899b139e28dc5288a450e920fac191894f129a25647a08941167a1f541098f93198e4d1a45ec0290f6e17cc72142619e062a0c4dd8a3d0cb60fc468c8d6d04820982368c6b9127a0c3c8a4869b0a1e1be2130c6d126410976130802914de0cfc336824b0b7a393c53586a10d963eac792896712ca25a44b687bf15ca24846e287d50c9a193c12e8d190cea1c1c268898d09e6087472c88bd1075393e0148e4ea4231edc3bf4e4f8f6e40fa704c4490ca9367e0b28e4f1b3d09860148e090f6e40fc3d1914b0e92253459e92110efe0f5c5cb8a8325c9037e1fc806512b60f7c1b1836904c2037c0c583570bca191c3458206a4d749ac3c0528b86660f5c5d4926ba49603945434e0980521edc704523b8182457a704d03f0f46152c9088e091609484681f87a30be22ac47c5877d058a1d344a68b3d1f8a4b3c8edc3e31c09452e5b28a68a07f40fc81e4f99844a01a2797c95d0d6538068a591649aa300345404c0d853e081a239c19103260d920c3c7351c024a2a014c669005229cc23985fb0e96253c4ab8bbd0fae4c940c385450bda15cc2da8fb8830f35440148a730e9629540c38f2f1475061e23983d7181a2ac42e985d5030e1af49a54f2f945608644a783211e8134e62da911e95131c4c62a471b94aa297c7c1926a8e273ce48ed8a9e8903089c0fd81f71e5d11ce01487131a7211cc7c580290e262a24264871b14da2924539874912aa19a45158ecb09012a262f88f8b1a711c4e23980290e2611cc1ed83d915622b2c8c586bb01f20f5c4b84713a3161aec1ed83d9225e2ac456588f51f320f5c389447388e6354238ac7150efd12063a489590faa255c3eb895515ae275c4d18a030dfa19a451591e7090239140ed83c70c862a2420f4e4598aa2a8c3f788c503aa4cc269cc66924c92a261f48a8888e700a42398187181a1c4c61a87158e2a1e02389ca5514e629b43a5894f177a327451d8a0512ae1f5c4aa8ad7108a2f045a589d71346280c37e8bc30e2530365d4871521d9061e0148a6d14e6275c4d18a030dfa17b42f88ab114aa0aac3a4894f12aa255c5de8bc1108a2b5c3eb8c9d030e28ec63687138cd228ac908821923ce113c240931f06ab31545518f1311562a7c46291a50c1234e20c3c02914aa29cc3a4894f16960ccc0c38b9f077a0f8c160840f0182157439686692475061e014838d14aa0aac5398749129e2d2c4aa8ad712ae1f5c5de8c9d067e0d540a2833f0e9225643ea89570fae255456b82ab071a275c4d18a030dfa19a451591e709021c4c0ed8187083e03041f18cee8e273154551885f0fde23140d991a489031b5c32c84fd18190d564eb89a314061bf41c38f1b06aa06140ed855d0c8613d429188c30cd222ac79c8d39145511ce358847315621204389877c9aa300a45248a730cd23544515447395960fe447a829f0672382c1de81c102ca3914239536586720ef2240c29709023d646bf88f49a5f0c8410c8d2f26c73d0448a536185e60ee29afc49f0bc94d76161873115554d6e0608c8aa6b30a3c1db53578bda30d4698877b17761ee40c691e3216d2d7e10c8b5f1e832ef45e08f4112814d5600b80ee805319a40145353912e0cec39e535183ce423a9a7d057099d1c6e35880f912b640f438d9328a69b2ac42e985d526970f6414b92a50e720ef29a4c1dd01a94d1e1e1841ca68b051468953439cde28b2016c02d0c794d06120865aa67f158c2ad80d3192934d635a8d34a67b15142b9533b87a608941998362a54301ec26244738c8e11cc00986e9255147b610f829505a53e6625c89a89e5f367c25c869a890319142608473090208a26cfc3331f3201a269ac3d3062a0a5c5cdc22505a500a65cd86b100524a82606cf1b0c722a8c27988c523492e6e01492a101f200a451491ed267630342f6878112b642dc51c8197173601a41ec8a46981b00a499d8a291e5e00a407c91ed181a28e499d86fd1452294c4ff899f1f5634d411c8321159e434422886df10e221dc5e087d7042a367a606cf8b12b61df45588713052e3d6454e8c0ca67703e4976933b0bda3f7a99dca530bf64bb42a580f9056a18343058607145227fc4e9933b148e08e46618acf065221c443a86e112822b5c3f985330cbe22bc233533ba3460f6414b8d7f1206382c19c8f59077a05ac86d4d7d8c8e0ce46be53398dbe119432c4f2f9e5e291a8d2ca7d0a46075431f4c0d9afe240a554c87119851ace8b291a4856b19142608aa8805300a415a86b30bda1ac407c878112b63f7c85b819700d20f6460650bf945a42fc50e5337808a096a359c6b3097214a422d85eb09d94cd619889f0a66702240458422a45f30dc1fc930b216e367491742b5856a1eea7d6c0111f594c8e27986589b932ac42ae863d0c720aac6e451ed8d6212e429485f109d9442e45b8e4123d9256e7c5878091cf1c6c24a48b787720edc0b2932c856b00a42fd86fd056a25fc4d989df143e181c3a48a21129a152c59e88e7143a082c1f88a830dc21d244ac87d5129e)) (q (ReplayFast.packedGroup 6 0x189c8a585d319c1452e93b8fbb002241444b79170a15f018c372873122920b0c66e4fe780521b947ac8297153a1a5c34c84bf1fce0f8c202840723e53f9e3988deb00552af60318abc9f2b1cd41b24efb9df600a27bdc6211b6d257e2a8895e9df71ec481f4e4f880e378c00a80111255381e2fd8d3b11d53606086803c988716ec24a4c338c4216bc2e8810d08f12ed60738b0691eb2b5c6e286cf0cb60b6438447fb889e2a22130cf7b153d073e36786ff1fce29f20a3c297198e02a654e88f4805302a40148a7114e6275c501866d04961edc1308a6d0d421b0c0a38a3b0e9a42d46668b31129e25544a689570892084c10d85190a42147c5a58bc11b8a2b5c5488bb90e12336c181845f0852073c52a84530bda3f7c4518a5f083731d43f741cf93ae268c501824b1812362c50c8049092a16bc63a8a5e828f29c453686c30d4229cc4eb89a314060cfc0668a550e92253c4aa895722862ef46e28ad724723274384870719b62a8422783030612147c0f3821d106a20ec4558a9f0fde1fac2338147039e0fbc30481070ff509864eb8a03207e28ec3a6894f177a4c94130869f150e2d94666864d02f217cc52483c324f2030417290b714a90b9606589f884c340fc51d874d12ae2ee44a78bc11696275c4d1824b04c228646c58a550bda1dea130c26114aa17b49b542618ef629c481f8a3b0e9a253c5e08b4b177a275c4d18a03156232c463682ab14923d4462e89f90ef2084c12ec6ab267d03362f685450efe1dec1eb8f8b09d2137c8ff90b6815300a433680cd14de097451c8261142e02a46218c331a6e29ac35087b705ca294c20d877f240a0b445da806907c2112426f8d0d12e10b9635089ff13a60b9467686d312c930ce53586a1049630ca66bccd71e490b9635086cb13a6267c2fd92ed0a96178424f91171246249449087bf155a2b944b489370c9e2f5c3c5870704260b947ca89e098870334014866d04960984537825d147202a453586a1142e1edc3bd8c3383ba1b2c4ff89d30bda294c06886d3102623ec48a893712ca3284093863d17ae1c241e481b1008e0b646a646d3977a2d2c5e08f110c9e312c5e189f909131cb47a740a9819a00a412e86d30151106e2a286cb0b4e3f7c2ba8489175e106c7038c368da719bc51c8a6f0f6e1b4c5b2ca870be623b6557877e8ef3193c4fc864c815319bc01480cd14de09743db877d0782393c05446d3948e0f0c05440cd805219b412e826118662d9434f824b0b7a310c3d188ed22961b4c2ab8545019a1d220d5c5751b024cf2066c5bd129e25544ab81ab0ef22ef456b8bb900a2284c3268bdb03b20334214812708a6011c3f088a89d6f2ebc2ba4d81975e478a621c0290cda0974619869f049616f4543817918864d9c3a481ab8d96253c4aa8bbd1b8a2b5c5ee864f0c9a3c0c38487071fca4cac5ed8bd70426086c16c851f00aa1f9c2148301115222cc3e0860d08a6119c06581aa988728dc7ce89e313061d24666894f12aa2ef46e28ad70e123d2c5eb82b1228e46fa5b2c69f0b7a17b455886b90da72d943d18a3713c628d45178749129e25544a68bbd12423c446e28ad7167a327488b870917b62e1479290af1cb21b4c45089dc91db28dc51a86a1199a1d24104894f12aa1de44908ad70e6e1cec2a8855315f62f5c4768af384f62bca5b2d14b0e92253c5de8bdd178225544a68ad7167a4cac5ed8d8118862d945274c4381a2310c5c58f93172e22b426a4d8196ca284a619c02918664802680c54b0bc611e405a908c8a13136429585090d29331e14b8d7e986700a412e85ed0f6e32c466386cb04c21df43a682a707822534619923e996317c48c5877c98a31a845c28d53045a259c11782ff0f7e360413741ab88a20c842978c51177a193c10d89f90f92041405588231f2e056c5ec81ab12ce1e42628ceb71df51de64a7894d12422cf488b8d01093e32c2218c16d00f5098612e802904c210c44e989ff14de28e453586a10ef216d42d78a53240a29745da8b850a5e259c4b58b1f0f7e1f5c193864f1e3627e23bcc029086229bc1308a6b0d421e8c336804908363eac792443180521edc99083c10cda0974130914b0f460124218869f0ef20b4469b83e100d22bac2748d0d18a233344b880250426086c3a6894f12aa25344ac92cf18d22cc45a58ad7167a1f542d78037001e02345ed8b6514b213cc5279001181110c601487b7264219b413080490f46452c3a6894d167a2a0c3bd85f10862462c3508a4298a328d43508c50a6d715149b4c5b50ae54c86014866d04c21edc3be869f22961e8c024877f08632ac4155874d129a255c9678c69199a2cf43eb85af006e00942184c51946a1d244a692cf167a16bc6538a3088632d9452c86071f6e400478d879107e60c02130c25d005219bc1308a6f18a20f043db80a9155e393a054c6cb1472274c4cf8a4707d60c8c541896712ca219c572883310fa2f5c5ed843124d20e6405481ed05be1f1442890211af1393e8c585f10ef5314601487b70efa2a1c2f9877e8837259c4b487bf15ca37147274261a6424d9c130869f155e106a583c54518a1106e014866d0e920124967848b0835098601487b704c21dea20dc6cb00921d2c4a78955129a2ef456b8b3d160e2a0c2d7841aa6cf4c84130825d00521d2c4a78bbd264a1edc3bd8a87155e) (ReplayFast.packedGroup 6 0x1cdc39d85510a8a152c2a98749129e255456b87fb27224e749d080770442037c54391fd12b60f0425c85e50d36051413d84a0a743004c844878112b60f7c9cfc4b925ed4e76360898713ce28f48288a3f11a2196c32c819f03ca090400689f0a72302ec2968ff5854e29ea3fdc5450e92253c5e085530a96154439d8737156217cc2eb86b90d364a9c44482c311a201dc44691fd1f761fec62e40bb80521a2c7fa8b050bc617843ca81450d1a12e4341873d01f21e044ad831f01760f0484693770e96253c43e926d24564c6e9cc839aa4db4c6c99e4ff580521a2c37886ef005617b455882ab0d7203e47fa903f0f2a18c493690bb0e92253c43e832927324e442608a9d0bd24e0e13d9382a72318c49388011237a33ac4955271a51e1a349c650bb88f242ec0888d14a4db1b044c389bb148a279c51e90510e92067c4a7895512ae31a45a58ad70fae08fc12086591812147c27e86389feb2ac415585f30bda00a4345866f0b7a3fd457c8e430e920f044a78959178221f43ea82a724564e641cd839927360d247d781e9013605f4588c41d083e0b5c0d08b109feb2ac435c82ab0bda00a4345802b0f2a1ddc153874b129e25344ac8b4b178221f43ea926d1fea446e9cc911a9feb1d2c4a68a911fea11e2936c2a70e96253c5e092d312aa2b5c6e28b4b0d8226ec52289e7147a28b47a08f4b17863d3c68c89f9267d42ee15a803d08f11fee3a4894f1696005493891bd119200c49c8468b80524e3c34587370e661cec2a885530f5a25743fd8fcb150e0d5c11080de9f97256c25c86948ff725742a58749129e21f41f18737054e48ac7e5869f0ff62a1a7e5c7810d2e0f047e547fb82f21d244ac87d5129e2d2c5de894d0a5a4ccc85d832f064626dc51789830c9e193475a898d0ff542ee296894092bb1cdc55885d712b91a2e014938f00561a2c014874912b21f544a68a91129e21f45e08b4b271e0a9c85d922b273249b42f181451a264e6e517935d99d628c2936cab10be61ae4936935d22354e661f2922aa4db1e943d6877707c6446a915ca3d19d628fa85dc2a72175446e15593331d1626dc5178983146214bc684859319d63ad4227926c9d170c8c62e83c3268e08241cc82ff1d151a2e9ca8c430bc60fe454285e10972256c54386870d16057c0b183570026090c9154c43a07e00a455885f10be61dcc3bb822501f23d649cc807f0a56446c4af8077066e0da41b180db04da310a9ccc225272e1eb43988735257e4e0400891fca72f4aac2045395a07e1d0c90c82b508f237fc3188d47007a0cdc05a8dfd0bc617a43438ab10eee08949555393960a2ac42f98e430586452285dc74308f237fc07a90baa7230d64495538f8a8a17b42f189e507f217840af84b9150e367238ec71d135a179428786f6a71b17a495392bca243144c890538b88d644ea9c4c0b510ca4e1e2f484dd0bc5429e8538a1ca70b127c7395383828a0e8296bd2a925ae01e29c0c4bf12b92be63a18af90f514dfe2328463209d4df61e18faea6f71c1c24f845f0a32145a9bcc46315b92be617d854b23e611e457c91211a29413e194904ea6ef152c2f181bf08f148ae19a922aa6eb487c7d44ce788f2487468e846b19cd4dce3a18f7ca6e348943d6536f8f624d5a651ccc315b2328a9b6c743081237fa94ac239143943be26e85e89e5f28f47088e989aeb08e450d47c79c221f1a015c029217e00aa387cab10d7a43ba1aac4bf1e5d00ae1aa80290f6200ac52e935714a6291c4ff89d3133e1c3c6ba85fb07ca0ca46404fe78d623f9a6bac7b126ae294c2978d7525291c3e1aa80290f6200ac52e935714a6291c4ff89d3133e0f8c194870f0bf632029b5c2f322ce174c698470f80521ec41f1802b26ae1c3c55890871daf2974529852f148e0ca44a0891511c221c44ff89d3133e4a245918ed6a6cf1ec437286b11fce1e92990c60915014a563d586c10cb608e494a53118e8637fa94ac66914513a065278a590e923a04521526d865e2a2291fc3e30f550d561aa8029217f460c55886bd07b23372015c621005542be1909026874f17541d34efb88da39169a9913a96bf197c1b7893e8e2b48fc52c4355805242bc77d8669252a17ec3108749129a2a444a78bc126ae1bf41aa871516be1d244ab87d71dc62534584895515ae253c5de89871376290c51f8a3d243642fc50e8f1b193a2c8c35491e71c890d563a4894d1522253c5e093570dfa2ac4155908706aa2d7e988832316be33ac9904b5f8646292c5af8a2086ab1d244ab87d71dc62534584895515ae21144a78b4b177a261c4dd8a43147e49b451e921b143a28b478d8451089e2f0c59191e706a94a563348029215e4d5c3a4894d1522253c5e0870f1562421c01582a724664a546758a2f264325bc50f5295854e28f450e8b5f145900ae2a587431ef611e470f802b0dda4a52967c52f1fd11c566708dcb0e294a7603f80810dd610243d55279a53a0054673470f8e1e1ccc582470f8f4a1c3c67051f38c4207148f9523f996a284a902c3c30646409a8f9c74308f145c62028d7d00f127964f2914a9df71ac477d514b8a8a178c8fd8578a15f1ec40144efb8cd23bea7f3d0af22950eae32284c10755358639b816d1ac235fa77dcefb00521d2c4a78bc11fce452e5588ce09fcf00a43728fe70f6242bc70f87a50f4e))) (q (q (ReplayFast.packedGroup 6 0x27fc4e9899f10ca178424f8e73124624844398ae5126e1c1c28f914514ba336c19484631b59219601485bd017600ac5378a470cda092c2198a6b0d421b0c2f68ab110ca294c15583dd067e0894767832914ba493c9cb852f08a2248c49c893f197239cc57d8707120e13cc72c82850c9e22fc680c83d0439219605d8a390052291c21985ed0be217cc68083e51dae47cc4324d01817600ac5378a47086617b4529832314d61a843618029186629749cb852f124624e465c937b1ce530ce3a192251bfd10ce015866d017600a49c78c330e6e1cec2a8855312ba240c2198fcb0442037c54344338e661eb41f185510aa6240c2a58a5d12ba14b439b8a53148e29bc4ff89d3133e28e419183c3244a310c2198f6b1a022a1a7b5cc430f023d6464980691a0305e4805443383ca16f434f86ad0d561e0434b86951eb24aa4649827b093e01a40cf81790fce315440e87c1089e10ca621c10501964192219c7c102b210ca619c0291886178425c85e3150a0fe4015866d01762c14680901d150e1dd40b189031866062c19a822106d130ce05d802918862a142f18a4707ca0ca40a283f9271e294c4ff89d314720f0c7c48a1718663daa80ecd9d25ae1bca619c74323e611e461992a901ea347434f837502f221c45de8bc10c9a193c172834a9a0302ec523802907ca0ca40a283f9271e294c39886470d0e1eb48fb8781078234047b5d3971db321fc1cd4881a46a1de2219c39708c610cc4404c4395621ae47ac82ab0be602ec014938f14a6291c0158a6f13fe274c4cf85bd1db24e4c7e1938122924afc260827b0de6240c8f980971886297419483e5147214bc1e18f8101a640744fc8f6aa03b0f0c1f28329246a342432688d30d562a4443d8c55195640741cb4ed995621ae405d8029271e00ac53787310f5a310c76c500ba0161de276cca530c8a1cc47ac83e3148e28e47c48a1718662974297832913fe274c4cf828b128224fc302887111a63b62621c029271e19b49ca8c429ed735e4980886910c6113c56b8a9116123daa9cbcf5314b94e4690f8fe9146d4c6e5228cf114394b3e62e8a34a59b287c51092cf14354a6e51e8a2d1942282a88dc50f09893fd66618a2699cf330c512449194b22b1c509435983ba284a1a3c5ed229502ee015866d017600a41a385530a96151439d852d0e6e0d6424891dd1fea302438ec2210e3930262a9855124aa4b32248c52d0a8a152c3a4894f0e661eb41f18fa90e9225643ea894f177a2914521835d190626346044359956217cc1ac822507ba47f21a3c02b01760d1c8ee802919ce178c2f0849f0a1e3a044f284909d031d0c7404ce7805602ec1a391dd0cda092c01485ed156217c42f982ab247e493c88d83598e92253c5a5924f19ce0d6291fd12110c93a0623c8d1d016a019489d846b09890d768a18a44868f00ac33680bb00520d1c91f85e1228a127c3a4894f12aa25344ab892115ae2a445dc835d092312443a4894f12423a043fd937489231d244a78921177a291452186a11906450c3618c09055e19e21aec5e12536279499e90b71a7201fc03e849101821c543fc927926361e041e0836106ba425c137822f15420f948488a14a6a3296c8be9116a637127c34f84df0cea1314213917d1ce627ec4e786d7209d49e651f8cb5141548fe1a3802b0cda2ac41ee8225055617b412580bb00523b3c927911b8e92253c19f8c091d024dd41948749129a2a444aa8ad7129e009c9cc8941085a446c29789c306e64d448a1511b94964e8c88d4c098e922534584895515ae253c5a58027137629144f38a3d148628fc90d86a1089e1b0c68c88f515422c8c6048add0c12161a767cab10e8636dc6ff91f30ee64e5a1a3c02b017600a4767929b0bc6051493682a7228a49e41e087810d3e0d1c1e1939a868f1d2c4a78bc1177a0a9c5168a3f243648fc6668347020a02aa93cc74b129e2f045a58bbd054e4e843a5894f10fa0a9c98d4ce7854e4e64673523f937629144f38a3d148628b4350939ca28b178c3a1847923e634746808f7b9a6e1e02767c0bb005600a42f68ecf0ee63dec3d58749249e0f8c4a782a71696339c1ac511b937e27ac6d68a4a99cf1d244ac87d5129a2a44927939b268e38bc01383c319cd3b3e2f985f1156217b401580bb00523b3c040807d05aa219492782a70e96253c5de8b4b17824e849cd92d322360f0c3bb923f19cf1d2c4ac87d5083e4ccc4aa8ad7129e21f45e0894d18ba3ebc0c091451fd24dd41cc839b0ab2027c14281a1149627c466d48658e8611e467385af10ca044a767c5f30be217b401580bb00524e4493c91f3249e17b4153874b129e2ef45a58bc1274224842f885f324f2067c55885bd22360f043bb87ab038217a424f84c5084e3b3c51a8d03222e28da767c74b12b21f541f1841f054e253c5e092d310fa25347d781811d023fa41cc839b0ab2027c1428159137e3b3a9d1c46519b547ce3a191f31bfd4e864dd8a4513ce28f45218a2d0d422f0c9cecf4f0ef14e4655885ed005602ec014807f08121eac9888777249e446e3a5894f16960d644ac87d510fa2f044a682a7223545164e582e5149d0d6601389bb148a279c51e8a43145a28fc1ac9142a14f340c8a28a368ff71b0c88b468b831a01a205dc02b017619b2250ca45143a0c2c85340bb80521a2c37886ef0176) (ReplayFast.packedGroup 6 0xe0c3b44f09949629545178a0d07d63f547848bd4a7430c043214cad865232b29cecc39092610f42858470a737117c28c8492a73330247534ff1808e0f147f8539591ea21d2981c3291f7e330a7a9cf5312cd47ce2d688190b3d3ba62978ec2961b3ba47374af9815e062c0774af3863e1cb456a83648ebf418c50c8f891475091627584e30e5502ee05d82450a8a20bc2f6875f0aea30dc2b9818b01f22a1c98a448f947e292c7c48a0e848b02ec33580bb048a123c3d78e811da62b4417d840903822bcc341c7af15a21dec34185e495e702ec12287af2606123c5688af916f23b4c17d8409033e3a0415383e30d8217cc5588e4305560f048518af3143a35ec8f94af3a1462de41538edb12fe26cc4ef8a1f15e62884621900b1f02034c9c982131a322c346bc539393e219646d589150c0a2d2c7c7538f84322f1a9c0d38d0e6e1a6a5bcca27148a28dc5bc8ff4a6f728c45108b7714b14dde3508a34a237304488d535f99e2286a994d22114a1446e00c8553223617a2981c0bb048a1ebc91a92fba07e3a0297ac5f115623e2c167877c848b02ec3358244a5e70f0c58152e994a24554910424581760914332926525b30af450e92292039491e80d855a848b02ec335824488f34ca44ad4245817648d4122831d248e1d042a584790b5a037c2cd843d0a164b5e26280650be24bd218eca710f460c7295fca4f1f2e296295eca3f149228745218607061648fe350822c97ff1a845ff4245817648d4122923f248f491c5249271a4522872923d253248e48a4796c30b1346275c98c8cc3078a0f1c43a88731b8a23d44498f2d1bd91e3e36586070f1d494e5158af30d963ba454152478d5a1aac11c8cc31db60f94438887510ee21cc1e38bbd15ae1f5c4498bdd17ae4cac7368ccf26662a8c27f81cea47f2aa452252358f6a421c5588e889b97372c3bf51f386162f1a8a2d2d915b23302879cad9158942ee1f29302a12f084c588501da5e629c280cc46d08d6131406f4f4592860a4449e8f44969b295452f8b4d14313dae4908e729d031cfc7408ed29e43010403d835a9dcf1e8c3618a6c9daf004c9294ecfa59629c218eca69144e491c9744117822e02fa122c54b01761d042d6859b08d611b40c3847925f618c439e80df21760914962868d0d26102c17e831d058e0b241b44e818f4a489463e4c9f8a5e3b9a554ca2726ea2aa2604cbb119852bce80c8a20935b0fec51e471d949e1b5452a448f8cca02ea0a5c3290a5e20c4397904715ae114422786590cb63464232824115ba052c53e44338a8a17b458241fd95c61bca06fc5e121e617a205dc433005619b405d8a4714de27fc4cf802901be29ac8ee81fd0e6e14b439d85450a96154c6048a5314ba079424789ad0e3a28e24d6c6a106463dac7f48cb907ce0fa44698691978627c2247c5530a96151439d87330a5a1cdc5238ab11d9e087c3d489ad081107f605d80290056037c5378a4714d61a8421991dd03fa178c2f089e5093e143c5298e7312463a04194939683fb00a401580df0b7a02ec5378a4714d61a8421991dd0d8217b455885f10be6294c15581fd067e48fc1948a5d272e493c297892308a232e44a088311ce6119448a8ac91cb2196c32788bf107a3d320fec0bb0056291c06f85ed0be617c4014843323ba48fc1f28ed681bf02ec219802b0cda291c53780290de22bcc39b873b0aa215142a5855314a6297448185d70d22088406f8a8723fa03e44ad83c1212e0ca41f284b926521a6c2f2848f04f607f40a2826f072e0df443f8a1710e62b1a348c90303ca297437886ef0de6067c3608a4713fe274c4cf8a3906460f0c1f2900b188627c432c8915123a2ef45e088791af23d4486882090ef208bc34f82070f02324c34845d79562175c35c92a695e702ec21980290de21bbc3798a4715e640fc3ca863120ca17b4558877314a649c407c84c1056a2a7419483e50bd24e5c13d814510fe0e82579cc9f017610cc01486f10dde1bcc0cf802b0cda092c5238a6f13fe274c4cf8a3906462bcc52e901d0bda2ac452982ab0a5e4e5c42a872f128224fc823893910ae21b443c8915120e11447a88b231e41407651c83c306461bc437786f3033e1b044ff89d3133e178c2f0906502be12e434181e500d203e4155926d07ca402c5298c4313e21f3432c844f08a224543e08bc11ea21f9a64fc0bb086600a437886ef0de61b04523869f01f2407481f87950c6242ec52e90650bda2ac452992710a5e257c194894108be327a832c3f9257a178a80ec69f01f202ec21980290de21bbc3798a4714720c8c579901d0bc605149368a53272e0f9443f8d12a03b02ec21980290de21bbc3798a3915e600ac5378a5d148e0f0c19186ad0cde1b042de85ed14a64e5c297894107ca3e0443f8893122a344c1cc8c4301a63464588500b8606090420e865b1616223a579c0bb148e00a43a1937708f2043c2f68a1714a621961f28f88886702ec0158a6f086629ac35086c3148e19b401483e510ca1cdc296873b0aa215142a585531c6e240c7678f6b14720884194894110622454492865b15e62bea7b5c3230e5e20c444189251a2639cc0a2935e9d9f294c5378a6b0d4227fc4e98ab10be61ddc927821f23fa28e47f4890711a6193c2ae8dff81a60b92432c029005602ec5238a6f08660f9453586a10d86)) (q (ReplayFast.packedGroup 6 0x1cc40248e2519a617c42f98ab10eee1dcc36891ed0a123d1424e8c390d350b2e246844501760b2c27d8e0307060e04909450387d62a0c75d8d1289f702ec24682cb09f60e042818cd38b721db439985e109b24e7254dd37512c913ee24684450b7a0a9c54d8db3059611142de848d09f62a6a64fc873054e28bc7978cab18ca03d46694a9b854e297c52a8a491346275c5018f8314e2418c51d83c319023fa439786050c12234c44788830b263a941cd42cb8a060b2c2a585e30a961d048f942cb888a33fc281848d017634743d1905315062a6c4b3896500ce21cc4ad8e81059e0b2c9ba8a8312ce2b9464f8db917ae0dfc70a5053947e486c5228a0b1486181c7098ca6953712342228d1d0f462a0c4b3896d10e61f5454d83c11d02327c7a9cce5141d3a065258cad14192a6e54d848d19fe140c05d87811a6e1afc4ce92fd225e13942f292f715f201fc1b284710ec6441424d4d1d94be292450c8f8306523efc6564cff8a06123467f87410a96178c2f08d5700c634747c84cff888a12346d187a319fd36ce51f921b2751355e4ce8781031a0f8267fcda3054e1a0c78492eb1aad267626f86be8a072a6c246844501762ac43bb85031b660e0470183811d02267451f921b148633fc3038b1f044a0c7c1b1499d87023a047a987a31506259c572899d155a16e43b687351f2a0d8c0608225191636e24ced24517ae0894024899c9ea71e8c5228a51243e29a49058a83163e259c5568af29d030e0453885b90eda1cd41b18225259536ce2818a9b091a111405d8db30e82152c7a987a320a62b3c7408a1ca0a73d4c3d192eb20a62a0c4b38ae50e822f6c22f85ad0b35414e3d18a8312d61f5c4b3887312ca266c4fd8a51142a07741948f63001a18f41b990c50c162a027a9c74114e24b2c740c5ad169136ce3bb8ab10e8e36cc740868319fe0c7c92f4e818f463a047a992eb1506259c4b2887315ca248480c898f13de270c52c8a0f0cb62f6c3509117065208fc1ba80fb01ee090478884f9085629fa80cca8312d61f5c4b38ae517b214bc3038f971f6e3b8c2c28ab30a3e402e9bc865a9ea7292c5068a4f0c0e414c6534e81942a482c8298a829b672ac41558a5f14aa29244d189d7140628645368f8314e23b9c350814b0c121f4a6d1ca55164229226adc32307d6355e5418c519ea6123a621c3eb26512c8652f8a1925e228ea281cab10556123422280bb0a06484c1c18e03164213ec4c389e7147a26ec51f8a2d148a181c14544fb8f46484c1c182a71506259c41980490f462a0c4b687d512ca4dd4490896715ca310c297898f13de296451893510cb6314454984fb22d5310e5258a4f0c0e3142590c2a714be295452489a313ae280c536906314e23b9c3508c810c12052a281c5f1088a123428187410a962c842cf90190b352c86222848d0b5a140a54dca9b01762c1439987690ef61dfc16885510a96123469b86bf15d613a427292f700fe11c4649838106fe440254dc5f1091a111405d8a9b16420e0460f92f50ee21cd49714b219c4a484a54dcab10be2123422280bb15364bd47c58b211aae310c67fd2bd1489310e5a692eb15523b9c8a2852f25962a0c4b38aad1066157418f923a969b491452a4b2186fe483439a87689537111424680bb1aae140e15386831e124bac247852f128224fc4b288d32482157450c80d11475123622280bb0a061ac43da877d1a622ac41618a9d1ab60b2472a84710e461ba4166927d091a38942dc82470ece1dc424c87310e661cd409681310d36081c2ed80bf007512363da8d310d621df455882c3153a49f491a82a71ab60b2472a84710e461ba439582cd078217cc079868325d6310c398869b0bb60af439a87330e621c8c360872b153a12343ae849904be081c01d9173017e03d48398a9b164228ea54dcb4d1536368a246c771091a09e2621c7690ece0e1424682730492175c32392268a0748d43da84450a06356c614c2a71572261c4f38a3d137628fc524860707e2320255cce250579140e3da8d5b246a0a9c22280bb0d064bac91a87b50a060af446acab91e11140e3da877b160a1dfc5dd86bb0e6615440c6876908ba179446a8c290a16140c1348496957317cc5588bbb062a1df439183c10d822ae45188a09147614bc30388de95732d343c5896710ce20cc1a5852f01a2283a341ca3f2436292450586071b6511163d7844525f602ec39f87af0ece11142d68ad11da60bec1f186c10e8e3a043778409033e070434185f10be62ac42958e4305560f042dc82a72652310c2478a3d157228b2621c2a72652123c8398ab919fe282255cc52f00422ae46218f8113b626bc069900b2726084c9b18d18891f123c5185073949628bc5068f079fa62ec489f4e818f5e3a04222d235190e02ec39f87af0ece2b4476982fb07c61d1c2de8409033e0704222852d0b720a9c7298a3d147e28b463c8a0a9ca741cc5598ddf1ca60f0c7c48a0f13b6310c7f4883311a6223c431887f1d6a164c58d8f071a25385e40e81589bbf385c52544459c3e4d9c58285e90be217cc88d84c51776006c2228ddf19b932ce29d8cb29573034455c53a99486181c58f53a787061dc267fc52f03ba03fc656887110ee2d2c5dc88571a1204942c48449008633fa752cf81083a032c0ac83031d494e9611f8b10a7474b24444869a9fab) (ReplayFast.packedGroup 6 0x29541f58e6f1e12259c4b687d5193d30a683987af18513476009892a98f335e41a582131dd530a67128edd143d2ae63618a4e91ab09a42fd833f11aa28fc51e87b5157231e46148a0a98f328f46468a3e95731cfc312862720a22a9c1f18c7923e6282a46ac269157217ec19f8e53057a23543da8e2491ab0c8c19f82bd0f6a3a9433388d51a3a1dfc60583c112ce25b441987d50a5e3d4a729c269157247cc31386250e7e0c8c1e18e53237a283c55383e31ec1394e2978e52a3ef0f0c1918c3d12de281a729c5bd06460cfc7f4888f15260f947294ab9a3ee41cc3da833f157147de8f990729fab1ed43338fd4a3e719942dc8df2a0e70cfc1f29072a3db2f0c3bc51eb89ca14aa8f4c53908c61d928ebc3f91206154c8324da78936369c24e51ab9d6a420c55191a781a61572841c6ad210509a60548a47067e09a28bbc049258145ce3c29240a237005c88d50f98bda43e28b8c6b9269540de322903696730c9c59c4ee78dfa3b9a7a2c0571e89457e1ba8107020a47aa42fd33310bd2f7e5c38bde9be343946f84d9f9b3e01a2873c08b21cd451654e93809e4300ec790511ba2ee05d205ecd3901792ad62328ab4928b43944a251138bda49b2847c025211d0a9619982a4a1f34acc72c50f5866646aa874c06722bd41561999054a1af1ec494e4cef80ce33ba854c571262942260e491f6a0a71d0493750378e6e49fa80cc01321113fc631091129f2b0c846554b398a6a2ce20c3c73b030d2ed62f78bb49efb1bc48b84f65a3d22b2a15ac551056912c625883f89d3f0cd474f4f4585a2469a774c54921f13b562a18f7c9d7715f48eb4e858c8e3a12752c38d25d539662f6933c925b133449647ed81021fb270ac4cd1cb1384e1999036836f06dc87a4db3886e42a202bc2d100ad368e5518c5514fa08f454f4cfb85620ae463d86370e1911863a4894f178231744ac87d51526255456b8bbd06460f0c7d780d30196270c4f7898f105611823afc51f0c7111868b4877904261aac7b68c550d9a118454f42e58112022c212426984d202a45298a5d14720c8c1e1875f05ca2e760698f80910318247ff423d8d9e08f432d42e58cde16f453783c30646294c52e852f13fe274c4cf82e501960d2c434886310d62f045648ad716122d5c4488b230abe2a4c440864f0d5a20ac7b948818436192c47a8f7285cb0f0c29782e510d2218c4358bc115922b5c5848b5711221de45918eb515261ab462a87ef10571b3c007865a85cb0f0c191852f0696243410d821305ca20ac355888090570f0c62a8aa3116a2a7c231882b11262a4c257891b0cbe196400788298d9a29f2257c8571052161430284ae9057118c5ec8ae510562c8c257475f8152294c52e852f14720c8c5358fe910c6241c1e1834b1ea2032c246ca6f13fe274c350877884c3032c2978eb522d2084c172805518aa22fc130426981521bf413493670ebe261c4f38a47147a28fc90d8a2d14921d34303894f129a255c5de8b4b17822cf458487d71f2e161478d846516561234192832717aa0fd44f8448d9376279c4c3866f091a45a400181031ed92cae1f990d68ebf02a413493670dfa1d7c67d8b2b14623b5451d4b2b8cde16f419183c30e9a253c4a68959177a2d2c5e0887d167a1f54595834b1ea2032c6d18f5107860c8c1f58e6f150633ac5a1933313862e726d1c9d714063e0c2464cfb94963b5452a475f94a6297451c8a7325da3ba2134c0a904d2261c4f38a47147a26ec51f921b148628b43a6894f12aa25345de8b4b17822b5c5488b09054e3d3c63a86839d6a45a45918c550fde174636c934084d317440548683054e09a2341c68306460f0c3a6894f178231741a5874d129e2f045958b4b177a0c8c3af89ef138629644a0855922d2084c64e933e8ebf0c8c6754683815228e41918a5d0a5e3fa443183c3069624347a780cb251227fc4e989f88ba302a45298a2f0e9a0c8c4a7894114961d344a78bc106460f0c1a5894d152226fc4c586fd1d02046c284c53b0e9a253c5e08c5d12b21f545de83c306463d1c8b4821319661ffc42c90e901ad123675a9169125e1de2165c2a7106509a69ae8a38815302ec24680a904d2152c3a085ad0b3e1db406f910509b230e424e42698176123416582690151111652a875f149109a62a587410b5a167c2cd876d0ece037c23584d918723d940968385103209a413285e315621ddc3b991ed05a6174434980b71bf902a6165848d088a02ec284903f01520e042dc8cd30eda2ac43bb87730e621cd47ca836301b60b041118a9d0d2e01e494b40a98152111424687470d06314451f921b14161b2c3038e131ad931463658a8312ce25a44b6887315ca37143ea8e8118a2263c4f789c31ea60ca468c8f4b078a0f1c64a883298a31b2c80c4683948a266c4e78a51243e296c50a920b03ba39bc4b3896b155a2f6441987d71d6a161419783310c8233ec2318c7f1911142605484450596123405d850909f64b62284c0a9088a1234153868325d63c246289240815302ec1658509207e12342228da3070216e4669876d15621ddc3b9873506ca0d8c06d82c1044602a26d1c445143212345388f8314aa297c67fc1dd1406268c5249063195a03fc438887710e62d2c5dc88931d6a04942c9841f1d4e3fc2284c4450596123405d92651b4613ee1c185b90eda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c90584fb1586285227dc66b188613ea79fc9fb133614bc4398bd90b0a32c62328cb099ef1c3c0618a4b19ee29526b6d04d171d33de52886cb0c0e27ac4c58d6d12ce21cc5728bdb267232c6231872586420fc48af40c38e8e052c3d78be716ca1a7c38780c31a0628c45178a370e4a244c50d47259a0628dc4c189b713c628d47128a0903ba32c447e8939214e1c1c184830303ba220418080cf0e4a322a658c0ff0a5e1efc40a8bd915ca19345968cf71e7e196c22780c52641030e3a3814b0f5e2f9c5b2869f0e1e16f406187af1962263c4f789c314b629648be937b16ee389450790d911fa24e438487070606147c369c1dd01a21b4c31e88131942049c0d891b8a1b32ab440a88671b1532c6061838d2256224c47e8923127243643d78cb123e614bc83d873f110245641e683cf241e0c0419093951c8d483e01390c112fd47ce6f687070d8628928acc2e50e520c24181830b12fe45645124cb18f5e32c28ebc6c322530c0c384507b807200d401b907a99631cfc71288812252234c46c8b0b159223d49958bdd2106475c0ee8cb10c85475e4ed8a1322b31b0c4968706a2532e1c62689db142626bc36187090e0e0c24181892ca1b31ebc534852f21b2289c5c78907121e24445858b0916ae21b48d38bc3144e27ec4e7899b0a5e483c228844f1646479c8ac8a7d118a07543049128a1b3436471288dd142a206c07f8ca0a2571efc5568bd90a5e469c3d78b8f0c9a40243278c4d178627e44ef8e2513b543666268e251429030e3d7873f1496262c4df8a51149e1b0c06192a3112623f449c87090e0e0c241818e25141a32c60ee88810c7a0c042fd83cf22561ea25f3ccb10ef5030e5728873102a292c4f5898b149e1b0c66d8aa1254611942318e25141a31d454081dd01862cb233cc7090e0e0c24181851f125a182486e8dab0fd601542318851117e12ac33c828720ae000c32d8be70ef124b628f86c30a5e29f4180884b1142034c86e91a716aa24b446986791616415c5504f7d9efa0cec0b690d8a20716e402c4229898208a27bec6f1053a3df432284c10d39433e1d98698a0e7196480084650836228a727c4051c9d400632c8f4b08c6114a7fec52f1b56119447e893912ce433c59590010fde3ff462a4f2d8f12259c3df8aad208a20cc8418eb522051c3e3a3814b0f6a1c3c8764e678f1a1e241f186c11af935c63228d70981f1994607478f9bfe0d220a5c78f148e052c52e8a7325da294c2978ab51cde259c4398bd90b0a118c1f589ff133e0ca48af4dcb84f209d4176824895ab07746568c99165909a62e98ab10ee64b0a0a5c78f04d228e45298d4d14de29746e586090bf614bc52389d313fe267c19488550e5e20c45ab8879124a330c6568a29142e0df40a58a6b15aa40fc7338337066a240c1fc8ab10eee0daa733d03f06ca1ddc733414b8d861a8457d82810295372e3c782691472294c5238d4d14de274c4ff899f1b962972733c36706ca08841ef8f8b23ae4e7a729cf1b269218f26e5c52f0652215441891e90eca2d5c42b87d715922b5c2328eb51eaa3c6c083810515ba368c32d86ad0d9e193c10889f09a9b1ec48438ab11b96338267fc1dd03b6035254dcaad0ab91e3e134878f145a28fc51e89e7130e486c05485fb246a291454d8a490d960fc43c8896717b22b947cb858508ca402a628cadd0cb52a6e91a8a45153628743d7903f14861b0c554c6a112252a6e39f8a978f5e10fa43bc96717b23e5a3c7c2691ca62a5c43b80a90bf61e3c52f8a5b20e2259c4398cc31442310c628478f9a9a09a40548e53152e21dc5548e671cca17ec54d925320e633fc1c0878f0d3e47cc39c86470c8a25cc06d8e5e8f1f1e3c79651f3a5263f2a67fc52f19fd41ce9658ee7159d353613480a91ca62a5c43b85fb153614bc6218cff98a233fc50c4a9b94e22a6c8384aa98a5e17ec51d82a71d824d0a43bca97015217ec39f86250c4e1ebc43b8a3114b640fc52c86c30d42244c21f8a2090ef353421f80930a5e2aa43e989db135e281c47582d510ed3d4e47089151eaa3b7656e8aa09a9b14bc4f189b7146e3eec16a887714361f4c7128a0890ef0c2c661887510ee21cc4228ad710ae224c591894b18e2353254bc0a90bf62a5c91a8a3b14624d0c2978edc952f02a42fd873f0c4a189c91a898313c626dc5188fbb152e0f8c1538c809ca702a41348a2f1ca648d452a83eb14a217ec8498c5118863842729c73f246a1ebc528903f149e1b0c3508e53122619ac50f4e5387ca307c3b48a0d1d020dfc4398a1f11263a9a46aca91161231d48688585047e27c2134c8d514a6297452382690646274c4ff899f0bf6394a553d36b154d3c260b1819c9dd7199c9d34edd8596259a6adc76711c61dc268ec6cb142933e667c913e9853004400a8d1c952f1ecc37687a691ab09a446a8a971851327e120823f248530a652285fb147e28f44f3898713760a2a590d30712dd2a5e13488d518520cfc54b82bd1642310e2dc80490cd6144431a81c7037a3862590c33f1642310c3658d5a952f09a446a8c290bf62a5c64f8a5b07861ebc76d8e251441327e3d78c9f1c4a0f0c76d89df12fe26cc1454c9f867e38945bc4a9784d2235461485fb067e327c1918021152e276c4d78e5387ca320264fc3e5091d2a5e1e18a96985317ec19f8a511852) (q (ReplayFast.packedGroup 6 0x33dc39c86450c8e16b473c816d1a4e35fc6b083b9053a188c2084d278eee462c25c8d0c99ef1d042a5873d0b5a24ca622c3830b621d046f249338a960ce419d8e79098224cc543877320cd24ce1d5934d1b251b8e1f885d88bb71b8c95245d99a4e1e2a240d01b1895017e3a3814b00be176424089331ada176a499c73f126512062ec848114b2297c3a3814b00be0ccc91a83d714b61a846dc83f1241a3c941048cd48903176402f8747029648d42408c450c8a33da240d2350c8e120267bc9310aa632c22ecc05f246a33dc3a3814b00be176c2ec4b4d8d86244a49dc32d0f81176e19983d70f5e1df43bf8d3715624bd41628d7f25fd17662ec8cf70e8e052c02f833307ae3a7c49d8ba90bb61a7c55fca7114563b9c489493b802e17cc558822325fd176e2ec805f0e8e052c1eb8cf7002e0ccc5d4869f1a6e4bfc10481f71c0a0f8c66a8b4c8bb333dc3a3814b00be0ccc1eb85d9112e192422085db19a605ac0b292ff04fa089c7028067059e0f8c3be893b082202042958abf12e6030464588d3167a2c2c5a68a7114da33445154b4d8c0e369a55fd1050ec61d8424d493b94a229545278bff143d176e67b85d90c921d1c0a5805f07ae0ccc1bf920d06ca089455882a514f2310c57c45d98e8e052c02f83d719ee0ccc2ec855302da35fc39e82a520aa0b043be875706c517663a3814b00be0f5c67b833312762d34669816b02ca4bfc104827d044e3814167841117521df403c85db0bb20ccc39e875712e6030455f8c8b0c0e482c4698a6d14562c2c6684abf99162afc46c845f1592111c22486509b4f1e8c3c84cd386660a941de806700c609f494f493b8e8e052c1eb833306fe48341b2822515622f7c1528ba909d2137c0b58af909ca24ec2f08cd31cbd24ee2ee893a99ef017c91a8cf6957f14bc55f4d9f83ba286267bc05f19ee35b63d7903e99ef1d1c0a5805f19ee1cdc322864719630ccc1eb8d6d198e390403c8cb09adb2ac45d486b71b3d33de3a3814b00be33dc240c29f002e0ccc1eb8e051d3e0ef40b28a8725fe4a642404cf78e8e052c622805e99a739f431a4c4586660f5c81f8c45197e0d8c1c0875715f21cf46b88b8d0aa647d4658c077082131161998c45044e0b3c94c8e40988b0f5c199837f044a0d94558928b17522be435b8d9f171a15448fa9089082130f6495852f1a592f7e887806902ca0a925dfccd1140d24ce8ba87b31c3e07d48de46e38bb60eea27bcee30c7213dc49986e295670f34180470fa0b60a8a369c3ed0606108a0adc82302b513ee231865884eb2b0c50441f58c4e076620387a8828f0c8461e40c383ea092202fc70f0186017c4f189b7130628c45178a37147614bc7ce86071b56051c47e8f1b1ff9051e23184651306278c5ec8ae51f2e2b745eb40fd83b218f202fc70f01fa296c0618a5f0d9633dc02f8acf1441017e52f814712ce09d430585fb049624e447e889314b61b2c4e189ef09f6076c1e786430a3224ec507805f0da524ee3358049070616e46d38cd289f7297c305860d14b61b2c7a589c313de263c6da870b0e1218dc356830107e6108a13aca5b172e297a0a3ca5b14be1b2c4e189ef131e1efc421886715ca420c0a38a2104320c2c7768ffb0ca2096c227931f154631543ed8a9f008a0c9c6a1414794be296c5728bd7045e092c335814700920e0c621827504ee334c1638ab0828f270c4c790d9141d03f679f8cf70a5e030c3a3814b20f613ec33c80fd0c0e1b2c86e8147121f23f47718ffc8cf32e1c5a98bdc828f1efc4218bdd028e3dfc4ef414790e614bc30386cb196236aa07ec52f20f60e342de89a3140628ac185893b112623f449c867901fa181430481470d9e29f448786ab0d5a1bfc4bccbbf1545243e185852f171e37b4483890f0c6e24fc5ab84250686322a0a3c30b1ada1c2c34f8637084a108c1e083e30f02382c0a38ab081fb0c2c49d88fd043214bc83d90dd01fa1b3c3668979171e3bb484186ff15463d0c3204979920e244458488470b0a195c12a40fda1ba0c2c49d8939043214bc83d8d6d1e961c2c6d586ad0a3e118c5518c550fb625e442088e1122a3aa412d8f5514fa03f402249799282410c622493b843214bc83d87bf155a210c4338eed17be46ac12d80d1226113ee67b852f1e7e41ec38780c30e8e052c1c685bd1276224c47e89390cf213ec4bc86070d9643747718ffd15663cb44bd4979849614bc83d89a31406286406881dd2016181430489790d9e29f43f787d9008e049c409901f977a2d2c8d549798c0a0774297907b1e961b4c356901f079e25e280fc1dd01a22a8c3ed8047219a049a369c70906061b4a805cc8d14313cb6650901f1ea919e64b389390a5e41ec7738f030cf2181c65390dd132e3ff233cc9391dce3c0c7a589230a5e41ec4d18a6d0d4219e249dc24b0a5e41ec3df8bd917ba3cb427d904d0c0e3e5c365852f17b22b94591865920163b8c49d8f02a0172b94805504da1b22862796cae50a5e41ec773865908be41343038f2d011648fc4fb4f2d95ca1964231852f155a469c3df8bdd20f63cb2826c7bf17ba19ac1258a6d21b21a8450c864d009216e45e74f3f99ee030c3878f3f144e29c4826896722aa45ca826c21913f6266c3df887315ca194499c844f0e493cfe38780c319ee482c5388f3f11fa259c67a8a690e1e) (ReplayFast.packedGroup 6 0x255c3eb894d1612253c5de864d1e3220f465bc4d10c7113161478545196e3ba4262844908b642a48f1857502c6121424380690c4210c43a6838923de253c4a69259177a2a448fc864d0d3e1e043bd83c105920b34161879f1e8e0bf413c822f201a281a262c0190c4a151485b91ff098a137c6498780996f0a3c3138cb71ce2478a65bd0b70532065c7bd4be78cda44024b8c06508b60a62147c6270c4a18842a2828f105e004400991bd003a23c43508749129e255c5de8bb90c9a11244b88d39216e32dc47549718892189c3128011105e151494490b90532019494c42998a8a15cc7ab90b6851f0a3c2a28be717521e043cb918b07b20f6c22d935312e10a3e20286210a8a155c34f8d37257a0cfc69c83331c0a2e34066828f053205b43cb806900f21cf4264842722ae03043a8895717721c5441ec75112ae2ee44aa8ad71b8a253c5de864d199a114c454883d25ae296c96b8cb514294b5e3618aa10e120ac47a652bd880a189c31292bd258213148c58d0d211a01e2960c54508b6137c88985e6a57b006422b897122262b9a0b4c1690bd14ace41c8f4c86ab1bbc25f8afd06a93fe62a28ff8971317b435c8b889d271cb41cd4deb8f2e1e6c3cf85ed0c4e15147be8e93088a20bc01f873d221637ac35b86990bce0eb43c0529f94b632b450a529d87de2a027bcd2691ef2338a57ac3ad15ea1e0294cc62502ca065c2f38dfd105e1312846c33900260a646f183b6a02f34dc80b4c11982239c68468f7b1ce14a5e2a285e1010201f43f2914aa5271a84598528b81c60f4a944c339007d49fe1e687c8a02b40544b7527da5ae037a93ad1bd11d62b54828526f83b6107a1e9c333081e0f4c16083bca4db064453a5059a0b21382417c6250c4e0052218c7af105d0d562a286250dde12fc1aa85e90c8a10c20c8c1df032206542ba4f858022005400e4eb7842632ca70fc3e520a136562a28f8522ca3ada62bcfad1db6414219ec01900360cf44ec4bc59b2a2f1470f47f1a44a10243f88c569c030a4418782fc94ef16dc2a2911f01d20e0470085b7070229dc07c876c912f16cc5d2482f912e2d94417525f86fe4cea44bc8970b6e41be8378e58912f225c4d8c5450bda03343bf906f218615e244bc73f112e26c492f8d6d8b6635b292fc3850b661daa929c55109823512922ce99148911ce23981dea487138c295524190e631ba91fcaeb1a1948ee03e807706761c3a91aca5b243e1612387c70f077d489e52f8a3b227e286290ed37b14b51ad614b86b50d2d366e0b68d9b1595484e36291e0a1df0a4c1de4d9ba1de366a907cf051455483636286a123c319d495a878aa37300540098fcc8bb717c48c58ab10be62a1c14b85da95d32ba439d910b0d6e12e43c092750bc92ba639e91a315d21ae43c0515984721762760c3211d812f9619d8be4897729e425d85e2a2a71ccc88485e2a263238c51d4a7995960a641478a7900f144ae4318d78845301f403f8228a19b017c2a58741015218842d6921d0b3e1ebc62050b3932e272c4fb8aa49f9b010401e85a49bfb4d841de4cd38e561c84178831692bf17cc5dd40a980be3574054461f87822d1a222c3391f990ad6117820904e502a66698445056a02a4524906314e228ac9cc8a188153111415a804b00be334c05486230c3e17ec3a0854b258e4b644b3887321121b2c83d83eb1bb6117c2d685a109c2044c8758c31002e37f44b988970ec240fa270c49b0932138429542b5888a334c02f87410a9616c44af8a4924ca29c4515931925960e04661830b04720f04318876d10e221d45de884515ae4c9432f8255056a117c10492b723c1257e02f85b1088a334c05485fb0e824b1c4b3887325b20e043b6895f21133fd4522495f867e4b1c4b2892112ce2b9443987bf0d9641ec4d683eb17b6424c01c895f19ce1a8457d8bff0c9e451c140908f1619257e2a5863112bd26b64d68e112125257e2a5895f17b541ee5678a1c9c070e04701444599a602a42fd805f0e82152c2d68ba5188a4ba422292c712ce21cc57282a717b6117c2d0904d81ea454a80dc3831c0511e632786510d3e112423c500b92421a8457d864f0502423c4a04f4398de28ba4afc45f0b42043401e932512bd397e1fa83009b2b1d648db4cf78bd236542f14cd399ee017c3a0854b26a616b467b805f0e82152c6698e5f0bf6188c08985a108be402c7bf8f42a017092c7bf8a551346275c5388a191dce2e9432c8a3b122a246c5a58bc11772362a7bfcb8512ce2b943d186589cbf152c2cf8e5f1032044c2f485e300fe365279fd2a314a135d661f8cc899a733dc02f8cd314aa31149224cd399ee017c2a58f3f1aea334c7a1ca71145629b47738aa899a717ec3a0854b20163d0c19983d71efe0d8c66982270baa0b3c5d4500b87023d0a7fec6a119e13d0e3d18b8512ca3d0c006896d0faa0fc499989691b8a259c43387bf20521a849af8cf10c9e19341908f4f136627e27a1cacf144935d63a0859b08d639e47a18d751eff0f5c4e64f438e820e046bacd75147629c45158a6d1b873b9c5bb4d7587e2167c07a8dc318de35d41bc4dc38f46370a79fcc4500bd3aa69bb8a369cfb0fc468b4e5f8a96166c2cf843d103217a26c9c7411b25387e17882769b4f1d048594d938b5a35b6335876699ef33dc5b2cb6517cd33de02f87410a96))) (q (q (ReplayFast.packedGroup 6 0x18843128627051e0cdc07180110de20d547748e77017e177c0b180691d2e0b441678d6686ab45942e98a851d2d0d1e07185ed12b63e2c77481e11e122a1a147c0bd03a6116c22b81230a8a17b44ad903f06ae1e5c31840bd868e02f400b81d30892048c21885450bda178c8328f651dd227940578fd10b4e121c14743478246189405e862700223df431085fb002e074c21885ed1dd20d1c15385ed08921d34624894f0d3e2f043c080f907820a3c1aa8487069603047e8435592b21f544ab87d7146e1664504428f87120a3c1a3ca39148e297450b83e51e0d0a3e624869f0f020f048b08dcb21462af488a40bd82460a3c05e854506aa0d1a219c45f0d822cea05ec43103a60a3c22d84570892048c2a285ed0866178c242816b02be01dc0df80bb00d22a1c32387811b3a0a9c1e082c9059a1e5439e81ff017a2ebc1c4857504e2169c5bc90a3222a4b7c55ec749129e25345e08a91121a48cc10c8cad140d02f605d85450bda178c2da8b07017a167c06090591f5e012496d44858a8a0a3c2f685e303a6116c2248123086205bc0318165176a06346ca87810d3e169c6248a39148e0f9457a416f80d22e240b7428f8862188409181d30c4e189422485450bda0a3c55e848507122b542ba8487158e1e6c3788bc50efe2de41e08c5695ab030486187810d3e2b52563c45708922b1c51c8a4712064aa41f2869f15eb3c448f84ac7854e1d244a68a9115ea46f44758e1f158d2bd603c8c5325511216218862103a62af4091828f089203e4242869f1fa2030456acc4915a92af62f6812308ae189c31286210b6a2ed4543877b01f21e6c82c92a90075074e2f681d2950b015c8ae434780fe12fc6a2425f871209c20e9c347024610c42a28a8507f217842f184b909b22bd469c8abd26163f7c85b806901822eac0e9914b00ee191c19a8223052a02ec2389207040e125c117825f221a48bc3608c6915a9074e218816b03a61bca5d5c07d1efa05ba57ac299068f188409184310a8a17b472c90b90b6a0a3c8ff84b9068e2af4543895a868f03041a38ad5948e297456a8a16868f1d244ab8bb924f248145048cb514610a3e6f58b6482470a3c0918d5715ea10c41a381231aae291c2189281142e17b47ef90b914ba030456a4347868e0a3c0918d5715eb116c85485450bda178c2f0924d1bcd0d1e6ab9281067e048c14784310a8a17b42f183471fbe42e42f0930b252e067c060849f17561cc439a8751129e25544ab892115ae2ee493c871526a239c47588ccd0cfa082413d8f790496481c8c08af51f153de633e82e303d20abc10e932b1ce61b5c41a89fb0fdd3ac64a7895712422ee433a87149aaf10c40918d57148e28e475890a9051e15142f685e3160e051450b83c307ca3de26abceb1024642a4224828f086215142f685e31fa2178494b8b07090e12143f28d5700fe018c0b780170e9225341c48249152249648db9089216a339a758c5ed1d613dae285843d19ed3ac61478298975747740e087ac95eb019425a807702dd0a662a293691ff1048e14c828f02462bd422d8449086229ac53786a10a8a0ccc2f685e11a72417c3f28a171e8e4dcc0608a5d196a3c444094af582460a6414784312502285c5358a6f0d4215142f68fdf2172178452e80c1093e32d47b5881282470a6409184490bda314c5d4499d880a4d62154ca791755048e218828f05324a042a28333067e0e342f685e307ae2ea47ef90b90bc205ac34f899d058a0b3c060849f0ea20aac1db9181129e25544ab8405049624845dc82a90e2a2bd466681e5043a20d441d88490fbe011c7588a5b02462852758c6c311ea0a1c33d4af58a8a17b45d485e12616137c9504299851e0a642188a3914d629bc35089ff133e15142f685e322261784565897102ca112422b87e515ea462c94484ef26e60edc52e83e30642193436189070f9a2a44231915e853317b414c496184f619ea14cc28f0a8a2b2c2f18165053211244b8918b18a61e020e9d1bd03a623aa091c0ff02450a3e2f68eb11dbe116c22b896108620a3c31391e3201a42a46f3c95b1a6e1afc6f38f469d6317b44b09281051e10c450b90b701823ac42188a470c422b5452e4eb1886229ac53786c3216e03049408a170d4210c448484050c422974702827b03ba2cb440989210ced25862f689611dbe116c22b844908620a3c51c8a6b14de1a843108a5d13a6267c2de900d148e0c8c32690470d861f344838bbd0a7614e4232891f126e39cc33b8f4b1d6212aa806c6270c4a3434481918b211925862f68431051e28e45358a6f0d4225842188a6b148e0c8c2fd854521f242e42da80c123fe285c24f83c303ba0d2c434886b178224943eb88910cea1904381842492c30a3c2188909080a28e43108a5d0a8a396485c91130b6a03042f38ae7142e26740ee878107820c844b08b2c851f0a3c3cd84c495ff25d457f8e149ef713e470a44c58bda03343bd877f25820b4435f428f8bda189c3128545051e131441780110026007447886a10e92253c5de89210c9a112485b938523fd3ade75b8fe89eaf01a47a3c95b1f164572608c209199920f6102873c898b13141478627019a1e5c41e8c1123c520f62a284c5051e188485b91ff1a72127c060833f0bf6155c3a8894f12ae24845dc871524f24d4441e8e718d422b5450a483d8ea2) (ReplayFast.packedGroup 6 0x1d244aa8ad7129e2d2c2978eb504221b3c32d42b58e9225345848c050a5e255456b8b2304223d52134c52f1d4504d609a82691fce0ad2134c1350a1209a4323864500f202f42fd862105aa04d47be814b0e92253458489570fae3b8c54489590faa2a444aa8dc5129e2d2c5de80970ad600e4578898f14b63c6c1f283291986308c11f86571e96118496a8ae708521ab454c4af1817a17ec31082d5026a3df40a58ee315ea2a22134c5090ad602f42fd862105aa04d47be814b0e92253458489570fae3b8c5448a9104d2266c5788a5a84d302f42fd862105aa04d47be814b0e92253458489570fae3b8c54489590faa2a444a78bbd0de22c1c4c78f1b07ca330c74c823f08c228c481f82691f961a7c5734b07817a17ec31082d5026a3df40a58749129a2c244ab87d71dc62a24548894f16962bd65c38af180724dfa2b5c0bd0bf6188416a81351efa052c3a4894d1612255c3eb8ee3151225643ea8a9112aa2b5c4a78bc1177a48d4602898f13860f946618e991e3608fc5538a31207e196457382690ad52b9e327864d131a32dc8df4aa786520f945498b1b1eda1b3432c4a89a436261c51f85850b0e041408389f1065633aa284c1351efa188405e814b05aa17ec242ca4b14a228f4189c9bf13d6262c1f283290ea225345488b091d320dd411f8105020e27c488385850d9a14e482742b58de21ec45534135817a433409a8621017a00ac242814b0a1202f45258a3f1a9a28c415383c30e9a0f94811894f129a2a545078bc115224b340248c5d21a20c4c15a48d5903a1cb429d8cb3050a4b82284c621017a12140a5813505aa17ec6a684870a5e1d344a685091612265c4fb8a43146a3d541f2810511a9142605e85fb026a1884242814b1a9a121c37e894f129a255c3eb8ee31612301423184650a5e40245a58b8715222ef416a8509209e28b2284cf1b1511121e37e898b137e293c51e8a2f0e9a0c8c4a7894106460f0c3a6894f17820d2c62e89590faa2ef44a6896f140a3adc2848859090d121624281349513327450280551546232c8d2448783ba093a242c405090e460a09ac0bd219a04d454485fb017a188452e8a530a5e29bc53586c31b56117c0a58405157a2ef4350864d0c9e112410484848ebf14cc7c988ad0ebe119a563c53b0e5a4a748af41358c4202f42fd8749129e25544ab8bbd1b8a2b5c3eb8ee3026a263c5258a5914b645f48fc8f1b19b64a4c7a586a1089e147c38484670612471209ac0bd0bf61d244ab87d71dc62534584895515ae253c5a58a89067e0b5456a852f170e30147aa9009026a29a478d8b231d6a08462318107020a368c4f886ad0422333209ac0bd0c421d244a68b090bf62a2419f8ad5180a117c4a78b4b170e14bc4ab87d71dc6255456b8bbd158e2c8c64e8dc9026a11569ba8a44826b189c312840506660f5c5c68ba9211a26743bf816d0d3e2f7c3cb801d199a11541048134958f02f43a4894d161217ec544833f15aa3d54602894f16962e1c29789570fae3b8c4aa8ad716462b1a242c3d7090e04d43cb877e826b101424283330c4a02f41eb8b8d090e32fc9a983630f0205940778135026247ac24a4ad58e92255456b8dc5129e2ef45278a510d42450c64186c3154240046788709228e22a41848d00958f118c76e4a89817a18845448a6b1472052c1c68a6f0d8602f452985fb0c42297486e852f05aa16f46d58599157b1b0c2978dab08c611944ff899f1ea5166653786a10d8627fc4cf8bbd124212345028c9d000601543f588bf10a20a1c2cc4a898b7a02f42fd862104c1177656e858684c30b543a4894d083609849c88a4484c31d244ab87d71dc6255456b8dc5129e2ef44a68261145e28d44db89831a064ddc5168a31214e196c7a584fb1e360c248a38a8884c31d244ab87d71dc62534584895515ae253c5e08b4b177a177452789971396296452192cf06f60f0c19182611f5d17763a489570fae3b8c4a68a9112aa2b5c6e285dd0e92253c5e08b4b177a25348a18c83157a270c51f8dff06463c7a55ecb090a5e40247aa91a7020a27e220dc74912ae1f5c771894d16122a444aa8ad7129e2d2c5de82d513ca29444e7899b243e296c5348a3706f63ad45918a05083631524f2c74912ae1f5c771894d1612255456b8dc5129e2ef44f28a2f146a26dc4c18d0326ee28c4853865b1e9613ec8838f1b08ca3d541848db5228e31540818a9e93cb1d244ab87d71dc62534584894f16962ef44f28a4f132e272c52c837b0a5e30147aa908308ca3ad42318c552166040c8218a9e93cb1d244ab87d71dc62534548895515ae37142ee874912ae1f5c4aa8ad7129e2ef43508c83140a3274872844f0bbe45f466d92931e36147c62a88ab08cd177e8a182130e92253c5de86a121ca32745028c83071a25345848921169614bc8048c051eaa37fc1bd89f918aa040c42488b51ee60a1c36385988bbb26fc52590b50d8641ca2e9c77f202e1dea2ccc67b1ef61932243cab10baa2b9a242c73b0bba2bc48fa443186423eba1aac20916690d1e1a58a1a851f01247ec41d39ed617a20b1c04904e502f69b780bc8247101492840bd8246074c22d80bd02c60a3c00b85450bda41941a3428f83a602f422d8457024610c42a285ed12b63e2c69c8a8706ae03ac19a836906ca08841c54163817a074c22d81230a8a)) (q (ReplayFast.packedGroup 6 0x18948fa8135095e00ac2cc81370de202f405d8a4b14b628fc3a4894f177a25643ea83e50652253454883730c4a1a0c284822f152a28843af87ab0e621e9434392770fe330e426c8bab1da2124a343c6871eb51eae17986f10ad61e648a485f316091d7e3788bb51c0212e4558927a8ad71bc43d687a505e615ac91e468380fa494c03c462587ca27bc4c7807d0102191c5b092a922921a7c0bc864d199a11444c6846125661f9a284c07d010214242384599826a020425785990e86152c16a807d017a189452889cf133629141f283290e922a544a7894d12b221f44a08a910faa49141ba823f01ea3ce406c859f10b2142467b81450b5e242450a830d200518962578599026a02ec3a1854b00fa020405e8625149e290c194874907ca2a544a68959144a2a443ea837306ea08bc07a80d90b3e142467b85af08f6284c1ac8f89084628d417f82730442496a312c7490c4a1662284c0190a11189609a895515ae1d0c2a5807d0102336c22f80d9271244ea2ccc4af026e28fc52c8a5b017a292c26ac74912aa2b5c66d89570fae253c8be83291a3225044c789c31f2622b426a875e895f1d344aa8ad7095e0b9620293110d82020409a8f7d0a96366c3a182e4895f04d415484af026e00ac3a6894f17823df44f789c314b228c452d83211e9e1d344a78bbd0d4231b43bc44af817a04d40158f7d026e02045258a4f14a2152c3a18d9b0d861d344aa8ad705cb196422f807d22750ad615d82b7199909861b7865e8457182469f4137826a04dc015c6ed00561fc209bc0bd0afa0b940a5874912ae1f5c99785bd05aa02f42be822b05ca052c130866f0a5e1d244a68b092012253c5a58b871522255c15a86090c0a1f2c3f988bf090a106a099c0bd0f5a2ed439a84d91872130425c84711f162eac24985bb026604dc1b244858c0a0f9482780050c49106e5a58b870a5e15f475a922b001a0d7619590e313e2113c25742b585aa02f42be822b029614bc3a4894d161240244a78b4b170e2a4415a42f5970e2b9c53e42b58b0a4dfc5444261817a15f4172814b0e92253c22a80bd0afa08ac29782e502961d244a68b092012255456b894f16960b54591826113ee290c75a82b50c1229f44a78b4b170e0f9457842b593ee14bc4a68b092012253c5a58b8712ae1f5c16a8f1b05690986115852f017a15f4172814b0e92255456b894d161216f45919009129e2d2c5c38dc505aa1b0c7818261067e0bd4304806f0f9620ec45f848506ba1a8496b42f58e9225546e286c31e062b5c66d8aa1129e2d2c5c3894d16122a442ee42618afa1d244aa8dc50d863c0c56b852f129a2c245919009129e2d2c5c382d504c218243e58a7d117e121480f8a2c85cb08ac16a81350b7a3df41728a6b055228e453786c313fe274c4cf838d0a5e1a8417a86090c0a29f480f89371e961c1c38483091b6a24b48d38b57124d0bd653786c3071a14bc6d582f515790aa619983d705510bd65a591a70b310b9611584051efa14bc05e82d50b7a1d244a78955129a2ef45a58ad716122e1c80482e50d820bd4702841b164612ec29789f714d228d430491ab14f912ee3a4895515ae253c5de8b4b170e14bc4a68b09201213ec5918bc10c1212ec4fd8a370fe6438c34144bb8c1214bc3a4894d161240244aa8dc51e0601bc53e883b0e9225546e28f0315ae14bc4a78b4b170e334468c82fd8e9225643ea89551b8a253c5a58bbd228646ac67d821c85cb14bc3a4894d161240244a78b4b170e25643ea895515ae37145e08bbd1efa10140408135017a16f43d587ad0e661cd46cd82a907821ddc1eb83db07b212ec53c912f028a0b9403c81e5083618244af82fd146e0c84341c37b0d05257e75e8a3485fb0b5466d8aa10b0627c41178b3905fa0bfc853441b8afa106a115c135160e02ec11586ed0fe31ec457a8e3705de1c8c4af8b048aff1d444aa894d15ae2a4427d904e890b1b0c3a4894f12aa248456b8cdb09f615fc2678941050a4cd2115c0bd14a62c1c51e81350176121430289eb05aa26fc4c5857d00fa02043a48487129a1bc45488e8107ca413c1948c231e5e109c117847100922eac5da82ef05e61fc493b82730d3a0df435c81fb04552ed63d587ad0e621ccc7e14bab89b24742583c2d5017a04d47be840515ea121a154c2a9133a2ac2243ca4f14a21b0c52989bf13d61d2456a86a112aa25346248dc515ae2a448394485960e02f4529857d05aa121409a80bd1a9a4d9c2434b07817a294c09a840515ea29447be8a4f0d862cec2028af514a227ac4c58a530e9225544a68ad715222c2455085dd88c6119456385dc95eb1bb43d887aa95e314bc4a7895916961f5475a8ae78b26189a312c6050c1214bc3a6894f129a25645a5887d15222c243ea8b872012164c99987e914fa1fbc41181590c4a0ca474c8909195a20bc62a4909878a10741568396905f1fa4402874d129e2f045a5805315823e3c06a81e718b9189e9998db515460f1420e46258e9a25643ea89551b8a253c5a58a451d6a2a8c67d86ad199918861e28aa28ad745243b992148a13154421e8d4484230c2c99b4135817a43343138625026a20bc31091bd0bf6242405e8c290026004402088c9111a00c401d874d129e25344ab8b4b16121f5c6848f55180a3c6c31c84490a32125c015801d020a119423181071502) (ReplayFast.packedGroup 6 0x47f48af8e6323b506e653580bd14a614bc115813500561bf403684ef13fe274c4cf8321037223744368f4f04c31b0c09b85d1060229f438386a3154506e6277852f234e0c8411586c308f209820adc0bd029629745de8b4b02b628e405e81b914a50986361915f06e6001400384fb04823e3c5728939026d06e6350864f04124d6c65f415b96961b0c52e80bd14a627fc4cf815b11ca23a456b887919b6174468c8c750d21056e52e80bd14a614bc5a591a702960e342de822b06422ef437e852f13fe267c2469083193a041406587c902b602aa036c6f708ee1bca035c06b00da29645348d4d146a0c8405e8ceb149d01b603580bd00da263c4f789c31496296c6a68a310e9a0c844a7894d12b22ef45e08a910faa3d3c85f8a3f07ca308c7f48b1b047e327464a406d80d606e403680bd0e9a253c22a8d4d054e33aa0dcc06b00da1d344aa8ad70ba242fc297874d129a2c24115894f16962e1c4aa8ad713f633ac196832b13e209842c4406d817a16f44c589bf14a23534517874d0642253c4a68959178221f454887d5217e28f41f28e9919863fa41e181b916364d1c120830d11aa2162035c0bd00d6293c52c874d129a2c2403682a988ca0aa2036c0bd149e1d344aa8ad70b7a0c4c9a0852f129a2c241158957129e27dc4e5806c862702f4527852f0e9a2534584822b129e255c4fb89cb0b7a1b3c036ca7d0fe622845a5852f13ee272c4cb8941001a3ad41ae406b8dfa02f4035806d1496135451f406d80da043417ec74912aa37143618f030a5e25345848ad716462a844a78b4b170e08ac1208a7d106e1a848a1901f25ad01b64c589eb137e28f4361857f00da1814189406b8dfa02f4015813500d6292c3a4894f12aa2ef46e28ad71542090424384ef05fa336c37e91f90d42450c22792d708ce22c441d42fd8dfa45f405e8a4b0e9225546e2813715ae34644a78bc1138627bc4c783211e9e0bf47b644878dee11dc8de42fd8e92255c3eb894d152207541f78c6f036218f209bc3090d4a1c22035c137067e1bf405e8ad5021a02f419f86fd15aa1d244a78b4b170e25345848a9112aa2b5c6e2852f0b7a1b0c66d8aa116463c0c2ee8ccf1a3209040358fb1106e0bf223ccf03170e14bc11583ed14fa0bd43518ef085eb3c0c5c387090e0e26ac6da4137817a1d344aa8ad705ea02f42de86c30e9a25546e286fd0d421c2418184bb13c901ae3a689590faa4ccc4a78b4b0b262ef41c69143193a04dc4c6806b0c12177c42f447782d6101c3d68733270e454a17ac6fd090e1b0c9a042e58306189a154c605180907e619483e50a5e38ec5b382f4826f1d344ac87d5228626344a78bbd0d42439464e9333129a2c244aa8dc5169614bc2c9813715461b245b38a7c826f1a8494989890e11043601c80351a4a270a06fc4071bc63e12015c0bd219a04dc0868a5d05521bc498882f305de04d46db81f9148e0f94015854b017a294c46b807d01be30ac2cd913b09b212e461c85af0ad6285c5f386871f121d7c51c40df826a00ac086813714ba235c0fc8a4706520f9405d854b017a117c172859f01ea037c26c8c39093a010c6518a290092285c0ee8c9a85cb07e409a810d026e297446b802b14de291c1f282a901761bc498884b105e60bbc17b8db70a9602f452985af142e3e2451c8631120615ac3438699097209dc9cc8a28855304340fc8135005604dc52e88d7148e29ac1f2832914de152c05e8a5313a601f404086a10d86244c138927d01b2167c22f85af19b6285c48a891d1f122ef443c8373047e402a138c019271507e605e810d14a604d41548a39026e235c52e802b064207e446c881710d23d3c05e8a5314de3df453586c30a9602046cd89ff13a6267c03e86a116ee362c9c5913b142e33dc03c845f0b5e05148468cdb0f9a167c1e0891d01ea35e459c89f883f3043409b8a5d15ae0b92086c4af026a00ac2cc86f1017614242a5874326220f8c17b82ef0c4a04340fc874906522a544a7894d144e2ef4548837501ea03642cf847b08ee16bc1398479244107e60868135095e00ac2cc86f10a124c441f182f705de18946db87430a9607e4341856b0e721a1c93b84b9026a02ec3a489590faa2534548895515ae253c5e08b4b266609c23afcf8b12b62e6c55842718e86152c1948cc31d320dd407a813d01b2167c22f865904ee16bc36691f70716281c50d897301f603048b5855c83f304d4378931105e60bbc17b83e30e86152c05d81e50c8e45240bc873d0c620c7c0fc874b129e2f0496989590faa2534548895515ae4ccc3a1854b05aa330c74c8375006e03d406c859f08be2a9c23d82731435043609a84af0056166437880bb0a124c4417b82ef096236dc3a1854b017a1d244aa895715ae2ee413886830ad61ce4343927709b212e461c875f01b203d405a92c5021a178c5f3929b0eee2ac411283688ebf152c05d845f0cbe08e450e82770b3e127407a810d0086318c50542778b5e11ec13b827307120894558895a84e301f4040864725521a7c666873d0c6208246bd91b304e201241c446258e86152c05e80bb147a0ca43a68a95129e253450f8bbd15220dd407a80d90b3e16bc23b847b04ee09cc1c484798412089455884788a1304d401584af0b3202f437881371496296c51f874906520f944a7894d12b22ef454887d506e6)))) (q (q (q (ReplayFast.packedGroup 6 0xf9437980bd14a6152c0a581d308d6285c0b492228297291c3a1936708be328c51480bd07ca02ec379819f14de294c4ff899f0a964c446db81c51eee12c42cf8ab10be21dcc3bb85af1eb211ec50b8903049246dc0ee827707120bfc163833708460da444980c1155a21cc572855d1d32115432c40df80da01ac09a814b01bd01b6017806b0e8600ac09a806d0f6206e2036c31314d61d0c2a58a6f0d4201b406c8e4501ea02f452987430a96101c569816b03ea043c36085e90bc62e3450b849f0eee28e41dd8ca104f6204c490867a80db0c4c236806c85cb05ac67b414ba24230ca017c14b00d61d0c09a802b05ca2e0c017835d21310b960a5806b026a01fc01582e522424db2172c14b00fe01ac3a1854b026a3bea0a5c13500d6152c3a1802b04c2106c0e280d908be1d344aa8ad71a0e01ac3a181350a9600ac130841b038a03643a6895515ae117c32c8135005601ac2a5874304c2106c06f8f7715621ae47ac824905ca052c25881c501b2074c0e085bd0f0a02f42be819f26ce0f8c22f82ab08664a3c81b80c1158214cc7e680970e9a255c5dc87f90fae255456b866f0cbe4cac173932f08c213dc2808a8088c301ac3a181350a9600ac130841b038a037c0a584b101b2074c05e874d12ae1f5c7bb819f26ce2ee43fc8ab10d723d6412482e5038216f43c2857d07c6117c1558433251e40dc0608ac112aa2b5c32f932f08ab1b348b544338e9a255c5dc87f912b21f543eb895515ae4ca459d86cd0d9e4cbc99587cb11ee187431c870303f90b960358743026a152c01582610836071406f814b01b2074c05e874d12ae2ee43fc89590faa2534548895515ae4d9c22f83e3033e27ac4df8a3d14a219643128a0d065238ec366932705fe0b9453e441b81be04d405e806b0a964c443a1802b0296098420d8ff116da130407a810f02d21d34153894d12ae2a445dc8cab2535106e20d806a82d3152c94786310d1a05a47e641d3821e2dea06fc06b026a00ac2a5874304c2074c06f441b88664c420e9c54b038a07040e980d884c300448dc414b8e86152c8d186b9052e0f646bf8a9d0296382c7e6414b8e86101c6f180151f99037e0358743005604d4130931080d702f406f806b02950fe65a58bc10f1e156a099c6cf268101ae09a806b01be04cc1cbc6ef097e48945da41f9945e3f4c506413381be04cc51f802b237a02f4525806b026a4d9c52d8749129a2a4405d839707c642642588cc108e211843f88a3103f21e7481f4397826604d403580df005646f405e936714b61d244a68a910176253c43e8a3f0652292c1f28c23198208bc1fc847108c21fc45188bb5207e1e541cb87370d0e106c7a44397a51e1cec2a989310442175c10385e504f61a140a28cf3072d0fe62a883f909822ac42f486b92706451220dd38d156104ce035813526ce04cc05e80df08aa0434360866f0b7a1d244a78b4b170e106c297894d161208ac4ac87d5090d106e2978749129a2c241158a9112aa2b5c4ab894f13ce0aa427d865b08362a041968dac88ab02f43a4895515ae1b044c589eb137e28f432c84650afd04ce06f806b026a04cc258845508e216f405e80df00d604d49b3802b081242643a4894f16962e1c4ac87d5129a2c244aa8845021a02ec0fc819f07c619bc2c99333090a14bc52282a91d6a36d43f88bab143a010c7b84455826a01ac099802b01be102484c81f909620f8c9b380bd017611c422a41f9a46225742f441338b7a02f406f806b026a4d9c5da80bb098211c401581f9033e11dc3a4810d12aa25643ea88450cde04cc243c48507ca4cca242c749129a2c24154894f16962e1c548895708363a642bf82410cae12146024133a6ce2ed42608471017602f409987f108f335ec250441b87ca0fb453e87f31142106a23bca3d07ca11563a8894d15221fc479741f99c3e4144614801100260ca4297801d111a00c44648749129e25344ac8b4b15222c243ea8593195a308c1ba82a904560904082857f105e07e206fc06b005604d406f831388aa0d743798229080e0c4c23b40df80d600ac09a835d01be46f4203847886bb1154377835d0f4911e622a802f0f5a46f4114831382d6485c18980770d1e2f92189c5db15d1037e03580df0dde1b04189802b0e92253c4aa894d15ae2c2423c8407090d11e609a845500561ea4243822902d6485c03b855308f1121e27d8b4b170e14bc008801500260aa411588c91aa2196a23cd1a31a4e331a06fc13500d6037c22ac7330e6a2d948d187991c81037e09a847700d60c4c3a4894f169625643ea894d021a1eb43d280df06bb12fc57e925506b9037e09a912d07c62e1c584852f26ce0e3401580df1bc6004400a8eb5055208ac464893f0b260c846da8fbb083a40641c3878105562ac21aed25723461dcc14b8698862700ac09a80bd06261bbc7278c29045205ac90b8b6500ee2b2c6938d610bb50c4e0158135017a11dc1898c290e621ccc25f8fc316c90c4e09a802b017a11dc3d687a5185212fc57e925524ae17a43b990ce84c3260437b41fd830638aa0adc2c1054501ae05e806b0296056c85f8a6e837307d40fe415b826a00ac03580bd02961bf403684ef14ba294c2978a6b13fe274c4cf815b10e2238448a89370456334451481b914720f5c19986c319b6174468c84fb04c227c40bc8097065a) (ReplayFast.packedGroup 6 0x1dfa0b7c013002200543a08e790a96010468a86330b3902e600a8013002202e43e788528173004c00a8011008200ec33291bd090a205c2d985950932470422d80b9119e15140c8885f02de497242fc0150026004401d8d150ae23f646fb88ea82df15140088c370aea062c0b740b9802a004c00888170cca00ec02085b30b2a470424d8519017246f240bd1bd00260054008892b0a5e217c2dc88eb105e4704015881713e9217e00980150022010401d8665093614648668df313ea470405cc0b91f35214e3328013002a00440208d150b5a43342ce8df30c6520be07f88111f2d1f3e3a087ce902f17f469647f192820c847dd47cf8b52150c73c47ab8e8639e23cec063052e45223c7cc710da62acc212471f8aee139c4a840c38cd616dc02480591c4a0e0c399926d00fe01f488e871f1796030c13c475f928624f413746d19a6e11ea352c7411ac91a8e39c910f081e1bd41de8dfd0d12471a348c4e706d24a1c2b885f88d1b297c50c87d314911a1e12c85748d07129c36b86748623015c0cd864509ce10dc18880688cf727cc0158a028c6b0a0c1cc4621878e1882317ce27188d189e59e8f9a8bb73e0c01584608acb0ef41db81c121b511862b284611495164e1f890628aff3a6494283788ad726f452b456588c2364226acac3141d0c667528e98823f159409340ed98160fc4920896680bb16a43a0866b1692406c2bf87af0ad6150c02e90fb0aee39648e485f51a1e03045d78017003202b405892b7176e1cf422f903b0bf619248b882a70222286451d8a4903ba0f0c7af8c6480bb19ac80d87410b522d242bf87af0ad6017458a8bb708be17ec0768f7f089229c45368ee7138903b63a08b1508da1ebc5db845f01da18cc03e86f90386103422d903b08ae16a42a183190182047c12bd18b04ae0ee208fcbb70bf61d0458a845f0222047a18cc575206e365a08fc2a7176e070c2a1874114e228ec5249063023e0f0c26a90370f9e224a076c5fb08b61ebc2d485430e823f442c9862301822ebc76f80ed054e04445388a3b1492418c1e18f5f09a90446963896715ca07d475281111bb628da0facbdb14890446963896710ce0a9c78f40ed9266462c45b8dfd082101762d487410cd62d2480d805d1fa217b47e781c721d50176335901b0e8216a45a484570afe15ac2a18627234211d407680630bee254402e90c3258a43ac03e8319236617dc3c0873d0c8e34da076c45b0c4e468481d845f0e823b5440c84570f5e01a4076805d022202dc00881f50eee37f420540ed903203d43d785a90a861d0473c80ed0aea1ddc3b992a70bca176c31241f5a342117c3a08ed501ea1ebc2a1801700ba044405b80110ee6416c39e86250c923a5c36081f48c4f03d43d785a90a861d042fd81c721d6044c319857501021ddc2088917054e189473e92c68c4b29c451d8a4920c63e545d884d48bcb0ce487745df888248da2edc7a303eb166478b81f48b3336a460545939fa217b47e0457f8e8235b22b5c6670f6a3caa284c6ab1cb513de1e3839a823f115c39e91b114760c7c52484490aae16cc27b866b1456086411c8651218e047c6af8911008a21c443687db229a0d241a6880101320f2c06b44f78b66115c39e91b114760c7c52484491ab61ed48318a710786135444988910f7e219c43e834912de0d2c1048a2b018215d468787770bee1dcc1cc827b05a61b447f144d587863f4c90791031431095e19d9288823f0c8448389111522211c436914d04ae047c1a644c58852119a158c64f0e12451c158824d237d12ee89f8c99196912c683f911f095f015c7f944a188be2f3a246d08101d21ddc7c5845b0af5121e39c873b088d1216317802b0c6911ee27585f888ef29bc5508a6a88c314c42978a5688ab299c74d84338a6e34b2175c31705d60bbc1db441b84722bbc66743978a62299a17ed0cd06fe28ec471838314ce29542988767037328ec1908a1914aa275c4d181dd20d24a345a888dd16961ed4301886d0faa23ec5388f4f0da631ec9d0405f94e207744eb805f14e61edc3a8895717722cb40dc8a5501a20bf451d903f14d906e65b281b880bf077407f857d00be17b42d98e591fa2112422d80c1231604843c088130d3e3c421aeca49147615f41e183e506b90dee1998365222203ac167806886bb489c50c88731126338a189c02b14810b1e29b8d2a84ef1e6c3ce81ca807b37042d086290c5602dc01e8d150de226e20fac5ed0c0229020d1c1a503460dd20a4c5fb005616f40fa899f13a627fc5358a7314de3eac36186a1170a35d484e822d242625944b48241061213e4217887d1242371457d8707099612ac45f88530f96015482b8149078e35020fac5fb00563ef40dc85fb005607d42be8b3f0bf600ac52a89a3140629b492487491dce2cec9498451089e25544ab851f1b8a1f5c23381371e3647120fac749129a2cf45c28a5513ae29b417e8a5e837300ac3db84c482d3005476b414b9416051c5164135802a004400988f081bf1b0c59840d9909a22e49a740bd8a5e1d344a7894d177a2d2c5e08b0922d20dec75a82a904562a92036c285073100ae05e90cd005501ae94392fe805f3bfc06a402b80da04d406f839701be01b4017806b005604d43798a47017a294c3a1814b01b23fc408781c50982285c988816910ca28e20a5ca470e86)) (q (ReplayFast.packedGroup 6 0x24aa014c0150026004400e80b9008200ec10482270ca2019c1ee844919ba19b42958496803b02e43798013002a00441308029238200ac4fa88c9111a1d244a68a911612007401f85fd134a1774868403f8026005400881a7125600a48e080411a2a46f43a18b14803b02e43798013002200543a489590faa069c495803f007634547dd801d078206dc475837d01d211cc09c41b784c2338a00ec23b1f760a840db80b90de6004c0088015003a00a48e0874912b21f544a68a91129e2ef40d3892b007e0984015824b119222343c0869f203204d471e8d370d7e450c8c884c90412234403888eb03ba263474c841f228e0f1c8df42a1836e02e437980130022005401491c10e92253c5de81a7125600fc015806700c608941ee8f4712b605c403880c10d3e4064326905508923f7c93a41b781721bcc0098011002a00a48e08749129a2c240d3892b007e00ac4fa8d0f036e3eec11283dd00e20da4475856f0ad20b1c3d591bc836f004c00a8011034e24ac68780b90de61d244ac87d5129e21f45e0826105420afc3b981b71d1623420dbc2bf054200a48e0801500260044190833f0056069c49585f702e2343c05c86f3047600fc4fa803b0eb2416c1de87990ebe29ec0db8388857f0a8401491c1002a004c0088321034e24ac68782ab0bee02e4379823b003a1d244ab87d7129e21f45de803f04c200ac4fa88c9111a00c43be8e430d3e0b1409a864d23223c8c8a18a7b11a2084c1e1839b1d8a16fc65b42a1802a004c008832101721bcc0d3892b0bee1d244ac87d5129e2f041308d1507820d2c67180c122ee23aa11dc013002a00440d3892b0052470401d87590f62467c61a91610476343c1648352847700a48e08015002600440d3892b0f62467c7dd832101721bcc61a83c104c200ac4fa888d0062460c468874d129e25645e0887d12823c8c3ea834b06920e6c29f8ce304263be20d3c0150022004c0d388d1065208ea0d3c0b90de6069c01491c1005627d4298824b002a004c008888d00620e3411d8321065a0cac560874d129e255c5a5889f1772156c2e485c502fa10ac87187c3153e208440287d902ae035402381d10352049211dc029238202e4379802b1d6627d20d3c013002a004401491c1005627d429880b90de61d344a781a71f5223420d3c0b90de61d344ac87d5129a2a444a78bc10052470401589f50a622b04060801504c20e34150841f083a06040d3823b131a35e47dd8e1307ae0afa11dc029238200ac4fa85311696156c44f8261002a004c00888c9111a00c41ab823b18aa1f9c40e87ef1d2a38bc21590e286af00a48e0802b0bfe27d2150c38d01721bcc3a689590faa00a48e0802b13ea14c456080c106ae0a821eac4fd0a022cea150c029238200ac4fa853101721bcc56081850e9a253c4a68a9104c2005400980111192223401882a10bfe08ea1abc3c104c200541e682b31f76384c21182bfa4960774475423b8a622d2c2ad889f089613342e68e95013606b4410881f0f8229f4871823b06e50a8656081850e9a253c464888d1dc20e1a130c02923820afc8de874301721bcc00980150022010468a82a1125609645be8e0704c10a8605c86f30052470470f82bf237a0f8c01582a10e9a25643ea89570fae253c5e08015002600441908743111a00c47a78357082a104c31e86430bf61e3c4c0816886af00a48e0802b13ea14c405c86f31c3e0f8c150874d129e2d2c2ae80150026004419088c900620fe215fc3e30052470401582bf1c3e0a867dd8015002600441508b8d06ae05c40c78ba8857f00a48e0832101721bcc0158eef13e90a8600a801300223eec709870f02e2018c1ea8e1a805302e43798749129a2cf460586f7129a2cf436080b90f0a0054009801100761d642fd86070c021e1c8de88cf0ace152c014841104c231cc39886cb026a05a435886950d2e12e488582a111120afc13946f787e202e45a086f28acf1cd439d8015002600445ea878d237a17ec7e641b78026005400880411a2a14dc29891bd16fa24aa078c9990c223c3205cc0b9002600540088041007603c40db84e081e306dc078416f8bfa10ca078c015002600443358fad02de1cfc01580f1090a02e400e87af15a230bc3d486f707c61f3c40b8c2d0ace15c42fb916d007e343c721917121d20f04185841d11a23eec44883231e51205e0098011002a02e400e877b0efe40f434f83c1213e3eea3e7c04100763c8424a86b7123106de0b7802b002a004c00880f1237a27d42fe85b90b6630f4475416f8026004400a80b9003a470436580f1237a4704303878912ce1efc0db8ae502dd06de07891bd0172004c00a8011008200ec29785371256233c2d984e1264a39620b7c0f1237a13ec303801300220054464888d0f122ad44b38bd918a2161a078c5ad01e205bc3a087af0ed503c600980150022010405c803b01e21d8427040f18026005400880411a2a16743a08e790f9e24ac2fd852d01e242c41bf88eb18023eea078c013002a00440208d150b3a02e400e87411cf2152c3e785fb0e7600ec7d6830b102e3eec1c280f10276073444c81b681e303c40cc81970efd06de0e681df036e3194211819320d6234240bc0130022005405c801d0616010468a859d0e8239e42a585fb0d4a23ac0ee863d120a1f54753842507c6387c1e08b8d20fa) (ReplayFast.packedGroup 6 0x1546866801d1b26118475785511c4a28442fe8a0e8aa3312c5ab832110a9038607080768a230c846a1417782ee29f2282cc0b09d328ac6618a4889cb0a7c9b243fd8dc20ff43c5449788ae124a234c1c50f59112e16782268873154c2a88076882f072446d407b8d8a29ba03cca612286298a03bc07700f601e4008441382be179a1c4c66d248612721adc4610f0a3a6c12fc321082d058e0b1825e86af0ca451f431d967a2a4473785811df90c6e25485c485c3459469c42bf8426000c5c58349030a3b92149c62b0c5200420d3c7350ed505de4258c7f02aa0b8209aca151c4a289a05ac9db13be38944ff40b395722942020d081003a010439f87af112e1df43bf804b09d6343c87485690ae21cf4056852b151a1252056d2250f4e14543d44041a102007405687330a8e152479d8897008202d4059813502e7343c2b4919a826b1ccc44b804b0a8a152400e877f0f021d84543850501d6416403f817703c2067205acf3b210200741b280eb0ad222f4059cecf258e1e8c6dc896720f621cc5728ff519ce32b45df40ad803a02b4059807f23f602d2059c0ad01d6045c03380e3210214ac09a804101660d8c95d82cf00961df488e85df13a902ce05680e301d6045c033852b026a010488280b3223a11043ad873c826b420400d8e9f044611c40258363092a126c2b887610efd02d605680eb022e038c840801d010202d40208e9f0096088c1b1831b02e617b42b88e9b026a1df41698757107904d634f86b91d9e3dfc6fd813482e71dfc3c0909b0ec21a7c35c8e9b1d9e3dfc6b78135a58e1e8c4b3896920f621cc6e287071fe9045e68780690f0213a42b940b5803a02b4075908108ae11a472c85731d36343c059836325760b3c025877d093227543a9851913b20c7477392cb184e2f444b483591b8a1a848f940b388ae00741bf9105093227543b085190efa390c34f831d1dce4b2c6c68c26815b420400e836506d23f442ba8577220a343c2fb845721d2088c3b0804120b201ae03f8173022d00761eb8333034e1ebc3da801d002e01ac056854901c602d41b29031220a1d843b180670aee4a2c0b3919720b102b603583e3034e03bc00e87b50f5e05a419983d7057e2be405980ad1bfa0a4c09a84111c923e42149c741026b0a4c09a435397ea157215fc0ef003a005c19983d72062019c03185f91e8d02d6035801d0a9e1d0407781a70f5e0ccc1eb8d670b520174206827d08220ef404080b5223104d652f8e9b09aa2e4447c40ef803a006400b81a70f5e43342a28261159634349858cb11dbd01ae00e801706660f5c5c680af19de40c2018ca130866298200ec1a70f6a1ebc0b4833307ae01ac5d4869f003a00c41b1836501de2be469b83bd1bfa2e7c344829f00820f8c10490cd082239240e281350eaa1cf42a682be826b082409a82bf8526295c52f8cd51f350a4e74d8461052634b450c4293852629345288ddf0d9603c2149c82f1422285484989850d960dbc07841358e8215342cf4031834e0074866806b17521ed43d7816906660f5c1bf91050ec21d8c3ab803106d24bfc57c806500c634dc1de86a3053e1cf4020854d08721412018c33307ae0b3c13e82271c0a0ef42b28029003607ec0e080651a6e104434e80810985007609a806b1752069c3da833307ae0a4c2d9801d00d21afc075829f206100760d3816909d2139472c801d009600c43b0849c854303ac5434293834e04d40358ba90f6a1ebc19983d71c0a0ef40e0829306ca0dec86f84df09d215142f090fb1cca1042149c333077a070488287610ec6104404091eb0476150c88e423b8ae615d427486f4826b01ac5d4869f034e1ed43d7816906660f5c03380630d720b1492f837b1c0a0ef4014804b0ec21d8c0b588191cb21044040905909c22edc22f85fb1efe2afa035c1a70f6a1ebc0b4833307ae09848b7806b1a1e17dc92f85f505820a4c025836306d21a4402087630eae15a409a873d00fe11041ad406b80d607dc16081b701de40c20d3c3d70efe08ec0d382618bda433211dc3d70efa1dfc2758333002e06dc721806920aa02bc87441b780c6066481841a787ae1df43bf84eb066645bc1628d0f00d201ac0cc81f7206105a619983d7070243dc1b18365219a039406d8029058201a40b4877d09d61dfa0b4c33307ae0e041b280e521ee433406d802906c607dc16087af026a01f41518a8700821914034807f0f6a12dc6a74135866605c46fe8411173d010603d807900ee02e2014c33307ae00a201fca4d1916295a018c33307ae0d8c1b2899504fa03ac014d1991c09007619983d706fe3a7c95d836506f6038c07586b720aa05c403e81c10546381200ac51109c1004e1ee877c802302e4379801d1f5a00a48e08751129a2a4459e895515ae253c5a58013002a004402088c9111a00c468a823907e242141bc8d110e5a0cb4605803f0f16197c2fd858303621b848de8a7d0b3a31fc21485a70ab624aa01fcbe10dbe13f4330403b8e5a333c3c38a948053345401589f501721bcc00a801300221d3c4a780290a6e46f4298892b0e86010458a40298fe22ef405c86f3003a3eb43a789551b8a00a434f90190c9e04d41048941063e3c9c0b487b11d124a1c5dd402981721bcc3a7894d152200a405c86f3003a3eb400880150026330c46883d7066632fc8c080c11582))) (q (q (ReplayFast.packedGroup 6 0x656153813990661cbc4b388790a0904be1fd926082330084712805f01860a9c419885512ce215c93383fb24c24b72061c37f06c901ae3a084610e7e3a6c39a8199032a063c02b8c2d08fe120c00c801b0ee206dc898806b00423bac1ad82f880d70e1409d80f50232071488482a70b260b2c42a896710ae1e4c36a92be80171ed43bd877d03361fc43e7873f0e8201ac00584e700d2462c16182cd05920a9c2c9872b0e46395436080c326ae15b42b88e9b1b660bb43b8869b2262120c37d879304e601f44b3838503be21cc8268fd88187139c86685f880d71f3c39f87350fe21ed43bd877d0336030c0338aeb048a17d4271872105e20d1c00e8cd306fe1dc402f806b08e6078c03f812f0df64e8c1b3406b8e7e1d0439a8733003a1ed43bd85f11d36164c360879312ce17d4230806b06ae20ca035cbd9155a0dfc00e877b0bea17c42308e9b15d61df40cd85870b0a03d422f8ebf00d60304645856680d70bc41b393a30442098c37d8077027201aa1a3c7b50336334c01083e081871f3c3da877b0efa066c1e080691f16462c16480c285db0bb412486fb003636fa061c7b50e461b04153873f0b261d0439988170bf23a6c2d987710aee44c4060879312ce219c439834701860d2c5048c4714610d1e1538ac5068d205e39f87b526ae02a23e7c7b50ef61f3c3be47f18f6a1dec3be87310f9f1d9c3e785b3219a1ba23e7c7b50336019c2fa84e319a600845e983e08f5728f43e98a4a85f328ec5048a33145a28c430887d285db0be417687228f1f0ccc1eb8cbf077a02bc0c580288edb0f9c1f483c523751d96952879d0a1e36ca23dc77f08f61df237bc3df0ded1d8e5188eaf0c0e00ac51d475f90ee329a3adc0e51f69005600a84e10b36167403f914e8eb343f42e4471b958a288a379c96722e51ba63bd8f0f0ef91b9e19a833700ed1a8e02184948ccf00ac2fc46258f5e3b4c3d391dd0a2a12122efc38123590cee19d80768aa71b9c37480108a9f1f9c7c390a08a531b34991870689e313c4515444d98fe113455141638cd2058a278c321171e2e0456244df86660ef225dc3291995128639b86970a1e1a6a1aec6970d3a137c26142fd8a9e153403b42578b0a16242fe89bc80bf19ac2508a3b05fa295402e85b31ab61ed412b876d0e66017c024926d00fe14a482c857280bf0bf452a85b30cd6128451d8d5b0f6a017452f8a1908aa017c1ae4257894228ec17e8a550cd616cc6ad87b500ba297c1c19131143203fc31284551cb23f4422d845701822ebc25d83e304ad115622a8a5e85fb19ac2508a3b0aae13c41c182fd143216b452f80ff0aa63cb2278c557219a155c6a485db09423a6c27844a18cd60dfc00e8d491492297c2508e250ee228642d985db219a3a6c3e944a186fe35243da84a114aa225c2d987330e6a01043bb8bb31f1512861bf8d490aae12842a9c0a91d3512861bf8d4914be14bc00e8a490d1a155c1bf8d4914be14bc33580490b720ca438d84a10ec913c62ab90cd1a92297c51d85531c4a1ed4190814101ea161c47088e917b221e447e83750c7a105427841418b72012433581411c320064647807f08e213822a9c5570d450ac62278451004e2b942988bd70d962f6c419932b0f1207bc4b28969113e24846e2902d0b8a3c0c05384f90f82213445c84ad0d4208b457d8c3b160106e684186ad056106263d78d92824b43340928601031228ca092c12503130dfc6a441258e8206e447c8b3d1fed0086866801d00421ebc0928741031228cc51d82758c0224040dcd10304e906260c490cd00421ebc3da801d0aa606e42ef86671bea2842333d0cd003a00843da81890aa61ebc0dc85df0c7714c412f41b994ce14c40dc45df8c02298c50880d10c0207744e389f31326183430586cb07e20c847b083cf079a177c2ae88dd16961f5447d86d32741177e8b585d88aa731140924189824a31148668a4d00421ebc52a86010f6a29445cc8a0d03ba18044c589eb137e319c290851f07e23e6c076896d01f61f5467185530845049686680210f5e1ed400e8e9b08c2062494685df024a292c6968a0c824b3a6c3798125071a18ec4b38965155a2f6444f8b87234e34248168f19140118ee8458c011a39177e5178a09105e28c20c4c0210eee1ebc3da91030e6a06222a8c3bd076e07042084189870619ac02485b90a5201fc040841114ea06241dc4529a4864472278ca0313ae2d2c2ae832107f10a2e440863902ae13c445d40218bbe15441458d930cce092c71290cd003a11840108a31024b30045074021a19a007423086fd00422824519882f01fe0b1c0ee8a3b11c223a45ec889f103623f4092863b0a52011c51a87dd118e171426584a70a4500868668461071a1d1c1908c8d004228444ed89af10aa2d5c42b8bc304562154923893f16ae227422888630aba469c8168dff02ae0d2493f88228a531ac4372877d0e4214a48c5475590ae25da145ce2505151d4e5a587550eb2322a145cd930bbe1544866801d08c21d4c5048a0f142a25ec4ed89af05151d6634f8daf07f11d5e43888e1255e457a3aacbbd169647b23a9cd2d180228c237bcd370ef91bce5198c0114211a8e53385312519198620384050021177e86685510acd15a637882928acf38946c98a0d149611846964553879e36d22a8d0cd0aa229342fe8d931495) (ReplayFast.packedGroup 6 0x296c6228a27042b29c48aa9071195e2b1209ac5b9219a3964239845b2315030e0548a5b188a289c19f87410b72046c3b58b79064208e410c90c106ae112453180c305ee14b42988a511abe018448a812b0cbe117c5be40c3864208e406190c108920864337848114a2114409a81791e9e034c7218a8710d22c3c8c5877b108a117c27186a317e504d64fd899b0fce24bc3ee864f008a21ba061c215182a0c12054c11b13f6273c4cd857d034e28dc18e8a51243e120c7128135064208e42488a710e7e0bdc33790c108a202a4434886b159221145ab8b8f060a030a248ca3706423efc6884483834e28dc18e857d243e1ebc538920b1d8241c20d3c57d0b7205a40d38a450f5e29c49058e6f12ce25944398483091a4dd2241c73522063fd20d3c169148a0e042dc8e251842069c844873310e212c49ba431d867e16e408d831d1c4a04d48378b7914c614dc2408a6905ee375c39f8a70890311fc1ec8aaf1a1e1dea23fc77f0bee390a18ec3210afa16e43d78a7122aa482c4c28a631fa2396423980c108b60f048c5834b148a218c18e8ec288e716dc07785ed1fa2039c45e44718642086449f912a88bb0c848304055914622a442487ef153e015458086030a7e3f221cfc0e91b050e5e0ed864086cf0dfc2a28a770b6e03a488f873524960e7c1b3439587e228ea1b0ca13149e3e2451a40ef81de43321adc0651a6e256a077c0ef0b6639620d5c197059a0d841f040ef81de42a41ca40ef81de1514015835b146a29b40d585b71fa203041cb874100ba289410c83f106422d645b8439781de0d6c2f68545035616dc2b98fd101ba11240158a6d001629643038b8512ce1efc326869f12e246320d5c0ef03550d6e077835b035716cc0d5435b86b6002c0778a370bda15141cb805d144e16dc2b9844921810e5e2db8fd101ba0d6c005802b14e203bc51b85ed0a8a482c5c287a312ce25943df892112e2462c3c0869f171e19d4513849f188617820d5c5ed0a8a06aa1adc5b306b617b42a2800b0ae6112435083f10c9a2f8c7e2435b81de00ac51d805f1b8628aa1abc261219a41bc3bf85b7231648fc4d842f7801628dc5138a690642250411c8dd710e224545388ac50cb61ebc6b9424785ee091a105c35704164a521abc6cb0dc50d1e50d8a3b1f3a2b3a19bc6290dd636da18bc6ef0de2004217cc5d30da20912178c3e322b50bbe6c987af00bd0bb65208a3d141641a451642eb894e3bd2131c2bd1439095e0608a9a848b1df464986e883f70f9425d400b8cca002a0efc601149906de5118531143d06566a98a588297297c29b8a668187469c49740a988a2086410a8f4f069a1d4c06588410a9d01d62c98a3f141e28c49798c0a80d728cc2988a2e801701d43da806b1d1206dc03a800b0f6a01ac3bf87b91d1243b43588733060e0a9c39f85930e82433423088330e5e259c43c81df09d101d600586b10f6a01ac87680750e7e3a24153877f0f7202a43a090cd08c220cc4b38593048902a6399830680eb1ed46b687b500d643b47448fd500ea02a46c982f0817f02fc03b40758f6a3f540358e8921da002c3bf83c10d621a7c2ca8785190e176c01587b5015a0a9c13182730d821cbc43680c307ca01d2061c14b147901d6153872f10361fe442a885710f220cc49188fd11de07ec12b83750b060bb2035c00b0d7a1ed4687806b0e2201d439f8c870f4e1e9413982ef090a0c5c01080ac80eb002c5dd81990d7a343c55886b100ae35740ca8021018601d47ea82f0818700842c984610e6a030c153883312ce09160ef805e832b002c35886bd15623574687806b0e322eec0cc80570d3e1ed40ca89c9220a01d43ae8317010244720cace9b08c2091417c876705d6065217cc2f908c20d1c19b8a3a868f11844a08915224e0cde4188ac9066e46bc327433790aa2d5c4188ac9189a2e3c2dc8a0685f3297c5188a4b144234bc52c42eb8e6a0baa122c31f05d60a9a0fdca3114961204507406b80161af46878ab10f6a01ac3b3807503f63f5401082450b5a0bc62308e9b05f20d6c346424580161ac435e8ab11a1e07ec010806b00ea1ed41538fd50d3e1e1464382450bb6098c13986c112821cbc4188833102621c447088fb1106249447787f905da17ec3b18ed307c60dd4248856b250a19d42e08d1285db499c96e876f0cee00d42b58ee3187509ce3d381c90f49098e00884850dda2bda122ce5715c507ee03580750f6a06de3b387690b720e1208cca49064628ea03ac7b50ece002c35e8d0f15621ac402b8bbb0d7600745e98c1f02321e1464380ad0bb601d42638335066e01dc18f872f10aa21e45ab885724661f1c8ef82570892117c24341198b5a046209cc39714a9046674d846100ea0c7c09c4075a50e06dc0fd807480d7002c5dd81990d7a343c02b86bb0e6a01ac08c81b70bbe0d94061801b00961d7422e90788233002c35e8d0f15621d04358873f0e6a2eec0cc818f00ae1a7c12284611d361ed408c406b80161af46878ab10d622eec35d87b500d6002c35e8d0f15621d0423086b10e7e3a6c39a8bbb0332063c02b869f0f6a149c08c8245036e177c1b2801b00961d742388498848b1d04230873f1d361cd40ca83b9077a0f8c13d824509e228ea122c73f03be259c4b2883312420c8451a8def0ced077e39f87411d361e4c36a8f9b14c1)) (q (ReplayFast.packedGroup 6 0x3cac3328059016e0dfc1b046fb8baa1b0c52c85d50d861bc4773802b0d822b442fd80308de31754773873f01661ebc85245d581661e8c53886c10ba91b4656184b08bab00ac531873f0f5e2b4413987690baa00741bf8059015a289c2428f2b0df629422eac56d07c600ac51b81170ada0f8c3d780a90cca3cac99445c19fae337a059c7a30baa1b0439f87af04e62b4405984850ada0f8c0779225003a340c08b86c306421704562866b1449170636085d50ada1cfc3d7827315a202cc2429225003a340c07783e3022e1b0c52c8a610a6e27dc4cb89cb0d9e13bc43988930cd628942e0845c822f12c453186d114b502de38886c30de21a941e18a348167175436087af0cca016405980a91b4e1a9468183c30de102ce2ea86c10ada2b443d7866500b218a41f1873f04e603bc33585ad00961dac1c286f701663fcc2a191eb1e8a1dfc08b82cf0e22289c844823910ea2b5c32f845f092a2c544ea8691022602da388c6c3144a4e6450940b3816611ec1e086f1144e298c37dc53126051bc6361930e8dc712c45318a5b146e1b4667c82c6827716dc0c880dd02751b16519861b14111aee301863e8bab3b9c53845058a1a1a721c4c3891bfa178c2f3850d00210e260b58acc802700ac00986c51475004e015855708921bf43a383c114920ccc35d8ab10be21edc009874921d24bd488682c5129e03041de8b4b1916175457c8a5f25c60df4098812b0a0a0e22362c02b0d42280c4eb83cf199a31b44fc46bb80561bf43a383c124211a8e36291168c1f183c30987f28d1b26445d0451b8bfe146c31c46658e8636dc3d3840505250d1e3c283468c6b298c2589069146d18be0cb83ba8c4b1b3c414461b8a6e35622f7ca1101a229322cac0f5164d12be1049180892f1d0c149854903a600421cfc37d073d1246235849688f3197c173865888e71ecc8ba83370921047e068811e86cf0cac4a042f98c364492178c2f1037e005a178d2ef037e05c208ec6390c7a134c08e41cf8d9a1bfc4bc81ce85db027c7f742dd8c2e44ca10ac63100ed082e2db913c81fb361448840858c023684042405981fa1ebc02c80fd0e7e35b407e820b0b2a0162105ca4501fa1cfc02c85b30416282c10a8c2105ba28b46bd8479108211fc5e0918e842b1ebc07e420b81fa1ebc02c80fd148a1cfc2d9876b05ba046c1c281f588fe12bc81e40fd8016292452286cb01fa290402c907b041601745058df7147d03f65248601148a1b2c3c4896717b221cc02c81f5141603f402e862f147d07d65228a490d9607d483d41a78c0214c45d08967155a0ac42ad4059a19a290402c81a70016282c5248a3d0a62261c4f389bb148a1b2c613896712ca25a43df8aad15ca00346e28bd71a3215742ad80cf037242820d3d0cd00b2292451e8a410a62069c300821504be287451692291c06199452241a7947e28f48668a4100b22924308853104be28b400581f524e2069a02cc73f219a002c3d78a4500b20b7421f82f885bb290c36186a11226287202cc367145a28f48668a410a62002c52287af0e8e261c4f389bb048a016434f8a8714160bb40bc80d103ba30045568b550c060b7417884511b690d9e51e90cd148214c40058a450f5e1cfc3a3898713ce26ec21f8093143a282c0ee830b05e21efc55688431d6a15742ad80cf018a113c4fe8df1215a1ab411990a085e3224c47e842305e218f210ac1f50e7e440a0faca4904162904005808512ce2b9452281f517ae117c1178c45070601242dc866b0932416404091b68417433410580f98b6e08541c180ef08e639647e88a8703560f8407c82c9009209e2105c36721990166522833f219a29042f78a49010a259c5ec8059054e082a2f7ca3d148214c419f87af048a1a7c712845d1439021630092c680b328f42dc8059188a0e0c39f8a3f0282021452445d38426174c82143138bda480216ec60b0bfe0c4c52442378a020b743f740fd948a1b2c50e830b130e26ec3c4896712d225ac4b68ae51b8a1f5c3ea823726361c2c07e8ea70d5a397a016c60d0059177e3068c608baf0c9c065834c8ba71cb47a0444d8c9e1934109844c8b831ab4355870118e2060c55241fd861631c40c181fd0fde14246f643f786521f0463f87f307ee18d22b6c7af1c9915ae071873c823f047c2ae4567a656368a05dc023017504463c281108373014c0dc40758f0a01d22a8c539158d00f6015803c8a9f1e14838454d80161892138c54d04e10bde0b3923a842b151417b417582ea0852170c54505c115262a1937282eb175c21c40e38a8e05d203bc0e300ed05860b0807682cf059c03b40dd81ba01da06dc0db00ed05b60b68076816302c403b40b7816e01da0bac54900ed02be0578076812f025c03b4019803205d20b8c01902e1045600c8114802f005c0b84113802e044a282c46d0b5e1672278c3ed0fe512c60548a1489231cfc14981d901710d5e2d9857686770ce419d40298332343c2f680e3058200a20b4c57d0bfa05a4905431d8d82393217bc0e70bde15d210ac5470bea343c35c92a7052a128426141698056298a09ac3211e51030e03e8550817717242e2817d08562a62054c0a914b6311451380c3146e1a9470181690f5e29145388329042a17ec30080bb14c5030e0548a5b188a0cfc06187af203a0c8406187af14e204d453186010152) (ReplayFast.packedGroup 6 0x1422044c29f052e059c0ae84b700d1021e531800b14c9021608f89ef0ece27fc04287b30cf6002c4fd808b1dc50216042876713fe021c4ef808914061cfc046c7af1ad902263b389ff00161dc44fd4085823e27bc042876713fe43340b789f2810b1d9c4ff808d13c6007486689f30016021c04480850ed202d2046c76713fe43344f989eb0016047c4f7808713be023419f87c701a2276c1c187b30fa223f45ec8f0102811f1e3b389ff219a27cc08f846113d627bc04683530fa1047e3b389ff010e277c3e3837f0706278c4ed805d219a047c4f947c78ece27fc0438d4913bd1ed60b080688f6717f4303867a811723fc6e2808a8f4b01c411080e28117022c0468e3e8ecf2f2499740878116021c7b88767164a27fa3b8c6cb1e0624d459e876b8c021e223b4c7af1405047e043808913d614c408f47678ed2280c3d7802b001627ec0458089011a1d9c36080b30ada2b442fd876b128e1a7c3be86e900ce2bac34c83a520911dae3b48a030ece1b042b683e3001602cc3d7808b090207d423f89e713c60f04191938e8ecf002c3b389fa8ed3002c4fd86cb0ecf3c0c68589388ebb115c2b944ff88ae15da119cffb0466197c27f84668ea725f431e42e182ca0e2202fc05f05c11cae260833a8e234bbc2d246f785220042364c9d3133e29fa216c42d12811b1e22b913d0aed1a9636b8cce88f30cec1de444b9f160da40608bec86270d0c817414b8a3e17fc31c40cd88b6409a02bc42b0959004e06680570f6e29cc0098a5503ea2ccc91c8a6d14e629c45338749058a253c4aa889f12422b5c6e28a6d14e21a8450189a313ae3b9c73a865b11ea3d2c57d81370e1210ac4ba914700a9004e5398013149203345338057067e280c4d189d70e9214c44a78955129a255c5b78b4b113e2b5c3eb844f0aba04e40a583310e26002463f87ff11660c4472985fd0bfe05dc23c8a7c8623180c7ff417788ce13e427e85c4829729cc0668eb314cd04e6197893e819b015c0098a490f6e29cc538903f019a29b452a86a10e9233344a78955177a248456b92390272052c53d82c502ee079c55041778a6a113c4d189d7001222fc0bb42c58a3e0976363929282ef29b453886a10b7a385473a414b8e92253c5a5902e827315646904057802629243db8a7314e228ec9328119078604e452a874b129e2ef45e0834b0296030423f8c9300ae42e418984491a95015e539874b129a253c4ab87d7178231741e1834b1ede084c10d866f12b21f54549895515ae21f450189a313ae299c02b85ff1e4620ac0bb405794ce03047f08a5f0b4e15d42bb83111a1e015c31e8d3b0586073450c85d51b020a3a0a5ca6d002628ec53981190272295452483c314e21d2c85a8faf129e11244a080c10a5a42e42bb85a7029504e652483c314e61d344a78bc10696032c5248a730e9a253c5e08f5118ba2ef45388a031346275c841821313f22d2c12e8f1080271edc0098a6d16ca120409c8a5514e629c43a4894f16961574225894d058a027449f444b890229540bc80d31c860f5c51d42c596ca120409c8a5516de299c378838d1406268c4eb874b129e25645de8b4b113e1f5475a8ac101820b141e0877d08f6063c272844b2106174c352444b87820e3450189a314760e1c1998cbf171a0acc22583e30846492c6cf42c58272295456080c10e96253c5de8a031346275c1628a3b07ae32fc691877c858b2d2c5de908307f21cb419290a10ab5004e3db8a730cde29c43648a3b06660f5c37b877d0efe13ac03482cf150a0b14888878f1c0a0ef406683e30e9642d457c895900260df43ea920e8d930c843644013871a0f04009871114a91b263a5894f178225341c68a031346275c49f86c9013e14fc29a834b14ce29541e087118bda1dfa364d0b50e96253449f842d12aa37144a7892117821a84666821304361f14004885111521b243888f4f08a51b267f284cd0d911c463f587e710a21f0421591170d9319f436482868de323b43bd46a58f921f9c41187c108563a52108c7e70fba0842209c4390336065c20984c1017d175600d86470de113a62f68780890710e40b685e726620e2222ec60114c5115668484490c724e6c60242e1801611542d98a2b05c228ec53885d506161174488891d171e1a7c2418059199e1c443608737165e038a241c2e10579117651582e1147629c410c90aa88ab28ac1708a3b14aa433409c800b14e2086462d832104723d0422e883f04aa24543808cce860b0cec39e42e19456280c4d189d705c21cd419984e90b2608e443a88731b8a211456b8893060a197c66784ff08aa297c24186a51431120e2dc83811842303c241813303f9115622f86e7084e1cd439d857d0b5a061c2d08467038e22cc61887e102360e040228c0f1a6629c2170ca2b047211541708a19003a13a42c9887311261a960058ea714e10b862d686a505c2123400e81390e551156515823908aa0b840a5801d0e5707ec02c42e18702433417080e9180e41fa22ac455219a16cc005801d00820f0498c445588aa286238cc5470aea15cc0738a8723111c4611c8219026a3e3237dc1351229037606e85748de31a5c34d850f098517560598a7114da017c51585d516ee28ea2eac01d1d9d0d86602907711c102de03b83648167175405986c11dce1cfc3d7856d0ed20f8c36186f10df6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9a25aca1514b605bc53144139f3632bc68843a7a68628ea17bc0e70339071e0e38c3085cb0754437410382061da2151c5b50af508a65198e051481052636592730f12259c4b28ae51242196427c8e7280f702cc03d4111845204440b585450bda03bc7a48c37096a0524151918b0d7a1e02114c1110a8a08a426086451e92459414b92a505a242f2088c16b022217b461b420598d229ca088c111067615140e481c7074e104c7a44111867605ac03f854505ca07241df82f7040a188c088873c8c47151419d807f05ca07240b583bf05ee081439e802b0c461d1203dc07b14d5104e0b583b920b612e490b841300d10a8e00d807d0a8a45941518f49217a12d48c548eb8d9e44a2472c43902da179a471c2f1127d236e52e92ed0bfa00ac53243898a8a0e22468c1db03aa385c25f47419a321cfe3f386588e4b2d7c2c445b9826a21c222ac7710cf50106020832900b20074190874114620444519873f00be002c7ce8e9b0f12259c5ec82c7141216e44b587d7155a0d1c335872508aa28ba392c0410652016400e83210e7e1d040888e9b1462017c0058f9d146e1e244b38bd9068e19ac51982c7141201241c185b90e6649b403e868d045e46da020c00b0e7e1d040888e9b00be153c4b380410e49203e02f8e9b0a9e259c392c46110650106392800b0e821cd439980408e4b002c39f874102223a6c02f854f12ce20cc2a7896d0faa25ac3eb896710e6219c4b288d1101e14dc29c899314c61c9428f8fb6901f263c52b8a5b1e4614fc1f8805b18de1b2c11f8b1b0ed21f0440788d5097e14845e88c6711b3075408448d5879e49ba468ca310a6e28ca467cb0b199d23263b484be917f17ac25f46c98a6e097a05acf4d0ca100ce01980b4810b02143644211810a0842307c033010a183a0e7c0850066073a08ec033010a0472312c033010a189202ac033010a01521fbc033010a0fda175c08500660baa226c0850066113211bc085006608da0fec085006607f205dc033010a02ea0dcc0850371188604286208edb00cc3b64509810a142215fc085057d1d5e0428756917700cc04290a0916f02148df4551810a15422eec0850bb90fe6042803307f102f60198085017922660198cb2911b00cc63c4567810a159a444c085125d2206019890e8e4b0214392487780664362437c033010a36d2389c0330e251de604280330ef121ae0198d8a90cb00cc0428dac90bf021485d48538066423a41fc033010a3b1241ec033010a432a417c08500663202414c08522d50e1e0428386902f02140199032902700cc77b48118066439a3f9c033010a27e23f8c08500663c4a3f7c03313c11fae04280331be11fa604289dc8fcf02144f847e1810a41023e7c0331f251f2e0198f388f9300cc0428f6c8f8f02140198f72860300cc18047c58066021476347c380661f12004c03300111f0601987c28f7b00cc63f47b38066021478a477180661f023b4c033153d1d9e019808514f919ee01980850fe517ae04280330fdd171e01980850f9516ee01980850fd101be019808500dd163604287c88b1702143f544ff810a1f9a278c085154512fe0428c54854302144f64263810a2b72130c0851501044608890cd0b6603bc27885ed12b60a847e84111810a1d0486685b309e203bc39f805f0e66098c00585ed1fa2098406082a70b2647fc07c9173097e2ebc4b385e310ce21cc2fd848506ea0dcc03a8111033e4b4c64f44e79bee2822131c741219a16cc27880ef0e7e017c00582610b2645cc1a3873f0e66259409a826284c3433413084e689e31ccc2f58bb285c30af402c4041808216cc1ee8f8b1a1e2eca020c5b3008109861ed87350e66098417044e7971201a2249c9a909ba1752239ca47260628a217ac3d720ba11ea178c329148d0996334849282ff29cc5868a4682831a74286835c823f063c1ad410d85e2168201cc08500660ca45418e6f07f63bf486485011d8e02944a0403787320e840bf8fb2806b1b9c39d85b501d213fa019c10d1386047c01c8d93265624744d9810d1386047c43c8847006e00cc01a837706f20ca402c8d3307e2273c23989d6807300e408fc9d30e96255456b932a8073047c3d789d7006e00e46d8865e823f26dc08f800b139d047e3d789d7006e1b2c5eb8ad7003a25a454189ba821b04344e38537006e00d401c85fd1b9e1632086c02b13ae204401589d70c0e00d401c858a816b0cac49d408b880e0edc14b83b902ba01a470581670c8a109c044802b033e2a1c34a877d0d821b943d78795011602d468784e309ce382c39e82fd0e92253c44f852d077205140868a4d17f2292a086ce0b0e7a0bf43a4894f169614b41db8297077205142ae80c1021a32fc1b2811f0b7609941c5411f8182492c113410d8e92253c5a5855b004e255c3eb894d16122a444aa8ad7113e02140868141023e28c452d8bc3064234640a58a810f7a0dca0a0c0851466295c68c8bc306420aa43e084f11b59047e2fe902c816b057445e408b880e0ee41db80891c16059c322815d150e1a543be87950f5e1b943608297028a00ac0cf8a650f0229bc32284270cde343c529873d05fa297404285fd0a62267c4e98069099236ac232808b0266196c53e8add1142161c2568fc711c1022e04285fd0a62245448d8ae51696227c3eb89390b8e3c6c17a84ad116a) (ReplayFast.packedGroup 6 0xeae071875d075526ae37a819701d613943f6438981c61d741c4492f95f232fa487c087172a29923f6ca33013629023dac53b1281022614e82970112004425987ed0f69208e45a84aa8e4f11b428b451d8442288a1cfc5b5073e04fa12ec1050fcd06861f787668303451c195837282c7196c32c81e718ea1f9a04dc3e50786021c532821112b21f5420f8323129e2f041a5818102c6107458d8c5d10fa264c1cc8d1303d2068404d82d716220564411858d0b76147412e41ad87860c8c449889110ce21f41a583991a260b8c0d6809b02fa26aa0b1c16314c51c8e6758a4c8b732164186424d9482058e0438a6507860cfc1f2874d129e25344ac8bc115221f5462e8c5f083a0824117824d05fe058c5114507889e00cc49f448b929a2c244aa8dc516ce313c65d8b3089070ce460642998bf63a6c8b282988757038c2b9857508b60384034438981c6243a124c4810bda092419d8482849317b41c48775075507fe739868309520e020e4c9c7148e1f8c68782c9059a07240ff42018a0e435a0ffc3e5233e28e424586ed0056299451c8b211452058c1178249040207ec0ff8537125d122e8ce87230e4e122c33485b91451072668782cd0592467c4e383e30fc6291c91289c90022351c0e489cb148e12ec239822f02c5272e0158a650a5a14dc52e88d717e127261f18a390dda470c3918669091628a42dc852d2605271e8bd9182938b101c20280110dd61ac44e38ae30a1a271434c49c78d621cc434b89c5874a1df219bc81f02ad07663a18337179a004414981d88b470df47288e1d0b5e03d44bb8a5c85eb3a2401583d70666337423d85a305ea4a1c1be827c8b073aac52941a392b21f544a68a9107de068c20f41a5883a0694212403b929a2cf41f88b431816255456b8ca5138a2a5401d867b065a20345af85830211271611c8b6a93870c844a78bc1069625643ea894d15222c6c6378ce309fe02647b449bf864240e2430c06f10c100b64ab87d7129a2cf401649bd929a2a4459e8039129d26ee6f4898d199901ce8668a0d03be01ca4dcc965181526de3b888b8936702641ba44b5815212d24d8c80b0bfe180c3b381092071175e19091e921aa08644a088310e5e24fc92384651082238448a8ac910da234c228822b0bae469c3f849af8dbe265a0abc09b02fa055a4d5c159103e1d9a4ccc965113e259c556855d02fa17224cbc2dd16561d9a37dc6fb199d2656901835c8b730c842dc8ac49323130c34c498998ca2ec43b7497d922a24dc32c8d190a521ef47b3494b928220c465c8855208e245449b892511ea10a444e8d190a5204dc1c0491d9236247442b88470faa252c63882ee8e1f01f4203870e92f30c9c49f4945928a3d341b949718196034c464496f92ba28824afca5912bb181c2fe805f0056021a4a9c04119d11cae2e887e688bb1b2c22e43898a8a17b445e816520ce1cac1c448dd88de375243bc2c11a1d1f8e2fb8bba8bcb17d468785ed2316446c2f245d58bea343c2f682950ba91f7639b85748bbf1d2c5708654873f01241be875b073d15b610c8b5a8a23084c4ba800911510e063618e730cee3d2c384805512e908460438ef281a30f945204087810e29840058a6301a2288c0598aa8810f002c53180d114460c2c04387af042207d4240847f146601641e08fec8423002c53180d114460c2c04387af0ada1df43bf847b0d7206641088a33003a272402c838107ca284460490028423021c3d7856d08f605e43be869f149a002c53180d114460c2c02089930432177c1e687dd0f7e210c4338eed0a2208423eec0870f5e15b423d80410016298c0688a2306161df434f82190bbe0f340bc8993112624e46388cf11bda1b3c18045df9922224c49c87288adb0f040058a6301a2288c185856d146600744a980588adb0f040058a6301a2288c10c830b0642106c5e383e30ad90e0e3be8d3708f5021e3a3808700be03444ae42ef8fba19ea068c04101a229346b680d1149a01743d78a5700be37dc508838305dd1056294876685df01043a387e31bc903460688a11028f010488140d181a228cc1bf82ef028e034451980410afa2a5c74d414781a228cc00e80590082051c4b3843f0f5e39bc02f414781a228cc1bf814705df352452b414797b2347a068c0d110ee234c46e8b4b1522206c43687d511f627441778a5701a22cb489f8415028d0bbe3a3808713260bbc2ef81dd07e21b4c32188d5060121de3a380870496264c6268a5705de21dc0ee83f1112623f44b386431ba21e2a4aec6cb159e288a4a8d0950f15233e75388cf111d251e243833a87bf06641ef83648e4b1cb45858b090e49250e141828105d5188e31184ac916b22d425f456d8d821b2c2b6805e927b43cc668448d808216cc0498035091924ee85e8632926701042a687af0016121463e82729263169c2cd492f812a2972496c5a70882124413689d4925703a4687877706d503de27884ff115a1dc423380f722a1249e071857882e705cc07145498c52152248cc2390825245e2a18fda86d70df41b5490f80ee15d2481c621073524063b992e7150d23fe3c082d31a1d042e08580be82d305a452d48f1a5564d62273c4e714611216020848500224a0c7694117946e0f9408b413f81d20df42da80491a72458c09f48ed8c421d9a35ec5fb0c0233f453246239142)) (q (ReplayFast.packedGroup 6 0xa6c29d8535012e295c526864511ba2b4c0f989f50af20a7437a83ba8537193c109864d089a1de43b480090ece20b425f8609196d06f619080c7010e29943a5894f17822ef47d7829b037a29340658778837b021c532809b148206f40f98e7b204d07ce240877303e50a6e04d8a4102f23d3c5438a4d041f1e040f9cbf702170a5c68740c7810e299404d8a4102c6298c3a589551b8a23ac56b89930d821bbc18b87070e120a6c0cf808b0a42147c43784270ece0c7c1e78faf018e34643de401f94ce021c532809b148229840b18a63019a1d2c4aa8dc511d6253c5e08bbd1326462c264801f0d820c5c3838709033e147c4378767114a0c847a7864d085a114a00fc08714ca026c5208d7d07b6462c55783c114ce058c3a589570fae253c5de82690eee007c39887370c8a1eb404b85fb0c9a112408590af1499042e78d8778803f021c532809b148235f426483c114c61d2c4aa8dc511d625345848ad7129e2f045a5899315561a5413d829d07520eb425984b709b6004404b819f15a6295c08587ad0e7a17ec29681bd0916161452687e708c6469c192801f03e6083c2b3410b810e299439983211f5e409c060810b0bdd09a63d38aeb156d058e37287b10d62058a066ca6101362904533869f019a298c37287b102c733744e287a723160f6c3988aeb1d0503360438a65013629044c9874b12aa25344ac8ad715221f5419a80cd07c610142038ce311aa107420f8de913ea0c0c38081d509de0c8468c8c6f0ece1f247d780991e69033619a808714ca1d2c53081630642021c532809b1482462c26483d9129e2f045308993069209a452681bd1a1e0332134c2b9129e2f044a68f4f097e084c2574163810e29943a5869f013629043c0816317ee0a5c6878a4d0642021c532809b14822fdc14e826882c71a7c0438a65013629043be894d1522255456b894f1782264c36087950f361bbc18b829b01161cec18f8faf0692434c27d8a5702c614ec53d44fb83a611ac49885ee866b021c532874b12ae1f5c4a68a9112aa371434f8a61013629044c983c1079a0f3c19a83130d820c5c0cf808b063e434c1808dd886270f040438a65013629043c0874b129e2d2c5fb829d052e343c526831304d309a434a873119d61eb41498a5684d3021c532809b14820a74705874b09ba022488487ad052609a452b4335879e0f340438a650e9625643ea89570fae2534548809b14820f8c1908c6f21a60cd2257c7cb127d0cd6202840713ea13bc4c986ab09e21d9c0d881d518e21c1431f42a1864e1dc214dce0b06760ee41db8167053a27d2126c61d0b7623ca0e1c2711b0106f603280e28283191c32286930a1a142c38884de80f30bf414f84a080e3021c532825900ca2984038859714cd01c60388a63010e2994108894f177a1cec39b806514c2155c03c86a1058a320c104895515ae253c49086c30cb608bc57f8961040d02462fb85e480e3473c3d88a33186a271c1264065810e299403281bd0e99019603880650c8e006c0a08a41013628cc04881f4837b25643ea894d0a5a06f462d8a32837b05d40438a6500e201941f1903d239e298c0e18a11174e424451183c1044206f43c041c38e76021c53285b50f4a03a4511857b1e0a11241e084af166906f65438775232905061828799090102463cc863080e3299c03283e30422253459e9185010e006c0388647060a120414f8a670e8a06f43db40718816019603281411e763a6c108894d167a01c453381bd14c63ae40488a40837b191c0438a650d620fc42ea869b0d2e1e042878db3078215cc2d5909114210506108894d167a01c40328a670c8e050453186b11aaa1a5a0a0cb9714cd02466be8e0b242e39a41ed801680e3019413d829f052a29046878a67010e026c519903d0f6e1ac43c083c107d6021c532874b129e21f458940658c8e021c532814114660cd404a8a570e92253454881bd148201940fb8cc3195a01c2032c141146606f45208647066a025452b80650122021c5328749129a2a44323801b1326070c3ca835d09de0ca462f8551127d070e0438a650e922534584895515ae0cd432389930c621eb429686c1062e2c8c53d84fb0cb6067c198822f0542147410341bd853e38120a0c0910f62298c0438a650c8e07944c9809b0e9a29044aa894d12b20ce46be8e0b15ae1f5404a86c1062e1e541e0865914ae067c39e882b0fce14b44bc4091890207d43f6406580ca382c90b81c3031a005a032c06514820504735879b012105060a08a410dca18b42a186310eb9050652087a1053618b2032c647003635f40a0827b052a06f4032429b8bf61d0c53383fb121d06f66878733148217ec0de8a670c5a16442b9832907f639bc224896712ca1efc43e83990782352c3c041bd8f2e02460fa875c80cb191c00d8141040607dc6be8a4100ca143434a80910f4e1cf45438775232a1d72032c6470036050410180650123024431640659afa2904323801b0282080c14d8011038606f40fb85fb05261e9c52b89ab0d2a130c03284dd0e7a467445e852d14c60f0464987d31db601c65088071144526ae10182950c8e1cf40ba86b7150e1dd44d5819c9393074407d8120835f06bc0d98f548ebb026c51941a987ca0f0c190894f129a2f0443e8a911e9e3e5462f834b003e0e6c06581a902b2250441085330ee1) (ReplayFast.packedGroup 6 0x2a2c59e802d00770fc4002402d800a38e401d8a11005a1e343c58b4303ba021c532833f0e9a255c4ac87d70faa108c20f82370566221446183d100a2190c3818522807700b45208333067e00140438a6502360fc41eb80c700ca288c3a7894d167a38e401d40c7810e29940028a4d0e9a25344ac8b3d15221f5471c8c130f162d0c0638ac101a303443ff80df01aa061493740df813a26ca068c8090bd63f741738378818f1cb406340cd958240bc063c5350f89014e1f588110832207c27882ad073900b60438a65000a0fac3a6894d005a2cf45ea89bd129a2cf47378a8312b21f541f5899303ba339421183c5078e08dc99384be803f0ca41f2894f129a256443e8a910faa1dbc1cc839b083e107415680a111a100160438a6500a628443a789590faa255c3eb894d152207740028a33003e0ccc52083e518be1dbc656842305b203ec5618643007f13d4126401f810e29940298a110e9e25643ea81dd000a28cc00f83c107ae034420f401f803e021c532805314221d3c4ac87d512ae1f5c4a78b4b03ba00145198a671326031c34f80cd2272337453186a11a76190c53085fb0a321c1421284230eda0f8c520838704522e7c045829d1c16061418b801101121c9c01f40c7803e29340438a6500a628443a78957177225546e281dd000a28cc53380c714c6037c104836901820484560852f1a76313c0d8861d11ee23ac2e340df810e333453240c7810e29943d88e8908f630449434053810e299400f80051466299c02980c70e92253c4aa89591b8a1f5406f8a4106660f5c093837d1446069453181af8f620bd20d2c993061633c46f68f05084a069417483e303b608a4180827b042e209a093c08714ca30441b140df80a6007c526808714ca031c3a489590faa2534548894f10fa2ef44c9832907ca1dbc20f841d07360e640c081db01420ab45888c9d11a1031e53380051466031c066c69f09921aac5318f8b19b9031e533801f149a014c0438a650e92255c3eb89590faa031c230874301be14cc29785350e5a2534548811b000a28cc4c980cd083e37a40ea84ff101a3cc2066c94d1522046c4c981a307ca290406684ff101a1dc4084823f06ed037e0ed8f1b083e109432185fb07c61c144c08a62818f007c0438a65149a1d244ac87d512ae1f5c4a78053000a28cc533899312820ca4006832b1482031c1f680cd013e076c78d8b6f0c86113c3de87ee819b1a7c3568a6307ae3372063c41f1bd2076c04fc8bb16dd01c60ea81af083d014e00f8a4d010e29943a6894f16960014519811b14ce027c038805309923ad4228853508c2158c3a180d51006221c1e88a4d010e29943a6894f08c22ef406386e71b4a112a04fc9570fae253c5a583c1149a0f1c0c28f1b1482157401f85fb066614b43a190e10b5e074c2cd846d002101c600f8a4d010e29943a6894d129e001451983c10236299c4c98071089e027c1c384ff097e22bc066855902721c4a066ca4d010e29943a6895515ae253c5a589930aba322c01f87cb0e86079406386e701b6492c1198a22818f16bc296808714ca1d344a68a9108d6258c2d0409f810e0ad4532407196962ef42ad85630a6a0354402858d056e0aec329401f808e007a032c0e92495011e03880e2803f021c5328a67000a28cc3a589571772007c18f832b0652290402383e306da019465f8cef0412343c3408ccc80cb03040748ca91421011e51983d7010e29943a589590faa255c5dc8065199a08244c68cbf23020304074824b142208740ee812710761f7c023406587ae021c53291cf14c61d2c4ac87d512aa2b5c6e289930d3e1ab43508ba914c2343c0458133052e26743c789f5044a13bc0fe8a22803f021c5328a67000a28cc8e78a630e9625345488993003e1a7c3508a6100ca027c52083331752343c14b8e410f1e0f8c112871a813f1d2c4a7894112b21f544ab87d7129a2a4443e8bbd07ca317c3b780a5013e194421680c7119a108a063c6ab0d5a076c4688509074207b43b4409f8e962534548876f014a03d462f83e512b21f544ab87d7129e21f42ab820903ce03342138769018e142404f81db0da50336373807706d23dd405f40c7801220b204fc0a50a72226408385810f7a14243b3851f072d007e0438a6514ce001451991cf14c61d2c4a7894112ae1f5c4a68a9112aa37145de85571326391c666864d041210b400f8a4107ca1dbc0c080a50ed20024451882d0b02026e65b8452803f021c53291cf14c61d2c4ab8bb912aa2b5c6e28557197e03040748a1103ba272465a8121014a150420a400594ce007c002809b0d42298a04dc09b14820c8406640058642021c532809b1482264c0668a630e9629ec36180df018e253c4aa85210a3e001404f89211b8a3ebc7398137079e208a066c08714ca1ec40ec8a5722fe1c8a063c74b0d86037c4a789550a42147c4908ad71ce619dc66d8aa1085e12ac0f689b6803f021c532809b1482299c4c98a61019a058c531874b129e25544a6895712b22f046e28a910fae1f54475801f07c6101420388d513ea13bc1908c6f1636031c4a08bbd0c9a10b414d40c78e962534052893e803f299c0438a6501362904530816314c603343a589551b8a23ac4ab87d715ae253c5de8993003e382c06381bd079a0f3c18986b70d721934327852908920d044a0842d0a5a))) (q (q (ReplayFast.packedGroup 6 0x43340788111033e05ea088c73b0c660372078c00b0082011c866805f063e1cec54381790d3e007403f80dd0bf616b42d0817b0a9e03d42018d168173006c5578a87021605e434f801d0016011c866800300821ebc02f81c50e760c7c19d80f1017204440c5846f0c2e100c2a785ad12ce168443980f502ba3d0a078c1c5063e1cec02390cd00061ebc02f8a8702f22abc34f801d00161b0434280f11276077c734817b01ba185c22f878912ce2ab45728bdb0565077e02390cd00161ebc0e2831f101d03c618f873b00fe145428980f0838b006c5578a870216010439e82fd0f5e00740058047219a0442085c739053502e654381790d3e006c023810b053a02e40cf818b8f5e007400590cd0082044417e873d063e05ee001805f02f611740ef853107e2404a0bdc54f12ce25a43df8aad10e63714159815d131628bc869908305720c04383415d9e7a000a088c05f0006203c1908a2f1462069c51b410b808e433400187af00be2abc005804106ba24ec34e849f088610f439e810b0776051482984611d36173c44f89b882170c7c86680410216105c407410b863e03c640780dd8082166c97c85b11861006e02390cd0036191c14f80dd155e2a1c70584e5031e057437887af0492265206ec047219a0a7c00184930ef61ebc02f8601008e4334001829f09261dec3d7805f1352127c02084450942001429686470016399c4b2889f0b9e05145c99216808f037407886c1021614b42a2804701c6382c90b818d028a0714543805f1e7626a4613849f1f8e2592085c0f101ba0104088833b060a1a3c1db917b00821114088810b015e05ec1824111821601044ec83b50c8a062c34d849f088a04440a28003047603c436081c500be3a6c2e590fd0f11062e085804113b20ed406e818b0e2e2a1a0c5c04113b20ccc08584570af215cc0c5820a821703c406e810b0d0a2abc1dd410b80820374078830713b2042c133835708b20bcc034426780820374078830702162764199913d0b6e099a088c1111539099e24087190eee3834687410b8b66010406e80f102160c1a11dc0f101ba01042a184450476099c0b0830684cf150c2d4810a847708ec0208543088a03c406e82e700d20c4c13382f7060f0cec6b5830485ef01042a1823b05ce01a418980f10d8227643228459096e0ccc4a388dd259244f422f8011021e2edc2fd85690b32017a133c0af13b2191425b826685e71ce419d843725490b9e02080dd0a8616a411d83d9021b0a5c1db83bb0e720cec9528a9d087a043211dc5430b5203c406e86851e8a0eec11d8a86856f11ac4a3423b80c61c5c11d410b88ae26d2078c0dd1afa03c414b810b0b660eaa085c10b01e106ee29b906d0b0d044614e829702221acc8b280110a1a426c47283b51ae103c606e8d7d008203c40dd89d9015e0efa0ddc1bb01e203746be80e30e720ccc19d869d086e15cc2db913d175e18ba0ddc0dd0e2e0704543918b17ed03c60dd80f1038313ac26e869881e303740dd871701e106ee06e8d7d01c60c1a078d14901ba01a439c8e4081bb010406e83b1076607044ec80f102da02bc2b58161049205ec0e28a870bea480c4c8417b8b661f72078c0dd0766010422285450762276432381c104920d740e2920281bb010406e84450c8e0a7c0788005247a12846f1800b0df103c606e8aaf09c903760bd804101ba276432283af01e21034124869d087a12f48d080e10c6503c602080dd13b20ebc1d1864501c600740bd800307c6002c24081c51d36480c0dd80f10ee631aa078c041038a017c3c6896b0fae259444f896710ce276418f8645071a22f40ce82f70182139c1a5834d056e0b9c34e86c101e21352173c49f05ce17120ddc1bb032216dc0f040e1880e101405c40dd81c600741f1804106760c140708693077a0bcc1e080e3001612040e2918b0eee017c26d80dd22e615e44b380c109ce219c68d42f386760104071830501c21a4c1de848123161ddc26d90fa81c303840e2c7af0901038618a804101c60c1419d920322e2343c1798011038a40dc0708a87117a0e9434c42f385e637f45578698862b0924203800b1cd10c4e2d4871e84930c5c86d417b80821514222824881bb038c2db80dc81e3180429b908b12d622742e285c90fae259c40a80f10ff218f431c817b1d9a132c40e84be85cf14dc26a42d38c8e120a0cac00b00be482434681948577443c1bd42b98d960aca15ace4b08f50ace31a8a5085371914344816107790936191815310663b62114c1d507ea107a108c023004a0d420f9c059148d06f602f8a72834b12a425188c8824f1d3401286fd0436084c10c8121929a24fc4ac87d5129a2cf44a78bc10a62204c29e853f10ba1ef43e08805024229241e1824f069607740ed80d6824318044d78788818f0f6414b8086814b343c1d54087862a0b4a032c4f1191100b63668f5c800b191c5974003800a00b45198211129a2a44001805a80771f9c19387b480070014108894d167a302c002802d146608444a68b3d1c7232948a08767129e181c01d8003000e410c2e9854080770014303808714ca00b45198211129a2cf471c8ca522821d9c2f589590faa2a444aa8ad7129e2f045de899300a200ec46a878b097e195c993832118de2d7c05287c480a345a44dd821b064e1e1c59a87bd08521962016c08714ca) (ReplayFast.packedGroup 6 0x233c0ee897f083e1b4c7a588ec828714c400d8059065220cc47788fd0b8a172431c86d10296132c0a98831248e2b5c22781330c45049600d80590652000c02f85930c023cca07fc531003601643d7805f0c022c32018d303144d00560498041112e005400d800b03ea1ebc02f8593006245ca00ac00b0082024c2d9801501e71b9c0c3846b038e2c5200ac5b30082150c3188389112e276410a89730036016419480930082225c02585b303ea17b43d787610006017c00a860108be4b1c48c89671ba6289a018ccaf0061038613b83168127038402087af012503c60ed82e481c30104881801b00b2017c00580a9091a43340018601135a03762988b0c80ff19dc4a1867480e7006c1224031803601641948ac51dfa135c9194021803601042a69225126500760fb815a803703cc00d807f219a0374005801d004200c434f8ea90ef60c843d7880e806301fc866801d01e611840188073004e050c4c140318036037403f90cd01e6010452c895f220600c2039c01b01c2002c059807f219a03fc00e80dd000603cc230838d008201cc2a689330f5e0f8c27783830782462c26480f106421d8c51888df22062822078ccb91066411c4a088310852248c49c891511ea2bec09b8aa11a32415c42888b10f8601bc2c58467020a053430981d50fed038603f90cd000603cc230801b1316293c005801d016629445178e210249037603f80dd0036002c00e80b31e7d0376070807f219a000c079846100360104005801d0f5e02cc07f8383243a0f048c584c90cf2037407840e180fe433400180f308c2006c02f83f11b7218443c6898512ce06545ec836f0b0d01fe00580e10082440c00e80f3008201fc6b640ff81e612d2070c01b016603cc07f80ef003a000c90e8ea90a6e0c845ba80e1144d03fe00d80b301e6054452d8169144e12c48148ccf01fe00ac00187551235054600d80f3122628844bf8a250aae03bc00e8003143614dc092c321129503ce005801b01e600740778003024a01040a8805f0c020d1c7bf859501d9054600d80b301e600740778003024a16a42a1857d0f5e2dfc1c280a90aae05444bf8a2514361a84190894b0a7a14fc4be8bbd1242357c3268511222d054648986fb1d51049600d80b301e601040a8815d003a0e1479b87af024905765288a1f1c42244a0a8c0a9003602cc079801d254603cc00d801d219a000c29880a9016604943d783830782462c264815114363aa4489415186422dd4418872f12fe28945648ad7124a21b465c86a121060d2c68c8e73085e25c2092d0cd000614c4079801d00be163c1a340f380ba03ca088cd1903fd03ce079801b149e262c86680030afa010400580b314a238842d68ba5145e0c844a5853d0a7e25f45de89210c9a193c28887fa8217214482b40f3831201ce02f866b00e503863508a2481730c844464097940e0b1c510407f8f5e017c00d800b016603bc613896710e6139c1908d1112da1f544b2892110ce000c80883211652296452d8a0f15f61a8c1f88b1b11aa431416f82ea80e74334005801d003602cc1f8878b12d61f5c00185310c022b0c085825f20362822023d04b0211006e023809701c2017c03f800b0172006c3c080210a9e259c866800b003a21cc02f83470006097c02d85311c21006e05c8047012e038402f801b05fa01fc00e800b07820f6c0888151188a153c4b2889f219a000c0798145205a01cc51740f386760bf407980bf01ea03b40924151a316010432284b718ee1cf2088c3c10172011c04b80e100be0074005854f219a259c4b68aad0faa0acc1f8841d0616286c0db825e81c31ebc33281110ad23b4a05cc0410e8e17ec07080b90379038602390cd0c02000a04bc0e1008e007404b80210de21ebc02f810ba19a1184001804104be09d204bc047219a118403f801d00161d1c04b8a2f146e0d1c0de87af0de21df437480f10d820c741d281c081e3286c18593171226106c48a864b2399025e0058321101e1ebc3be86e90782132404b40e1808e433402085fb1d3602e656887af02221ea204bc00b0642118440787af012e11c450f409780160c842308003101e02e4020809701bb0c842388a21173a3e041fc88711122238449b90d318ea2c742f5886f0a121ca205cc1690152321204bc027004a2d1a03fc04701721bc4010800b003a006c5578a870216063c866807f056a010439e852d05fa0ef434280dd01c213bc56885fb07c61b8c0bc869f000619bc1c68097084e03c419688331062411c47788f50b9217140a884cd0c45025e023800b003a02e4378801b155e2a1c085804100fe1cf417e8021031e433415a852d077a1a1406e8ad10bf6038427783e30dc605e434f80030cde0e3404b80f181e21efc41990e50c9a193c190832b235e286c4a488ba81e3224c47788fd127217242e280f1064228bc4c18a31143623ac0fe8217260210ac266828a81e324fc82389070856133432787eb235e1fcc50d40dda19a017c1a38321101d01fe54380b90de2063c557800b0e7603c434283bb05f604440ae86f900fe145428980dc82bb011c0788a8701721bc40c78aaf0d0a0eec088831f219a002c40741118dde0382078c31f150e02e4378818f008e006c557810b00164334078880f15762b441d7850501c103c605c8665067611ac18f8a8702f21a7c00e800b008e)) (q (ReplayFast.packedGroup 6 0x10e4001429f8a96000a119c54500050156156805483731b2c440404d809a06e2003c0070465000600082be85372c2c5af428b87f22d3a01ec73b007909de59b81f281e700d407942758a62266212ec10704b909a62a386c684cf1d340774023804625c2124c0271175009601288b6848b019c1e9408d8c52023211dc543092d08462d3849081130a7c044420b8bea40d2048c339012105d60ba80e2840b178400142018bd2000a0ffc7a301fe045c67692b515f507e615381f3018e39bc1e180ed1a7a25944b6887d0faa05741cc88d5083a028415693a483ef0f0c95c400980123e920efc0090b45072600481c8838f00242c141c5801208120dbc00911b506b600486bc832b0024471419180124b420c5c00905e10216004808482ff00240bf4189801211da0bdc009272d059e0048faa82c70024927415d801249a20adc00924b105460049180829b00246b1414780120e2a0a1c009145104ee004899e824b00243db4117801229aa07fc00914dd03e60048a5c81df002452940c7801228e205fc009142d02ce0048744815b002433640a9895a173204bc53f0a620c845b482131026217412781db03ba2232046c46d0b5e370203ac00908e501ce2988d2080d725047918ac50a7e1da460b406185261e7c716402b8d6233743d88d3100c21ac40b186e50056066c1f082c9058608048a48645185e459a030c6b10f62058c37290870efa40f47c5826909ba412202fc49f0b950176186877110b9016609987408083156c2ae80cf11750086004899f148e29ac0aa814f0349006e00d8a71143206f44d1802114760c84025894f1782248465e80410182039c2b6834d17160d2c5dd8a2b04120f041e784e90f02000c68780c7010e29b413d89410a7e204c0d284ff0d4e19f2020c01b14e2286402589170fc60102025c74b0379010650c89171a1e0aac03084490b563f440108a3b037a268c4a6895715221f5c0208735067627a421a80f5021e36ec4df8c490bf618cc277811c8083255c3eb894d1522253c5e08a19122e343c15585ab1fa2000c0308449004228ec19081bd0afa268c2ab8041084e10ec3b28a6d18921a9c53d82bf0a7e204c3de84ff13623c6a020ca19122e024403084490bee00842a18d81017e059c8bb91d8804306f41998ebb23a60f5c2f6844906aa1a42009c0090025006e00486fd0025002e19490748013002c004811b00e50026005800900ba006c02c874700be06f41f2802100820234247400b8036002c3a3805f037a00ac001853700120b2a005c74700be06f400d804b00b20f0c01580030016002402e81170f5e0104056848504e61b041f288931fa601cc29b841d060621fc689815515260a9c035897b128224543a0407380ba283c035c1470041017e00d805907ca017400586f30096006c02c83c307ca017403580730c02182c03a8a0f19c62c0c02f407580ba008403987851d361834305860100d6006c02c83e510e6012c00482a70786219c1a580df1dfa046c07c87c51fba292c281880b1e9e46a2039c05d00d6002400d80210082440c03a406b8096006c02c83e500160f0c612896d0faa219c108890d043621cc63a8009054e3444007809709622354180895d1d39012e004805d1462006c02c83e500420a9c0208747009606f401591030d89012e004805d0042010488184e68043012c00d80590056000c005800900ba045c0358557054e01043d78021015a11fc24283c1033e09cc85186c107ca3b6c510896f12fe14dc46f80ef128207ec0828915047e090439f406b80d6012a02fc1ad15050176005800900be01cc0598b7f070a02a400d805907ca0a9c02e90a314360f0449e847f1469017603985ad0a860174004805f01662dfc1c2849700fa064416a800b0152046c795801b00b20f942ab802b00060a9c02083c31db625fc07780f516fa117c23e846b1fb204ec06081e5069621a44318ad710f624fc32c839b0d9a1eca077c3c307ca31bc4c4887103b62f044a08f230a7e2232059c7af00b901ce02f805d00d700ac00487af00e61a7c00d8059054e002c5bc80b3143601ac98140b387863b6c4bf8a1f036e411c419894103f6113c43f893910e22454294885e80bf062402ec0090036016415e805d0036002402c82bd188a002c00d800925d2017c02c8593054e43340018601258e25b43ea81f90d9614c4711409787d63c2a049c83f0b95012e004801b05c100c629b92328013024c00440158056000a004c01501de000c004800b016614c400d805900820ca44198967006210fc3d78a8300bd00c60778003001214c400a801b00b20ca4397887910aa215c4188ad7127e241c4198939001602cc025803119ce422465c80970d421c1c326845f0b5a37e2077c01501dd00262de801b008200241bf88971a9228342308ead0f55002600d80590652005407f897f140e28941f2800b0166289c3508adb047e186c4a5853d0a7e00244be88a9177a24843268975222d03fe00d805907ca006c02c8329002a2b1443a8ad70063002c0598cce802b006c02c80410126005486680030652002c0188a0d14a20f9430d8a4b0b5a2e9450f92911e5d00c600a90cd0006024c337804101fe10fc866800301fe14c4005801b00b20ca43a38125028617ec2ff860322b6254c1f18833112624e40a8814d006105465ba8a06829b) (ReplayFast.packedGroup 6 0x6f430083f30f2225b43ea896b0fae259c43381f3158602fc07781bd240600045d483d70666268443b8e048003180409d80c704be000446a881309fd04760bb80ef012602ec0de811d03e6045c25384ef0c021e244b2889f124217142e5867f0a5a14dc0a2827b01f2082c8c582f1077a1ce419d846b1b31047605d81bd0c02045c354813b19da25ac3eb811c84e7076c0ea88be82ef02ec00481bc812702ec0de809302ed054e1cc83a10c4209ca049c0bb037a0fac1c68601022e1aa4353813b10fa227c0a980930ce60bec1834093817606f4300813b022e1a9c35481531242227c0494153913e18040a943078b920c4c71142fb8e5a170c1d040938cfe1714142853d0125054e36d86dd0ce2172c0a9814f117d09ce0a9876684c71084141830c8337227c43e8fc9029e3a4a0bbc96519bd02ee081869f0f6202ec0778c350392338205dc0150a62045c08187b10d521a9c09d819b0d821bb437580bb002203e446b862b03b226040f9818b07c62504923872f10662454227888311de196468c8177107e240c456419b8f62066c2fd8db7036d066e00a85310f621aa4353813b0d3e066c07c88d70cca1e9c13981f308120bec8e188fb1e39066e00a85310aae1ec409d869f19c233740cd82f309c61c8433483070286175c06340bb822e040c35486a70afa06dc37686eb0022098c00a8537022e04ec5a5889f12820bec645855b205a0c7c0f9809d017605140f2870e862707cc197802084c700542be81b711c238cc23185370b0e2c7448a86c10276098c32d4307802a14dc3d886a90d4e1a842be81b702761a7c8e7877d01de0f5c0f982fb11c223ec31c8f1b163a019217dc89f06360bea181c463089e0d8217dc89f128240b4197883e85af28540b48d3b020507ae3bb8af2836b169c3434103822e1a8407f40b58d422962055cd691a6502264bb8a0e80af14dc41a88390bd6183c2c38f19020500b60da802d0e5a0c7c055802b146e031c3a589590faa25546e2894f113e2d2c5de866f1306005405a81eb199a23d4326870d0892146426880570846109463d83e3071e0f0451683871c820edc1dc8179030a01a40448a87205e13b42fa8a2e80af13440ea86370ece1714450805683d702d401680ab005628dc063874b12b21f544aa8ad71b8a253c44f8983002a1aac35681eb03b613c42c5888b03aa076c39687670c4a20ac38583d10c6e0e420f5c0ab005628dc35686ab0d3e00b418f80c70e9625643ea894f1696260c211842507c60e3c1e08a2d070e39040c28781205e343c51740b5805a02ac0158a37018e1d2c4aa8ad7129e2ef44c1801506120c0c0f586ab0e021c140788c690cb20b5c33d8839065a098421480b485af031c3a589570fae1aec00a41eb86160c0c18480c70e96255c3eb8ccd03d6087441a83110bd50abe31288a501362bb2064c74b12ae1f5c4aa8ad716c62dbc227831108ce08f445988ab0192171c28488f4836b02ac0158a37018e1d2c4ab87d702960052016c0ab005628dc063874b12aa2b5c6e2894f130600544a08f230a6214dc29f8a2f14621d0c15782d708be06d42a485a71b760a4c3158569047a00b4366851f0d3e31a46e392a9045e286c0528e0107c6040211ec467115a22cc3de823d0b8d06d600a853714621d0c2988a2f0a5a02ac063874b12b2067c0ea8603062e06d451685490416169c18342d7802a14dc51887430a6228bc29f852d015600ac51b80c70e96255456b89591306196436085490416169c16b82fb0c0606d45168307888a19848c580a50d72083a17dc0ab005628dc063874b12aa2b5c32c86cd0cbe260c13042d78cb21b3432f81d504c10abe00a80c7015600ac51b874b129e250429b8a310e8614c4517895515ae260c07a8b1508be197c0f3c37102031d2c4a789410a7e14c479189590faa25345488bbd06e608fc3b488a300d6193c32886ab08a501ae1b9823f131a01aa055c01501561ec437e8a35018e260c3a5894f12aa25344ac887d15ae2a443ea81010e5a14c4517917f186a28b41e082d707ca330c62f823f07321074409828110ba0c32080c101018e1d2c4ab87d7129a253c5de8015015628d44c1894103ce1b5c36c87670bd619ec46182fb0c9a0abc516917f0a0e28ba17dc6a70d52260c27886fd03b61d4a0f3c0c70e96253c51a8015128204044ab87d712aa2b5c4908bbd01561ec437e898318d219640f386a70d520abc51681d914621d8c78d87d108ca0192157c38d054d079e0f7864d0c9e1a0c33b842905be0abc3b3884b0f7a0cc41434101818e1d2c4ab87d706220052055ca35018e260c51b8d031d521d2c6348ccd129e25544a681e7177a24846e288f51522013488b8afb0d0633c410e84a9106a21242f58769050e054c1f4853f065a037c08080aa85af003c8f2407985fa01e43308e0a8373336c3e6891515ca2ef444f89211272193c33a8afb0d063d2c38484a912ea07a402ac2d700a9013e30381b8809b013c02640bd864202f2000c325000100f63a1803c81e7169c07942f780ce3d1a179c5bd0bf100662de8018802f16f400b41718b7a05c2178c5bd098d0b9e2de84c285cb16f431640038bce000a170c5e3000505b60b68002859717cc001415f82be000a0b2c165000505ae0b58002857f17b400142bd8be2000a15cc4c100050ad625c80028567)))) (q (q (q (ReplayFast.packedGroup 6 0xdaa02ac4a9094e128c0ee84230c9a060402a845280ff0fc409d83c107ae107c11481f303b601fc0d6426d87e209b415f8d0f1f3618044b2889f04f203e46fb8537130a02fc2e4818b01d20514122427984da0afc7cd89670f7e000413c8e7b23a509e613682bf1f3625b43ea89651242343c3f183f1017e077421182ff07ba045c00080090cee2b3c13d8143044a23fa136c26d01f2304c4b387bf1bee02fc07480011d1209e43ba80350b6a26842bd82091c1109e613680f91bee02fc137c0e9043e256a136c3f1022e3c944b687d512ce1efc000854304da02fc0ee841f07821e045dd80eb1cf615e2136c54323a9090e72e8a1884771dfc5dd8124843f116c15141d787ba0daa0dcd31d0e9506ce21881bc834306cc891418783ae21ba0adc0df01ad05361f681a0825325643ea88d51385048e5848a910bfa1772087c32901fe045c1f286c315b5023e2a187430b4e082c07980b11f1608941b48017811e005a058c6bf032d023e2a4820b0a56169c3a1854300c6043c056814d0422048c058808f05a21ddc13c408f805a02b4060862b0a92169c3a180150a86155c047908d16f204a422f812b0e960b0c4a78135143904ae09d811700021b0c0dc41298b4e2c5409484e0824701dc7c589cc821f082c2d3874302560a347c5822501e6084423589d504da0d8a00bc063041615243d8852b0b4e1d0c2a1859f002e04ac1cf90f123ba11a200bc7b1002e03fc08b8001169a050a00bc7b10b4e1d0c2a1859f0b3611ac962820b0a9214ac00b81871f16088c0a84017815a169c3a185430b3e166c23592c500c6030400a802d20560b0c08781290476005c24e81230892056a095c0630e86150c164828d0b3e40ac9628049047604ac10f8243061e09ba164c46b04d201244ea42c386464df2146c2930e86150c187834f051a02c213cc5430416065c2a480150ae633842ba878112b6112422b80c10782462c01682e706a209e456f815a84f3150c10581970aea15cc22b80150a920b9c1a8878105920b34161918b12b633843bd806301fe09e40f943518e86150c953834d258a167a13cc02d08ae1d0c2a18117202a050c1a7859f0b3648648158475025609e21a7c7430a860a4c3cf879b1bba02c60588cd8832f01a46878575032e1e021a6c62b052615242d392c30ad24aa4052434796e60afc1198785024a2fac3bd877f05a208141708aeb0d150a0e0f98117000219dc1418675027601fc2538021078e401c0424343999a03ba05bc7390c8e191405b416d82ca0ce4742816c86730ae43228694866b1004370824112a10cc639c864502da0ef2197c6950d6a0ad4034431d8b5e394218ac16505c10b5615a8204854b1b048a44263824a1dfa113c16d05c107de57c93550549070e139864281b3050c3c2816722b102ee165831a81270bf42cf81d30385008e39686010eb21e22000c0d90e5a024c0008117017606f435486a70276059c0fb83251e4a259c4b2896d155a2b9449087d50aba0d0c06980230452107420f858b097e20f44288b010cfe12942178273001e198a0fbc69f022e1a9c35480bb0002024c06c81670e5a07cc0de86a1018e2ea418a81f7197e0304131855c83ef07cc06383d7063e0d7c0fb801d063a063c0a281bd044e01a415e860121fe3e6a113c1bd19de089420882d5044d0c760c7801704460c6e15e8068844f0cb4195818f0aae04ec113806705e605b421380330f7a231c27f831b03b625ac3eb8752862b024c0f981170176000406c8167062a06f200ec4df1bfa007218dce3916861d9a18ac3d715e6098e91688d283ef01f400e80c281b302ec0b3800103ee02ec0de80090126045c35480d90c161e4c4b3896515ca248484e81bd0a6614d40048117027608fc3b8884d20ae19fc27c8cc881b314cc29a8e7f0d5204ec131860d0f2625944908315047e1dc406c43158c1a4272131c13b105230fc32e41f7817606f40498001022e1aa441989671e4a06f408b8009163e182c3068941122a20cc4918e7f07e61d9c4258103050e07b432e41038ece228433f84cf085e3322049c001022e02ec35486a70126040a0c6c13b0ece02142788213069d024e0de860b0c1a1804049811702760fac0048f2512ce25944198f6310fa248429a818d05060a14042418d8732133c1e388b4825f0fec0fb8c0a8207045c35086a70d5202ec0008093037a04ec004812f07f6259c4b2896d1c462b9443e87d5031a0cfc567831502061f3c3e5885b097e0f1c0ed82630731040e1428102862b3464429418d825e259c7b1886707f6388c4b686a90d4e04ec063818d0f96008c25f83cb05f506361428213020708fc3fe4093871a062a000c0ef017606f4081869f000208cc15f87810782024c0f983eb062a15e42ba818d03590c560f983c104660c4c1838573037a0fac08b8f2512da1f542da8ce5017d0c4e10292b100050c1e76f87e526260b820c6cedf09b61e0c170895b1d1a063454741ad857e08cc00181ad028a45e43c64093857e1e041e082332316024c0bb80be85f7346c06341778b6a2eca049c1670125047608b8cf501f1024e0ee811719ae06f2000c117017606f435486a70d3e18040498177023a0fcc3c8896b0fae0bec56182d5002206f430083f30f2203bc4b687d512ce219c0f980bf00022ea41eb83331342343c16080c285f7) (ReplayFast.packedGroup 6 0x164c3a5894d12ae2cf45dc8b7317d22862014c017117a03ac3c0869f0042015c2bc844908ae1b9c1b482090bbd005e0108029239e005c07485b5006a26841048055006a03a407d878105ee1afa00bc0170052473c00a80210062343c2fa819d02ea1cd4373845700fe121c22f80f30ea225544a68ad715222c2402e816e80ff06b400a405d934a336c52c403180ae1e04018857880af1cec02e80e28063116c22b81610d7d005e01491cf002a008419f85570062343c2fa81730ade0aac02b85490e86005c29580f30e7a03dc7f985fb0d3e0b3c0a883630e96092c496894f00ee2ef444f81e521ca193c326821d1076229c4ba85c50a7e14f43e14057805200c468782ab0182473c00a80210aae2a2c585891f1522226c3a8894f12aa255c5de8dc517721fe438a807f199a193408882090666015c1258150822305bc47586c30221015e68782ab01d6473c2ab809100ae01da03fc6a105ad015e19980150ea2253c5de8a91123e0cfc666864d036a0f8c203818102e208741de883b04f6229c4ba867c806300a403f878100521a7c00a802115162a4402b81470ea2253c666820906c60c7c1998031128106b6178850d0a1e4dc202bc0290042473c2ab824b01822a2c5488b0b0d3e005419f8751129e255c4ac8bbd17721f548728ccd0e2a015c0b7927915420ca40d64057802a030434f8bbd21ca2c2438a864d1522247c19f821107c619840c084ef131a087441d88a712ea4d4433e867505c6015a108c69f036b38145cf827b028a226c48f8bfb1d1d00a6010802901d216d401a89a1041206d402ac17300aa15da0ebc3e31c0a164a0dac029016700d44d0820901d216d4010857b00ab112459a40298052015468781730166169c2bb845702c31b9c0ba40b380aa00a415f8021033a1d342c9894d12ae2cf43eb81d680ab00a401080550afa06d202ac029044601542bc84570dce0da41b28147044202cc66c40558e76038c02a9194827f000c76f82e0805304fc11282bf04760084014859302c2268c50c8a49009634ec194894f129a180c2ff89411e462a4429f826106e505865ae816080531f8c2b882bf01d6082c03485a70a860ccc048802911e2054403b866908d6084429382f10022111c72487311b7508ee01080130f4636f2112c0eb044708ec131413f80421d344a68957167a1f5c11282bf027e164c0ebc08103ad04fe112894d167a0afc09f856f0ae205cc1998091005201dc0a880b30e7a11041328519044504fe09f8012844b253459e80eb042a164c112823b97761e02112c3470025088e4ab87d7043f020431c421584762ea20f3c23306260c1c2b941e1815a12720ebcb731f71072e15f82e51a1e17dc0fa812503ae078c0478115081600640e541d78c8a154c7419149097a1bda0d6c1e70edd05d61b4822302e906762fa8d0f012205fa0c8c261166d05d60ba836882ff0ccc2078175844a0642040c5fd0c02297a03ec015010201f46fe908d02e219220b0c601255904fe0b0813e82df4a7c52241618c222e1209fca59230e296a07dc0e9043d02de2a18fa280bb0da402ac3650442051a010c05501fe00840fa813b024a005402e80e9016e343c2fb85f502ea1ddc3b9892b0556050c18580350b6a26842bb82090582115c20d82390d821b3c36682550d324524422884305ce1cc444a89390a1a46d41f181fc816f03a405b821f1f1502de07480ff0f021a7c01a85b5027e26842bd81430412112432a90ab1221017602a802103ea049400a80bf00ba343c0ba877702de03e446b80f3012a03ec05b8225028d03ee4ec821506d1017602a802103ea049400a805d03e6017c3a185430b4e18c41c4405f817e03e429b81b70fa501761eb83331752022c45e86b7057607840758147033a103c11080e302c2115c2bc4055804207d48e786b1037a0154074826f057e343c3bb892b1f3618040a1896712ca21cc44f805d198607ca02ec333052e09142b2814500be459a02ad1cf02ce06f401086b10dfa04ec05f81dd00aa0afc6878f9b0c020aac4b3896512da21cc3ea8423011e062c0bf84131e4638bc48c853f047e0172047c6b10baa07d43bb8d0f066634d40a88029032101566fb80f90a862ea44ad8781031607cc1e08ce51122223c43e8b3d07363e6c0a282b50005008602a81bd239e03fc0008117035a343c0b983dd0042046c07481d702860c2c01a85b5134215dc10484490caa24445de88470faa24dc12d8c711bda475c022851f05dd00860d68d0f07ba0aac0b98055037a473c07f8015022e02fc0b780f911ae169c0798229031607cc1f2893d0286023c07b86c30bf6008207bcd8f18823702010c1f307ca062c07f816f03ba04ec0878241047e0084438889111f61dbc20f863f01f60f1c180402183e60f9408b8001027621f449091170d063c8c251802109ee03da114c549133a19841499192835b01540de91cf06b606b40748035043e3d5a0d6c055037a473c1ad8015017e06b407c81b7058e14dc47487d3103607cc65a83d70666030417b836506d201a40a3822108b6249a0d6c1ad04163e2a0d6c055037a01fe3bf85430e86169c1c4807f028e273203fd1cf011d0156136807b01fe045c1f8900512ca248457d896d0faa227c4b388730f7e2ffc0a1920d093e00043c2813b0aae049403f877f057e343c02a80bf01d2)) (q (ReplayFast.packedGroup 6 0x1d344a78bbd2106255c3eb894d15220c84869807f8c7a18e40a5852104e5016e3a6894d1612161423189590faa255c3eb894f177a0abc0d081d517f9015600780170e9a253c00a853712820c840164047802e003c8bf802d002a05a42fe86030bfe263c00a803b8e9a255456b894f06423c8c53d853f047a0642014c321131e1d344a68a9112aa37144a78a59016a29ec8a18f231c8e14fc1098454804331d408282af00b1006e0ed8bee801f005c007801b147606f408c8a490026012c4a78bc118ba008409382328043005c08c8a3b14920f0c025894f17820d2c0608c5d042632f400986fd24ca092c4d180210b4e15d409082be8043005c08c8a3b14920f0c025894f17820d2c06081bd197a31744ac87d512ae1f5c00986fd24ca092c52f812715260f0c15f85750b6a28640ee8fd30c7a093c1f3860510c1006e0078017003608cc2a180891e761eea00dc00f002e155c00d80210afa011c01085a7002e006c063800f03e60f0c1f582bf0aea030401485fb0f1a259c43382fa80530afc7ef84570b4e15d4014820b05c205148fd80af0dea057c2818647052a0a92010c0170036031c00781f307860fac19181b701f239bc7858967017e219c4c285b5002e031c0f983c3057e15d406082fa80372d747cd808f00360afc7ef84570b4e15d400780290416005c170814523f62ebc05786f502be06fc0e98647052a088c2ce82a70b261cd48a483c10356117c3608207045e341413b401b802e003c3a6894f129a2f0459e8b09003601545b9876b24c60ba43c38e6f05ba28fc4d285370075006e00b874d129e003c4a68b3d10fa0afc60585fb0ec64b9417083eb2689003e00b8557003608cc2a180e31e7607940488021147606f44d1801314be1d344a7894d12ae256458487d70faa26940438a6d0d621e0400283c10d82154c0d981c5033e3e9c00787e68043006c79d852d002e008412f80c6804308cc07181e50e6614b412c874d129e253444f8b3d1612186459582f91c6a3a843b380e7027a1ef405189408037005c02d8a3b037a004c02586fd00fe082c2d3801b2316046c01080a11a1e17dc69d82690bf6025419d8a6d052e03a406185528143016c0de807f0416462c7ef87810892314a04ac1dd0b4e25643ea894f17822ef40de89a30c0617fc9938a05012a0c8409a814d1e46250404b83cf09e10086050802080ff005c02d804b12ae1f5c4a68b09129e227c5e080130dfa28ec03f808114be269429b89a3064232f45f7821f03b613cc03284cb0b89021e0de89a50a6e1bf44d1904312820c9c58e84630f7a1da446288a30c72026c29186a7189101fe15f807f01663ee202dc01701c203ac10585a72316016c24080a1024a18043588197052e03b44b285a7018e0c8404340ed8f1a1e241f186c1041d016e07580e1002e045c010860119da259c4b6886710e61f5430081170002031c09d816711aa0c8402d825f163614fc004823f034a4782010c5a7002e0afc059802081d7038400b80c701f206dc07586c9014103ae07081b701f2005c0638117023a259c4b2889f01d614dc8228833064e03b41f983f50b8a12a4253808481db005c063811d12ce045c07c80eb0a6e20cc193904512da1f544b289210f7e000409d838d0aae002433b867509521dc43b4884d11462c044ba865306821072075c0f9057e02cc6fb80be81c32d747cd80e081d30a5c105879d22ce1cc43228ed505cd039e21785c48077410c01d40e1802e0afc05080b301c2169c010cfdf004215d2070c07f0f7502ce2da81770aea462c073822281430afc24081250d621e04001918a80ff0afc00b85fb05c2059411183d92316116c14c40478c0207cc1f580c70786302c03f85c112ce25944b680ed10e6066c3ea809902b62a4c02340959346108c46a84bf046e17ac16c81c4810f3ca46af81430412021a047c5fb0f75022606380f903e60c8c1f5898480ff0bec313886280ef191425b869480070ad4001805782da05ac2a94055946218441d34053890205dc480918c80432ebc09f4017802e3e2c2fa80fb004100c620e841f03a2061a010c0171f160f5c1e0802100620054105805500a61d3202ac74d129a25645488b090faa107c0ee8a0f011215fc29b836f14f5014e4a68b0907ca015a01ac3e5148900c600b83d70b260f040108031006a164c72e40318062005c7c583d70b2617d41e0802104660ad410285fb172a00d2018c01707ae164c1e080210062424412140318042005c1eb8f8b09920f043a6895717721fe44ac87d5129a2cf44a7887d0b2600c401ad091143100c6605878b0c1a4c3420e841f03b6014a014c23303ce15d200bc021002e03a42da803506d2082402a80b3002d006629584d90dde1a6200bc017005207d43b985d50bee078c2fa8d0f057e0084018817f02ea1ce418f87350dce03cc2138019039604548e780e122921a5413d8291097a00440cf8751129e25344ab887d15222c245dc87d702de1fe40a5805718be0f943b7826101420e8202bca0b058e28fa018c017005207d43b985d51a1e0afc010833f018201dc3228031239e015c03f874301e6025203fca8b0ea22a444ab8bb90ff205bc93c805d86520f9408040578666022c18b879c8063005c01481f50ee6175403b856f0ae2030415f8021024a072c047846b0062010c47384988063) (ReplayFast.packedGroup 6 0x182c30386d50e9a1b844a7894d12b22d2c54887d5012a046c06880cc812b1d34305860d0b8e232c4ab87d714260d64993875281131c746c34055993a0252027c6a9131a193a00bce89210e02ea009c0b10172003c07780ff027601543378013002e013c29887891bc2259c4b289690046029c3df8aad15ca0ac444f8dc517ae2f6c2b085c51e9601340f7808902fa10bc4d3404f802e02c402a866f024a004c057804f03e60fac0fc404f80aa049405a4017802e02c405c800f01de03fc02a8125002617ec300860b0c1a02bc14f80c7009e07cc06180d705960c5206bd18b00aa049472140c3857a0b52027c3eb15060c8c1e1896712ca25a441987bf10ce2b9443e8dc50a6614d48418bd707323d2c16f818c802f02c405c800f01de03fc09d8055024a004c07c81b70a5e069c6d580af08c6031c86e804f0f7e2ab48418eb509fe005c6f040b9816203fc3658012816f12248d340b1802602c46c3405196762f045a58bbd0ba61e2c65287e90f9e01448d38eb50fc102c600986cb0162004c7ce800f1c6201543a5894f177a2f744ac87d5129a2cf40928817016639bc52280b58de20b2c15e918b1c8502ce37086df0c1a1e1c2e988d513761f22058c055024a004c00780af016238c46de40b18e9225344ab8b3d0fae0f243a4894f113e02bc71c8cdf0c022d8c8168337132d02be81e82cb057a3e2c721407b9e36213c25f4055815e045c009807b0002003c07780ff02760524058857d00aa259c4b2896912d61efc57289211b8a193464e864f19b62a8433b8e731ffa1c2409b81e9098a03c4456883710962284278821d20ae385406983cf1f41015600980af00a902c608b800101fe03e40db8cf51aa607fc116900f12ca25ac0f683090fae03bc07c81b70a5e1d7c78d894101460922057c9c1002502961eb877c81430f5c10a409b889e1dc441f860f205902663e584be812f1a7c5dd864d02f2092204aca05097d024638e8b5d2609023e29881b88113185427c85c480c7108c89a841e80bf1d9c2f584f10a12325a02ac7a3007900a61eb8333197e0d8c1be8028807b059c3c540358a623ad2014d35515f24152010c2b3044d00661f283c30e9a01544a78957034604a429f853d10fa1f5c28d806d07ed005e19282a0801f008400b800f005a00640f980150aae2c840a1805f01fe00a403180f911ae0cf401e8915006900f60f983e507860c8c09d8bbd178221f44a0908306920574109803c80c707cc191805307ca0f0c09d85371ab2065425d8941001609344478863047e245412e810511aa0d2c32c80d71002189202fc1f3002a1ec461a81c919c22eec3dc8193016e03e402f8537051e03d40054029822e00041f283c3064604ec07f810f00a61b0c11f80291122245449b8a93083a23542948f4b10dd00a643e892112821a0c014403d829e05541f283c30a7a16fc41f80b90a423f4c7f58c6680531ecc74840218032005c00780210e8600a419e874b12aa2b5c01ac543002a082c2d38549006a0b9c05286b9069a4b0c6c78e61002100d62a4801504160b9c2d387430a86191c39e8203007a35dc34e40298032005c153800f005a29ec3a5894f1782498c5e080150a7a14fc2ab89590faa00a41e18c5d0696084c3e0880518ca076c176402992b21f544a68a9112aa2b5c6e28bc1197a248444f8bbd002a14f42ab8a4321a600a464186a10d861a0c68c83808053005429e8a450f6230d41e08b690432025a010c019002e0a9c007802d002a1d3460c894f12aa25344ab8bbd178221f456b8a9116121f5c014866f005600d401083c318ba29ec1098813109a014c1f2902480432c2454880150aae28fc2fe89a5004225da01aca5b006a2c7479188648053005c007802d00320a9c3a6894f178232f44ac87d5129a2a4460c80150052250437e87b10a6e14f461a92330782092c04b405587861d344a7894d12ae068c0948bc110fa0d9c7918a910fae146c1a58c6f01320fda023c53d0a7e450c16290b50d42084c8eb88130ed219ec4518603013500a6777874d12b21f5451f8a5b14b20b1454980288033005c007802d002a45fc00c854301c6011c09d80f901fe06dc190805303ca015471988e117b22ef447e908300fd0156190805304ba06ea023c0190a5a09643a6894d1612011c14d8588808f005c00c80e3001e09643a6894f177a25345488b0917ba0794016801512ee097419090d28043118c0104019801e00643a1820b0b4e1524023918b0cc2111405280630d720432029c13315b2434a023c20b231615242d3874322fe005405882f104520cec22b82b68077180c2ff803a8033011c0db800f22fe03fc07c8017005a00542ab80550642006429b88e10b0a118c58e8ea1122a23ec43884810276155c3ab8c7521a60b1c082825d07c6053402c80bf0426229436085b51202026c30f820e8033155c00b800f005a45fc02380f900aa06dc00b802d22fe03fc5de90830642005429b813b003226946d58bd90d9e23f403f4019802e00b48bf8481002a117c21980bf0b6a240479480531abe050c68785f70bea1ddc1048049052e006447f849b092a09ac2b88d8280ab005429b80ff0276000408b812b0d8611942318321128220c44199047122a24dc564892511ea23bc0c48137228e0e02023c00f002e00b4023805522fe296c4c78015010f))) (q (q (ReplayFast.packedGroup 6 0x4c003802303e6062c19f8167001e03bc09d86b10cde17ec0db860b0c1a0a7c061895b059601a4155802510fe224c47e8967007a0ff42f587670ffe207c42584bf08a2491c29a882902b215541d0887120422ef45a586530f8e4d2489b402590e620cc414831880070af415a800313520aca010c0c305c200261658068800b001c33780130dfa003c00289a314aa1d344a7894d12b22d2c54887d50012164c52489bb0632330c11f803d0352008475a8024807b076c1e3841e804b009401cc889199900863e588531252333459a84510d5d00263a689570fae253c5e08b4b177a268c33786fd004628ec19080b722d200342e98a7b00121de43e7888909a605341ea863880130c843a6894d15220dcc11f8ac506ea434c05e894f177a2f048b48b4b016e255c3eb8bb9001a29ec3bc87cf111244dc405886b11b1001600986fd001e00e4002859300120a9c3a6894d15222cf44a78c1b1c722d0c4a0882906e5001600380130e9a253459e83f10d621e2c3c686c10bf60ce4002802105960af4034832f23160a5c19840398e92253c4a68b3d1816003c00986fd000e008c0048593007a1ac42fd8329128214b4061895b059601a4155860d0c1632942f588590c0e1d3454a894d12b20c3454887d50846077401c403d930e1d344a7894d066a2e545a58a910c16183433d803314f620a468840338e5a020c019400984ce0fc44a7894d12b22cf454887d5147a4c147378cc3184a0ff41ff8501007217ac00440238d62015c1eb8ba909be0b2c15e932c802f14c45a580888013077442c8062800f001c00780ef002e06f400980010dfa14c43008117027600247078b1f0046259c4b2896b04ea029c55689210fae3ad42ad86830cee0c4431c844f00ca07c413f8084803f23042914017800e06f400481170002005c00780ef0a6a14bc39681bd0276004c37e8167007a0364567896712ca25b43df887312421f5433b801f023601040638c6f21a2434c11f87cf1016216c08481d500c5010619f809703e60a0414288530c9d007e396813b017e07742ec90d300c608fc3e7885a802f001c0de8009002e031c0de8ec10079005e00381bd0002045c00481bd0026003c01e8acf12ce25940a1883312420c7c0c5867707ae025c13d83bd02ca2be405081750635001e3a4800f00a2295453689a30026253c4aa895712b22ef45a58bc1113e211456b87d70faa001c29880351282156c2ae844f002e28ec05b801e802f027418885310dfa0cfc00b8f1b158617140488638802f027437e80810bfe03044d1803f0fe2005c51581cd03ba28641be831c807f076c0c28753084a107c46182db0bd5005e32180b300c9001e4ab87d7129e003c0288a5514da268c00b8f1b000e28ec00fcbbd00aa28145a585d3003d001e007805114aa255c3eb80171e3625643ea894d1522253c5de8a6d1346004c64e803f000e29246628593063226ec11f8098800f0e342be894f177a295464e89570fae3c6c4aa8ad71242268c37e804103aa077450c809714563b248f384bf0bd6212445586d7000e2cec14384f90cfd01061c6894f177a295464e833f12ae1f5c78d89590faa255456b89a30c82025402086a500c900fe4a7800f14aa255c3eb8f1b129a268c2ed8a5f128234a4051803f149202bc09c81d5012a027a01fc00f14aa30742318d290146253458482a9129e2ef464e833f12ae1f5c78d89590faa255456b88451346004c1c6803f1432025c5158ec900e21fc201fc94d1612003c68f8a54802f01444a78bc116962ef40078a5514da268c00b8a3b0ba602dc5028055003f1f2c4a083270492157c1a28b34802f014453680b10afa253c5de800f14aa32744a68a911346004c00b8535007e292405a876f003e06c40848621101502d60288a6d0162003c0098017007e2924396857d129e2ef452a8c9d12b21f544ab87d71772255456b8bad1346077404a80b51456479c05c83c71f3e033c3218425083e1fd412882530fde0e4c3fe87ce8173255456b84bf1156001c3e540b5801e014453681dd0162004c00b803f129e2ef452a8c9d0dfa092c52489590faa255456b89a30b26174400f80630c42216a01fc72d12aa2b5c4a7800f14aa268c00986fd007e286404b8e6d145613f454a8239029a075c3e7827b041a209204bc33307ae0df492590f506c6039415e8f98807f0e3419f857d14aa077404a894f177a32744ac87d512aa2b5c4ab89a30ba200fc02084f104962a543f48e6c812b25643ea894f177a02ca01fc1dd0fae2ee40678643139200fa020c3870b16472a00bc01714aa29b44a78941177a32742fd89570fae255456b8b4b134600341b385d1065229240208a19012a16bc7368a2b08be13f4764859d012e09cc5d48b6f03d6190c224812d1b1101064ac87d5129e2ef40ee804101671aa463d864e80832d2c02040b1801e29544d185db14be1824057c94f1282255456b894d0e4a00341b3872a812b0df40f590f48123129c29180d5100e232a044c89f0aba055c816405180a21eea038c38700e10146300860d0c16003c044809118361d344ac87d5129a2cf44aa8ad7129e02545a080510729025660d874d12b21f544a780b31bdd0246527871d012228bc634838d0e96253c4aa8b41177a248456b83f3140a01bc08581028113004c37e800f0112361c19f87870c1a) (ReplayFast.packedGroup 6 0xc4434180c100161ec4744801b0b5e01241be875b1b05006e09d80bf018a09840fd400b83e60f9408b80ff03121b0c11f804d0505002600280030002045c003800d01fe1b0c48981430012002a006c7b103b1002e19983d70e86002c39e801b001a0a4c6fe811f00f900363a190e10019006e8ee8ad2801b09c4008864908da044c2d2400b87ae0bf41108cbf163206641ad4007800a03e40018015001e03bc29881b71a5a04ec0068143000e00ac07f82390606006c005818a803708e4298813b00a6006c356807f11fa2ab4421855b0c9642b200dc05301f20c2c29889130d9a247407c83030a6204ec0bd882f128224fc0dd924711fa0fbc4208907020a114478d87f080170cb4195801b0ed21ab43ec807b008a02aa003c005001a050c0018015001e03bc07c85310276045c00381f3031607ec00588551062491c1188235020a227476584510135001e0018015000a045c000800d028603e400780ef0a6206dc69680bf0276001c07f8163089e006c4a0893f10aa06ec47d8937120e22740838f1b23ae3b2417585c480370c2c196832b0f7a1da43ed80450026082410b8cbf00f603041a9401381fa193a006c00501f2000c00a800f01de14c40db8d2d017e04ec009800d002f0df40018015001e0f5c1998009011649ac92583630d3e0c5c1ef82f3044201dc06d4013800a000c00a800f01de14c469680bf02760004004800d83e6062c1f2882e801300141be8003002a003c077853107ae0ccc9258363018208242ae8b530c9d001e001800f035d00160038003000a003c0048003002a14c40158749129e255c3eb83110cde004c0a5800c80273484522400d8a622d2c2ad844f0aba2c5c01a889f12820ca401988211172055c054400980560cfc00a898b001a2942003c0070006001400a853107ae0ccc045831700121d0c332806121c21eb400883e30e922dbc4a78955129a255c013844f16962b5c54887d70aba030465f820906220ccc277866500c21d0c06f8ccd04c21a7c32f837900f2300a004c0070006001401580150a620cfc3a4894f12aa25344ab8b4b15ae1f5c2ae80c1197e0824298855d162e00d4666800914b6052c35680c9039e2cea004cb090a6217f416389a50fa2006c5918fa70246035463488050dfe007a003c003000a1e1400780090bb6001a004c00f000600140158a510e92255c3eb8015029625643ea894d1522255456b8dc5129e2ef44c583d70666022c18b833f0e86199403087ad07c604cc4dd807f03fa180c2f5883500121aac28481c30e0a060a004c9450685001e0158749129a2c244aa8ad714a2262c00a8a4b0bfa08ac4bb810500b60162002c003000e1ec40098015001e001452780731485001619f80090006005437e80050e92253c00a85311f5100162988987000a1d32009ce8907ae0ccc0528bbb250e063c00e4009800600543d8833f001e262c3a6894f129a25645de887d16121f540048a3d07ca0ca401e8941009e004c34f86a70efa13fc1e0806d1025004e3a6894f12b21f544a68a9100d63332004c00f00061ec400a82f503b228341638a4a800f000c00a8749129e00242988fa9001e000c00a833f000e1d244a78b4b00122c5c01a853112ae1f5c44f801314862d8c1eb833301822dbc0a58cbf089e00740a285cd095a22e401989408027003c0018015067e001c3a4894f1696002458b853112ae1f5c4aa8dc5177a25343508c83058a141c8eb83110cf500260078003002a0cfc003874912aa2b5c4a78bbd1316293c8a18c8304120024006c05d14790026224800f00060f5c1998cbf06c600245d492870cce019c27181f706fa4c2409881e08013003c5278d3700523a1a003c99b14a21d34298800596c6253c4ab8b4b06ce00344a087d7006a156c019844f118e1f043a9880519fd000e0018013000e003c0048005002e06f4077860101b9005e6e6807314a9002600481bd01de031c300863a801319bc37e8dcd1346295451d804b0a622d8c190894f01a6032c1458b6f0fe60f342288038800b000c007833f000a06f4077816703e618042988f9b07ae0ccc4b2896b113e1f5c2e48ac3028a2e346fe8411033e259c4398aad12ca14c413a855d002e037c0174005800600142c98e5d149100160018013000e1ac400783d717520ccc002800914aa14c469d8ac11432030465f924b04fa0ef42b2818f03820bca004c7bb000b004c003833307ae000c33786fd001e00144d18a550a6217fc301874d16de2b044ab895908a203043eb87d5197e0d9401f8209199a22244dd913903ae077413e837d143100163008003800a003c07781bd000e19bc0b38023018e0c84012800303e60f0c3c6812f12ce25944b6886710fa1f546bc8f4f1636350400690968007004c00386b10006001c00986b100ae462c27282b3004200245d1829d066248f2004d18b07760a5c0048780804b001401180c70642059c00780ef037a04ec00380130dfa17ec0db860b0c1a00dc14f802103e62c841e1802510fe224c4b38399083a2a0c17182ad046e16e2010c6b100ae462c0108201052e0ae423c40378bf606dc14f80c2804700140de8013000e008c0f9818b02ce003c077813b0cde01043c68b0d12ce25944b5896d0a6614d4439887d0fae1f5418c8efd21a63c6c11f87711042213401b8fb312120a22020c005037a)) (q (ReplayFast.packedGroup 4 0x420c5a28006801b0c840e3400b81a60f3c5a74009800a000c0078009005600b400a8c1b011e1d344a78a51064225040438537007500260018015001e1e14002802d0016023c004400b8bb606e2004c005000600b400a800f1316293c0dc83210e9a00644aa8957147a37143eb800d008e2942003c21b079a35e2002c003002a003c00280ef000e15f4298813b001219bc01580ff001607cc0c583e51062491c4198941127e01d45648ad708a2113c43f889311fa238446981330622052c2ae85c700de1d9c0a980c1003622cc428862103be119c81081cd0cb238a4327400b80060024015800501fe005400780ef000e1d0c29883d70666022c18b866500c243843d6801107c6002c0a180ad048e0c2c138846d002e16bc046809318b201e4169804304121a7c0094017828602fc0a38ea706ca095c449400b8006002419983d70116001c3a183170cca0184870801109de1eb41f1838d0056001407f8015001e03bc298813b067e005c05f81dd04e211b400582fd060a16940a08819258a145c1228cbf0a321494104864300d2242c47e890502f21efc22887d50c9e00c4356838680170f5c2728221125d00260028003002a003c07780070a62000408b800903e6062c03a8195038e20c43979247120e234c47c8935122a2494441844f0aba) (ReplayFast.packedGroup 2 0x4800f01de000c002802d002a004437e802b0002045c006887111f614c409d832121a620c4397800b248e249443684510d06001c03281c2801b00240018005005a0054007800c802300240018015001e001401680ff01de14c409d832100a6002c00688fb0622052c2f58011097e017c5a980348023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2108816 : (runProg 6 (evenMask 217) (s2108816,get4 s2108816 0) p2108816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2108816 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z834 65),Z4010,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1552 27),(R u48 Z2385 48)⟩,⟨⟨(R u71 Z313 71),Z3594,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1013,(R u100 Z1837 100),Z2727⟩,⟨⟨(R u27 Z486 27),Z3762,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u32 Z1168 32),(R u7 Z1978 7),Z2863⟩,⟨⟨(R u6 Z644 6),Z3906,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,Z2183,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3445,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z4038,Z873,Z873⟩,(R (R u32 Z1611 32) u64 64),Z2420⟩,⟨⟨(R u1 Z379 1),Z3629,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1051 u69 69),Z1853,(R u50 Z2754 50)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3803,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 (R u27 Z1220 27) 57),(R u48 Z2025 48),Z2906⟩,⟨⟨(R u7 Z688 7),Z3934,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1454 u61 61),Z2220,Z3254⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3509,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4081,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u65 Z1682 65),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z421,Z3672,Z421,Z421⟩,(R u70 Z1089 70),Z1895,Z2806⟩,⟨⟨Z578,Z3835,Z578,Z578⟩,Z1274,Z2086,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2291,Z3321⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3550,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z986,Z4135,Z986,Z986⟩,(R u51 Z1758 51),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z454,Z3718,Z454,Z454⟩,(R u7 Z1124 7),(R u70 Z1944 70),(R u51 Z2824 51)⟩,⟨⟨Z612,Z3880,Z612,Z612⟩,Z1312,(R (R Z2142 u46 46) u58 58),Z3096⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3982,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1528 u96 96),(R Z2323 u125 125),Z3359⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3422,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z4016,Z845,Z845⟩,(R (R Z1581 u91 91) u96 96),(R u48 Z2389 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3602,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1027 u5 5),(R u100 Z1841 100),Z2733⟩,⟨⟨Z496,Z3776,Z496,Z496⟩,(R u32 Z1178 32),(R u71 Z1994 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3912,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2194 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3463,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z895 u114 114),Z4045,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u1 Z1644 1),Z2425⟩,⟨⟨(R u1 Z386 1),Z3641,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1056 u69 69),Z1869,(R u50 Z2760 50)⟩,⟨⟨Z555,Z3810,Z555,Z555⟩,(R u57 (R u27 Z1229 27) 57),(R u100 Z2049 100),Z2910⟩,⟨⟨(R u7 Z697 7),Z3940,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1459,Z2252,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3517,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z950 u91 91) u115 115),Z4089,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1693,(R (R Z2537 u114 114) u115 115)⟩,⟨⟨Z428,Z3692,Z428,Z428⟩,(R u70 Z1097 70),Z1905,Z2810⟩,⟨⟨Z583,Z3841,Z583,Z583⟩,(R (R Z1291 u28 28) u58 58),(R u121 Z2100 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z3962,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R (R Z2299 u46 46) u61 61),Z3327⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3568,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z994,Z4158,Z994,Z994⟩,(R u100 Z1773 100),(R u100 Z2692 100)⟩,⟨⟨Z463,Z3724,Z463,Z463⟩,(R u7 Z1130 7),(R u70 Z1950 70),Z2836⟩,⟨⟨Z619,Z3884,Z619,Z619⟩,(R Z1320 u122 122),Z2150,(R Z3100 u122 122)⟩,⟨⟨(R u1 Z798 1),Z3988,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1537 32),(R Z2328 u125 125),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z852 50),Z4023,(R u50 Z852 50),(R u50 Z852 50)⟩,(R (R Z1585 u91 91) u96 96),Z2394⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3615,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1034,(R u100 Z1845 100),Z2742⟩,⟨⟨Z513,Z3783,Z513,Z513⟩,Z1193,(R u71 Z2002 71),Z2889⟩,⟨⟨(R u70 Z670 70),Z3920,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1434,Z2202,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3483,Z88,Z88⟩,⟨(R u27 Z900 27),Z4053,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1655 1),(R Z2431 u112 112)⟩,⟨⟨(R u65 Z402 65),Z3649,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u6 Z1069 6),Z1880,(R u126 Z2781 126)⟩,⟨⟨Z567,Z3823,Z567,Z567⟩,(R u57 Z1235 57),(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z704 7),Z3944,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,Z2259,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3524,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z957,Z4119,Z957,Z957⟩,(R u50 Z1710 50),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩,⟨⟨Z437,Z3706,Z437,Z437⟩,(R u70 Z1103 70),(R u6 Z1918 6),Z2814⟩,⟨⟨Z593,Z3860,Z593,Z593⟩,(R (R Z1295 u28 28) u58 58),(R u121 Z2107 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u32 Z745 32),Z3972,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1506 u62 62),Z2303,Z3335⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3574,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z4164,Z999,Z999⟩,(R Z1798 u115 115),Z2703⟩,⟨⟨Z472,Z3739,Z472,Z472⟩,(R u71 Z1146 71),(R u7 Z1962 7),Z2847⟩,⟨⟨(R Z628 u69 69),Z3897,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1339 27),Z2161,(R Z3104 u122 122)⟩,⟨⟨(R u1 Z809 1),Z3996,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 (R u27 Z1541 27) 32),(R u126 Z2363 126),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z860 50),Z4031,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u32 Z1601 32),Z2399⟩,⟨⟨(R u1 Z370 1),Z3619,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1041,(R u100 Z1849 100),(R Z2750 u125 125)⟩,⟨⟨(R Z526 u91 91),Z3789,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1213 u96 96),Z2011,Z2901⟩,⟨⟨(R u70 Z677 70),Z3930,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1450 u61 61),Z2214,Z3244⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3491,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4060,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u65 Z1675 65),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z409 65),Z3665,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u6 Z1076 6),Z1886,(R u126 Z2788 126)⟩,⟨⟨Z574,Z3828,Z574,Z574⟩,(R u121 Z1260 121),(R u57 Z2078 57),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z717 71),Z3948,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),(R u100 Z2269 100),Z3317⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3545,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z4127,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1724,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z446,Z3712,Z446,Z446⟩,(R u7 Z1116 7),(R u70 Z1935 70),(R u51 Z2819 51)⟩,⟨⟨(R Z602 u5 5),Z3864,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1301,Z2126,Z3086⟩,⟨⟨(R u48 Z752 48),Z3978,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u126 Z1516 126),Z2309,Z3351⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3579,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1003,(R u100 Z1833 100),(R Z2723 u49 49)⟩,⟨⟨Z478,Z3758,Z478,Z478⟩,(R u71 Z1155 71),(R u7 Z1971 7),(R Z2857 u115 115)⟩,⟨⟨Z633,Z3902,Z633,Z633⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2168 u122 122),(R u126 Z3204 126)⟩,⟨⟨(R u65 Z826 65),Z4006,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1546 27),(R Z2377 u112 112),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z4013,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1553 27),(R u48 Z2386 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3596,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1019,(R u100 Z1838 100),Z2729⟩,⟨⟨Z487,Z3763,Z487,Z487⟩,(R u32 Z1172 32),(R u71 Z1988 71),Z2869⟩,⟨⟨(R u6 Z647 6),Z3907,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,Z2188,(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3446,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z4039,Z876,Z876⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2421⟩,⟨⟨(R u1 Z382 1),Z3632,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1053 u69 69),Z1860,Z2756⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3805,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 Z1223 57),(R Z2034 u36 36),Z2907⟩,⟨⟨(R u7 Z691 7),Z3937,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1455,Z2221,Z3256⟩⟩,⟨⟨⟨Z141,Z3510,Z141,Z141⟩,⟨Z925,Z4085,Z925,Z925⟩,(R u65 Z1684 65),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z424,Z3689,Z424,Z424⟩,(R u70 Z1091 70),(R Z1900 u69 69),(R u51 Z2807 51)⟩,⟨⟨Z579,Z3837,Z579,Z579⟩,Z1275,(R u121 Z2093 121),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z727 71),Z3959,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1482 32),Z2294,Z3323⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3563,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,Z4136,Z989,Z989⟩,(R u51 Z1760 51),(R (R u51 (R Z2620 u49 49) 51) u59 59)⟩,⟨⟨Z457,Z3719,Z457,Z457⟩,(R u7 Z1126 7),(R u70 Z1946 70),Z2830⟩,⟨⟨Z613,Z3881,Z613,Z613⟩,(R Z1317 u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3097⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3983,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1534,(R Z2325 u125 125),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z4018,Z847,Z847⟩,(R (R Z1582 u91 91) u96 96),(R u48 Z2390 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3603,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1028 u5 5),(R u100 Z1842 100),Z2736⟩,⟨⟨Z501,Z3778,Z501,Z501⟩,(R u32 Z1181 32),(R u71 Z1997 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3917,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2195 u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3465,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z896 u114 114),Z4047,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u1 Z1647 1),Z2427⟩,⟨⟨Z391,Z3642,Z391,Z391⟩,Z1057,(R Z1874 u5 5),(R u50 Z2765 50)⟩,⟨⟨Z556,Z3811,Z556,Z556⟩,(R u57 (R u27 Z1231 27) 57),(R Z2061 u112 112),Z2911⟩,⟨⟨(R u7 Z700 7),Z3941,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1460,Z2253,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z188,Z3519,Z188,Z188⟩,⟨Z951,Z4113,Z951,Z951⟩,Z1698,(R u50 Z2560 50)⟩,⟨⟨Z431,Z3696,Z431,Z431⟩,(R u70 Z1099 70),(R u6 Z1909 6),(R u51 Z2811 51)⟩,⟨⟨Z586,Z3854,Z586,Z586⟩,(R (R Z1292 u28 28) u58 58),(R u121 Z2102 121),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z735,Z3969,Z735,Z735⟩,Z1487,(R (R Z2300 u46 46) u61 61),Z3328⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3569,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z4159,Z995,Z995⟩,(R u100 Z1774 100),(R u100 Z2693 100)⟩,⟨⟨Z466,Z3733,Z466,Z466⟩,(R u71 Z1139 71),(R u70 Z1951 70),Z2840⟩,⟨⟨Z622,Z3885,Z622,Z622⟩,(R Z1321 u122 122),Z2152,(R Z3101 u122 122)⟩,⟨⟨(R u1 Z800 1),Z3993,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1538 32),Z2360,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u50 Z854 50),Z4027,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u32 Z1589 32),Z2395⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3616,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1035,(R u100 Z1846 100),Z2745⟩,⟨⟨(R Z521 u91 91),Z3784,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1196,(R u71 Z2003 71),Z2890⟩,⟨⟨(R u70 Z673 70),Z3921,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1442,Z2203,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3486,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 Z902 51),Z4054,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1661 u49 49),(R Z2432 u112 112)⟩,⟨⟨(R u65 Z403 65),Z3651,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u6 Z1071 6),Z1881,Z2782⟩,⟨⟨Z568,Z3825,Z568,Z568⟩,(R u121 Z1249 121),(R u57 Z2072 57),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z706 7),Z3945,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R u100 Z2263 100),Z3295⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3525,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z963,Z4120,Z963,Z963⟩,(R Z1715 u36 36),(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨Z440,Z3707,Z440,Z440⟩,Z1105,(R u6 Z1921 6),Z2815⟩,⟨⟨Z596,Z3861,Z596,Z596⟩,Z1296,(R u121 Z2109 121),Z3083⟩,⟨⟨(R u48 Z746 48),Z3973,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1512,Z2304,Z3337⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3575,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z4166,Z1000,Z1000⟩,(R u100 Z1828 100),Z2710⟩,⟨⟨Z473,Z3754,Z473,Z473⟩,(R u71 Z1150 71),(R u7 Z1965 7),(R Z2853 u115 115)⟩,⟨⟨(R Z630 u69 69),Z3898,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2164 u122 122),(R u126 Z3198 126)⟩,⟨⟨(R Z814 u49 49),Z3997,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u32 Z1543 32),(R u126 Z2365 126),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3439,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 Z863 50),Z4032,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u32 (R Z1608 u28 28) 32),Z2401⟩,⟨⟨(R u1 Z373 1),Z3620,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1043,(R u100 Z1850 100),(R Z2751 u125 125)⟩,⟨⟨Z527,Z3791,Z527,Z527⟩,(R Z1214 u96 96),(R u48 Z2013 48),Z2902⟩,⟨⟨(R u70 Z679 70),Z3931,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1451 u61 61),Z2217,Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3495,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z909 27),Z4062,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u65 Z1676 65),(R u48 (R (R Z2457 u44 44) u46 46) 48)⟩,⟨⟨(R u65 Z411 65),Z3666,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u6 Z1077 6),Z1889,(R u126 Z2793 126)⟩,⟨⟨Z575,Z3829,Z575,Z575⟩,(R u121 Z1261 121),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z720 71),Z3951,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),(R Z2272 u112 112),Z3318⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3546,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z4128,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u100 Z1730 100),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z450,Z3713,Z450,Z450⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z2820⟩,⟨⟨(R Z604 u5 5),Z3866,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1303,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3087⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3979,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u126 Z1517 126),Z2311,Z3352⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3589,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1004,(R u100 Z1834 100),(R Z2724 u61 61)⟩,⟨⟨(R u27 Z480 27),Z3759,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1156 71),(R u7 Z1973 7),(R Z2858 u115 115)⟩,⟨⟨(R u6 Z635 6),Z3903,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1348 27) u59 59),(R Z2169 u122 122),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z828 65),Z4007,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1547 27),Z2382,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z4014,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1575,(R u48 Z2387 48)⟩,⟨⟨Z315,Z3598,Z315,Z315⟩,Z1022,(R u100 Z1839 100),Z2730⟩,⟨⟨(R u27 Z490 27),Z3764,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u32 Z1174 32),(R u71 Z1991 71),Z2875⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2191 u44 44) u59 59),Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3454,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z4043,Z882,Z882⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2422⟩,⟨⟨(R u1 Z383 1),Z3633,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1054 u69 69),Z1864,Z2757⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3806,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 Z1225 57),(R u100 Z2038 100),Z2908⟩,⟨⟨(R u7 Z694 7),Z3938,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,Z2222,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3512,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z948 u91 91) u115 115),Z4086,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u65 Z1685 65),(R u121 Z2531 121)⟩,⟨⟨Z425,Z3690,Z425,Z425⟩,(R u70 Z1093 70),(R Z1901 u69 69),Z2808⟩,⟨⟨Z580,Z3839,Z580,Z580⟩,Z1277,(R u121 Z2096 121),(R (R Z3050 u91 91) u115 115)⟩,⟨⟨(R u71 Z729 71),Z3960,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1483 32),(R (R Z2297 u46 46) u61 61),Z3325⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3564,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z991,Z4137,Z991,Z991⟩,(R u51 Z1763 51),(R u100 Z2690 100)⟩,⟨⟨Z459,Z3721,Z459,Z459⟩,(R u7 Z1127 7),(R u70 Z1947 70),Z2834⟩,⟨⟨Z616,Z3882,Z616,Z616⟩,(R Z1318 u122 122),Z2147,Z3098⟩,⟨⟨Z792,Z3984,Z792,Z792⟩,(R u32 (R u27 Z1535 27) 32),(R Z2326 u125 125),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 Z849 50),Z4021,(R u50 Z849 50),(R u50 Z849 50)⟩,(R (R Z1583 u91 91) u96 96),(R u48 Z2392 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1031,(R u100 Z1843 100),Z2738⟩,⟨⟨Z504,Z3780,Z504,Z504⟩,Z1186,(R u71 Z1999 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z667 70),Z3918,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,(R Z2196 u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3467,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z897 u114 114),Z4049,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1649 1),(R Z2429 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3644,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1060 6),(R Z1875 u5 5),(R u50 Z2766 50)⟩,⟨⟨Z561,Z3816,Z561,Z561⟩,(R u57 (R u27 Z1232 27) 57),Z2064,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z701 7),Z3942,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R u100 Z2257 100),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3521,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z4114,Z952,Z952⟩,(R u50 Z1699 50),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58)⟩,⟨⟨Z433,Z3697,Z433,Z433⟩,(R u70 Z1100 70),(R u6 Z1912 6),(R u51 Z2812 51)⟩,⟨⟨Z587,Z3858,Z587,Z587⟩,(R (R Z1293 u28 28) u58 58),(R u121 Z2104 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z739,Z3970,Z739,Z739⟩,(R u32 Z1492 32),(R (R Z2301 u46 46) u61 61),Z3331⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3570,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z997,Z4161,Z997,Z997⟩,(R u100 Z1777 100),(R (R Z2695 u114 114) u115 115)⟩,⟨⟨Z468,Z3735,Z468,Z468⟩,(R u71 Z1142 71),Z1952,Z2841⟩,⟨⟨Z625,Z3886,Z625,Z625⟩,(R u27 Z1334 27),Z2154,(R Z3102 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3994,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 (R u27 Z1539 27) 32),(R u126 Z2361 126),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z4028,Z856,Z856⟩,(R u32 Z1590 32),Z2396⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3617,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1037,(R u100 Z1847 100),(R Z2747 u125 125)⟩,⟨⟨(R Z524 u91 91),Z3786,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1202,(R u71 Z2004 71),Z2896⟩,⟨⟨(R u70 Z674 70),Z3922,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1445,Z2207,Z3242⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3488,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z903 27),Z4058,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1670 65),(R Z2433 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3661,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1073 6),Z1883,Z2783⟩,⟨⟨Z569,Z3826,Z569,Z569⟩,(R u121 Z1251 121),(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨⟨Z709,Z3946,Z709,Z709⟩,Z1471,(R u100 Z2264 100),(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3528,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z4122,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u100 Z1720 100),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z442,Z3708,Z442,Z442⟩,Z1110,(R u6 Z1924 6),(R u51 Z2817 51)⟩,⟨⟨Z599,Z3862,Z599,Z599⟩,Z1297,Z2112,Z3084⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3974,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1513,Z2306,Z3339⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3577,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1001,(R u100 Z1829 100),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z474,Z3756,Z474,Z474⟩,(R u71 Z1152 71),(R u7 Z1967 7),(R Z2854 u115 115)⟩,⟨⟨(R Z631 u69 69),Z3900,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z2166 u122 122),(R u126 Z3199 126)⟩,⟨⟨(R u65 Z821 65),Z3998,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1544 32),(R u126 Z2372 126),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3441,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z4034,Z866,Z866⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2408⟩,⟨⟨(R u1 Z376 1),Z3625,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1045,(R u100 Z1851 100),(R Z2752 u125 125)⟩,⟨⟨Z528,Z3792,Z528,Z528⟩,(R Z1215 u96 96),Z2014,Z2903⟩,⟨⟨Z682,Z3932,Z682,Z682⟩,(R Z1452 u61 61),Z2218,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3496,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z911 51),Z4079,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u65 Z1679 65),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u65 Z412 65),Z3668,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1079,Z1890,(R u126 Z2794 126)⟩,⟨⟨Z576,Z3830,Z576,Z576⟩,(R Z1263 u91 91),(R u57 Z2081 57),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3952,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2276,Z3319⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3547,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z4129,Z981,Z981⟩,(R Z1744 u114 114),(R (R u51 (R Z2617 u49 49) 51) u52 52)⟩,⟨⟨Z451,Z3715,Z451,Z451⟩,(R u7 Z1120 7),(R u70 Z1940 70),Z2821⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,Z1307,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3088⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3980,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u126 Z1525 126),Z2315,Z3353⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3591,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1005,(R u100 Z1835 100),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z481,Z3760,Z481,Z481⟩,Z1158,(R u7 Z1976 7),Z2859⟩,⟨⟨(R u6 Z638 6),Z3904,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,Z2170,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z830 65),Z4008,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,(R u48 Z2383 48),Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3420,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z4015,Z840,Z840⟩,Z1576,(R u48 Z2388 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3601,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1025 u5 5),(R u100 Z1840 100),Z2732⟩,⟨⟨(R u27 Z493 27),Z3775,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1176,(R u71 Z1993 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z656 u46 46),Z3911,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2193 u44 44) u59 59),Z3231⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3456,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z894 u114 114),Z4044,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1640,Z2424⟩,⟨⟨(R u1 Z385 1),Z3639,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1055 u69 69),Z1866,(R u50 Z2759 50)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3808,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 Z1226 57),(R u100 Z2043 100),Z2909⟩,⟨⟨(R u7 Z695 7),Z3939,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,(R u100 Z2251 100),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3515,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z949 u91 91) u115 115),Z4087,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1687,(R u121 Z2532 121)⟩,⟨⟨Z427,Z3691,Z427,Z427⟩,(R u70 Z1095 70),(R Z1902 u69 69),Z2809⟩,⟨⟨Z581,Z3840,Z581,Z581⟩,Z1286,(R u121 Z2098 121),Z3052⟩,⟨⟨(R u71 Z730 71),Z3961,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1484 32),(R Z2298 u46 46),Z3326⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3566,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z4139,Z992,Z992⟩,(R Z1768 u36 36),Z2691⟩,⟨⟨Z460,Z3722,Z460,Z460⟩,(R u7 Z1129 7),(R u70 Z1949 70),Z2835⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,(R Z1319 u122 122),Z2148,(R Z3099 u122 122)⟩,⟨⟨(R u1 Z795 1),Z3987,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1536 32),(R Z2327 u125 125),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z4022,Z850,Z850⟩,(R Z1584 u96 96),Z2393⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3614,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1032,(R u100 Z1844 100),Z2739⟩,⟨⟨Z507,Z3782,Z507,Z507⟩,Z1190,(R u71 Z2000 71),Z2886⟩,⟨⟨(R u70 Z668 70),Z3919,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1429,Z2197,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3479,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z4052,Z898,Z898⟩,(R u1 Z1653 1),(R Z2430 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3645,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1063 6),(R Z1876 u5 5),(R Z2777 u62 62)⟩,⟨⟨Z566,Z3817,Z566,Z566⟩,(R u57 Z1234 57),(R u57 Z2067 57),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z703 7),Z3943,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1465,(R u100 Z2258 100),(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3522,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z4118,Z954,Z954⟩,(R u50 Z1701 50),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58)⟩,⟨⟨Z434,Z3699,Z434,Z434⟩,(R u70 Z1102 70),(R u6 Z1915 6),(R u51 Z2813 51)⟩,⟨⟨Z590,Z3859,Z590,Z590⟩,(R Z1294 u58 58),(R u121 Z2106 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u48 Z743 48),Z3971,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u32 Z1493 32),(R Z2302 u61 61),Z3333⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3572,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z4162,Z998,Z998⟩,Z1783,Z2700⟩,⟨⟨Z469,Z3737,Z469,Z469⟩,(R u71 Z1144 71),Z1958,Z2846⟩,⟨⟨(R Z627 u69 69),Z3896,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1336 27),Z2156,Z3103⟩,⟨⟨(R u1 Z806 1),Z3995,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R u27 Z1540 27) 32),Z2362,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z858 50),Z4029,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u32 Z1595 32),Z2398⟩,⟨⟨Z368,Z3618,Z368,Z368⟩,Z1039,(R u100 Z1848 100),(R Z2748 u125 125)⟩,⟨⟨(R Z525 u91 91),Z3787,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1210 u96 96),Z2005,Z2899⟩,⟨⟨(R u70 Z676 70),Z3929,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1449,Z2209,Z3243⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3489,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z905 51),Z4059,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u65 Z1673 65),(R u48 Z2444 48)⟩,⟨⟨(R u65 Z408 65),Z3663,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u6 Z1074 6),Z1884,(R u126 Z2787 126)⟩,⟨⟨Z573,Z3827,Z573,Z573⟩,(R u121 Z1252 121),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z714 71),Z3947,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),Z2265,(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3531,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z4123,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u100 Z1721 100),(R u51 Z2613 51)⟩,⟨⟨Z443,Z3710,Z443,Z443⟩,(R u7 Z1113 7),(R Z1926 u46 46),(R u51 Z2818 51)⟩,⟨⟨(R Z601 u5 5),Z3863,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1298,Z2117,Z3085⟩,⟨⟨(R u32 Z751 32),Z3977,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u126 Z1514 126),Z2307,Z3341⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3578,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1002,(R u100 Z1830 100),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u27 Z477 27),Z3757,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1153 71),(R u7 Z1968 7),(R Z2855 u115 115)⟩,⟨⟨(R Z632 u69 69),Z3901,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2167 u122 122),(R u126 Z3200 126)⟩,⟨⟨(R u65 Z824 65),Z4005,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1545 27),(R u126 Z2374 126),Z3388⟩⟩⟩,⟨⟨⟨⟨Z35,Z3443,Z35,Z35⟩,⟨Z872,Z4037,Z872,Z872⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2419⟩,⟨⟨(R u1 Z377 1),Z3627,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1048,Z1852,Z2753⟩,⟨⟨Z529,Z3801,Z529,Z529⟩,Z1216,(R u48 Z2019 48),Z2905⟩,⟨⟨Z686,Z3933,Z686,Z686⟩,(R Z1453 u61 61),Z2219,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3508,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4080,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u65 Z1681 65),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨Z417,Z3670,Z417,Z417⟩,(R u70 Z1086 70),Z1892,(R Z2802 u114 114)⟩,⟨⟨Z577,Z3833,Z577,Z577⟩,Z1269,(R u57 Z2083 57),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z723 71),Z3957,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2289,Z3320⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3548,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z985,Z4131,Z985,Z985⟩,Z1746,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z453,Z3716,Z453,Z453⟩,(R u7 Z1122 7),(R u70 Z1941 70),(R u51 Z2823 51)⟩,⟨⟨Z610,Z3875,Z610,Z610⟩,Z1309,(R (R Z2141 u44 44) u58 58),Z3095⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3981,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u126 Z1526 126),Z2317,Z3357⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3593,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1008,(R u100 Z1836 100),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u27 Z484 27),Z3761,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1163,(R u7 Z1977 7),Z2862⟩,⟨⟨(R u6 Z641 6),Z3905,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1416,Z2181,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z832 65),Z4009,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1550,(R u48 Z2384 48),Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2108816 ok2108816)
