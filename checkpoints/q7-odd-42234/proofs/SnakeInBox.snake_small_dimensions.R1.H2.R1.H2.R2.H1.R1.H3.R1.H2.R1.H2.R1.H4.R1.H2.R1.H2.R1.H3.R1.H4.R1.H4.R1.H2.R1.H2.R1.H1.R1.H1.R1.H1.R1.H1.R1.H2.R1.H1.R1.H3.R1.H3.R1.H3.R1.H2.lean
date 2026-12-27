import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2430839 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141303419347153) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 102264782405656) (lf 6644080675) (lf 6644080675)) (lf 35738221977629) (lf 14698569875)) (node (node (lf 647185) (lf 3162371) (lf 647185) (lf 647185)) (node (lf 101716168335497) (lf 131955757547606) (lf 101716168335497) (lf 101716168335497)) (lf 106115691389089) (lf 1810525)) (node (node (lf 117108525703317) (lf 3162439) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 8412670172896167501956) (lf 1876069)) (node (node (lf 1286173) (lf 16107044869) (lf 1286173) (lf 1286173)) (lf 103915996995733) (lf 14027432139) (lf 130857655943338))) (node (node (node (lf 1089541) (lf 2023635) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 119858042454056) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 120960574963908)) (node (node (lf 1695919) (lf 3326221) (lf 1695919) (lf 1695919)) (lf 96218878664867) (lf 9445602264933595545760) (lf 121510733455565)) (node (node (lf 118207768879251) (lf 3244383) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446953) (lf 1646665) (lf 127558718357668)) (node (node (lf 12684894365) (lf 12885426183) (lf 12684894365) (lf 12684894365)) (lf 34088216215574) (lf 7449731147) (lf 130307900350669))) (node (node (node (lf 1368199) (lf 68726792364093) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 109963645616186) (lf 125906229502117) (lf 125906229502117)) (lf 4362592315) (lf 122609976533143)) (node (node (lf 1812127763) (lf 3244315) (lf 1812127763) (lf 1812127763)) (lf 4094009387) (lf 14161584323) (lf 6376087631)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (lf 8855301943827497320592) (lf 8560226109437932765320) (lf 135255501095078)) (node (node (lf 6375858207) (lf 16644104312) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 62127843434569) (lf 9298240007367613317292))) (node (node (node (lf 368669) (lf 901214) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (lf 105565935485086) (lf 423388398255423514)) (node (node (lf 46732801122323) (lf 3244331) (lf 46732801122323) (lf 46732801122323)) (lf 15906218149) (lf 97926681079912863791333380) (lf 17248805073)) (node (node (lf 10404224882845128286226) (lf 12482723845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824083) (lf 129207314768067) (lf 136904835899593)) (node (node (lf 10625612834976808796176) (lf 14228267092) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 855787295844221098) (lf 6107603027) (lf 62129856716849)))) (node (node (node (node (lf 548883) (lf 141303419314353) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 117657945423896) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 51132995624981)) (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 131956025983066) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744801) (lf 68725718605901)) (node (node (lf 7822122132367603810436) (lf 3162443) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 12027628456416746422278) (lf 59930162274341)) (node (node (lf 6241361947) (lf 16912523388) (lf 6241361947) (lf 6241361947)) (lf 103915996881045) (lf 14027432133) (lf 62129722662957))) (node (node (node (lf 565253) (lf 2040055) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 138549740404776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472885) (lf 990909030104334484)) (node (node (lf 270353) (lf 3260687) (lf 270353) (lf 270353)) (lf 129204227498147) (lf 1597507) (lf 139103053766813)) (node (node (lf 963853893275631750) (lf 3195235) (lf 963853893275631750) (lf 963853893275631750)) (lf 91882494649641645356941328) (lf 43985364631620) (lf 16040927431)) (node (node (lf 14832607389) (lf 14227767303) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 14027448523) (lf 139104396091621))) (node (node (node (lf 79790579942186610048679940) (lf 68726725247036) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 125356808634426) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 532543) (lf 1108007568553853078)) (node (node (lf 10403094675) (lf 3277089) (lf 10403094675) (lf 10403094675)) (lf 7315267629) (lf 945866985711370435) (lf 12913148743045081579550)) (node (node (lf 88520954912905) (lf 1089543) (lf 88520954912905) (lf 88520954912905)) (lf 3959857203) (lf 1663051) (lf 16712016101)) (node (node (lf 14966595743) (lf 10201735192) (lf 14966595743) (lf 14966595743)) (lf 270248416591036442) (lf 114912858317001) (lf 1648379043718479918))) (node (node (node (lf 1286289) (lf 7382745150) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 15705112648) (lf 26940786647049) (lf 26940786647049)) (lf 35738356260897) (lf 121510733439179)) (node (node (lf 46732801187861) (lf 3211569) (lf 46732801187861) (lf 46732801187861)) (lf 3288719403) (lf 125907571876035) (lf 14832771233)) (node (node (lf 102815008792731) (lf 13422362629) (lf 102815008792731) (lf 102815008792731)) (lf 33538661834773) (lf 1053962173263995074) (lf 136905372803241)) (node (node (lf 106113677910169) (lf 14630920282) (lf 106113677910169) (lf 106113677910169)) (lf 855786745484361882) (lf 5839151171) (lf 62129789599792)))) (node (node (node (node (lf 1597573) (lf 8892402629997261095088) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (lf 95509714816837451367415836) (lf 50583239802900)) (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 138553766936676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557105825) (lf 12839352759550854397980)) (node (node (lf 1677910035) (lf 3211601) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 13490512067) (lf 486444291670442020)) (node (node (lf 4093878293) (lf 10200743943) (lf 4093878293) (lf 4093878293)) (lf 846776247694688404) (lf 15906480325) (lf 68726792429613))) (node (node (node (lf 1613957) (lf 141303956300009) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 116560312827956) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 47834326425623)) (node (node (lf 1319057) (lf 3195157) (lf 1319057) (lf 1319057)) (lf 129205167055019) (lf 6644342851) (lf 16980353229)) (node (node (lf 18143619768341) (lf 3309933) (lf 18143619768341) (lf 18143619768341)) (lf 132503030849705) (lf 43985364615176) (lf 15637995687)) (node (node (lf 2214846487) (lf 14630469639) (lf 2214846487) (lf 2214846487)) (lf 136902151184553) (lf 13893198023) (lf 139104396091565))) (node (node (node (lf 6198790635083801870468) (lf 139104127525053) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154452519) (lf 109964048269376) (lf 3154452519) (lf 3154452519)) (lf 4228341807) (lf 52233044189259)) (node (node (lf 12013723795) (lf 3227941) (lf 12013723795) (lf 12013723795)) (lf 11879686315) (lf 46734412128323) (lf 14967038159)) (node (node (lf 6789122479188201341064) (lf 1089553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 417827) (lf 120410416455883) (lf 16175145161)) (node (node (lf 12819095703) (lf 12080783412) (lf 12819095703) (lf 12819095703)) (lf 103916399648939) (lf 16174948559) (lf 16175194319))) (node (node (node (lf 1417349) (lf 17249050865) (lf 1417349) (lf 1417349)) (node (lf 26391030841352) (lf 119860995244116) (lf 26391030841352) (lf 26391030841352)) (lf 35738289143840) (lf 122610245066907)) (node (node (lf 83418980840616371656237060) (lf 3195197) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 4228243499) (lf 117111747322053) (lf 122060556337312)) (node (node (lf 120409073885339) (lf 14362001413) (lf 120409073885339) (lf 120409073885339)) (lf 32988906012692) (lf 6241755211) (lf 131407546245323)) (node (node (lf 10805813401) (lf 1917073) (lf 10805813401) (lf 10805813401)) (lf 35738222026781) (lf 14430150867) (lf 132507192107185)))) (node (node (node (node (lf 1335443) (lf 811091) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 105564391079976) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 121510330785989)) (node (node (lf 1433735) (lf 3195149) (lf 1433735) (lf 1433735)) (lf 8560118009301034123400) (lf 141300197695649) (lf 14832853205)) (node (node (lf 5838659603) (lf 3277149) (lf 5838659603) (lf 5838659603)) (lf 62126769446959) (lf 13893165251) (lf 128108474179749)) (node (node (lf 10537361557) (lf 12080021511) (lf 10537361557) (lf 10537361557)) (lf 4161159206) (lf 5436465223) (lf 139104396091627))) (node (node (node (lf 319495) (lf 140754200477880) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 15704948788) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401632412) (lf 47834259308566)) (node (node (lf 1543675923) (lf 3227927) (lf 1543675923) (lf 1543675923)) (lf 1053944579064430763) (lf 6644392003) (lf 9298154428528259072156)) (node (node (lf 17593863946260) (lf 3285391) (lf 17593863946260) (lf 17593863946260)) (lf 132504104607917) (lf 114912455614601) (lf 16577519783)) (node (node (lf 4228112411) (lf 1916935) (lf 4228112411) (lf 4228112411)) (lf 1116998273120764072) (lf 16040714439) (lf 9298240007368016167084))) (node (node (node (lf 368657) (lf 1153060608667254972) (lf 368657) (lf 368657)) (node (lf 11342766243) (lf 125357211287616) (lf 11342766243) (lf 11342766243)) (lf 106115691405487) (lf 423388948615282762)) (node (node (lf 7748434236364146507923) (lf 3227943) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686309) (lf 55530505183301) (lf 1004422578034032798)) (node (node (lf 828750302635278472) (lf 11274616837) (lf 828750302635278472) (lf 828750302635278472)) (lf 12550840499) (lf 129207314784459) (lf 15638012073)) (node (node (lf 1318945) (lf 12886089792) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 16174948553) (lf 1080995317913600174))) (node (node (node (lf 1679533) (lf 141303956250817) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 138552693194836) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421873) (lf 999920078253867162)) (node (node (lf 99516339626131) (lf 3195205) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 7822338331541218279556) (lf 140752254009504)) (node (node (lf 120409073868947) (lf 15301640197) (lf 120409073868947) (lf 120409073868947)) (lf 103916265447603) (lf 7315529805) (lf 130857723322570)) (node (node (lf 1335331) (lf 16912449553) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 14698602707) (lf 132507191877809))))) (node (node (node (node (node (lf 548869) (lf 141303419347121) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 105563317338136) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 8043744303020015894674)) (node (node (lf 253959) (lf 3187075) (lf 253959) (lf 253959)) (node (lf 128105521160359) (lf 138552827412566) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744825) (lf 51133398294605)) (node (node (lf 117110136316053) (lf 3211591) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 1630279) (lf 59930162520133)) (node (node (lf 2214830107) (lf 16107217008) (lf 2214830107) (lf 2214830107)) (lf 99517816152213) (lf 13758980293) (lf 1941613))) (node (node (node (lf 73733) (lf 2023603) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 125355600674856) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 990909030104334484)) (node (node (lf 927837191354318982) (lf 3162383) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 9445602264933595480224) (lf 139103053766869)) (node (node (lf 118208171548823) (lf 3277151) (lf 118208171548823) (lf 118208171548823)) (lf 91880723694654925561987088) (lf 44535120453701) (lf 129757741613220)) (node (node (lf 14832378013) (lf 12886007872) (lf 14832378013) (lf 14832378013)) (lf 106115288703145) (lf 6375989319) (lf 130307900350637))) (node (node (node (lf 1630343) (lf 8389492828) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 116560715481146) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592315) (lf 1108007568553951430)) (node (node (lf 5570256915) (lf 3277083) (lf 5570256915) (lf 5570256915)) (lf 7315234859) (lf 13624729795) (lf 6376087583)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (lf 8855301943827363070096) (lf 1044945627757707400) (lf 1108016365787725990)) (node (node (lf 10805829787) (lf 16912449543) (lf 10805829787) (lf 10805829787)) (lf 279256166205636650) (lf 62127843418185) (lf 1957999))) (node (node (node (lf 630813) (lf 901182) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 117661166649416) (lf 26940786663461) (lf 26940786663461)) (lf 105015844126878) (lf 122610379350227)) (node (node (lf 29139004497941) (lf 3260715) (lf 29139004497941) (lf 29139004497941)) (lf 15906349229) (lf 97926681115943859833552900) (lf 14966988961)) (node (node (lf 10404368998033204142098) (lf 12483338298) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 837768498751226002) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 88521357631641) (lf 14362001425) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844221082) (lf 5704933443) (lf 62129789829200)))) (node (node (node (node (lf 9518817198302440767492) (lf 132506789224625) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 119856968712216) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 46734814781461)) (node (node (lf 647199) (lf 3260675) (lf 647199) (lf 647199)) (node (lf 101716168319113) (lf 138553095848026) (lf 101716168319113) (lf 101716168319113)) (lf 106115557171377) (lf 68725718605853)) (node (node (lf 7822230220957683957892) (lf 3195211) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 12027664488512367419398) (lf 59380406698052)) (node (node (lf 2214830101) (lf 1187847) (lf 2214830101) (lf 2214830101)) (lf 846777897163571364) (lf 14832771277) (lf 68727060930637))) (node (node (node (lf 1122437) (lf 16712130775) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 102266661453876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472877) (lf 120960574849172)) (node (node (lf 401425) (lf 3293455) (lf 401425) (lf 401425)) (lf 129205167038635) (lf 4765294659) (lf 14832804045)) (node (node (lf 963857191877664902) (lf 3228003) (lf 963857191877664902) (lf 963857191877664902)) (lf 106114751783085) (lf 360328107062231048) (lf 16040927399)) (node (node (lf 8117414157133615939732) (lf 14228185172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280873) (lf 14027448519) (lf 132507057823949))) (node (node (node (lf 79791760533807327459983364) (lf 68726725247036) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113757855876) (lf 15704997946) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4362592303) (lf 9076798001593970114710)) (node (node (lf 12013707411) (lf 3326241) (lf 12013707411) (lf 12013707411)) (lf 4094009381) (lf 1613893) (lf 14967070935)) (node (node (lf 101715631349909) (lf 1106053) (lf 101715631349909) (lf 101715631349909)) (lf 3557187619) (lf 50032947060803) (lf 15638241481)) (node (node (lf 10671579287) (lf 11274616849) (lf 10671579287) (lf 10671579287)) (lf 279255615845777434) (lf 14027448525) (lf 16175194347))) (node (node (node (lf 1417361) (lf 141304224751857) (lf 1417361) (lf 1417361)) (node (lf 216195324652584968) (lf 131954818023496) (lf 216195324652584968) (lf 216195324652584968)) (lf 35738356162593) (lf 121510733439131)) (node (node (lf 83417800140907063963435012) (lf 3244337) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719399) (lf 117111747289283) (lf 17248788641)) (node (node (lf 120407194837147) (lf 13422862408) (lf 120407194837147) (lf 120407194837147)) (lf 29140480991253) (lf 1053962173398212802) (lf 132506789159081)) (node (node (lf 10805829785) (lf 15301640209) (lf 10805829785) (lf 10805829785)) (lf 1548349) (lf 5839151123) (lf 62129655382064)))) (node (node (node (node (lf 1204359) (lf 9445818464107209818288) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 138548666662936) (lf 12013854883) (lf 12013854883)) (lf 106115557187765) (lf 46734747664404)) (node (node (lf 1433745) (lf 3211529) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 16108044400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728433) (lf 12839492372788973043740)) (node (node (lf 47830433718291) (lf 3342673) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 118211393167559) (lf 59380406452260)) (node (node (lf 6241361941) (lf 10201653272) (lf 6241361941) (lf 6241361941)) (lf 846777897163456660) (lf 15906611405) (lf 13429734148748914294828))) (node (node (node (lf 1105927) (lf 141303956185273) (lf 1105927) (lf 1105927)) (node (lf 125905424130211) (lf 117659824472116) (lf 125905424130211) (lf 125905424130211)) (lf 7084401006900703232156) (lf 52232641372183)) (node (node (lf 1450129) (lf 3227925) (lf 1450129) (lf 1450129)) (lf 129205167022243) (lf 5033746499) (lf 16980353181)) (node (node (lf 18143619768329) (lf 3342701) (lf 18143619768329) (lf 18143619768329)) (lf 132504104607919) (lf 114912455614661) (lf 16577847495)) (node (node (lf 4228128799) (lf 14630838362) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 14966972619) (lf 139104127590605))) (node (node (node (lf 7379382255801213173892) (lf 140754468831452) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154436131) (lf 116561118134336) (lf 3154436131) (lf 3154436131)) (lf 4228341791) (lf 52233044189211)) (node (node (lf 14161207443) (lf 3309861) (lf 14161207443) (lf 14161207443)) (lf 11611234469) (lf 55530505150531) (lf 14967038111)) (node (node (lf 720660063086346376) (lf 1187973) (lf 720660063086346376) (lf 720660063086346376)) (lf 417811) (lf 129206509478091) (lf 16175145129)) (node (node (lf 14966579351) (lf 12482723857) (lf 14966579351) (lf 14966579351)) (lf 103916399648923) (lf 14027432137) (lf 16175194287))) (node (node (node (lf 1679493) (lf 141304224686273) (lf 1679493) (lf 1679493)) (node (lf 26391030824968) (lf 125358553464916) (lf 26391030824968) (lf 26391030824968)) (lf 35738289045536) (lf 122610245001371)) (node (node (lf 86321931657363) (lf 3277117) (lf 86321931657363) (lf 86321931657363)) (lf 7449468971) (lf 125907840344261) (lf 140752388325536)) (node (node (lf 102815008776339) (lf 14362386518) (lf 102815008776339) (lf 102815008776339)) (lf 29140413874196) (lf 7315497035) (lf 131407546245291)) (node (node (lf 12953329821) (lf 16107044881) (lf 12953329821) (lf 12953329821)) (lf 68723839311931) (lf 14698586323) (lf 132507192074417)))) (node (node (node (node (lf 1597587) (lf 811059) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 109962437656616) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 121510330785941)) (node (node (lf 1695879) (lf 3244301) (lf 1695879) (lf 1695879)) (lf 8560118009301034107016) (lf 141300197630113) (lf 14832853197)) (node (node (lf 5838725143) (lf 3342685) (lf 5838725143) (lf 5838725143)) (lf 35737416605737) (lf 14430036163) (lf 130307497435301)) (node (node (lf 12684861595) (lf 12080701492) (lf 12684861595) (lf 12684861595)) (lf 4161159190) (lf 6376005711) (lf 132507057873101))) (node (node (node (lf 581639) (lf 136905708339384) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 131953475846196) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 51682885550102)) (node (node (lf 1812111379) (lf 3277079) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 3615931174303144902723) (lf 1826911)) (node (node (lf 13745371906056) (lf 3309935) (lf 13745371906056) (lf 13745371906056)) (lf 132504104607913) (lf 128107132035269) (lf 135255904026822)) (node (node (lf 6375596059) (lf 1917063) (lf 6375596059) (lf 6375596059)) (lf 1116998273120764056) (lf 16040845519) (lf 8855504637150434525356))) (node (node (node (lf 630801) (lf 139104060407996) (lf 630801) (lf 630801)) (node (lf 11745435815) (lf 15705047104) (lf 11745435815) (lf 11745435815)) (lf 106115691405471) (lf 423388948615282714)) (node (node (lf 1220629) (lf 3309863) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 55531042054213) (lf 14967087313)) (node (node (lf 828750302635262088) (lf 11275378728) (lf 828750302635262088) (lf 828750302635262088)) (lf 12148170915) (lf 120410416439491) (lf 136905372803301)) (node (node (lf 35736342749209) (lf 13422362641) (lf 35736342749209) (lf 35736342749209)) (lf 105015911211163) (lf 8855378520966094717072) (lf 1974385))) (node (node (node (lf 918828892453732484) (lf 17249018049) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 119861129461846) (lf 101716705222823) (lf 101716705222823)) (lf 106115691421857) (lf 999920078253801626)) (node (node (lf 117108525670547) (lf 3227973) (lf 117108525670547) (lf 117108525670547)) (lf 4058562945784431853606) (lf 8412634141899923931268) (lf 6778806339)) (node (node (lf 837756402579759250) (lf 15301910628) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973740197) (lf 6241755205) (lf 130857723322538)) (node (node (lf 2617548835) (lf 16912621692) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 14430134467) (lf 141303419347177))))) (node (node (node (node (node (lf 286727) (lf 132507057660081) (lf 286727) (lf 286727)) (node (lf 3422871587) (lf 109961363914776) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 1744981)) (node (node (lf 385031) (lf 3195139) (lf 385031) (lf 385031)) (node (lf 128104447402121) (lf 125358956118106) (lf 128104447402121) (lf 128104447402121)) (lf 106115691323553) (lf 68725718605909)) (node (node (lf 117110136348821) (lf 3227975) (lf 117110136348821) (lf 117110136348821)) (lf 11745452199) (lf 47833655337027) (lf 59930162520101)) (node (node (lf 1946378261) (lf 16644087928) (lf 1946378261) (lf 1946378261)) (lf 103916265447589) (lf 14832738507) (lf 68727060930661))) (node (node (node (lf 172037) (lf 1728691) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 15704850472) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138605) (lf 120960574963860)) (node (node (lf 1187857) (lf 3211535) (lf 1187857) (lf 1187857)) (lf 129204361732267) (lf 9445602264933327044768) (lf 121510733455517)) (node (node (lf 118208171532435) (lf 3318163) (lf 118208171532435) (lf 118208171532435)) (lf 91882494582086001678942224) (lf 40136939708425) (lf 1062977070777794724)) (node (node (lf 12684861589) (lf 13422362631) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 7449731143) (lf 139104127639757))) (node (node (node (lf 1122313) (lf 8389492796) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 117660227125306) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362592303) (lf 1108007568553951382)) (node (node (lf 3025491222364862709779) (lf 3178785) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288703013) (lf 14161600707) (lf 6376054863)) (node (node (lf 101715631349911) (lf 57349) (lf 101715631349911) (lf 101715631349911)) (lf 1466419) (lf 1044949476249747592) (lf 135255903748262)) (node (node (lf 10805829783) (lf 16912539772) (lf 10805829783) (lf 10805829783)) (lf 279256166205636634) (lf 12396576851988690042896) (lf 7584211023))) (node (node (node (lf 630829) (lf 770110) (lf 630829) (lf 630829)) (node (lf 22542605918217) (lf 119860189937736) (lf 22542605918217) (lf 22542605918217)) (lf 1581121) (lf 122610379350219)) (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 112713432342723) (lf 17248805025)) (node (node (lf 10404369013426501156891) (lf 12885426181) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1482805) (lf 1053955576194228418) (lf 128108474212521)) (node (node (lf 106113677910173) (lf 14362484822) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844155546) (lf 5704933395) (lf 62129789829168)))) (node (node (node (node (lf 1204357) (lf 9445818464107210014928) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 125354526933016) (lf 11476967587) (lf 11476967587)) (lf 95507501207548606221221916) (lf 51132995510293)) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 15705342052) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171361) (lf 68725718556749)) (node (node (lf 7822230220957885309060) (lf 3342667) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040452263) (lf 12027664488512300269574) (lf 59380406698020)) (node (node (lf 4093911069) (lf 1105937) (lf 4093911069) (lf 4093911069)) (lf 846777897163571348) (lf 15906513101) (lf 68727060930605))) (node (node (node (lf 1220741) (lf 2023639) (lf 1220741) (lf 1220741)) (node (lf 88255274414894044026257412) (lf 105565196386356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472861) (lf 1761367)) (node (node (lf 663569) (lf 3326223) (lf 663569) (lf 663569)) (lf 102816082649251) (lf 5033730115) (lf 16980353237)) (node (node (lf 963857191810515078) (lf 3309923) (lf 963857191810515078) (lf 963857191810515078)) (lf 132503030849709) (lf 40136872591368) (lf 16577798343)) (node (node (lf 1302559) (lf 14362001415) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 14966989007) (lf 132507057823917))) (node (node (node (lf 79791760605864921497911300) (lf 141304224653533) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 131953878499386) (lf 1368103) (lf 1368103)) (lf 4362592287) (lf 1794139)) (node (node (lf 14161191059) (lf 3178789) (lf 14161191059) (lf 14161191059)) (lf 7315234853) (lf 46734143692867) (lf 14967070927)) (node (node (lf 101715094446217) (lf 139269) (lf 101715094446217) (lf 101715094446217)) (lf 3557187603) (lf 1486230763086635074) (lf 15638241449)) (node (node (lf 12819095707) (lf 11275477032) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 14027448521) (lf 132507192090831))) (node (node (node (lf 1679505) (lf 17249050873) (lf 1679505) (lf 1679505)) (node (lf 26391030841380) (lf 138551887888456) (lf 26391030841380) (lf 26391030841380)) (lf 35738221944865) (lf 121510733373595)) (node (node (lf 83418980732527781374738436) (lf 3309873) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228259887) (lf 125907840311491) (lf 17248690337)) (node (node (lf 102814874558611) (lf 14227767301) (lf 102814874558611) (lf 102814874558611)) (lf 33538661720085) (lf 1679437) (lf 136904835670185)) (node (node (lf 12953329823) (lf 15302008932) (lf 12953329823) (lf 12953329823)) (lf 35738222026805) (lf 6107586627) (lf 141303419363565)))) (node (node (node (node (lf 1335431) (lf 9445818464106941382832) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 98967321215016) (lf 12013887651) (lf 12013887651)) (lf 106115557187757) (lf 414377900465750036)) (node (node (lf 1695889) (lf 3227913) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 16913350780) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728417) (lf 12839492372788972978204)) (node (node (lf 2080579607) (lf 3178845) (lf 2080579607) (lf 2080579607)) (lf 35737416622121) (lf 13893181639) (lf 130307766132933)) (node (node (lf 6241624093) (lf 11274616839) (lf 6241624093) (lf 6241624093)) (lf 4228276247) (lf 8707854109071898132676) (lf 13429788193594314162220))) (node (node (node (lf 73735) (lf 140754200477928) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 119858847760436) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697964) (lf 51682885648454)) (node (node (lf 1712273) (lf 3277077) (lf 1712273) (lf 1712273)) (lf 837765199746654370) (lf 6644359235) (lf 139103053717709)) (node (node (lf 18143619751945) (lf 3162479) (lf 18143619751945) (lf 18143619751945)) (lf 106114751766697) (lf 128106595147973) (lf 16577847463)) (node (node (lf 6375612447) (lf 15301640199) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 16040714443) (lf 139104127590573))) (node (node (node (lf 7379454313395251101828) (lf 140754468831420) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10846892702916925472774) (lf 117660629778496) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 516143) (lf 51133398278171)) (node (node (lf 12013756563) (lf 3162407) (lf 12013756563) (lf 12013756563)) (lf 12684992683) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 828750302635278484) (lf 10200743941) (lf 828750302635278484) (lf 828750302635278484)) (lf 3959840803) (lf 120410282221763) (lf 16712016073)) (node (node (lf 14966841503) (lf 12483436602) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 132505178579145) (lf 16040943823))) (node (node (node (lf 1417373) (lf 17249050817) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 15705210964) (lf 97318121824421) (lf 97318121824421)) (lf 35738154827808) (lf 120410684874907)) (node (node (lf 99516071190675) (lf 3309885) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 125908377215173) (lf 1153043565163184288)) (node (node (lf 120407194820755) (lf 14630469637) (lf 120407194820755) (lf 120407194820755)) (lf 270245118056103956) (lf 5436448837) (lf 130307900137643)) (node (node (lf 12953329817) (lf 16107315312) (lf 12953329817) (lf 12953329817)) (lf 33539064504365) (lf 14295916739) (lf 141303419363537)))) (node (node (node (node (lf 1597603) (lf 679987) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 116559507521576) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 117112149942421)) (node (node (lf 1433759) (lf 3260685) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 7121298999747529801888) (lf 16980353243)) (node (node (lf 84023517438318590189256710) (lf 3162463) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62125695672361) (lf 14430101703) (lf 129757943210180)) (node (node (lf 14832345243) (lf 12482723847) (lf 14832345243) (lf 14832345243)) (lf 3355754518) (lf 7449747535) (lf 132507057873069))) (node (node (node (lf 1122439) (lf 140754200363192) (lf 1122439) (lf 1122439)) (node (lf 125905692598437) (lf 138550545711156) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808193998979228) (lf 122609976631495)) (node (node (lf 3422724115) (lf 3162395) (lf 3422724115) (lf 3422724115)) (lf 3288703019) (lf 13356277955) (lf 6376087639)) (node (node (lf 17593863946248) (lf 3342703) (lf 17593863946248) (lf 17593863946248)) (lf 7084346957107568115856) (lf 1044949476249747652) (lf 135255904026790)) (node (node (lf 4228112407) (lf 16107044871) (lf 4228112407) (lf 4228112407)) (lf 1116994424494424216) (lf 8781650092566125297862) (lf 9298240007368015970476))) (node (node (node (lf 237573) (lf 1153060608667254972) (lf 237573) (lf 237573)) (node (lf 11745419427) (lf 131954281152576) (lf 11745419427) (lf 11745419427)) (lf 105565935583406) (lf 423388948615217178)) (node (node (lf 29138736029715) (lf 3162411) (lf 29138736029715) (lf 29138736029715)) (lf 15906250925) (lf 55531042086981) (lf 17248805085)) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (lf 12148170899) (lf 129206509461699) (lf 132506789388489)) (node (node (lf 35736342732825) (lf 13422960712) (lf 35736342732825) (lf 35736342732825)) (lf 102816351084699) (lf 1728595) (lf 62129856946257))) (node (node (node (lf 253969) (lf 17248952513) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 125358687682646) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744829) (lf 990912328639266970)) (node (node (lf 117110136283283) (lf 3260741) (lf 117110136283283) (lf 117110136283283)) (lf 11879702699) (lf 8412670170696942895236) (lf 6778806307)) (node (node (lf 981871590655615122) (lf 1916933) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973740181) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 2885984291) (lf 92369177608216) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 14430134419) (lf 132507057856721))))) (node (node (node (node (node (lf 286739) (lf 141303419314385) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 116558433779736) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 51132995625029)) (node (node (lf 647175) (lf 3219847) (lf 647175) (lf 647175)) (node (lf 97318121808009) (lf 15705260122) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744817) (lf 51133398294557)) (node (node (lf 6641530511650192507012) (lf 3342663) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226795) (lf 47834058006599) (lf 55531981545509)) (node (node (lf 4093878299) (lf 16912449541) (lf 4093878299) (lf 4093878299)) (lf 101716973625493) (lf 15906480331) (lf 62129722662989))) (node (node (node (lf 303109) (lf 16510501042) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 131952670539816) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 117112082825364)) (node (node (lf 139273) (lf 3244303) (lf 139273) (lf 139273)) (lf 102815948431523) (lf 9445602263833815416992) (lf 139103053766861)) (node (node (lf 711652314142883974) (lf 3342687) (lf 711652314142883974) (lf 711652314142883974)) (lf 91882494649641645491191824) (lf 44535120437257) (lf 16577847529)) (node (node (lf 14832345237) (lf 13422878792) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 7449862223) (lf 139104127639725))) (node (node (node (lf 40134926082057) (lf 8389361724) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 119859250413626) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362592287) (lf 1108003719927611542)) (node (node (lf 10134659219) (lf 3211553) (lf 10134659219) (lf 10134659219)) (lf 4094042157) (lf 14161633475) (lf 6376054815)) (node (node (lf 101715094462601) (lf 1105925) (lf 101715094462601) (lf 101715094462601)) (lf 434227) (lf 1044949476249731208) (lf 16175145189)) (node (node (lf 12819112095) (lf 10200743953) (lf 12819112095) (lf 12819112095)) (lf 279256166205571098) (lf 12396716465226540220432) (lf 7584210991))) (node (node (node (lf 9887797121271134814212) (lf 7382745150) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 125357748158536) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260913) (lf 122610379350171)) (node (node (lf 46732801155093) (lf 3178801) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 117111478853827) (lf 17248788689)) (node (node (lf 87421711769747) (lf 12885991488) (lf 87421711769747) (lf 87421711769747)) (lf 33538661834789) (lf 1053962173398221003) (lf 136905372803273)) (node (node (lf 10805829789) (lf 14630469649) (lf 10805829789) (lf 10805829789)) (lf 846779546229620890) (lf 6107619411) (lf 508967238280806448)))) (node (node (node (node (lf 1335429) (lf 9445818464107210014896) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 15704719384) (lf 12013838499) (lf 12013838499)) (lf 95509714830349899919622172) (lf 50583239802948)) (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 131956697071716) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728441) (lf 68725718556701)) (node (node (lf 1237015) (lf 3178833) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 118210990497987) (lf 55531914428452)) (node (node (lf 6241394717) (lf 1187975) (lf 6241394717) (lf 6241394717)) (lf 828761849185206420) (lf 14832738501) (lf 68726792429645))) (node (node (node (lf 1351813) (lf 2039929) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 109963242962996) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 52232641470487)) (node (node (lf 1187977) (lf 3178773) (lf 1187977) (lf 1187977)) (lf 129204361715875) (lf 5570601027) (lf 14832803997)) (node (node (lf 1253401) (lf 3342691) (lf 1253401) (lf 1253401)) (lf 106114751783081) (lf 43985364631560) (lf 16577798311)) (node (node (lf 2214846491) (lf 14362402902) (lf 2214846491) (lf 2214846491)) (lf 106115288604825) (lf 16040730831) (lf 139104396091597))) (node (node (node (lf 110512261243017) (lf 141304224653501) (lf 110512261243017) (lf 110512261243017)) (node (lf 2751782947) (lf 138550948364346) (lf 2751782947) (lf 2751782947)) (lf 516155) (lf 52233044189267)) (node (node (lf 10403111059) (lf 3195173) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 55530236715075) (lf 14967070879)) (node (node (lf 101715631349897) (lf 1187845) (lf 101715631349897) (lf 101715631349897)) (lf 483379) (lf 113813212455107) (lf 16712081641)) (node (node (lf 14966579355) (lf 12080021521) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 132505178595529) (lf 132507192090799))) (node (node (node (lf 1286277) (lf 141304224751809) (lf 1286277) (lf 1286277)) (node (lf 22542538801160) (lf 117661971955796) (lf 22542538801160) (lf 22542538801160)) (lf 35738289143856) (lf 122610245066955)) (node (node (lf 83418980840616371454885892) (lf 3178813) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449485359) (lf 125908377182403) (lf 140752388325584)) (node (node (lf 120407060603027) (lf 14228168788) (lf 120407060603027) (lf 120407060603027)) (lf 32988906012708) (lf 5167996997) (lf 9150666052578913616040)) (node (node (lf 106113677893785) (lf 1916945) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 6107586579) (lf 132507192107217)))) (node (node (node (node (lf 1597575) (lf 9445818463007429755056) (lf 1597575) (lf 1597575)) (node (lf 801734203301724323) (lf 102265856147496) (lf 801734203301724323) (lf 801734203301724323)) (lf 106115557187741) (lf 50583239688212)) (node (node (lf 1302663) (lf 3178765) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 138554572243056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197695665) (lf 12839492372788570325020)) (node (node (lf 5838675991) (lf 3195229) (lf 5838675991) (lf 5838675991)) (lf 62125695688745) (lf 14430052551) (lf 130307766132901)) (node (node (lf 10805813403) (lf 11275395112) (lf 10805813403) (lf 10805813403)) (lf 4228177943) (lf 1695823) (lf 132507057873125))) (node (node (node (lf 188423) (lf 1153058410315186360) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697948) (lf 51682885648406)) (node (node (lf 1204243) (lf 3162391) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 5570650179) (lf 139103053717661)) (node (node (lf 144128933447761928) (lf 3211631) (lf 144128933447761928) (lf 144128933447761928)) (lf 132503030833321) (lf 110514274869385) (lf 16040648871)) (node (node (lf 2080595991) (lf 15301927012) (lf 2080595991) (lf 2080595991)) (lf 864792845361676440) (lf 14966972615) (lf 9298240007368016167116))) (node (node (node (lf 237585) (lf 140754468700348) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 119859653066816) (lf 96218610196643) (lf 96218610196643)) (lf 516127) (lf 52232909905947)) (node (node (lf 14161240211) (lf 3211559) (lf 14161240211) (lf 14161240211)) (lf 15906218155) (lf 46734412161093) (lf 122610245099679)) (node (node (lf 828746454143238280) (lf 10201636888) (lf 828746454143238280) (lf 828746454143238280)) (lf 3959840787) (lf 129206375243971) (lf 16712016041)) (node (node (lf 8191210140627843104918) (lf 12885426193) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276715) (lf 16174948557) (lf 16040943791))) (node (node (node (lf 1679517) (lf 17249018097) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 131955623329876) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 999920078253867210)) (node (node (lf 117108257235091) (lf 3350935) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 125908377247941) (lf 140752388227232)) (node (node (lf 120409073901723) (lf 14630821978) (lf 120409073901723) (lf 120409073901723)) (lf 32988905898004) (lf 6241787981) (lf 131407411765419)) (node (node (lf 7084274890716363292816) (lf 16643981329) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504349) (lf 14295916691) (lf 141303419363505)))) (node (node (node (node (lf 873787397950718084) (lf 6577340466) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 117659019165736) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 121510330671253)) (node (node (lf 1695903) (lf 3293453) (lf 1695903) (lf 1695903)) (lf 1342097980676988962) (lf 9445602264933595545776) (lf 14832853149)) (node (node (lf 87421443301523) (lf 3211615) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446957) (lf 7896134315035445444742) (lf 129757943210148)) (node (node (lf 10805813397) (lf 12483354682) (lf 10805813397) (lf 10805813397)) (lf 4161060886) (lf 6375989323) (lf 139104127639781))) (node (node (node (lf 1237127) (lf 2072701) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 105565599039546) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 118211661586583)) (node (node (lf 5570207763) (lf 3195163) (lf 5570207763) (lf 5570207763)) (lf 3020251173) (lf 13624713411) (lf 52232909938719)) (node (node (lf 17593863929864) (lf 3252619) (lf 17593863929864) (lf 17593863929864)) (lf 8855234388183685070992) (lf 936859236700815496) (lf 130857454583974)) (node (node (lf 6375596055) (lf 16107233392) (lf 6375596055) (lf 6375596055)) (lf 1116998273120665752) (lf 1712209) (lf 9298226494919463764140))) (node (node (node (lf 630789) (lf 7449862207) (lf 630789) (lf 630789)) (node (lf 783718705347707014) (lf 138551351017536) (lf 783718705347707014) (lf 783718705347707014)) (lf 105565935583390) (lf 414381199000682522)) (node (node (lf 46730922074131) (lf 3195179) (lf 46730922074131) (lf 46730922074131)) (lf 12684992677) (lf 97926090784102505085681668) (lf 14967087265)) (node (node (lf 50031738740763) (lf 12080685108) (lf 50031738740763) (lf 50031738740763)) (lf 12550824099) (lf 129207314800843) (lf 132506789388457)) (node (node (lf 10625473221738958618640) (lf 14227767313) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 7010609527555859234970) (lf 5839167571) (lf 62129856946225))) (node (node (node (lf 385041) (lf 1157563659344281792) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 15705227350) (lf 128104984289447) (lf 128104984289447)) (lf 106115691389105) (lf 999919527894007962)) (node (node (lf 99516339658901) (lf 3342661) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 8412670172895966150788) (lf 1594329250314862626)) (node (node (lf 981886983952621714) (lf 1917061) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996995749) (lf 7315628109) (lf 129758144315562)) (node (node (lf 3422855203) (lf 98966247473176) (lf 3422855203) (lf 3422855203)) (lf 35738221977645) (lf 14698569923) (lf 132507057856689))))))
set_option maxRecDepth 524288 in
private def p2430839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c435c4c138fa6097439e4c0f981e304635887b310a5303e5b68c0a981b07cc35986f29817214c42a86b3167d2f9628e8be49813164c03d86b30f7d301e2c784f8980b20b400e851b0e761d043e9825e9807163c27f4c018fa620525ffcbfb0f661ed4568807b17fb10b442b4bfb90a621542158ad097f3011c09f4bf7838a07442514ad18d522b425fac3af17e707d40ac4bf188520e325f7c5150e751b7e36f8bcc9627040c0ab46df84d6255436f8965162625c45bc896d074a2fba5a9c33308c52c4e5898969021e00a401280230a5a140c58a896d0c262d7c2ee89750d96192a36fc6df16a625644b48027004600a4296850304de09345ea874495f71f4c57d4b538dbe2564013802304e60c844c0875116a52c4e36f8959021e009c0118b13049a09ba54ec10302a91b7e5e686df12e22a744b28bab04d625541d48bef821e040c5f6c1f502a92a7636f897104d625541d4810f129e251c0108b7912da040c54e81550c4a189c0ec81a30b1e01ec11d838f07260d641f58961088211c236fcbcd021e2e6c4ba86df16be25b236fc26b12aa0ea408789470042040c54e86de972f068c2c98b9697d713a43904be9866a0a6a5f3c257052d2f963e8873a97c71e0c38e4be1897a18825efc24d0e892f76372815897b71ab45ecc4f50c552f5e17784728dbf055431286df0c892d4e5a98bd58f862f4e224886296a72d4c126873c97a3215c42a838d034e2ada5e7c3ad10712f365ac895c979720a441a4bc9875a2f164148838974b20a441d4ba1864209ca135c11704d52e7611f875f0e3d2d362e5859491e3250c478426b96b209aa5a5c23f0ebe1e5c38f4b478b362e82135c971105a09aa4a6c3a316f909ae4ae8b9d04d524761d18b4684d7008c0128971021e04545a58965027e076402e894d04d6218c43285a703c22314441891d0d922d7c5a6426b804e008c21f8397089e258420984a309420c4c1d1826a969725c44168b4a969f250448e4b4b92e211245a78b4b103a25b45af8bc4973b25c45ce8ba4978f0acc550882697670d64209838a974b20b40118025027e259408a810f00ba25344a281e110fa23144c0888311462e94431886108aa2ecc0474ba5929a25145d24b9d821e2e725e2c94d128a112443188650732169c36482f7115b249c447c08f111e22b25cec971089220b45ce8b4c97870fe41e24b9b8bf22e6a5e0c6bb177f11244324bbd8eaa20d25cec029004a2e725ddc41f10b52ee60bc83e8976f1eac03d4bb58852215a5d9c6bb0d8219142fc8974976313d438e4baf8f56205a5d6c7af172d2eae5bc896c9753145c39d4ba78616028a5d2c7c50f8e023a5d1c74f10692e862ce8860973f0e9c41c4b9d8c262d7c2ee897517371b2c3224b99905620e25cbc7b100f52e564158b0297271d9c41a4b918d562e3e2788620917b250445e4b8d8eda2cd25c5c1d508c12e2643285a710c52e1e1f58856970b0d641f14b83811e058c45288bf928622fa5c0c6350b4a21825bfc7c510c12df619d84a484d709ac4ac4b7b883e0f8a5bcc029004a2dd25bbc4f700f52dd62ef861296e70fcc4234b718daa157c33f4b6f89d618825b6c7b500f52dae3ab8b69876220da5b3c6bb10c12d9635a885296c720ac5b0c87b10692d7e0148025162d2d761d3883696b71d5c59a4b59804e00945abc34706e52d5635d864496a7009c011826e96a31b5c3254b4f805200943098b4d92da2d2e2f8864516931aec4324b478676129a5a2c7c30e792d062f98b409687158433f4b418d3219e259fc42b00f52cf64378838967721b441c4b39905620ea59bcb2912b92cd61d5883a9667140c3a048e3811e238c4514b318f0a25e2446c88d02c52cbe44188dd053d2cb649f88d89657023c2cb80a29653009c0128372964f145c58a4b2589ea151a591c74910692c863cf8854962720b40148027004a145c58a896d0c2620643878b12963f1b4c37b4b1d8a2e1d0258dc027004609ca482c93f12092c6604788a5110e237c14f4b178bc2184a58ac5f10c8d2c4e4bc8b118e961d02471c883118a0782446c8c3111a238c14f4b0f8e9e2c3643b8834961724e44714b0986920fe41b74b0789b61c3a582c78b0f1a019a576c58515d92c0e2f8864496031c8438f85910f5a01ea57fc7210e3e164427c4af58b722bd257ec2b30f012bee3e880a295f31f2c3c04af79052209a57ac30f01452bce0b8817902ee2bcc00f82a7055a01ec2a880a295e705c40bb85550ab601ec15180a295e3161c16b807a95df161c33e4aed8b0e214a575c82507a619e2574c2190e452b9e068882695cb036c1b94ae387c6075433c4ae182f219e256fc45b07c52b7608b839a95b7136c3074ad9822e18da56bc88500152b5607086109577002c1138aba95a718042ff801e95a31a9c03d4acf88462ada566c35f06c2007a565c77b0f020b8c2c3807a95930c2c10b4ac7914a2b160338ac3910e2262560c88301c22206440800a957f15843bf4abd80162aee03388811282225a55cc8a31282243a55bc7a70f4a01ea55ac35908260f8a559c44f10c52ac63c28aaf88062112556c5170c852aae2ad84c89553002c047888512862292553c887154b22940474aa3897e1de2550c5fb0bfa007a54fc2590e812a7641285f50bee040c00f8a9b84620e3a54cc02d019206640bd809100f5) (q (ReplayFast.packedGroup 6 0x21926a0c51f0b5616e44084d3f86120ada69ec6b70d6a01ea69dc6b10d6601ea69cc5990c6934de03b8079086534d61c7838b034a0422699ca4b07e6296a57fcaff1a6300c43904d2f869e11041cc4d2d89b62992695c2330e3d2e9e0208ba69a530104185825e9a4f00b401886269a4b17c43124d2383a2192a690c6790cf6131c2b24d1f9282228a68ec4bf0ac9346e01681a51759346601680310c51332668189fb13da312403486810d3227842ef860f09b62774421878513ea1d446644935928224d268bc34906dd345619087ea9a271a640344d0f870e1c821bdcd0f00d220a463c80b5016202bc4a9806d0d021a7434c89fb1a2627742a285470a221bdc1bd84fe9a27312463c80690d3a27ec34c89e10bbe343c414868115b627b4673837b90f620ec4ec8953131e210c615878313a20dec38f4d1187ba209a687c06918921a043a4875513da277434c89e11a1b177c56d4d0b8c6614ba1bdc37b04722b4c4134c499892279206ac0d502f532f63cf8cbc9a0f20b400d851b024e192a624cd0313f601a463c86811a0e17e441686430a36312267bc4db0c2d31264f8882d021e254c4c7884707d631244e88cb1068e27541cd8acd087e0f8467b82b30242007a624c953131e31244134d09875e1272683c0690bf231e4682c82d0c89340e34e80689a03127467ec43f10c533de048898f193f049c60c8c87819e0f8a034cc79016a02c4034806d0d0227a464f86b90dee21d442689d9190e27942248863012a01b46428563098e33ae4168cea993f1ab464f4cb999720dca661c82d198533be65f8644974720a45d14ced82a62722664c0b501661e0c6648810993f27a44fd8681193e33b44f24c9f8be2327a66fc2590e79325e28d8c96993f31e464f89ed13f61a0405a80b10dee32bc4fa887d13b230ac5b989d113aa0d64662c82d104d327e66f806900da1ae44fd8cef18f21a0467b85f1016a02c437b89fb105a190c32285030a2e277467e89d1193e1d1c3a6887f198a273267ec5f1105a190c28d8953131e32c464b89d4993f20b44fd85f1193e21f44ec8b7319ea275264fc0b3015e21fc66289cd0746327a662c5f119fa17c405880af198a189c0ad84cb139233fe023852c99fb0e9466289c90c4e011c67dc4cb0a5933de2f880b501621bdc43d882b19ee276267cc7c310c533de5b989d51856274467ac359104d33ce3a4873c99e309341cf4cef93ca337c4fd89e90d0233b66568c8699d31af45df4c878d7a179c6434cdf99d2213466f89e918f21a0435689e10bc2183c2658c870d7a27944a9898f012a01b44f8877b105a1c8c3bc820d0ac62a84675c51b0c8533a663c8ce7816a02c437b4b25816a02bc5924ce590521d24671c86d1069337e63c80b50162337c42686f699bf337c4fa87c313d231e405a80b10d021ab44f085e10dee21d44ec8ce30996183a671c71d0e461d2c3a6821913ba2734190860f0fd2149c1394cdf98f202d40588cde99c31d745d84cdf90e21bda66ec5f10c85336e11f8cd98e9a1c8266bc44310c533563cf89f099a7006400e860299a31d7440b4ccf8e9a1c72666c8a7011d332e3a3871c9213019c44b894112121532664c7cb13e1331e259854c998b02444c7810301fa049a661c5f11559318600d817918c133063408842997f043c1cd4cbd904a158455f83dd0cfd32ee3c2870a997308944e64cb78bce2b6265ac5dd104d32ce3c1871e99630fe44234cad8f06210a63cc6dd18f227ec35d8681195932be3c28842995b02cc0588865177e10fc4ec84a319570fac4234ca98206056a63cc6ad18f1329e1a3836e9943036c6504ca581fa0e42651c3b902060efa650c4cb0c4d327e11f829a993b11244334c9b8f86218264cc7830e15325e5668826992b145c3aa85449927039c1b94c91844a0dba647c449191b0c842374c89977e276263fc2250e2531e65e089d918f21b2c4f486dd18fe278435d8681016602c464488511917320c2514c898bc21aec643c65910c21524642c7c30ef227c263fcc7900da01a436586b898f327844f28c790bbe1aec3408c7f016202bc0a980db18cd320e21f8864990308941bb4c7f95b2272263ec449073d31ee190827098f3278435d810f13ca31de2ef863698eb177c56c4c73868e0dc2638c3210fc931be34086f498db177c3074c6b8c0205ea634c3eb10b5319e2ef861098cb1a7442b4c638aca19da630c5650cfd317e08b89c898bb045c62dc34f0735316626c870a98af133c282852c98ab17a44404c53822e11041cd4c5190e2214a627c4cb0c5131363c1885a9897178c2f28abc98930d6c1ae801e988f13743854c4584d204fa621c7c30e752b5e0ee80e3027122164a18884910f221c26a8ad6958f2b1c0474c418a0618e261fc1170c7130f608b839c98770d1c1cd4c3981c60dc25bac0e716e930de1f68470986b0d241f6836e9107140c441870a9867225c0334c318bbe30b2617c4db0e152a9e55388989107132c2a0488191062202616c0e70c2130ae20188469853039c1b84b718bf22dc2613c08f0f9222ac492893a984b1a2434580669847039c610c22506e5307e4a08908886f12fc2c184fe886b10dc03a8434983b17cc33c4b6590e6306c59f87af16c9306e42b88550d6e2eb25d7c5d7175d30660688126967f10b459f4c178b1a162438e4c158bf2) (ReplayFast.packedGroup 6 0x1d6428b8da1105a17545b3864297e707cc25145d58eb220b42ea4b2b86761dac6ae4885910a002a561c3231203019c56188e891f724fc47d45d58f862ea224dc2ed05d60e6213ec27d1aee28c41a38765093617544808d7903b2364425049018a4209844ef89a912da240450385d504fa126c6bb8a31022e0d1c3b2839d049a0a5c10c836f07d612840ec813d009a22444a088a307360bd45f9832f1356278422b81ed16552fce13e8d77146217543b2849b093e12941f581d91af2369246cc0db06e1220e24f8d7d053509f63ac849b14e617544808a07022e2fcc19d8a771ad60c4c13089df13521f943f587c30b7e16743e388a70c76220c281827d0e7d229e363885f011e0e7c1cd88a706a224fc46c82549aff207456c4d6f928623e25f9c49f094a0fac20981d9146235e41a3836f17e60e72441c6370c7620644414d6b8f061e1453c841910a935863b6883c990f106469d885897e708646b5490197e6126c027896f03ea056c6b084a089371754290896f190e24044118d6f06260cec24d849314ee0f8c6bf87651aee28c41a38db31b56281c08b839b073a093443a8a791b1e36c63e1885f1b6136ce0648199021535fe48088231ade124c1f0833b14ee126c19a83130baa321c23289df135225bc5398d7f071a28c41a38dab140e045c1cd839d05ea093422b87591b5a0a5c0228d790276038c43a81e114f223143c289410fca228c3e2808e9b6318ec6d7c5030e7d36b610682489b57013c0a84d7f9202208c6b7849307c20f8c19a832f104226ac4f0896f01920664085807b176608c415b8d7f09ca155c6d1c511099135be2ea8c871202208c4f0896f1b4629cc3b28d7714620d1c6d58a07022e0e7412682991ade35e40ec849c9b571d94027829b05320864119823d06e60dbc06d83eb02a20f840f78305056e01ec3d08d589b4717544808d710eb221d453c8785108a0fac24e81d90dda35e42a287390531240664385d50a422404189833b14ee368c53987651aee28c41a38bf3140e045c1ce8875049a29e439e87c31b1f1f943f4878b1b1d36a6109821107c1369e15b83e09b47240419d8a770626175429089df135221d453c8785195e1fac3f28d450aee2d1c2e287c7157135fe5668d7f003d367602781589203175448087651aee28c41a38da307d636726d2c3471af60a6a6d1c9011aee28c41a38765190e175424e81d91af20a64126839d022e2fcc50349018baa1d6448083eb082628c41a38d9d86de35bc10c824d05360e740278d95822e281a480ca730eb2175424e81d91af20a6c14c8219049a0764290826113be25b44d4825b1b2a281c08b813d073a013440d881d11221c3c31b863912821b1425589010a1136564d589e103d2028c28a8a750faa1cea6bcc045009e281c08b813c990f36546bb8a310eca043c2ea862d135636742498c870252013c6bc4d9d9b2a35dc51883470eca043c2ea862d13560e7412682991ade013c24e81c5025536566ca8493135617543168c87025a072c55a8a310252013c3ac810f1af136565398d71135617543168d9d14f225bc3c28da3025607146ca4da3809e07d40ad849d1ac3031c6b04d9d8832127464381c50259366616983e09aeb0d1c1ce45d5935625bc53785170eb220b46d085d51aee1d0439d8a31049a1f0c1a3839d021e2d9c32545d592de26ac53785170eb236844168da314de17544f089ab0eb229cc416851712de366419d832f14ee36746ba8a79188635ca6ccc5170eb23684416849f094a36642098415038a049c00c82490c860a4c368825b014517564b789ab14de145c3ac8da1105a17546d1c64b18862d9a6d0c82d153e2a822eac5d509260cbc537882d0eb2145c4d5810f1b3a321c09381cb07c60d143a08d9f849a0e726cec9ab13c225bc02781230a8a150c05185890b5a13fc2fd86429b370f8c1f2835f056d17565398a6f105a145c2ea88751ae229e43c288450c920fac6cbc6e5093917564b789e1135629bc6cc87591b36365c53b8c9f0baa1f2c53a4d9b8832327c24e4d99905a1d6428b804f05360a642a2820b04b62a843238643024616b40514d9794f21e144d58c9f1b2b359c24e4d9390aa29e26c8c9e112de0fac20c8417082a0dbc53c807b043213cc42287830e49363e4ef89a910c2218c5a385c50382115455c4d8d8ba61bc26c5cb9b0c8a17f40be4ab99572023a6c4c8251542361e15983e09b0b21d453c4d838a1e191a6c0c35907c135fe06483e29afb0fac6bdc21906dd35e61a3839d049a0a6414b849b04322b940ad4d6f87d6124c6b74d77847e2eca6bac4190942321c0e281269ae71e143f2884506260fac24f4d7190fa29da6b7c36f04320a4a64fc1c5092a327a579caf30ced321e1b08c869adb143c3214d6b849a0a426b4c5f9104d2fce0278bf29acf0fac4224d658f0a21126b1c7850fc9358620984170215357e2f38a709abb21f42ec88148bab27844b784a5093a21cc1f58417082a29e4422807b0f0617544084d5b8f361de26acc4f30e39355e1f483e103362b2a6aac7830fd52ede3c1877a8f731eb45db47b78f6e01e43dc4d53928224026a8c70d0e261bec26f4d4f869e113c1e24d4d80ee01d43dd4d4b8be61a8c42b8c1d1a9319dc171819b15da01ea6a3c5150e81117e0e881d51605117622f809d08b9351622b8d438d8e))) (q (q (ReplayFast.packedGroup 6 0x21545cb8856851f1f0c13d8a77067617544f0896f051e0fac20b8415108a01ec3c185d710250a3e3e1827b14ee0cec2ea89e112de128c0f98a7504fa204c3bd85d7055601ea13ec79b0f3a01ea13dc27d14c214941d78a07074628c42ea846504c2277c4b689a913c225bc13d828f14f2106453a888303e61acc251885906261e0c3f24883956e2152327c2ab07c10a3e1a3889684f714942ea89e112de1f0c53a864f14f21064441828f04f61cf4411885510ae0f8c0ce8ab6910710644f0896f094607cc55b877b10b20aac69d464f94ea1f0c13e8a610a4a0ebc50383a314620d1c2328c25110629bc5e3864e9107045c1cd839d049a35ea292c5d504fa26ac4f0896f0a4a29dc19d849f094a104c0fa8a3100a60d1c3a988828a4b175413e8a6113be25b44d489e112de3624518852511460c4c19a87e90fca17043c18c87068e218c22a8457011e22944a18899113e2c1247cc193108d228e2928d8914620d1c2ea827d135627844b7849f094a10640fa8a7900a635cc6c788828a4b362451885d513c225bc53a8c97066a149453c84191a76128442c81f3156d14966c48a31192e0cd419783130f8a1f1c1a385d504fa298413089df12da26a429287dd0f0a1e2c539874d159a29bc6a2808f114a228c4a18941113223e44488d710092138a292ca750f8626ac4f0896f0fd621141f584a103b207cc0f681f500f6028c50385530a4a1de43d08a72992f29d43e185d504fa127c64b8a6f178f20b45e34d898baa09f45308261135627844b784131aee127c2508a7306260cbc19a81d903e607b40fa80a300f6281c6c485250fca35cc3c18d928a4b172c2cb89df13521f0c3e387dd14ea14942a98a6f0da214742de4d1f9a3e023a6c4c5d5135627844b78413093e1284189832f066a1fa43f58ab50f861e0c0e1819714ea028c03d8d858aa61de26bec2d7056d35c66128b04990f321c53c4c97868e26ac4f0896f093e12941f581f506de281c0298219022e367c14845d58baa35c2271c52f0a6212ac2714aa78816211a480c2f905ee0e622eac27d14c2119413089df12da26a42ea83af0746281c5188347192e29bc08b839b073a115422b824d10ea29e46128d7b10c224043628aa7160935ee22b8455022e09844ef89a90f8a023c6d888a90e9a24e453988c90f0a07842924c9784fa29842ea83af140e0e8c5188347091e119413089df12da26a443a8a790c9e225e431845508ae24043c68c25160a225c44c89411286228c474808f064617043f44c2581c6102c1b8464f935625bc3e18acd14ea0a0c4168d89192e1d122eac46504c2277c4b689a90c9e29bc2ea887514f23514431886108aa1b1404788a51146250c4a0889911ce36ac3c28b0514e635dc5188af3868e227e20588a7108d175613e8a610c9e29bc2ea89df12da26a44f0896f0f861f1c3e28a7510ea29e46a2808f114a250c44c8917113e0c4c19a8af30f061e14582877914e606046bb807b1462160c1a3840b1af61c92579c9df12da21143f58843032a170c34880670d7a179c16584090c6a28c42918d770e2629ca44fc9df0f8a26a43e3827d1a8a023c4528943113225b444f81f5093a0fac2098845108e28c45828347114f064c1b8489f84c226ac4ef89a913c225bc5038053022e0a64453824d15b220741ce464f9b0a20b42ea8acd0c5a09f453082611356277c4b689a912de2bcc3c2878d14ea29cc6bb8a31068e218c430845508ae193c6be83130fd2170404788a51152250c49c889912462c14364840b184a211a327c6bb0f0a29cc3c189ab13be25b44f0896f07d6105c20a8847113e0dbc03d868103f2080410c8aa1103e1c9432785830cee29c2579c5d5159a2bcc18987e4993f08341f04af39356359c64f4acd935627844b787c3105a1cec39e851d0a36096c12c80a3003e1b4c0f68173024a075a2eacd85135627844b78acd1042208c5798a6f0e9a29cc3c2884510860fac34083e307c2369443086bb0d7a17526d2c78504fa29844228843032a0fac6a2846504c2277c4b689a90f8e1f1404788a51152250c49c8899119207842928a0703ea127418982890fd62ecc2e18a310812019a579c82d1599227e3c6884706de0dc4115819311a6227c5824901908a1f8c579840b0812170c4804d9180ce227e492889e959b09f4530846504c2277c4d48acd14de35146d2886310c21154362808f114625044738d911b5721143f282c7064536966a2846504c2277c4d487c30f8e1f14047874d114a22a4539894312721e1448b88c9108a210c1f5819503c2149450381f5093a0c4c13f87eb0e8a170c28186911b431af42f386348a4b045c09e88a70c7618dc29288190e152b365668da106261d346b18a729b4326ac64f83eb108a36463c28d8f8e9a29ca64fc49d0dca07cc0fa81ed193e19146c5882507c52b364d589e112de1f0c53a8bc71afa0cbc13f87450a3a146c0518acd1aae0f8c1598173003d2f1e4d589e112de105c56583d1178d35f66c4849d0dca07d464f86449af3203c2c688149ad70ec443d875710792bce3f2884508120c8a2eacaf314e109f613e83af140e0e8c518834704c2119429085d5022e0e6c1ce824d135225b44ef845508ae35e46b588609af31b1404788a9114624e44a088c91122013409d813d01c607826b5c7591b6117564b789ab14de) (ReplayFast.packedGroup 6 0x1e1451b4dc180ee05ea6dfc02f005a0e4a6dcc04300821d12318c631073936b63bc89ab0f81269e10689a69ae308945844d0781fa303e1c7838d05be09124e2c5f30ac2156433284fb0c4127063aa883a937f0d2464849bb888211ba4dbc5f309de26ce2b084c8935f1d8441d49ab8ef20b5c3c049a785a6090a4d1caa309ee158c3bc499f868e35c24cdc875181d265e2fd8d06803f260c00f499392e6266a4c7c96f132d26364b38992931326244c74953930a26324a3c97f128d250e4b589429283257c4a0493f92ae24fa49cc97b127124be4ad892e925b258c496492b92ee24aa051c953014524a64a98928924b2544492403d805600f2019c949006523de01088f6929700bc6d6405580560152028c02b00a1014e01580528097029c0254049814e0122026c0a70099012e01a804a809300d4024404d806a0132051c94b0145005e00b80a2802b005405140138026028a00fc9bf003d266e4d7801e932f26ac00f49939346007a4c7c9c5003d26364e0801e928f26ec00f4943934e007a4a0c99b003d24fe4c9801e927326dc00f492f932e007a496c99f003d24ae4d9801e9253263c00f4925931a007a04cc099003d025e04b801e8087010c00f40418082007a01ec03d003d00ce019801e91ef251c00f409b8136007a01fc03f003d019e47b8066919723dc465408f924a023a44ec9391139222e49c888a801724e400548fd927223f2454c93f1151222649f888891a324fc46848b9927e22e2459c93f1165225649f88948dff250c37f49179286245a485c9431215237e4a188de919f250c46748b1928622c246ec94111b923564a088d4916f250445b46ff92521bfa455c92f0dfd22a649586fe914324b437f408f9156023a44ec8a9011d019e45080669137226c033488b913a019a005c88b00152226444800a980b005c60248978162225a6a0c0431a81341e00b8d0698c318046304d478e96351a5b4c76316d12dee1ac8b7a981b21d4606411d806e0472193c0ab064d0c960558324865302ac19441e1815207820efc0a903bd03b601280ec81df0094077432381560c8a116c027045908a601382288457009c115425580720952286c03b0a19142e01d850a8a1300ec28444e18052138226fc02909bd171605685c48097008c025404980460122078c02501e1171e05685c6809b008c02640eb804a03aa6d6c2d31b59117e415845e9b670e9c5d94d77874635da603c031180d300e0188c02983300fc60c4b27905a2c9a28fc0430a3d13f601884fc80ab00f402a45db816a176a083c02d020d04260168108821700b4085433f81660cfa19ec0b306790d0e059834283ef02c40fb4051807a0142029c03d00a52bd60218af4824f00fc093412b807e04aa094c03f0251097e020825e825b00fc09644f9806213e2086c02d02190d060598340849700bc12544ff806213fa27dc03109f514060188500849300bc1244245805e0912123c02f048d090e01782429b4b00b46d94d1d8b06347221bc031086d31063b1883a8e87045c1cf839b049a207462087429ae3206c1a882290e190a0e03c843c84f736944f0896f04f629e420c885710aa34ec3d38a7484f70a0c410827b1356278422c845b014610fc6b84da58506208413d89ab13c2116422d80a3087e21d453c8d71905a29bc6b8886510c61e0c35e87c31b7229d26b8c84310ca1a0435d86bd14e229d45e8c55f0ced2bee2af877e95a721e43b4883c95431064632428384f626ac4f0845908b6028c6b8828306762bec3a988150b561cea141cd7104f626ac4f0845908b6028c21f8aa109020e8c518834710c61f0c6d282830e8a16ac2db86f6954329dc6b8827b1356278422c845b014610fc4b78aa117a228c41a38863087e26ac4f0896f0f8629d45698a7110ca0e6435e824d14de36f628e8744954309ec21f886304f629e46b889ab13c2116422d80a3087e1f0c53a8dbd14620d1c6d2874d154136f613d8a750f8629e46b889ab13c2116422d80a3087e35dc550ca730f0a210c43286810d762a842d586ee97a310646bb8bd110aa215c5d98d4d0b2608ec03d4bd186b22f42569c55f0ef21e0457e8ab707b62b4c354867c9b771e6442a4db994e2157c3bc4db783de129a6dac5bb0b5a20526d5c80f0b5e205a6b8c87d04f6120c21f8d710e9a35dc518834710c636963e18d938e7a35ee12683989ae329dc13d843f10c629cc43a8a790f0a1f0c53a827b10ea29e44d589e108b2116c051843f1086219434086bb154216c428e878114de0f6c35e8d7095431aec4d5896f0e8a09645508a6f0d7a29c42af8d7a954326ac4b78aa10c85363e2bb87e29b13157c3ea87789af72b4c33b4d7381e606aa6b8c67b14e1325e25e8740990f145c29e4be58d761bc25e3c45510c52ea6027815a966709345994b97905a2f92582c82d17512b3635e8a70914b08f438f48a3832e128244cc82916d517563d087790b061c72292c1cf07c50a3e2f38a6e84f717544f0896f04f629dc19d8899051e09ec53b85250baa27844b788610d76228c1f58417091a1054423807b0d02175c37a48a38a4a09ec53b833b0baa26ac4f0896f094607cc0f688a5114609f453a48a59356278453a87cf0f9a028a451c813101e175c2e8828d00f6028c15182e4851f09ec53b833b0baa27844b7828f113329e420c84a3112f)) (q (ReplayFast.packedGroup 6 0x99c2984bb7976e1faa7b9c7c710c53dc63c68f6f863a1faa7b6c3fb1ed71e344224f69919e011c6ff81110a5a08b426788849ecf0bbc17b82709ecb0b344224f6387f621127b0c93d0f913c763cf874b1e3a1dea7afc6211ebb12fc7adc58309f535be6b78ac5044635427accf130c513d5e3a58bb09eab225444d4f53954613e27a8c5e10c1d3d3e2828f3c9e9b13d47a54c4d8be631327a5c5f10c413d2605c811c989f3ca45524c4d8d46313c6264f159e2a077a7a3c209053d3d1632983c49d93364447283f906923b227a1cb8910c6086c0dd82f316313d0619187ea9daf1c7c391876109f13b265848ec91dad3cfe27a86269e7b17a431a4f3b863a1e343f24375804a009c1ba4f39853a1f0c3e3829f11ca36443bd89ee9e6f24c43c94f358bbe18d2795c0471e553cce3aa8b049e6309347074f2f9d5e207a25ac4b50a113cb67848a5a9e5739bc29784cd0a19270641489c09e5330e41fa8ac49e4f110c792c3ed19193c8e05d83ca9e4316c42b24f179e2e19da78fc7970e393c764d3871e9e3706c41cd4f1981b63082626c9bf18fe0fac62645718cb615c43304f17839e19f278ac89d11913bbe0238eee9e27066406481069e2306643144e4d8a5e39342984f0f8be61a8c68c86210c4a307433b80db033203240bd84bf0b060dc404f809107d6159455b885a914f0d244534ed79dae0f22786c74b16092e0e1a48371078a0f0c07081bb17053c2e0df839a9e131e7c42d48a787ee229a783c57f15893c164ed85030a5d3c0e10d83729e031e7c3914eff853e080c1374c3986920fdc61c4efd87863bee14e877a9df30a7c1e54ef787f6211416183c29deb06dc6a74e318f8e38c2779c45308a22a92778c44f18b93bbe5a385a50a5d3bb61a78e389dd727440098017002a2502774c3c50ca62192773c5f10c4d06de0db80c102c53b96023813c9dc706f40d9813c9d9306e47644ee185e20a7a76fc6911116246276ec015125d38a671480ec857f07f415f829e9db702e42f586369db30ce440b4ed784360a7a76ac025004609ac09d4ed389ea1c92768c53113b53b3e27a86209d9b086c55e4ecb89de1882764c34907ea0dc444580bb1186058a56ac5e515a92e063628b809d8f169431a4ec5853e0f22268cd1f09a22a926f1c6a310a6215c2f98de31a913b0e41487449d83039409f4ebf90ae21543da8ad09d7b136c2964ebb8ea22c1275cc10f18b53ade05c839a89a330cc26888849d6b242c55248879d66207c3878355110d3ace37e86fb11093ac6633857b0c253a5e2d385df0d8e207c37e86fb1d2d3abe2f185e511093ab671a851b15fd3aae10882b496ab043c5aa4ea98a2e191a753c4db0c253a9644a804a9d47029c05582729d43136c3078819160d3a7e17782f704d93a764a4898b17fe26d274dc951014a2ffc4f54e998962207a74bc00b1112230c666816305e60f2a74ac6110c2e396c26e8c329d27216433c83eb02ba0f12268c5e309a2183a45cc39b120222e408e4e9194fe2e645074e8f89b61c4a746c76110693a2e3548bfc9d13039c4b98b9912ad3a1e2fc8d4897330ecc5cc4e8592f63a0e3cf897e9d030aa43bd4e7f905220da73ec34907ee39ee07483709cf307242514e77802e004c0204e75808e09c2723c7210e3a082c7234e738f2e39b2738c7a30e4539be02385309cdb1d1c38f4de3885a2cfc57685910cfa378c3144b8385e62e0a6a4c85710a6352433c4c0b9c3a1a9c3548c0a9cd716cc68e4d4b8d46215c42982e30be634646a58e69034a01ec576867d1bc703246f14e698be61a8c3124e678d06385a732c7cb0e75398e18987e887eb0d241fa4e6186e6397e40c860b0e1d397610d82211895396e2f185e5110139663a48a589caf039c4fe4e558bde2222729c44310c939462d08ac69c9f259c4ec8a5b10aa215c35b8ab68f2b1e5403389329c9b12ac2864e4b905620d2650c70f19420dca724c7210e3a391e17082429c8b188442e84f7167d0fd61fa822106dd390e19087e89c83132c10c87209c7f097c00e820b15fd38f61d9883c9c7727a44bb8e2a9c73113c1cd4e378b72147a71ac74910521cea719c5f509de1322717c97b13da38ba718c3170fd138be7128a8c9c5b114c2288ac69c5738945434bbd90522ef2714c8b31135389e06086609c4b387435b86b518172adc6054e2393d2005c0098015125538861a4881e9c3f0ecc41c4e159c2a058270ec85310ae10b455b48b99172333270dc24d04e1386657684c90b22163c4294e1789ba183a70ac8bf1549384e45880ea9c230fb44df4e0f869e0e62706c2a50ef9382e22083f308dd38261598d569c0f045c5074e05820a109c1c64e03822e18ea700c1cf02f937fe02382729bfb1ee403d8dfb89ee1c8a6fcc309061a085a6fbc25d0e8937d6159827d0ef537ce13e87789be302842d98def8f0226ac15a4ded8ea21cea6f5c043007e191a6f4c1d30255379e6ef8a009bcb377c5254de19bbe37826f1c1cf02f537865df8a3e9ba337445494d31805e34c26efc44f10c937761ad88269bb717d44134dd989e214fa6ebc4e70a7d37560e9812c9ba70e341c9835b0489015605780549ba31e145464dcf822e282a6e6c01d042a158c3c04dcb8c4e069c3104dc986ba17dc4134dc785a21dea6e2c4bf09d636b2683c01906ba341a6e1ccb11086) (ReplayFast.packedGroup 6 0x1fa2626c0b1016a312437a4c0d8d7630341a48b291d0e3c7453489b913de29d436086c3124739f44914c0d8d5a303405880b50de930367438a7f12fe3032228c4511ee530367228c0d16db1ecc5b649e99e5227a47bf86bd06922ca4016894912f625dc11289bf189a0dcc1fb896f089e038474b886293d33ca435d86bd13d20f047528e2b1e9a2a345438a75137e136c34e885987d6216463f4f7f9d4608944f54f4d8d761af44f48f4d1efe3e2611289bf09b63a841f58c7f0d0221663c188589eff302c5424f4d981629c2715cde31c553a9635e8349078226944ed8a6514ce378c1128a6106e6039c7524f298d761af478e89e9816202d44f4869d0de93c767438a8712fe2ffa787c1b103c13c2e0cf86f89c8b1ab42f88e449dff140c2e18eb189ae14a2743cf290f3e3a0e01780310e45393e3568f0a99cf3acc40f4c4f989e339a63cc02d006225bc356862a989f02c405a8c790df12f6e54b8a6b1bbe1aec7588a811efe2a3c1a4822506e6036c4c189f513e626044de88fd1512221c53b8ea1160e1a0c560c6fb0dfa2b02443c6ad1a491a4e37f8693110e2e1e54b8f2714bd221e5ed8c4f1e4e25944eb89a107ea219443087c30f8a296c78e8a59137e0fac1fb8e4f1c5a3cc452946938dfe377c349888691fb1a7474346938d7623f4227886317121f0c3e38a950d26284c77f81f515061bdc7868517105a17342e986430bf217ec2b18dac91fb0fd41a48b290a4223f45c38e7d1d063c3c1128f311d460dcc56280e71cbe224c40f804b0df61bf4137803915813c3e35d897b13da30345468e9d9c3a220c2158d3a9d071aec6738e9d005e00c474187229d3b1aec606899a970f1aec5c389bf07d638bc4f0896f181a220c53a4e2f8d5a215a5c3cb871c5e29ca5c3c6bb170e27844b78f2914e92e1e7a68c0d12e627944cd48fd86922ca435d85210d7a2e1c2ef881f11fa089479886fb0dfa3a8c5608e9b807600dc31c48fd8692177c40f8e7d0d7a23f474d8ea51d3a26c274dce9b13cd3a9635e86c50d8e0d24594844f10c61f1c75248fd8bbe039c6188613096215ec270869511fa24625c3c34907823e247878a7114e61a745c34f0f8d5a3c3c377897713d2174c59f88569f133e244f0896f17fe29c27c4cf0f181a25dc4f4899a910f1aec54b8eb1150226044de84650a420d241fa8cc314ee3dfc547822506e6039c72f80e1110e224c474804b1f0f09cc13782eb064d3dfe4c189f51e522a4a758c98313ea27cc4c089bd06920f0435e8eb115121a746f18bff14ee2a3c11289bf07d6216440f87830df61bf463f84dd15813df62e2806712252b061a483f51cfa0dcc5608c329e6313743c38c7e9e532c84216899a9e1738bc5c3cb87137d3be60f684a29d63260c4fa85df0bce29dc6f18a888dff3ac437f887f19df3be479486bb06920fd4594844f1e4a2e2443189d7134229443e38a5b1e6229544168cef14a639f47858923913a2a9449186c90bc22b147a1c4d70d06183a677c5f119dd3cc64d089d706922ca435d83c10d8e1af45528a570d3a3c3c52985df1cfa2e0c56283eb09ae3c243098a5901c23a5a58cc1bb16313ca61a489bd13e6297422183ed07ea3d0c61a4ef987823782627ce5314b91bfe1a4846510ea270c4fc8a9714da0fd46ef88e30412113c1cd8e0f1566093c5c481bf05ee023c45c88e501823be2104ca1303ea1aec1fa8a9714da261c4fc89c306921b1c36286bd1516113c43187c7152a227455288c3189e29e42ef8e7d103e2b142e184d70c1e14a4309857f0a0a038463f86ff02c608241e54c4f8be61a6433b86f10abe15642ed48e387ea261c4fc89c3008e30e47948a831eee3cc443187c7105a313c53c80e717f206d44714f7b91920782627c0470d7617c466e86450a06043c297813d0b8606d46274f77968e168c2974f299872011c1fa86c70d8a3cc443187c7113a2a944648f2903c2170c685813c9e63217c71685c30fc63cb62be8e6e9d63377c7bd887f17b72f6c2278eb110c61f0c7928f3114a93ac622788630d7a1b143638bdb1e5a113c35d852106920f043e187c71eee3c3c1a48b291e4a275c4d08a531d4b33347528eb09eef3df47c04f2d97b6113c7964f43878a3d0c1e14f2d8d760d245948b8910c61f0c3e38f2d0d861af47bf8f2513ae268452c8aa51eee3ca27c2ccc314a93dfe1a48f851e9a3dfc61483ed1e3a296a7a6c6ad1e993e1678e8a7e9e5b0d241e08f2d1f023c3c7c18c2901ce0fb41b9822514b13e0e5298e1114e53e0652b8e1115093cb61a483c11efa1a747878f7f18520fac1f68f2c9eff3c7453a4f7d9e3a2a1a5edc349137a27cc52e844307da2f6c1b883c507862e244318471031606ec1798f1497b729741f689bf151e0d241b88c2901b62f6c53b4f7b90ea2a5c2278b8910c61f0c3e386931dfe2a0c798c82d0a2e3cc43a24eff87ea261c4fc89c30d7614841a486c70d7a33345528a8b112a237c0258eb114f21a647bc8c1d152205741128eff07953ac655288df117e0fd41a485df1cfa2e0c40f8ac51d620d241b680e104de058c1038ef88d271aec1a486931506330c7868a7918462a42349cc39130e27e44e183490d8e1af44478aa512363ca47bb8a911ef615ec5ba86929ef71af45458c3114f23de634c85f31d9d3dde112878706e61c3406e8eb29eeb)))) (q (q (q (ReplayFast.packedGroup 6 0x3c00680111c7225047f289890766259c20183b5125e0c8423a4ff3801e00340088e3912823f944c48ff10766259c20183b5125e21dc647801e9fe30034016802b02b63fbe0ab81eb02593f6e3ab81409c733f94016802b1c72255c7ed83ad1f1938e64b9835912c60d1408b8e389fdb0c844dd4feb8eaa250a7f2c82310da20e44368feb10ae0fac4128d1912de25cc1a28011001e00341bc89411fda1aec7f2897b18ea255c1da8fee9fdb0034007886d1fd6215c1bc836300223fb4575892a9fdb003c006801110da3fac42b837912820d141f588251a3225bc4b98fe512f63fb47f7cc91125d3fb62ef8011001e00341da893f0d7a2b627f5c86d0022003c0068feb177a250a7f5c68112e61ab44b785df1fca2b6c4bd4fe9977e259a7f3c82310713b5e76b897a9fcb0044039802f1daf1c047428ed69fc71cf43a28fe18eaa147a7efc2f9158d3f763c2801e9fb701c40378359075a10e46df4fd989ba135455e4fd78f061e147eac72312f53f4e3ea8dee9fa316cc33e4fcf92be0d644964fcd801e0034214841906c53f2e4128d269f931e8c3d0807a9f8f040c1c64fc580ee01d43df4fc3885e10c403d4fc18842108c69e807b0b22214a7dfcd4b0d46215c42984210846164403d4fbd81ce184a7ddc5d90a893ee60ce83e69f6f0f8c16a83e89f6b070c3784fb3970a0f9c1838d7c9f6308fc38f4d6f8b8a35bc4884faf880e077423a4fad87363e642238d1e9efb21144218407080a15dc7be4fab8e1a3a4e40d836e938b17cc67786991e2619e44e2867c92131ab4429885705c6242403d858d0dde1be424681c9839207da484c1a1034a3a4a25cc81f0cb6197c25c86c10ae6242255dc21f15753ea6204879110893e9e37e834b103d3e9601d8ac51f393e8e1fc83709f430e945d94f9f8396049a7cec5a31f3707045524f9987360bd41ce45058bd2141431c4f9781ba0d341b84b778c4a189c0d48b769f2b1d9402785429f271c5c38c85949f2313c47a54f8f802a005c01f4f8d83ea056a7c5c7cb0e793e2601680310c553e0e27b8cca9da302b40538ed09f03175c37c4f4d8f5231427a2c5e10cb53ce606381069e6f0ce44094f2983ea1282793c87110ad25663568699151505060a08375144e113c4ac4e97857e0f0a4acce9710ca26544ac89cb07f20d246588f6d0d1a1a3c56283c508a22e240dd8aa49d2f25644e58e9710c93bce100822a9d2f0fe41a48cb1108a3db474b83c50f16062476f4cb39612211410c8cb29d9321ec70f4ec583760bcc552437582820dd46ef4e9787f20d247a28cb086eb0dd474b4ea58f0a1f8a1bac3f9069232c44228f6d06ea0dbc22888a70f061e2c10d8ea507863ce44314ea5914e0d241fc837510be38ac6198ec911ba194c7624e9787f226044f989bf07ea32c442288a70afe3a466c88f36970f1a0465848598d121a2c7164141841221645148a271d2e1aec43683c1170e28647488a210d821b0c35e8a1f028228741f6899513960d241b88e7d01ce110c23884511e293a760fa86f29d2f2e1c7298a189d2721b4356862b0c4a1be437988210b5a162441a853b0bb52e1e436895b139a1bfc51249238bbe287242cc2091bbe21645c38e9310da1aec1e08e911245050643686ad110e2e5474b81410de53a5e43686ad110e2e5437980c7033e041a491ce9710da3a7436086c319ca3a947c18f2706922ca44eb89a112462962752c3491d4a0fb4708837114fa036c4434ea594aa296478c88869d3b2c647c04e978d7a3c9c52b4e9394ba21b47088b19151d3a4634e86f310a6215c0d0897785c610ca42cc87b12ee2a5c58c8a91044a2164541887b0d760d245b18b9914260dcc41580db01ce29e42f88cdd1d13349431386ab1d0f14d4727c4bd09f5216635e8a8b0d8a1b1c43d8b191522113c42c4e4599ce2a9242cc225130e27e44e1834906e6036c6778a7910b23dcc5524cef8be61a643124bdb81ce3a9a4bbc34910f62c8c4bb887b189e33bc1128bdb06e61bfc7448c78915b22b43644977989e1af4677822512ee38761f58d1692ef25dc6328a8692ef1bfc42b869d12ed33be4bd86ff1519313626185b10a3d3036359885697b721ec5468a7f1d2208941b980db01ce221c53a4b2390f62c664148b2286f721ec743879f06f6214a471c87b177908261a482091452272c4ca8a2711c6286422183ed10ca11444318b890f86289458c8a230f3e3bf258cc3ed069230d41e183c5043e089c58c48e38412238c5144ac1921e1712471ca2510ea256c4e686ff9c3a1acc74e46938da61b4473b43f781b6184a104c693041233bc5c342098d261bfc1a4846517b60fdc5368ddf0d76238c509820903ea2a0c37986f70b16113c1cd85db021e16ac4f4c82d0c910fde1fb8dde924721645528ef31ee521661fa8e7d1e622b121fbc9e9181a3dfc7278ac11566393c47e8f7f08a20fd41a48b2910be169c42c86c312460fda42cce4f0d760d2442c897312f625bc4bb85f909b61a74749878318fd23f601a8039136a089413743f79efe0fd41a48b2914e626a44df8aa507ee2b143c384d918fd216672786bb1c8a21647c48a8490b31a7447e89bf09b6216247ec6bb189a23f453e4e45989a29bc47e8a7095830d2459489a514ce29841128f3106e6397c560881e981b1aec626845107ea3032715c0ad0156) (ReplayFast.packedGroup 6 0x11241cd8823104a00b40158011001e003408781190222264c4ab86450dca054a268c011001e00344128875131236fc42188450d020fac68c896f09a21a1449590150d761b2c4b9811918ed40564128d1912de179441183450022003c006867902ba03140878119202719144c94fd78022003c0068dbf108620943408d1912de1a344228195057a007c1a28951129200842278ef71bbe11445c4839b158a06fc5524dbf8022003c00682bd003e00c40178fd689a3038406f895f12ae0e946df42bd8022003c00682bd09a221c44c44ff992022a92762c22707fe0dba74ac3591bc113464128011001e00342688e95057a21f44b38011001e00341a2895112920084762892d06b225042018c2b155e11241cd839906de11c40c7868d10c62e240d882f7059a2b1a762c9511292008422183f319ae2dcc77b8b89078a0f0c238818f0d1a2b147624e95857a21f47f4493788aa2404431460b85621dea1bcc825006200b4008800f001a179c2ef892b131e1a8c31442bd8c16259c1a28951129224dc224839b057a0d644b18de115662e240df8901111e24f448087db0f910af630582bd06f21d4c1dc4937904624dc30589671d2a1cf27fbc6bb1bc13a561a2824d1a6311241cc49378c161c0e5ea89668c170af43ed8011001e00341a2882512a225240188021005e3fdc68c896f1a6226247fc872312f6182c4ad83a3075e250449f8fa901ce30941b99013043e1a3474a460b92f60d14305881f18961c0c49b88448e071a3c34686fd0df60d144a88949004221043c887050e0630cc1b786131102257c06f83a512ad312e7fd88428c170d144a889490042405442188470f221e3c62587090c160dcc4af835912c60ff42278e95049e383a625c81912a2252401086170e1e06446255015903225444a480210d1a1a3c303870b0e1e1e44625c21d18953fe63ed90151ff225ea80ac011001e00344c48783108a210c0ca868d068a404c49b892ea02725444a48011001e008400683a3075e250449f8fa901ce30cc1b9821f1cb6404640f900f8e0e184a49bc1950d1a0d144a88021201e257c1ac896307f6377c5598ac50b4e240449b87c8a01f31fc112900d8c1a0dca7fbc6810022003c00682bd068a25444a4806f004201cc7e5896f1fee25ec69889890d72210c42382cf0f1e3fec2ef89930d964034384861703220db4619895f1cb60e8c10e892ea01b0034008800f0bbe264c40c82bd10460d144128b071cbe250c1b985d912be1bdc32283a503da3062805c7cb1d753fee40f87030c1d3fde0188011001e003401787230f061ea442189889a633fdc7fd42bd8022003c0068825057a1346693898e857b34c43a9800f001a004415e8941068a00c4017892f09a20fac1b7822512f61c8c7fcc79712fd1346007800d00220af44a084d11a6224bc7fc8345094e0764805893f01ce2fe41b98943044a1d744bd500b89a2003c0068011057a2504698892f20123fe6008800f001a0d144a889490062008401783130ffe1c8c4bd822506de0dcc13983eb01ce03840748e5f10aa26247d4881f1f4e1bec7598881112630cc025868d1d4134c6007800d00220af44a084d1068a00b40158d3112f63fe4497822506e6039c7c68956a01307d42534ff9805600bc80344d18022003c00682bd1282259c26883eb08063fe44c45005844a1c32801c1d5039e0f926eac1d102a11346007800d00220af44a08967068a30a44ab8345005a00ac224839b08e2043c0ec8150857b01c403783591b7e258c1f58dd52006259c21c8de1200a25bc1a28951129200846a783c310c62e24707839b08e211bc0dd82f3040603040c182bd154a2b1426888bf0d0606da802c825006200b43568628a007400c008800f001a36fc1f5835912c610a48028988a00f0cec14d50058022003c0068825108e353c340815d1a3219e44b786851255400e1ac896320031aec6ef4dd586b2113c4b143799baa257c4118011001e00341bc898d1ffb21ec5cf43799baa257c1bc8dbf06b2208c038806f08ca2cec21c43799ffa20cc6ea895f06b2258c1d389670022003c00683ab125e0de47e5896f0e9e007c58c875512f625ac26d8fff1312215c340869d1ea224aa7ffc3211c153ff66ea895f06b2258c1d3896710460044007800d1a6220d44bd886d10ee262400f8ed787e635926eac011001e00346ea898910da3b5a7f5c6fb0dfa220276bc823106a003400780111baa26247e58073005e3fac76b4ffb9f9a21527fcc8551fef1e644bf4feb8eae3faa7fac3b510713fae3aa896b1f9625bc006800f002237544c4892f044a136c1a28c7f0f0621541f5836e9fcb0c841364dd58022003c0068dd51fd63f2c4b78fe512f6136c6ea8011001e00343a7801f0f0a1d5c63f892e9fcb1d246ea4e399032184a6eacd3112f63f2c4b78823068a0044007800d1baa039c4ab883b07660ed44b3892f080632426eacdd5068a0044007800d06e2100c5b1898c9bab38e46ea897a9c7300c401787490e413756007800d002238e44a08fcb12de375449f80e7068a0dc47fa800d001e00447f289891c722504411840316c226327fac00d001e004471c89411f9625bc6ea893f01ce0d143ab8ff3984224ba6eac00f001a0044411802d005601cc7f988350e9e007c7fa81d902a6375409686f7013e1d542ed4ff59fe2)) (q (ReplayFast.packedGroup 6 0x125c31c4623806200b4008800f001a17742ef8623131d3f562ec85469f1b256c7ea833b10fa3e327eac0310022003c006802f003e32bc4bd88430f061c8a7c6c011001e00344218783128e1f2c3a9880e9e5f00c4017875f0e49256e1048011001e00341bd893f001a003c00889890832256a774c5f30c51256e006800f0022262443a895a99b3103c479c88b11e5258e2f0901092b70044007800d18ca215c49586810d5a40844b7437b875e3e32104c9631dd20dec104895703ea113c1a7802d00560e6c087815284130044007800d131231e4006800f002226247ea8941089e0d3c01780e7073208244ad897b0f5239b2104c011001e00344a08031005e3cbc1048cd912f5256e1b9824d005600bc112895b06761d4c14a4f2f81ce113c1a78951129200841b98ddf10c62e241cd839903f606fc4808111154a3acc797437b801a003c0088ee906f62622693c5f11a4d0dee4b1834f18f2003c00680111faa2504817893f01ce21bc4a3837b12f622647f9502f87663e32774c9631dd2257c227834f12a225244318ddf17120e6c1cc8901037e023c472902ea0631a34421502f869e113c77b8253005a0044007800d005e0e3c1c883a307d624bc1e1824f053d40b67c4898e9dd30fe4227834f12a22524010884519623bdc4318ddf17123ba4453857f17063b7a812c83d1fb71d3c1b28fda9f1b00b40158f8c88ef0e3c23b8390a03f12043794d198be6346280ec88b11e61032809c0e71f453f56129802d005e10a41c84fcf88260f827e6c303067d3f2e3bf89469d5f24ac6dfc5e10c21094e7e783450022003c0068eaf0736043c411882504a6404a268c7c50d8a219a129c00f00220034129898d068a3abc1cd8497822e255c087802d005607d40a9437990ea3192129c3450022003c0068eaf0736043c7e78fcb12de094c6df9029204a264a15ec473031a11ba129c3450022003c00682bd003e094c1bc8fcf1d5e0e6c80f8fcb12de125c4a88949006200bc7ea87e31f9a2a9480e8fd509a225240108c479d66311a7eac011001e003415e801f006200bc3c187871fa936fe1a28011001e003415e801f04a60de47e78eaf0736407c6df8951129200846198d1f1f9a3abc4314fcd8022003c00682bd0f8a007a1bcc31912021fa2129c011001e00347e5896f1b7e11941a28eaf0732125c15e801f12a225240188021005e0de418c8d8b04a63f34239846f0f0615e44b583eb031a1c8c42d8c3312f61a0472d8ada86f33f3c1a28011001e0034757839b021e208c41290131f9e0d14757839b203e3f2c4b78dbf092e25444a4802106f240a48158c331a3e166c69c502b8aea15dc6365029a04e11c40c7818b18cd409e0ca819118cd409641188250c89407e0878823104a0044007800d0236404a7e6c24d00e200ac01782e704a20d044ad8759052936fe7578011001e003415e801f063e36fc2374eaf8022003c00684550892113c22b898d125a0d644a08eaf1f96263a757c011001e003424b82bd003e25444a48031005e3f343e28aa51a3e3abc80ec97b1d0a1c8a757c011001e003426882bd003e0d144a889490042407475987890f0e207c6198eaf01d2087c1b94fcd892e3f3480f887510a9407e008800f001a218480f84971f9a0af400f895112921e0c42687e30b362a9480e897b164225fa810c5e11859407e24b8fcd2029407626883451292008480f4fcf8022003c00684970d76251c80e9021109a3f3c811cc9b0ef1408624b800f002200345e0898d1f9a1aec15e801f128e13441a2882512a225240108d1912de216c784878312f62d2422a844f08ae24b41ac894110c21f14552901f9d66207c386821f1d5d407635d88650022003c0068497057a007c4a3901d0f3e25ec3c184d1068a25444a4802108aa113c22b892d06b225045b387c5154a3334759881f0e1a1c2c257821f11114076008800f001a1aec4a3849710aa214c7e68fcf12ce1de422490178f86219a7ebc3d105693f3e00880730b6619942b14dbf8022003c00683ef07fe3f3a6c5c31912021f9224bc00d0022003c4c48fd7125a0d644a08fcb12de0af400f8dbf12a225240108843108a06543468409158a25fc24b86bb10c221943e387c508ae2a9224bc00d0022003c7eb892d1b7e3f2c4b788430d0a24ac34088250cf219dc0bb855f0146003c008800d057a007c6df8fd7125a0d644a08aaf131a362c0fa901710861a047e5896f0d0a24ac412867907ba0f641a2802d0056056c0a986f1092e043c2df839d0fc609343e18310a0371b145bf4d8b801a00440078fd7125a0d644a08fcb12de36fc421868512561a04412867902ee211420481950d1a208c1a2806f127e3e7c6c589510042177c08b8ad907363e647d28638a02f0034008800f1fae24b41ac89411f9625bc6df82bd003e210c342892b0d02209433c817707b221141f58aaf131a208c0378e9d127e3e7c073901703b204e408b8d8b9b16264a80cc32f0621405e25186f5062616fc3f5501590ea215a4b9c3f910891346268811112ae0034008800f0232264c0878823104a00b401581530c8a07d435d8fe889a313441a28011001e00341cd8fcb12de17942278457125a0d644a080e1018a184c1b98371030e0b2c1f58ad512a200440078021001a1a042bd8c3310ae22f44c4868502c913461a284d112ce) (ReplayFast.packedGroup 6 0x259c129802d00560044007800d005e0e3c1c883eb08e211bc0ec849b02a624fc1df811704c2264c693896f0022003c0068ffb125617847f84c798bc21a1430849838062257c05f896704a600b4008800f001a00bc1c7839107560fac497846f0642260c4abc877174519261ff836f0c070b1423740a3986e3332039c3eb07c501be468822a806302fc4b3800d001e00440378989080600c44ab8347005a00ac224839b021e31e2037c06f0d763fa2037c0bf12ce11240188957001a0044007806f13260d1c1b2802d005601cc436839b021e054c0ab81d9077211cc130849b1a0a17747f84073801a0044007806f132620b41a380bf12ce112465f86030062255c0068011001e01bc4c9802d0056054c0ab8b9b0c8a19240f585dd00e614740514073802202fc4b384490062255c1a3836500e6028417385631a320ee41308ff192a2252440f8b890732397c6668e83840e30da68cc3650022003c00683b5125e2e8c1ba892d128e1c0e15887808c0702fc3814071861e1182037c011001e003405f836500e201bc3018989087a00c44ab80bf12ce1124201802d00563a0c63cc15303b211c24bdc6851855180e008800d12f618b463c8d190c06094c57b4d1992f621b405f896708920044007800d0062255c3168ff1076a24bc34e8d191746323400f502d880611ba766c347088e046c1cd4e8584423b32623c4011cf5141e36285070c6925ee63c896f0022003c006862d0062255c1a380bf12ce25444a4802d005600844bd860308920e6c814810f0232046c0a981d908e211cc1f5840307fe126c4c4869d18ca21c442d801f0f0613445528ac5188e3a124bdc365017e00c44ab862d1fe20ee41308c7912de177c316803112ae0d1c4a88949005a00ac006902f12f6054c087812d1d063e641ce86370c7206b41f585a306de33340fd8c37965a09524bdc0bf12ce0044007800d03b225fc4bd892c92ff110461b497b83b202fc4b3897b07d640b24bdc03112ae07ac0ec8c7912de0d1c05f896704a601bc006903308e20e6c814847307fe046408d849b12f60f8c1f0817d18ca1a74372867710b61dd44bf497ba06602fc1298951129201bc008800f004201cc006846101420c1c1f3817d18ca1a7443886e50cee216c00f85650f0613447848aa512f6311c5625033817e11244b3502f817e259c018895706ca01c4037802d00560044007800d131210f42018e8302a60764816c44908e13a0e3168347017e259c1298011001e0034087812d03960e6c0e8844107c624b263cc011001e00343028c7913123e2434080bf1856259a4b1c757107500c60188681001a004400780bf12ce0d1c4b189891e5e40b24b1c00d0022003c05f896700621a041a38e8307d600b442b885b10e21e0c00f84491b160e6c7f98117132634944b780e706e6258c4a889491d5f21945c488ac92c7258c74240318022003c006803112de039c757800d001e004405f8967068e00c44b78f2f13121a74073812f0c2217742ef89930d9619e47cf8ffb905a2e6a797c403185100c6008800f001a00c40168f2f1ff63fa605f8fe89ff70044007800d0d7a349c4c94ff98bf224aa7c6c769076d3a0e1a38031005a18ac614896e9a330044007800d07d6100c4c48c2390da215a4b5c3eb06e1188e1a38c28892f0d1c611420990f620f205fc20904a600b401780bf12be104c1c8437b84be1d1205fc2090022003c006837b125e02fc4bd849713120d1c4a88949006200440078021001a00bc72f87210e961d1c391896b003e1e0c8088843108a1a0420586230f8a24045528ac50d121a344958d19131d125e008800f001a24bc05f897b1d0a3a0a05fc3c10022003c00680bf1312106424b890f11de00340078011131208941a3846506e60dbc0c8840f00ca0b1c167827318fe251c008800f001a21d46dd801f0fd62d1c29385c4892f00340078011131208941a3894900420dcc1b78497200a1bf437d888101c231e226fc5a10cc1125e0c8800d001e00444c4846512a200843c182cf081e23d46c88787130621cc42a40bf844a0d1c1e0846512a200847d4837306de102c4ad8ac51866226c47488bd11f6397c05f80e701ba058424b8819200a1c3c3c284af09be37fc24d83269cbf115c1cd81bf10c9256e3c78c7f0af6210a05fc225068e0dbc2058373078222f44ad80bf097302ec0b040bf9f5200841a3836f08162544421878f113622cc1b980bf1cbe3fea05fc951006200b4008800f004200344c780ed017e12e4797c92b0d323ba24adc957044a0d1c1b7840b07d60dcc7d4825312a22524016802b0022003c010800d1082401463f86fd0df615ec4a38881158a02e41cd8f99087e2a941f083e30b2e0ac40fa80a30396054a24bc3471292008440f8fa70df6220408880dd01890dee7c6895b0412125c4b58681068e0044007800d06f624fc6128ff913060cec797897b1f5240b44a8894900421a34073837309b630cc10f8e5b0c253cbe1a3825300e200ac007802f0ebe3cbc3cb82950f060934422839907d610fc1f08305056d3fe61a38ff3184a1a044a88949004240447c4896f0d1a30a456288410c461f147fc501188123daa7f9c457022a0e6a311c9511292008443088630fc6070422a85c10b862b1a24bc6810eb200c40158011001e00342a18503092e145c4c944978c46))) (q (q (ReplayFast.packedGroup 6 0x24c048894f012a045c4e4815301b6046c08c90b709963cf429f85030c6a177c43089e10f8e1f140818aa51dd640fc44250b781b6024c0488095216e184c4f081031dd6089485550b7931602944a788190bd2218438787c70f8a087455450b5964a332485989ed016a02bc03685450a8e140c25e84ff0c6a18ec40e810f10ca42d470189c8a16b02c40578093012202540a9815901b6040c7758373044a11244e683af13b142ce05a80b117c942c60ac815b018e04b2592c0b5015e1d2c59285450a8e278428184cb215f177c05a80b10c6a1aec37886810c1d42b60818624a1571c3c40d8372a1531e8427687790b721322853c33b101d41b63a6906ca14b10b455b4631903a18c27adcaa31eb5428e0d38c072143006c084509f85661dfa84bc38f0716069484b509d86b20e2c84dc41b083a01ea84cc35b071e0e2c38f8721034a164484bc2e300f52b263b882e11592355a84ac2b107c20c3c3bd509385da3dca848c843108e1e2c1fe8c32a11f208c1f183e903520b5403d508d87560eb4028508b882e05c40d54e558b2606a403d45ed8bda3952844c19702f9421e3e886d10b79421684286b31a762eb421088549c2b198432c81b903123852842c85710a6108c5d650838bc2207a840cab70862215a83fc6290e360e4283ec5d90ddd41ee3a9907984b61cf283bc78f18b141d64158ffca0e71a64692507190c62e244a882ef154941be1ae882306b636e41ac8def0b0e12fc261873b0e8a097c66d906d8ea61f02835c5d910fa1be2834c029004e1c4a833c03106a22222831c7051d252f7e2278ab307321f0c5ef506181fa04140be4fd18be63f4460e50519392005400b8013127d413e1a38398a0970e3c0668d349f7f0c7c5634f3d89563cf2006c00d1f7d3f060068fc09f8700347e14693801a1a4a7c7c00d1f1d2db60068b6c9f9300347e44883801a220a712c00d1c492dde0068b76921300344844d49801a352275fc00d1d7d302e0068c0a97f700345fd4e77801a39da6f1c00d1bc537f60068dfc9beb00346fa4e09801a382204cc00d013137ce0068df2812f003404b403f801a00fa04dc00d0135010600680409bd700346f54043801a010a6dcc00d1b71225e00688969a7b003469e47b9801a1ee269dc00d1a75355e0068d5684fb003413e4d35801a34d260dc00d183530260068c08975b00345d64b65801a2d925ffc00d17fd266e006899a967f003459f4ad1801a2b42578c00d15e12c060068b0080f7003403d4acb801a2b2a55bc00d156d2b3e0068ace9f9706a40ce83e49623208c58849538b2213ea428c00d1f9624a4825800d1f96209442886210b22413c27d84cb0c4a24e43c18043007a04140d2894110ae254c2a28c7f0eb224ba4a9d04f12721b844a9504fa0a23f2a4a9c00d0e0220944288fcb1252254c4a38ab70f4a13ec314800d007e208c41280430c96264c42881990cf224ac82b8fd78d7a21824a9c947001a208c412804310a23f2c3c1804112a6250431084cb18fe24bc3ac874090a300347e58929109a214435b904e9f971ab4006809910b63f5c8318825013641843148fcb20cb160c2b14fd785aa3f5a831c85b19de41861f5834501b60e041b88940a0bf066c0bd505d8d5a314282dc2d30569415e006905aa0ab10a40d18856a09f220c4a35047833e128a7cdc19d02f92a662cd8f9a92a7003449487a71a7641544c68bd3089200343cf905712a61e6423287c320ba24a455b84310f4a1e9c02080430e8a1cfc410882d132625bc82790471256250c6f087590d76091433c8a9907214176006882306b224b4227886320b71f0c6dc5059871a0e441d58244a0af00343d38929156e21b400684311a76215a82ac9290dfd414e41687448dff003437f504fa09e24e4828c79f128d413e006801f0a4226344178041008600cc4928701208e24b42218cd708a221945c4896f0f861aec363892b011e1d1439f88db10421dbc33c826102ba0d3c70783cb209b080c12a504b956e251a824c6c7089a219a823c00d131a025c04c8929128e2adc230844916f625bc0b8892a9097100c4254abb89ba135455d50458f961cfa821c5d90ea215022d1c6390b4618da37fc8750dfd4106111821d157940fe10f834b06e540f608b8138a077039c71c50398fae182a817c24d205d40de35e8e52805b011c0168e6ea06b1fbc37a503387fe089c1bb502f8636088c1364ffb89b633fa7f8c6c310c93fa620580e306ed3e26342860e9a33179c68c4e39844a308440d8b069a4f133c37d870e9a331af431b4d058ba220322e3cb470b8d2e8e2268ac692df1af443249678bbe18e24afc6770b761de24a8c1b3036a21924a4c4cd0c2523ae0f686f0817f0bd405f4253840a07ec1b740bf85d611ba018c3530bca207a017cb2d11d500b629685990b8d00ae6b383908043133455e401189b638e4617400f821e33c2006c03112be094c016802f07220fac006800f002200ac1a7892d17462624423803112be094c016802f07220fac006800f002200c44af802b069e24b45d189890d023e244b7868d0d1e02fc4b3844912a22524010884510c62e24432847108de0bbc0da82c9158d2e8e129802d005e261620f83909307045c1cf402b817e259c224802a90d71a14423449b90d62e8a015c02b13062612015c82f0736043c018895f017e) (ReplayFast.packedGroup 6 0x278403489dd131602c405a86f1012a024462186d90be23b3c5f286bb015e01ac03687db0f82145c6eb88610ac632124ecc78315d127560c7847093a32d24378406980d227544c580b50162400437849cd905617c467a406980d2262c05a80b112532d9c3784093880631ca034c9f117ca27ec05289e113b211944c58093012224a43c18aaf108a27441f5835900d227946928461188641841f149298f86340c05289e1125214843bc8f5b131602944e64d039a0602944f087c31252262c04a87971886268c3104d0393b211946814929812a01b42f985f70bea158c57e89289a071f0c627898b014a27845f280b50162024404a887f10521bc468986d90be633bc3108827019631246814d138162262c05a86f1014a27842f886cb1a25276662789d910fa262c05289e1016a02c403489e50be21bc462186bb10c220b43e189f11bbe2754689cd13104d371634586891589344e4c580a513c22f9404a806d1b9a0d843108929189313bc6e249c98f06359a4c5c0a51a262782052c0a5016a02c40498091012a177c2f089e5189239a24a7c86510cf06f431b40a5a18e42fc4ec89c917ca27ec05a80b1015e024c0488095189e21f44fa806918921bc462186bb1c461a1430880db02b6262c05280930122253c04a83a51dd60d1c72f884720221964430886708163942863cbe513f61a344218be513f642fc4ec878b13ea21f462750c5880e430e347884697af077c5eb8862a1831a3426b860ea17f02d4058806918922f0437850bd919242ee0ef84729f7f0c647df50b981d6077c0da8edaa16f196442185490f061de241bc749106d312e62584e0a16b118410883e8a16717fc41350af868e32e27efc5c50fd52f1e3e38bc69ed710147b54f5381ce0dda763c5a71d8d2b863008ae09e0708e41c84ba1808e2e824e4c069139231244f28be513f6262c05a80b1014a024c048894f012a1bc435d86cb1c461a142f0861101ca183c43588431e8a196443088650ade0b3c0dc85a11fbd39a671186cb0de1340e1af892899db0fcc4224ce782120e4266ac40508dd31a62cd85a70fc52f9605a80b11a06313c5f28c6899931c3440d8cb988922b7264cc5610ced31a643a8c88988702d405886f10d9601a44f24be1859211ba5bfc7830fbe216c592c3eb08dd2b9e0bc83e691f3102c47c837695531a1442149ed82f219f24e6c62113c118c66d4825e8bd3034c573452386963c0a034c0690c621d1c4fa874d139a148c08785e913ba262c05880af014a253c08b811b023227240ac815301b627b45928f4f16fe219c5544b258a46043c05780b1022e27240a980db21661a046898c6713c1219e22a87c710cd27b60498091012a0d441278d3113b20e947818eea85f711543e3831704a20bea318c523021e02c40578093012202544f68cc9216618c440e8117177e27244ec815902a60e941d780db19723baa318c9ed199242cc2f489dd0a46219443082f9037a262c0528507154a262c4a780b382320e5467340698bd22774291862d012a01a44f68cc9216602cc4f088610f8618c428f85f517c118c6859810f016202bc049806d0e7e1cec410862109f6045c5df801d1392276412f83af02b102ce08780b1015e177c26d8b2480d317a44ee852313160294049894f0c6227ec03490b310ca218421f81bd0f860be40598783108a210c1f58195188627842ef868d0a0e18d45528503158a1cfc20483fb080a27444ea89d91b5235dc12f4c439886317e2fa8eca988742cc31680950a3e1cfc39d88210c4a045c6ef89c913aa03dc6d48928816718b404a89f101661c7438f84ef0a3e1cfc39d820b104224a431280f718bd02ce0368f530e3901a631889fb0a46262c05a80b3014a253c3408843108e1e0c167806910ca21840de87c305f220444fa87c51a261e2c55289e1204e2b12034c63113f6148c34088430f0601a4319869913c242bc5f1c4cb0e3918c666a85e90a46043c31680930122025438e871f099608643188eeb17c62784277851f1886036c30f8c6906ed310e0498091012a39a471180690d7a1894430882118852f8e05880af0bbe184c06d80e719d918c638f871d0996043c05880af047218c44f085df164b184c06d815318bd18c627789290bee03f43128e6900d1148e31889e10a46177c0498091012a18dc68c90b31c461a04664869d0c1e27ec2658be3108518c66898523216618dc31d886110ca36c412686308a47326429189e11a26188485985dd0c6d148e592874713ea1d344e685e913ba262c05280930122253c04a85df0c6e346431c85a30d8e42cc71186810d3a183c4fd84d70a46211c42182cf204e2b147188aa49933132c64c90b713c2183c34090b4a16f326468990b5a16618da64cc093012202542ef85e713c2388c64c86992165326659285df13c213bc0488093012a179c71187150e8e1d342f489dd10c21f0c4f8877b19de273406d8c9913923cf6023813a9933024c0488095020603dc775814112520acc4ea4b258bd201b44f68cc9216621843e1863718ee177440c89e113e2188426584fb19322a8a2f4c98b016a02bc4a78521164a27b466490b3216a1d643a889cd13ea3cf431d863710c2140c40c85eb0bd21f1429f85090996240c387821d11093cf659290b5021e1d444fa8759139a332485989ed131602d405880af014a)) (q (ReplayFast.packedGroup 6 0x45f41f0518f90b64636211918b884201ea8c4c79f14fd46162f8918514fd37ee03d8b6d1bf546162f885f314f62a048448a7d0bee17d44c989e3135a25c441288210566461421f8863171221943e187c70d862bf43bd8d1f0f063f243cf87a103022a0c899884510861d14344824d04b230cc6e68a1ea30b264c15983e107d20fac0cd817d1f92027c84f90650e4645fe10c8239194e28ca844c5f10bee17d44c9870122fe4224540918507d629fc8c387c310c6112452a84191aca2a0a8c3cafd0ef62b3c17185870f8146162f885f30bee17d44c9882510420f9c1f081cd087e05f4431807700ea1f0c53f8afd0ef644cc3e08df70dfe1182844c5f10be645fc2fb8825210a2a0c8c283eb1f360f9c1f081cd087e422443188650f861aec53f88010ef546164228a7f0f06460e3e5877aa303132c315517f8be217dc2fa917d1325328e1c58ca3072142164389084a2fb0acc53f517b90c62e246134be1859e2f82301c2cb0c0545e61a8824f1a6145de15383e0a14b0f6c89b406980d24292564c069159139560348e54a11b01a4846508f80d2423a84bc069212d4276034909ca10b01a4842509980d2426237fc0690dfd0036034800c9f8301a47e04fc380d23f0a349c0690d252db60348b6c9e3b01a478e4fc980d23f22441c069110538960348e2496ef01a45bb490980d224226a4c0691a913afe0348ebe9a9701a46a54bfb80d22fea6f1c0691bc537f60348dfc9beb01a46fa4e0980d238226f9c0691be500560348014802701a4009401780d2005a69ec0691a791ee603487b89a7701a469d4d5780d2355a13ec06904f9346e0348d1a983701a460d4c0980d230225d6c06917592d960348b6497ff01a45ff499b80d2266a59fc069167d2b460348ad095e301a45784b0180d22c02028c06900a1014e034805295eb01a457a407b80d201ea565c06915952ade0348ab6959f01a45675175859e40727cdc3e707c207347cd51738bbe207a8b8c7510fa2145439f516f92de2a2a8b6c0691cee004c00b801500861cfa8b5c0690d4a1a8403d5169820606840d18fc7104a18928b3c2df049145960cd817ca2c701a47e1885522c30b841c8515f8b22164c314515d80d208fc7d887210b22425a8adc44914b945664109134a2af1bcc37b858b0bb5426e034909aa2ab0b7c8a9c1a90871454617182e10725028e55984511bbe169c227834f1c1e397c051514f81fe0e946e9514d88822cba8a5c069156e1dea81ac7ed20693b7603480171db945268a386450be217f40845147818e049a292c1d50a49451641191438e821cec8a0c30d04bd44fe03486ab0d5e01ea89ec6a10cf944ee3bf877906120ad289cc069002a004c00b892ca26f0c1c15a508180d242044294c0b80d221bc605513580d213d4767871d0e42372c2c982e100f5258e414896295a70ec456951338b62130c2b15131803a157415b512f80d2156403d869f02d619e2896c8290eae1cf258ec759163944ae1b0835f128143a60e590e890031bcc40086f0a25328d42af8a38a10f14742e89086a24f067c0fb51258e8e1cf2891c4db0a5144863a5873ca23f05c41f3511d85561dea88dc5130c85446643e90a6a22f23544665115880a0c7c23751138b86136429451119866226c68f88d1133e362a887c1f50ded2cbe1f9834f16e633b47b68e0f078a0f0c2bf8189186602fc1018b2e8973197c32c81bb097144363b58816a217075437a510980d2203c40683390bae34ec59f885c824b049404b510783a203621d0c44f069e0e82882c11f012d440e2ed86eea20307b437950ff85a20cf287ec0690dc607cc13e8812a1f7096414b50f9887e129287bc2df07c143d643288610cb20be42d08c26a1e73f8439e50f1869e28aa877ca49044a285a876c67f0cee06740bd50eb949a1e1452450e9819e05ea7c7c06900263e3a873c1230c8943961d984a0a1c701a400a801700262622870c5430a8a162427f50df8f061de46e850dd861a39de0348e769ed309ac7b44bdf869e2f7a1bac26106e93ab63a48eaca15301a40cc807a9ed300dc7b44d6f815a35ba833c81b20cd410601390409577009c55d507b86923e8a0a0c365028139760138e5c8a9f153c85450138692404a756cf0d1d593e0e3d58f829be316ec6f84f9d8fa641ea54cc0ad15313d1e01d8f9c9d5320b475442c385863d1a755c3051d55416e106905a9f3f033c7cf50db80d20054009801713192fbe5f790d980d2004c00b80151b712e9e0348ba69cef005473b50d78832215a86ac21909961c92869c44f1c1d34d600c82391a6943462018ca6a19f0d7c41350cd8be2209a865c0dd06e54326849806aa18f086465350bf898e158a083c019020d3d6e00d817a80e710fc0394e6982060ea41c74e5187460e2a6ebc449209d373616582c704d9344e109825e9a07097c644c213104d3216105825e974b1d245d24c739d1e316e134853091e70834122441191e61042627c2190c2e036c1c94c4385661dea5f2c11907392e7e081839093f7006408549f58882316a4f8c3a902062ea24f2c11502792786202884493bb1bf40fd870c93170b2c56340b5868e2b72058ce1f173e041a057c01b020d02961058244812b1e2461940918bfa209a036c79910a501ae3e387e880d3262c05880b50de21aec627806913ea21f46444069814a) (ReplayFast.packedGroup 6 0x48b69168747249149361128a24a49310fc5a49248a4970e947e35249a45a49242f9801d0cee15443a884faa49348b43a3801d245a1d4427e52338142027c1c881091f421182916c35f245a48cc923c5f315ed49161d59184a46748b492287610d9a48ca922d22d003a48d63aa84fca45b0d7c9168719246a3f442f983db247e209a91ac6cd245a1d2c919c71906be007427c92330b0619ec1ed872b042d48b600e92351fa249142a886730b5213ec37786f1091248b2922d2350be6490e33b92418d76320a91fc72f042d48f63898a8ca46b1b3400e84ff0b1248d437786f1091221fa91dc6cd0ced48e63978826a46f283c53f8b7514e948d691a8551231d48d633d83cf10b548ce38c835f003a13e42c185890cf616f41ed92318e62085a917c53b0ddd48b62a8835f003a48b433c83cf10b621fc418c831104d48b62f984ff0ec2463c43f522b884601ea914c6cf244f071c37852078b1213e224ac099012e026c41f87db0fb214843e185f30d32218c430843f0d7619dc3bb85590bb61bbc43f8b410d3217cc6778199240e05ec24a81f507c20d647895225905a191a911c5771dbd447e84d911ea44307440e583e8a43f0c2c230521d8396033c096521b82b6310402a521990fa443a64cc5ff1931303611f83a30725266e43a8c0d13353e0643e8f80a42f16242c786f8a42b1e14386521386761d4c14c5211885e1ec442a498586b22612907c5f31fa2347433e520d91b218a2905cc6d0c1e178453d51a780f6468c8d35209846243ea903c6f10c4216242ed52058b1e468a901c5d90ded48063af915ca3ff209c1ad835d008547f606d815aa3f709648ee51f98e761d143a6825ea3ef1d348fac23315fd47ce1ae835b23c147c68f481030c4a163c69e8fc323df08ec1c951ed82463e3a8f5c0a3215947a60818ee6a3cf1d3439e51358e9644d28f2c6dd0c41478e1978290a3c3146c02151dfa1ba1d028eec74d0e81476e28d8744a3b30c0440951d78b7607541878014a3ab180c18d82729d83077476051d38fae1f547c751d18fa21f4c7c751cf91a2226a8e6c51b0a3a004c02151cb802e004c00a8992a393069c08451c780a215128e2c0a30c49470e03d84f70c41470603b819f237946fe0d081a9237b176c37851bb808e09ba8dcc2d9067d46de2d5851ea36b44fc31251b384720e3a8d8c51313d146be02a8156a25f1b3c89751ad866220428d5c213041e0a528d4c3b1093e128419a81a300f53ac68158eb0a34f03fc1c651a58d0a197a8d1c427084a01ea8d0cd251e9606942c8807aa05b40b433c51178be63074816c67702e2156403d40bf880602fc237836f0c92098c12a911704553c1e201902d08e22abc61582c920e2063c783519f8842209442a82d71f36035c1f3519d8f0226ac755519b9056337255ec4210c9d072637c81c90ddd0ae616a82b886af0f2c1e3835506ae0ff41fd8abca3332ed417085930f75465e1198720a32b21bc71251918f421d2471a873d226608443c051898e921c728c2c231071545fe42b88530f5e3f0a71bc73d1c6e1d02868c87b1071417611c8722900f0fcc2218b7319da11c423786890d162f845629070814717c405188071b8b29144f189ad15660d3c2278e5f120245ea051c5f101462a0c4038a450be629ec4f189ad12e221662288dc510b238763e286c110c121662298f6d10b2347c8484dc588a23db44328b890d86347c5528dc5212118661578014814717c44128e1d0c322954051842921a1028e2f88807148a41742fb85f5132628cc54081f913c626b41ba80a28c3317c44038a450886186453e905d150217cc53d85f70bea264c0fc89e3135a25c42ee8e5308a22e243618d1f154a23141a780a30736207c1908eb308e60af408881dea1a346541c8861b10b62adc53f4e1d8be2201c522821921a228cc70e8c3514a9387635685f121a2201c52290151466086470e50d18be217dc2fa8993046a34f48688a5522fb21d45da50d18be217dc2fa89930462287c11a8d3d0432186453e905d1502201c52285f314f6278c4d689710642110c72986c30d821144431846f057a347c5bf83ef18661fac2ba8712a0bb17c482e879914fd37ee4128235085e0e4230cc5f1100e29142fb85f51326186411c8a33043208dc69e91891c3a216a30cc5f11bf6462442d86190e4542263a2873d0e96147a6fdc5f1100e29147008a331bf610b452a83eb069217dc2fa8993104a422410b829d08860f0a6fdc5f11c0228cc4038a450bee17d44c988251bf60b54215821714aa42261268441209d3806700842f086237ea700c8250722465430d8dfd96da216a403c5f1211229f48c290d107d6201c21f83cd10c642143e18a83108a1e0c3bd8a7e900f17c48448a7d230a43442fb85f513262094403819b22fa0fa2403c5f1211229f48c290d107d617cc2fb85f5132620946fe83e9210a05f47008a830386211c340917f16021bc440386f2a1a317c42fb85f5132617cc41290d123220f846fec20d054e37f28c8d17d07ce07340be50d18be217dc2fa8993104a01d48c8843f10ca1aec842913f150645f41f381cd032e465c10c82391466466400a845921a229528ccc0a10ba21bd443e8460a32f209410b830b232e00528c8c5f10bee17d44c988252321465e2e886f0a32b20940828390a327105c20a807aa323))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180441093050d761b3c36692a324ee4c9664d8df6a64708ec1c553218d963372972d2e5241e4c0c312531f8d9a005298ec38f072249b4247848d0df14c6e2248a3ea63307b4835531787f20f2298ac647018e37aa989c6190ef54c463678c1ca60f4c1c985c75126154c3e03d82b501f60262986c677260619f2985cf5d0f961de2984d259072143c61a390f0a60f4bec2f98601180613fc939843700ee4bfc982c67b1f6a05ea981c1cf24b14c063e9833324c14bee97d92ff8d7637927f7c44f149d341e0ad8d071fdd4bf61a7844f1a9e2acc7768e5f1dee2e241fe8901006e2b1a97dd2330cee4b9421b52d5a5aa292297ccf5d09f6163c33b52f5949e110c52f52f39496110c52d52ed844a28f2974c01302f54b9633b9289013e347296ac44114b14b163aa8500a5731b342de52338b1e1a6427f4bd186b24b9223bd2d525d213bc274871908ee17fc96292b9097a12fc5e8858f09964bcc00d812d0d3e01ec2ff874d00aa4bd497b801708c21b3497c867f0b7e0f6c1ec82e5246611fc92a92eca5f31b3433f85bd07b24ab297bc30706020b9297ac43f079e2d2433f52f38d9619fc1ec8cc4a5d311dc96a92c517a21a6497452c5897e17fc3bf926515460f6c33f81d525894ba65e8869d25d14bc653a8c6d14fd4ba623b92d50bfe4ae45e8858f24e64ba425e84bf0996490434f807b0bfe19fc1ec83cf07b64bc422c8017255a16f2978c46106020b9410c925f24794bbe4168642a5d34ba434c8bd0a5db28945348e6f141d4bae155877ea5d32f442c787510a014b565e8869925a94ae60ea92b8a5cf20b4413836106be37aa972c35f048d4b8e54192e1947a02d450952ab86b24aaa96acbd125aa300a96fc2a7128d4ac60e88f8ea48720741cd4df1947230ac52d447797a211dc93292b1003a490c6f881d5002d4b765b98a52a48717fc92152db98da263a96cc8271bba0d7404b5243803615849214bff90de2ffa23bd24108ed4b5e34f807aa5632f4434c8bd125624b563a58c06a5a729e42ef8a82a577208c1ad835d1bd511de5e88477003617fc95d52d189024a640a08c6d14614b3e3e19052a59b069c0d4839088ef2f4434c8476a4af027c92b52cb948a045c50052c7a346303223bd2b10e322f44603853b0eca1d7423b44819486492430744778b1e117423b8481251e468c1c580cb2595120624084830ded11de22e928f08ee4b1c965c35b128d4b26521814114614b1e1ae8476a58b16ec00b4afb85522bec00a52c387f20fcc51652c181b2025a95fca4916e62962958cbd10d324ac295ed1a30719476618791d8a4f7005c00a927aa57712fc92152b9813e073468e867ea56f21bc5cc5279867249e295acc6d14e54ac621f8b4925614ace6998846a5632f4460185ff086e006c921d2430cfd4abe37b84811071497653c8c6d1505490e0ce81cd02f52f4621f924317a249745a485f3222e307415583d90ef64ab63938826879b3c242108423079a01ec935c5830efd4976920924324d62f4492e874b25414aae84d8390a4d749049358bd12486445c155877b255310fc67c526b97a2490c21f84371692497633d83db0efd2f465e8926b2486499423152298bb61bd25e8d241248649749329229087e3264953853b0eca13cc3ae92ab17a224bc00f92a91e12493c1f58c8d13192f463008bd100254aae0e680970c0219e2954c43f131224b437886ef03b212244c683f308e14a9e95092a909f149769539229248649749358462a51317cc9448678a54f4994921525d886e497495392ab24fa37c433b52ab886e005c27f92a980f244ea953c30f0ef1490e9149243087e2d2493fcae124fe4a96570928d0ced4a4e00985b304a527b64a382538c0227b205fc253017d32968d1835d1949490e94984630142347492152a38fb2436280fc483203d4a862c184bf09f14a7e874867aa53b468c1c8529b949e050451e5299948a050451952979daa255294ad249148a2b645005293813e347492e529186920fb41e2528f94720504525528d9a3a12fc04d50efa1de28aa945c5f3251219ea29ac535250d3e8e5268fa314754a2692c8624a50f12f428f528588063232941c3a907194a06366801686f71d5c414837aa4ff17fc4a3527d8bfe180404d527b8026251a93cc8731025490e9149277248549660649258a4ef17fc3008098a4eb37444224dc189fa140400d8dc0a4e714ec2c48500a4e31624409526d80ee01e421c522d8a6a12f427e5229a45a48a4935801524ca49b2937ca59080628da936d2290be648b468e9242a4d707540e68c1ca4b70c8452c5229a45a0074914925b0e32499c00a817703aa19ec68e855924d31d2c27c526786be0c2c931c2ad042d496e914922d003a10fc21b84fd0a6a2d2492d525f9ba22a5292dc67b0cee05dc4108015061e37da914d22d24be14ec931871924b6347493292290029499618783070ef5496e21f925b169219ec0b58015174e0c1c10b88250ced498e916925f0a6a007427f843724ba01dc00c801502f60c3c33e88211bed498643e8812a4bf007427e84f90e3201dc2c1925ba4b649760ea81cd0cf5496e00c8015174e05ec183867d104a085a92cc19902f548b604f922d24af02842314bc386922f0a92ac15702b2067c085525394ee177c54052518bbe29fa927cb3f10b5492652285df1485) (ReplayFast.packedGroup 6 0x1d1c30085f9104a0a94265909f25d2318c29a86cd0de244f60fa913ca4634954412867b0b7a0f549185255904a1cac2dd821707aa19ea8d7c5f305f618043a584f900ee042c3a685dd054a132c42d841924aa263c4a0803f0c260ee407391af127d4956152885b0be61d2c27c858925421d1c38c8601104a427c97485350d9a19ec1ea82170e621cac95c4d99931e250401f861301ce24fc0a981f507724952601c2b307d10bee152847706b20bec601858f0c3e45ac84d8d992555300e15282fb0be6300c9a8c35915ed4b7e1ac841324954a365348a7f141e4a3451252338892296a603cbbf14b5300e17d85f30c4a03f408280db215a0a9423b8c0718061d443a98f5d09f64be478b928b0b1248cc4a1893f125e264c946c1171e7948ce3669353002a202419981c8980711dc15282fb177617cc3128c0701fa300c7ae876f25f23c5c36692331286262400f84950ef2251a919c359046209649314c038be6189407e810506b213c46014c0781fa04141ac84f71807426c03d928d07c10bee152847705f6163c6018c0721362e140bc92de85f74d4427e875505f548be04f809d02ee4a9c3ec83e904221d121a1c2190e250bee9a884fd09fe01e403b82a5177611dc919825306b24ba417d834308260f849178099056d48be1ac841307c2094c1068ce686871d643a8834310fe48bc366894726a70d6400a825d055a0c441f487270ce2209a17dc2a508ee48cc974928b09fa1d643a884ff0ada094c5dd84cb1b12427c81c91cb0ef21dfc4c7892f006623dc492801f1312177c3e1829d266e2e0417d8d4526a54ba60bb92e8a6a31d2438c82a508ee48cc1298bbb06b21d2c27c80770b12339c63145358bf21c6429a933c98c71c64736887f054a094c63186ef269e1aec366853520464cf4413872f24c62f044c65263a4c6005299ec821266a4cf49514ce786b2104c7d08ce6a5bf1c641ac84f321364aac1f08b8521524a3615592dea4670d642c1843721361c641f08b85255605e485482ab054e4a32152c2a526b617cc9a8923319de1d549aecf5d26194d6e152935124694d664368852a6af17cc986920f1a3a4d5604f9258a6a31d24152529fa53e19129a3c20f104d358e1908d62a6770e441c583ad02113ed6412867d1e2e0352152c2a51f6a1d2c34c8c06a667294c6368a54a5f7211c936d2c3267e28aa647c09725f50a967da874d0e8e49b4152885310b61d2c1f58875191e0fac9508a4b14b6394c35d867b02ba353a936cfb50e9a1d1c152874b10b60fac429887524da323e27b8fc3261e4ccc6478a16a6670504516931d9fda2852936d2a10ef21f0c5598a17149a323e6478a3e854b3ed43a382a48933063c23a42a5a4da0a9424c8fb4a51717e43658676994b0e3c245839098c721fc36586ee89334c743a6874b26661c6494792ff09ee32948d185f325164cec63185a9251a1bc41ad849907154c763a692ff0e321d2c27c858900ee4a8433d925901aa4c74947534181b60e42999c74b26654cee99d86eea6674ccc27b8ff7268e4cee2ed85a925154cce27c858926ad449e89386f2a61f29340a08a3a819f033c01f526d9f6a1d1c93652e98d9e19ea5a8c5f916a14a9e4108f16a4db0a9404f8d1d24da17cc78b526d813e3474936935509f149b629d93410a76027c68e9350854b3ed43a38fb50e3249b43a58d89254e13dc9ac82a51b1217cc41192e921b24c3c31252e98fae1ca45ef9138854b36242ed93570be6209c393877b26260a949998c1c854b4cec03d82a525d14d667da8d890e964a9c27b85db26ae36242ed9340a6af3fdc9a352a7a54213e495393558b124d049a853539e762b1a9a8c87f269f1b3c33d81c30de94d360808624a69701ec9a4c10123694d1e43f86ee92bf157c4af42a5854a4bf619582e4a4db3ed4936874b0e9a3624265934b0c0a17cc27b91a321e24a6c59b92fd183a1aec9a48624a5fb0fac42388450afe43c4326815d1da24d1c0c9837125fa28aa9a5c4f9254e16249a05349834a10ec16a8c9b0ef54d1e42288470afe3b7c3c682cd194e28ea9a1c19b01a949b67da926d086a1d2c6c484f90be64d1c411835b06ba4b649a153478be6209c393877b05aa4d1603d810523694d0e04c92faa477157c91d53418d9e23aa0dcc3c30372058a770c7e905921f8a1e4c3c91dc20f1299fc403147d4bee00a913921c6436c00f88f7124a4532451c19b11452cbe4ef896d148629dc52992fb165d4cf64128df924ed411e0d29046a67701d40b7809905694a9e95092a7260e005299cd1cf04514cde30981930c1d496e92d8a22a66b43646fb8db8a663377c94a40c7818e00fa97dc44114a548de1df8c0ea27b48dc51c4fb5a5f63ed42f98601180613fc939843700ee01e43bc877f227644f4982c6cf26094c9e1d1838ea27b05ec30c85bb0cf53ed6919913d0d9e4be433c853b1f694c3e983855926261dec152930ea60f1de4184877ea27b4bec99886cd260e48cc993913d0ede13c4999d333200244e2999c7d726261dec152930f0c494cc69198677251210da997cab31491095e12b8216a65b08bc10b417582ea025a995c78512e54ca68a68a58a27b1d646c493271eba13ec97c8779227a01dc3eb81cf25d14c9e6c48c0309fe10dc03c877f1e2e186489d52fba60e4bec2f98c0309fe49cc21b922d00ee)) (q (ReplayFast.packedGroup 6 0x4c1c9564253816211dc15282530b1e125493484fe892b199c8b584951f6e0d844a3449586be0a9c1f442538162163c23b8667054a423c33286630d02132c91c825306c21dfc6f582ab132645ac96d42538b1e199c8478663104d02c612985ff097e19dc0588253097e0bec24a92c1255a12fc2ff87490eaa02746e052c18bfe4b92956c6cd0d9e005a940c35908260e9c94040b184a617fc25f8f170d9a005c17d8477092a19f40b880b113d94a965469293a52628e229ac30305fe3b0a058c757016214d2949cc7f14494a061f082fd093d14d629a801d00364a041ac841319ce0f841698244a50314d43aa850110f6485c0fa9273951a29a45128a3914ea40ec50745358e3213b48c9853500f502c643d801b09d6189405882a300f549c619984a29b83370433e40b1a32602c441183e0892b094c25f85ff092a19da92ad1a320be0e441c5816b074a042282fd05f2611462e1f68a5aa2ef15fc4224c3d987a281a24ac253097e125417d92fe9b2f34cc4224d139462089450e4c7590b613ac8c5449584a612fc24a82fb18ea10644f64c7590b612524afc1171ae9125612984bf05f617fc33e8f170d7612544af8c0697a3426c1f0495f82e2257c36680170bfe11dc5e883d307aa464c272876f104e096c197872706212f46265817112be365c366801705ce29d423b8bd100f615b4272876f065e1b2c68983a318e9344e54a925f14fe21145bc85df204e2e046a28a391da23a6c9764bd19a260a8c29a8bd107c1365e0b8895f152a497c6b3817109d601ec4af84e70ede11dc4f68d13866a1b3400b8535051a31d66cb849e92bf1c64276807b0d76301c9408809882a14d615192fc892b094c25f82fb0bfe3c5c33e86bb092a202429a83eb0ea61d1c89e48098ea61d443a3880902e21aec00e801b08ee257c1ac83e118ea01e4275824519ce301a688cbbf14b131d603d850105a60a8c00b92ab0daa036c081928c92bf257c27580550d7621f436586e5077242c45df8a5514a631d4501495f803a091c03d895f05c927b635d8c0692bf0a8c940449584a612fc17d85ff0cfa05c478b86bb08ee1d4c4af8359092a14d62098c06892b0f8429a82fd092914d600e8535056d257e12985ff097e3c5c33e817105f61d1c3a9847724e6007412384bd12be01ec2c489ed0fa6204c17e82ff07c2208c3a249ed803a005c15b825f07c2208c99e495f8a6a0cb424a82e48a6b005c29a82d107c2208c689933c8a6b16b42dd8812892b0a8c184927100f50bee2ff8f1712be4c1c00b425384a614d415282fb092a2bac57b4495854a14d412982fb1a2239ac33e83d315ed0bee6888535054a11dc17d92a5092a0d7c8bb42fb9cd63c5c17d835f13d9344615282530a6a4954949867d105234443bf52938eaa3d7292ac74904a548e684f86731805361e1af8d86a04701ec0d2862498070d7c60149ed87c20ab498f44958cee19e42c1817100f50bee73589ec84a70a9423b82531b1240e424a930b05f60d7c1598015193705dc1f442fb84a614d4152847705f6326c35d923910461c9c42d8abd0ef2108c2c1807a993714d4152902d0842216a17dc253092a14d417d87591eba4be43bc893f8d76326a17dc253092a0a9429a82fb08ee132c49f86bb24aa208c39390230ef6160c21b8673055601ec31281a507c5495635d9238a35f0d84413493f95c246ba24ac2530a6a0a9423b849506be4ab470444958a6a094c15290390e961d3402a8d8905f6125478488530832108421183b9205a01ec35d86e50d961b3c27b9293239642c44c78c75127d125629a8253054a40e46c48477092a1aec81185830ce648e441183e307d20b5403d8417034a49540e992c0a4ab1aec91fcbbf21b548e64138361245f415c43044958a6a094c15287470e962b8433b902d003e250c4c492a1055612543bd42538a6a0a9417d922f24721d443a984fd1eba13ec907825300f2092c4a3835f24aa216c41383d5247d495629a922f054a48e43a892f91eba3c5c17d875304a6251c27d807904960d7c92a85970d7615b44328a3913de26e44be8a95227a115c22a840b25db1024563527387d644f291cd22f0a6a0a9423b9273241e05dc0bc894724721d6497692f8a67b16dc2dd8744a5db09641af86cd002a49541568289255a0c4291cc35f241e05c43b784f100f60a9c1f082df24724932939d22f0a6a0a9417d84ff09fa10dc03c875904a63c5c33b824b128e1b34931c35f24ab498c91ac25d002948be29a82a50e321d1c91a920f09ee05dc0bc817100f648c4413872f245e49361538216a45f48c404d922ea46b1d2c15285350e8e1c6495082531e2e19dc91886cd245d48c6411835f1b3148be413872f24c6251a29ac5f30a6a48b63a49234a27b28e4546924d194d25069768a288a6b17cc29a84ff00f248b421b927309fa180415282fb0ea21d64125913d10b60fac974922f1b12427c81c8edd128224e41128ca6a45f4ba430088211b324cf43669230a27b14d42f984ff00f20bec27e875904961d44916843724e618041528477099644f484f91af928224e44c4801f125e1e1463f513d8c0220944108d99245e4cf42fc85f30d9a1bc4377913d10fd366604c809b012e4a8a631c87d0ddd14d630085f30bba0bec265874d0e96015427c80770216366417d91af0be61d2c27c85892542) (ReplayFast.packedGroup 6 0x44aa832c4bf20c939561718e54a8c302a40558474a8bf1e7c38f52b58f2e4ad2a2eca6f14a6314c5034d958b0e1eea690c69d287a319442982e318d634dc690843298ab36545374209874e08222f5c5eb18a9426611c9098a8b70ed441e5459a5421c72a2bc23915fd5156983905b0efd514e1da89aea8a30eb441d4e3d90f638f2629c34f18a5513e81d8a40a89b29cc5188d711439512e7768a2aa8930d3c40f544785be01eaa22c0c903320422a21c3b51075162e2c9858b102d51060738a0ea87f0b8442a4d2183360684690867b0b521bd2745c1a10de531ae632869d1d162cfc576858d269e31aaa1ec86d0d3a31944298fc30b0e16349a793f0a877050451b543982aa1bac41c53efa7de284aa1bc5930f8150d637794338b5250c62c085da9a6b0d6c69a542f818e303aa16c2d905b60e429f2c01327c9341e08183ad1a0d50ae10580409247248c50f54298036049aa13c44f1485509616c82df0945508e2eb91a2a8431ed411b8722a83f0904391541d949a285c6388a3ea83716d42b2541994fe2b7450753df8d464f7aa0bca4324921842446c19b00f50ba6237847105d206bc4465415807e1912a09c5590ef14e262bd9388a8230b5415a540f918e077aa06cfc90ee21a7c0b5867aa81743c41cc54098eee085aa03c23d1ce150164e9901ca807157c4d5443995960b5421c5401838e07440ac532992f227ac547932914914afe95f93ff9086211c875878507e629727eec013002a3f7449c53fd874608c41c953fb823630ea95ec3a325794fe61d1838ca7ef0cd424e53f5a1d6210a9f9ca4d19da29729f8c0770b2631aa9f7ca79150630c451e53ed8b0a19fa9f5c5510ced4fa613e92b4a7cf0fcc67683c30f063bea9f2c015002e24e29f1c1f30de94f861d784a4a2734b0c4224edd802644e47758edd1ae224e29efc5f30cf2496431442fb8ac20bea9eec82307194f6e41180ff250526ce2ff89b2a7b329545b98a44a7af048401f53d58362077a6f1d0d71bc54f4e9868ee8a7a32adc3548acf10ad483e789920ea79f0aac57353cd8d4e463442a53cb956629129e4c10119dd4f1e55b885aa5770ea407f81f1175148168f4920509ce4aea902d1e9215a481492553c58b7e1f8a9e1c5bf0de1246e033891b0d294f061598216a77f112478353bd833e06841c653bb904635b495d4d1b9a36214a9dcc87310ba129c0f78bac8ff7215c3fd885aa49b0d7c92653b786be0f9a73cc1d51cf14ed618383e2a7670b8484b4c6b8cee31ac33d53b184fa1f3c70653afa32611642514e619cc2207a9d6c01902114e761d1823b0521224e449939ca7570fb4237538ba3264e2a9d4c5a50b3a448a9d3d077103243029d2c36b0c254e8e19d83a310fa468c24f53978f3a4e5a9d0c1eb24b13d8e3c88f62a73f21f448e539d809214c2804c3af20114e6e2b089aaa5fb21f40f6891ca5bb4b74521510786c24bf48838012a23f0d6488f807aa73319a4975539788360cdc155823b05c938261af8e08a72b0d8497e4ba388962e8a88bd16b222d4e4e05480ab08e54e460098edca4574e2c55e922aa71f3f0c42d50fd8f9e0ccc22c90fd09454e3684d835927170f8c1f08171270d0bb674f886305da0bd413649e18f2227829c4c57f0e154e1e155807a99ab1a6c2ca49d5880e2754423431b863633529c2c57d1085430e20590c291e70b4c4794ba3a18a2e8a9c1c68f204e211a9c0c4dd0f1e1c2a901c87d03ea480a9bfc87110b94df60e1819703ed4dee34c907ca6f34b4437753778bae01ea568d37704822b44784537785be1e7c11c8fc30ab244ea9bacab314994dce347868d18654dc607f839293b325cc4ec8b08a6df1a04656536d87f20d241e1536b8be61a64856536994960fe451c53678892297a9b2c5f30c414d8e20a82d707c14d862f98b50a6bf2abc52d4c1da2d630729adc33306212b9e1b08ae6a6a72eec1208ad0a667426c1f1531f85564b5a985c5ff0cf219dc0b8855500f54c269688676a5fb05e45708fb725a14be60588722a5cb10546d4924c854b269c1528242a34f0e948d3460b8f9e182a96bd02d25a31a6c96b50f7a1ee090a95ac55f0f9a1de2938c45924e1497612092aaa4ab347c4738326a1d317cc0588b518d32188224acb8507ce0c1c15b448185be10f223bca7518ce29fa152c2df07c9094e3ec837a82f717fc00b81770cfd02c6058869d04a602c42c7868109023a1c23b82a5003617fc25f867f033a43a40bd8b51092a4c2c34c84cb24ba4b9465792b4892b163c74385ff097e19fc0ce90e9003605ec5a886810d32125223bc477090202c42c78e8704a61a04265843709fe17fc977869f25fa01ea240c0b10d321d1c3a6874b0e32094c058858f0d02132c95084f9003600742ff84bd0cfe067498490e902f6027c04e8b5124aa2a8c3938bdf090149563ec92d125f247e4411925496a320b45a8530980f617fc97592ef25e14bf697592f0a56b4ad453e52f9a4ba12045b99332a5db20943358fb6a5cb29dc929860ea5b7426c1ac933aa58b20ac32152c18dd2128a934c4a3093e07d41de4bd1a5560d641698bd0a4731d24962508f85aa1dfa6e0d19307c9264e4378bfa928f128c419849c8ccf0c2418290528cc7052424e449589964bc2129c47704a602c434084cb0d964bc223bc6990161094e12980b10cca))) (q (q (ReplayFast.packedGroup 6 0x14cc96894ac84a753bc085c669105253ec0854247a3c24b12085d3cd105219a46308d9902161d5c3a49351048e1edc92f898d15ee2a54129817707ba4a8c660930b0cee0b94261853484a720a46308d990eae1d249a88247279a1edc33f867909864b4412982a325ee0f924c6d3cd0cd20fac57b8aeb0d022fb2085c669279a20a4a7c94e326a231848f0804329e212f426185110d021a6c34f92d102f619fc085809d15ea461ca5487b7131a21ec40491932352091a4c6d3cd0f6e497c414873d06064b44151869f0d0253e49a8898d05ca091c90e91af108653428d7c3b528712636414873d0f8602749a893430902263418194bd05260ed4029518785464d4417f825b1c921edc12382e507d62fb64238a94931b497c53a886322b629fc3f2925b1a1a29a2334c829131a006400e86690eaa53bc2fc851f17da00543eb933497db26343348749235e0acc1af817707ce4aa48c34669931a46bc5f692a905660d7c41491af15ea05dc1f381c70bf2007457e873b0e7a461c334851f04161c849cac5330de146bea5394e097db53bc4c6d3cd105246bc3ab87490eaa2fb42ff86011b72007c4c487c319fa24be2ff8601012e24bc49c92770bf2209402a8d63131a4e2ca2d807918d609146d94beda35e1d543a48757279a20a481692d726a2176c03a9395279e042ca3694cd0fae474c5f68c6aa79f2b849e780131caa40e2a66d46d0f861f5c87190db002e4e447ee8c71003d51b66dc85611b594e56a3694cd012e071c1b088310ded46be9e6882929f240b496b91af15ea4e54a6f94f30f46158400b87d71b5946be41494f928da46bc04b4c6182f23184570428380ee0a0aa20d441147154062af87d515f953fe050809f08c153f615383e6a7db16c41bd4c61a7da3182a7dc5ff0c023662a7cc5ff0c0253ca57ad4db174e2bd439e5107a76a441aa7bc30f0fb153d630091aea9e701040218740a9e319dc33c817729b6130c0214aab8a322aaaa77c35f15ed505600b8015282953b651c9233209d53ae7478a68a9d30d1c51b54dfa72a529c81c8017002a010ca6f54e795b6136ca72c8191975538e3a0873b061a1f62a70ce090fae0052a6fd1df266945b6288914499371cf412e8211193645b2a6ec8291d864cd41088c9aa9b71d0486e873aa5b71d2441492db04723662a6bc51f29ae2bfaa6cc5b50b621cea2dcc73d0b721d02908d211104d535ea158740a9ab19fc1ec8826a9a740b49c5476990ee1da2816c0790d3640b2573d3b515ce0d7c04c54d194be112497154cfa8fe5222a66c6cf294d2ee61b08bb8a997174436688150672121496886f4a9932fcc3dc54c78d9a1b3c63554c586b22e141f0817102f223cc99d54c3904653061588d56a97f29e45488a6d147a28a481d8a1298d741449c893e5128631ac81d8eea84930b8412454bd813a028418490dd07d20f8414a8171090152ee00e8e48a9733f243bd54b786564ebaa2dc3b328b552d61558fc90efd4f4643693d0a9670ec43b18335047a38f4a58c053053552bea54871d0b0e01ea5f6c3b317d952b60d086f0a957254423854a98e420b8438e54a7a8da05dc9ca8c03012d51b604e809f28d952961da8c40a79b21b434e8c65279a46342c686eea94701dc03a87c0a9430c343c0549f92fa26e44f78ac6a93b25e44da89eb158d526e51e8347147a324c509549988b20ac41f253b5a76a0f9a6c1cdeb024e360aa4bc33105315256073813ea9270eb459c549187363bb498d548f876a2ce2a46c23d0e49522e16f824aa9130b8c21e4aef85c62bbaa43c82b1fe952162c88500a7a34f449e6548386a62222577c7c1286e2bbaa40c7ab1ab151fe03b947ea5b71c7c390859125b651fe03a87bca8fb0d6411c93c0a8f701d41208b00a8f30d6484d909d071a090407f807aa6a71e7c9a994778e4602c438f54759f6e0adaa39c445063211caa38c8911866012c1108272a8df04646ba54438eb63c7a9e6d3cd10a51db63b69442a8db15840bd546b8ac21e02a34c86510c210fc3e18e08a8cf1bf47f58889186623041f78ef4915f22bc075546590fa0ccc3cb87cf101d35861d88d60a8b707d485847698ed2516a635c013002e31aa4a1c013002e00544a1530596fe1c2a635c015131d0d8e00d801d06c52fee6358bfaa46303a430850919eda42428c8c82923210f363cf83cc921321b44844ceb8bf633aa908c361246147c641690d8a29f109c8a74ac986be2b228d2c3a923e146862f091a4a2ff39548d04c1190e2484469d917e933721d44cd8c11167d444683491109707169c5c14d6fa0d235ba7bec0ad1ef9441e0bc9106a5d34ba49825071815641c26a8d0691aa14a7e2fc929e933f41a44cf540592c2501292ac0ab24a912561ac8494a5cb0d7c97251878566461a8e0c1a72381486e4d7921aa2c701e48b1514f80ea453a564c2b315913ece1ac8fb286eb0d941ba4fdd802e3f72a06c6cf28194a0622c928097a301e45e853578c3e4d5a8fbc01d23ed47c62f891f0a28b00748a2510990fa44229ddc82527754ec603a93b0a40b17c4902539d866a4e7293cc7b124f14c5e1a49316a48b0d6c92251a185c64682a31c82d1559446e2f8911aa3d718b48f54b1d905a2c7282ac48920a93c7643a8f1ca6cb1a8c9b251b386b646ca898c0a12261428e30f90a2a6870f4c9a1512b86b2) (ReplayFast.packedGroup 6 0x347c44081190b4553d601d803712ce26b2a78c21929db036c4c24ac793a62b1aa70cd1d295d537e580823d00f5537681494d5a7263efc56283ef08dd533e1f78ac4a99b147c3a254c58e92536aa5ecd0d14a152ce3ab8da8a5f31e7c97c945ea95b33b4521443b893e12948c991a305c6068421d522d8eb248b2a53ca6b185e2a3a4bbc85712ee214aa3ac339101d51b640182fd0ef550e612d93ed809e0a52670c7b919c13dfe4e78f7f139519ae3358a36a2c339548b0495f9506284c4af8a3ca1db027c2af90eca7a30eec14951978eca465a9e7c74b295136761d78d9ca6f34e3c7e191608cd74b543354e71848239c29b2c5eb103d4d0e19b823b05354cf611b871ea6172db403d885b05be1c7a984c3a922b925de6a68976a5ef3f0442b52ed952228f48028a28a5d32a5c5148c7114bd4b6e38a80b095572aac00b432b882a0cac24e52a989de433c413836129e54a8e0f48d08a503096c8f35273a3260f8291cc5110a79003641980b1001a1eda916c25b0e7d48461ac92ab08360b4c1f351af89861cea8d4c51f0e75461e52f8a291522293c7088a3ca23f1a0431242e983fa02ec17450b581ee189a83ccf5d0f013f8e00693649fc30d7457b4da98fae41e26ccc51f29b52ab64148aac9af32bfc724824300f213e2690c86d1a41326ea6c84c329b530f66d480b097db1f5c3c04aeb875a2702497c829161919c608586cf1052042c338874f029e21e44974ae798260052497c247125e0054575492f8fa60ccc6008d790dc64eba338c10b0d9e053c085892f15ce19c42fc86010bfe209441486cd10f62fb461e88990e921d5493b803d28b631ac6d9841311e60f9a573c14f125e042c9a88c0b10521b2c3668bed0eae1d243aa8ae700aa516c6354bed8d9a2bd4a6d94e10d9a2fb4575492f821620a449788250bfe18042fc86711b321b3461e4bb984be4cf2497c14f02161b2c9a8892f0e921d543ab805528b649ca497c82916c2053e0858829029e1d3c123892f18261b3c00a492f829e042c36788290e9e091c57a892f29e6004c1458bb8925f20a43a78247002e1f4c334887709fa2052123c5b70b761cea0a7c10b1052053ca7a8247003a0d7c57b8d690ce230f404e81d518061f6464d8fe129b9091e414824729ea24bc2ff93d11b3124be123810b0d9e4f4441494f5104e24bc6cc4da98b2248e2497c86d0d3a31948c693430aaa19f2123c14f021620a412388250bfe17e4338892f187a02740ea83e9180608443ec8fe2987b20a400a82ad07d22bd4187875515df147c6fb492f848e18042ff814f105249dca7c8d991b72262404b801f0eae1d243aa87c308c224ba123d4ef187a1d243ab814f021620a41238da915cf40e43eb82b10f0219cc2b08aef15cd36a636792ad0026436c86c90e32722007c3e18fdd18e1358618283091d85340e42188470f0a49ba630d47507d130f60a7810b10521b3ca6d8af515d6091c5f6c7d705621e045dc856100852bae36792ad002653ca334c30305fe1cf227ec6e110690a2e18283090e79091e4f6810a829f042c41480a1267a16dc2dd873b0eae340c050809f104a49f433890b48217042c0a7874f10ee1f442e88815101a0b749bc414f82160a2c04f93cd048e007433485f9029e21ec44c83d50e921d5491687b700aa516c27e8aeb24e636cc1068235223d2d3651b866b94fa02d450644fd86be1a6c968866b232653f21eac87b1795053e3348247003a042c14580a1013e4f340a787570e9248b43db84fd07aa2bac84d846129892c3e11a90a895d715445a643d58216027c05082470cd213f49e6828b029e1d243db801d245a1d5c1af8461131a2baca45821707aa19ec2d885b51d852bae1af83e107c60a9c0b88675169a01ea27ed2d108c24bb20a7c669048e0d7c00e801902160a2c050809f279a20a42dc94d9049a0964105821108c20fa46d4866b029e4b6ca67871e829f1edc0a784fd29da2d3484d414f905214542e6883b21c21bc40a780508cd353bc123c10b051602849e6882924fa091c33487490f6e02c45558d9902f219fc2da93ec8cd349f405088290b72536433b867f0d364b440bc919301361464264873b0b5e19a428094d5296618c2334ce3d10f615146b08050848f042c93e828b279a20a412387490f6e02c455592108503136c1128a1a848f4f34085927d26a2028404f88290b72536433b867f0d364b440bc8da50136091c28c84c90e7616bc12f88290d0204b48d794d10502140411e8cad0e3d14d661e8a6e85031514140883a851754042af87d5280649f4984410b90522c3c085425385561e743bd410b8cd2042c00e82530bf20a2c43d889917961d243aa851f15d600549319281291614d2575c35f003a006404e845b0fb25372145c2530bf2042c1af801d0cd20a2c3aa851f15d614d4931809d02ee1f641f382111d8514d61af820b041a14d47614aeb87d60a2c9e686690e92497c4228a948517042c1af866910520a2c5759263013a05dc3ec83e704221cf2575c35f0416083439e8535a9ee0f82145c253105217e4085801d0cd2538c28f883b00324f3429a828b213610741c2908d0d36174c93192e91a3a151a145c8290516522c931809d0fb21cf44c6c24d29d90a2e1af8259225a1f641818df929ee0a2ca5e4535803a00649e692db299e1c7c38e82370902)) (q (ReplayFast.packedGroup 6 0x218c4308ab3087e1aeca69892c9317005400b8013008639dc4a190d11256565c871955b0d761b1c362898b0e9a1cfc3a087c31042208c4318ab3087e24b4a69927a9317005400b8013008639dc4c595a5a08a49ea4c5c46504c23f744228017002a004c49c801f195e06544928033178e2a9468f891711ce262c34880650b863d024c5cfdd108a005c00a80131272007c65781950bbe43044c550458ea641124c5c017002a004c49c892511ee00cc00f8fdd178e21144c58e8eaab7004c00a80171256010c49288f7006639dc43088650f860be421f927b0e7e4cd43a9874d1046007c49c8fdd1bbe351480d8caf108a24b455281952716245c2b68691158a0b2c74750d18d7a179c00a80170026010c49288f7006639dc5c0896f10c234640de87c305f21cfc552874d016624e2635c34719252f2e567955a801b003486d80150026005c224882920ae218a006c87b179656948e5887b002a004c00b8957008620a47fe90d107620ecc8288117177a53146358d1912564d844e2800cab4b005c4158013002a48be0218f8f13d21aec917406d8d5a01b2ad1d159135d568621f904eab3f04040f881529bb3174c6ec559d8d5a18924d1c015002e004c0218e770e7e4b6c38a89a2ab371d2c39f55998d5a3b3a6ddc0750556452a450c8731b7501ce00b8013002a472c3e180431cee1cfc9fd9599125a0d1c4808365124a00cc9f287470e9a1d2c00f939112861f14552808f24f622c4485911d048649ec9f28819002e004c00a892d124a00cc0398e2312de1af468c844915b23d3c08c90db1142385437f82010a46153487188f9218203b2039c82310424b5ca3b92f90d761e0c7e490e310ca21140b88072a23b1e8c88e5599868e24043e18013002e00540218e770e7e249447b80331bbe113c77685a70c5e383c08c8aa5011e207c46d82071d6609549f2874706e926264c495978dfe49eaacac51713d1564e0d486b8a1c316242c786f49b1b1aac6c64be7905a145c870801d09821cec3a09463061a1a4a090c04f0752048c0908be7008500fe091812115ce00faac8c82d0c82074ca6d558f90562f3aac6d1b9093955861ad8c1923c25582a72d4e515b5562e28b8c951e6616bca7155898f2e2a1a8a0c8291c6a45043a05587847e1c6cac2c0510a8d47467548ebb02464742a8fc81d06e14cce41183a322b941fe4118821020a41fa847c8232665312e6198fad088a0d1c1a8839f04a24ce2499ce550352163c25f908f00f51e4e2fa84ef0c52395439143698bc221ac421860f059e06442be8c331116019c45a88ff12661e4c62580eb06d2554440f4c4b801202f462547938bc2183c2be84db0f25546600480bb23423d142cfc59f0a9937ae2f88dc91bba209c67a8deb09de5464a8f5583a5b64d82ac0c8291d9155fe71a851b1e1a1d24756820b04ee35e2a67c86510c23784603843f0f860d647048ddb1b9236e21f8c3f1299d46a68d794d9235135fe6bf8cb8aafb0f9c1f081cd00e155ee21f83e12635357e6af953b14dd55e63e1955ea637113c98d55779c1e4b2c1cf55759b9e29eaab9cc790c2655c653684db152155be3428a74aadb112452b4d5faa76357aab5c5e71b9d55a652f868514a5553eaa78a82aacf19a460055658da6191299fd07b267e0dc297bc6ad25ed558e42188470ae6061c8ba556183a6190aaaec5f10c8e190c0e9955caabf2acc98d8862a9fb0d7ca7e5323a64601eaaaed147024e189400d86b509f542d62fb90b4812b1e1c04a555b90ae1e9c69d5559904a17eca15838aaaaf1b448d85083868e420aaaac86d2aa7215442984211a7555467f58792aa9f2914aa6cced14a9552ea6c8564a9433aaca5055498a2213a42a04d5980f62db46ac554790fa129aaa2c8250991047e08f8bf5809e2fd2aa1c1ef175155069ce807aaa7717842ef8a7a97cf0074118909917ce0054096851321c1047e1d7804f0eb254fc08f8f8f0a2a54ec2a280f50b5e2c14096411f8eb20ebc0279209023e07440f480971752144407f85450a8616248d193f700f554fe12d832f053154f613a87408b9314542e48540aa770ebc0278ba90a8a150c0f785892a73468c8f7807aaa6f006c09650cb869a432aa9ac74b0e3954ce429858d0df154c62d785bb0ded54be89f8628a2b31d848ac5169820a0eb48b4815aaa5b0cf417e830107c154ae436885510a654a63588fc2aa4f0ed44b155258c8a048c876552386b20e3484e810505d70b8403d402f83f60bac1628255005e0c8aa90c8290e9216e4844551f904a3b2aa8ec46506ca4beaa8dc213104620942dc873d0fae1dc478b8014aa333f243918241047244ec2c2807aaa2f21c483e5515849a1cfa78dc1b31e352a8654a89ed0d7621d45508de49bc721d434e8de2a7f7115c9fd4dc78f3a371c407551384821c7aa88c6ff21b5543e81587e32a1b15f42bf8c6c9e2b1d347d841af835e060c78a550b8b7e3452a84c41319ce540c1f04317862e347a69ccc691a721f8a818c78b20613df67be8d14aa0f0c841288f1508e54f860f493e0a89b5134521533ba59a4ceaa0ac7ad1021500e53c8a77195e29ca876c01328290ad62af882128061e04876801905694dce7b6937321213e66108825e8b47226c61988890b4604647cc5505847253e2a81c2d3056d540611f83a9071553ee1a391728b47) (ReplayFast.packedGroup 6 0x18bc7764da796aa3bb249cc04f1271343e78581c899cf040cace41218a1e048266cc21f000e40fc1b781911c51331e52f8aa914a531861d48765047e4c2484c872110460d7427494f296fb45ac9e94b3d806e00e46ba4b3390c20be44324b21875e2df255ed55316da1acc2118856931f31ec599852c93171af4a67492d8ec2568c27a91591d1a42342a386e71a1e18aa495c7df08e9188e436892507d6188a492c8570d66220a47bc3a716791fee2c88620803f21b400f4073820a2ada021c6210c4a1644854401f883e215c00f80430d4619c200fc41f10aa215c2c9801f06b20064039888300f63ecc064916280e701d40d390588087107c42a88570b26007c1ac8f9b05ae34f403d933b034e083482c403392c62e94479401f86b2107c42a885716422db43da819d259a08e424a40179c6e13143a04013802a005c0098043124a23dc01987fb21c6007c232844917a63c1c4328cc70f863bac35d91f123961af4495927b266a11844108abc803f49ec63087fb21c6005c00a8013124a23dc019807310c6218435d81c11316436422a87cb003e404449691cb21da33640518aa5131e430c4d1d031158924b63fd90e318c200540098017131643643e5801f202239dc021874100e6218c86d892d08aa21840e086bb087e249447b80331fae1b144958aa513464e2c4128ce7131e1a6433b877101621882673d0112186543c56249a3924a23dc03c856d222e2b14861898e931701cc43086bb10c610fc49690db002e00540098821104620b48e58fd729a624aa039c98b272231843fd90e3002a005c0098043124a23dc0198e770f864cd482991cb27f60d1c4808ce700e6256c7d4822511f20dcc5628c3311363b6c55288b31fd616947308e0301d901ce4c58c6106ca1f0c00a80170026010c99a8823125a39dc8298ce710ca10fc6ab89a7068e472c86d93e500e645cc40f898f0bce268c49587230f424e2a673c3471202472c9fd8017002a004c49288f70066217c2d38c3b154a0464317881f1d6601ca630c92d21b6005400b80131dd644ac630886310ca1f0c35d91f1239625bc495927b21b2104c41092d7205a4c7c4d5938d0ef60f9c33682e1203e2eca630d0db125a3bac209801722560054009843f18c21f0c43086bb19ce208441683e123963f5c495931f24f5339e3fd90e318c21f0c43086bb00263bac00a8017087e115c22a90db125a104c89583c113164e4449288f7006649ec3e58ab507c2007c1558f3b104e336455288f119ce1034562878b1089339e00b8015002606040be91170bf2263c9c191ca99b3005c00a80130d8a1b047fc91ca98c3436400a80170026010c73b873f1dd610fc86d892d082644ac410882d156a0f848e58cd918c235f40b880b116a2542266cc017002644ac775898b05563364711817d1a3201dc08b91a720a1336615592d7271a05c433987791f921644479936119cd24b600b8015002624b42278cc7802e004c00a892d0ff6438c021892511ee00cc73b8863171221943e1873f23e2472c35e86c71256331c775834f12022b7468f917b20a24dcc9b5898e998f005c0098015125a1fec871898b06ca05043a38edc92870dcc1b78191059e33623fdd27b2a22005400b8013008639dc232844924f61fec9f2879f17a61f0c82993350ef611848e5882312de24ac97c90432456416a3fdcbd3002a005c0098cc7131e1fec4a1927b1cee11244c5939108ca010c49280330f861cfc829933508c21d448e58823003e25bc81487c51256410c91f922b0d8e24b48698c532a0d331e3fd894324f6004c00a80171f1e1124232885117a62c9c3e191cb12de118449590430d4648fc91586bb25111fee380927b002639dc00a8017089200344c58465008614843fd898f10a22f4c3e1873f20a611843b791cb0f3225bc3bc892b0ab23d7491f922b0d764f7a3fdc52109b62f54006898b0e0249ec0098e77002a005c224846500861cfc829933508c21dbc8e588230f3225bc636877b0ef224ac34085590ff648aca084bcb9796554a630c017002a004c775912b18c205f403a841d1b4d262e01e90db0892262a647c9150afe30cc34882cd1ea52c462f386bd1c2a331c31a498ba4f6262c871803d21b6005400b80130086249447b80331cee218c43287c30d763c1c7758b1120ae208482991cb08c225bc647892b157b40b49c6498b807a118400b801500262c4400f8abd0eb2250c7ee927b002e0054009846121b61124021892511ee00cc73b933520a6208441191cb203625bc495869d13161f1c821923f24561aec363892d25122a94776898f0c663ac4a6e50438f4a504a4c5d0db002e00540098cd7131624b435d8dbb25ad3f765ea90da957b436c00a80170026010c73b873f29e61f0c3ec8821104620b466b898b239624b435d86bd157a4b5c4954b11802a005c00980431cee569255cc2d10529262e64e90da93130f2c6a782c1053d00f601e91cb002e0054009882d245d24e62ec876b0a8900f600b8015002626244c58521002a005c0098043007a39dc58890d10eb21cfc49587c310c21aec36386c512721f6419d887d0bb2410c9bd88170b2213fa49cc017002a004c49c8043124a00cc73b9045003e3f7465787e30fca15dc2e2909315712c4693d898b0eca005400b8013008639dc868959b16221d0449587c31042)))) (q (q (q (ReplayFast.packedGroup 6 0xe8c04c817f2a72161c1c9915117e20a1c0ad42798e7609e43a24bf1874612749fe8bf107190c1e89b83071a47116c0094c0d94da2a447478a7897e310fc1ac913710a333e43c0473995161af4541417f80ee01d421380ff181a1f0204cc3a3085221445f887390f4a2adc3d381ef20ae03fc8d3839327fa0d641ae80971a4621340d58099093a42940e6846302fe15845f64099865e0a24143809903960542691c4a709420cbc14482871baa02625f8c42907460cec4398bad123a068c9dc473990ea1ce213fc25b04fe4a8c009473990a210a41d187390e9a35345f88359176a164ca9c807b066a129c24f814903d2495c5d3939c97e31ce43a683a3085246641c5473990a22fc4170823f0e721eea5f8c42907460e4c07f8bb50b2601ec19a829b0292129a428c429074621d4428887507462fc48a88d3b17692fc643a806923922ed2428c35d17e20e2c07c82e100f61ce62c98bb48c6b20b4412835b23c2191a059c6010bfe025a04dc1d51a4502660098c9b1fa501a61d1806900e616442c3858d0b2618d404c87a508520e2c7e38231012e17d46d184c900a614648f0809b2a7e004c43a81ed2216128204dc3a308520e2c144837910ea127c21f8a7f12de2a1a04cc06900e616442c9863519b6161c1d1878301320fac20980b304b208c41c787310e7217cc2f8809a8e734c34413882d01351cc63a9833b052518d607e85f70c5102ce04c841307d601a4039859119b6164c2c383a3012e17d46d184c920b24784081838900a602cc3a9900681671e0c986809b908a261c4fc89c3152e2a445458a831fde1344059409980d201cc2c8858707460e341c580fd0462025c2fa84c901361cb44134097812e026204dc0690bea01cc2c88cdb07463f1c2c38da30b260e3407e838b046213248f080532a7e146400992fd035a140c10c80db08ca1e0c13088270e724a9c14c8313013509d608b8d188137026c13a89ad13c629f45418a6314122a0453d8caf0e262f1c3f5868b168e149c68f813f118a078213ac2750fca3f5c544427590be36c4ab586348137218c5c4809b0f8e1fac056827514fa25bc54242758e1a206440d86fd03ca26b404788db04aa0e620f2c96f1b9e18e204dc98113e62a3c54489bd01662a02039c3a31c0a468c99140698746208c1ad835d00d253cc0f28073013613bc2c88fc52a72040c1c18274813701cc03481e510460d741ad94f3104a0e8c66d87b70676026c2c385931b4618a408183832961026e039806903ca336c3db833b1f8a208c1ae835b29e620941d191a32a7201ec081934300a614446d1873b19361fb4871407380d20794411835d06b653cc41283a316ca01cc66d8d4d0e621eeca9c82e10206026a398c59322f9026e3dd833505360a4c029825b0a22368c39d94d90fb101ce1d184ef0b2235343dd953905c2040c13a406987461d4c3ac874d0136164439880691a9a54e408190a322f901a603980688e631d643a6859109f61d4c3db906d189201a4395810300a64e7204dc75906ba0d6c411882510a201e42c385930c52040c1c1805322fa0a44aa292d90133026c04c801285231d343a987b707461cc43948291065e41ba428c74d0eb21d4c1ae835906b60e8c8d190d10f6e35343dd88512a720cd40818053273a1cc4aa291171bc6159a88bd25710ea127a868d1a30eb20d741ad882307461e0c034810502062adc03d8053066a4e7412d8731008226ccaa2855d00264344876c8250c41438e25381c70875436e4d689e312e22a0c5228a8110b229ea86cc6bd1bbd434634081ed093a10fc0ea8cdd1b73210c5f4d16f15050796034838306b6208c4128105156e040c07e83a329e609d40f2807b066a0a6c02985111b460a5e3b8873a84eb1644273807b00a62fa20f2c8231b52209403c858720de13246d1873700a60a5a034cdb904ea41644118da900d2457c0f2505987460e3495e8e5520ab16443144275904220942fb85f5264e08c4a7941e58746454496392bd0f821f2c83740699b720e8c8a8879f156e01a43d28d3d17e20e4c9ee93fd2a4620941ae885120b618a427384bd20f21d043ea827521ba07940d581cd093936e61d1915120b241546dc8ab700d21e9469e83930356548c144849d039a118a6dcd0590e9a1d4c1d19151286e1f046dc85910faa1c9c31480131b9220942fa93270462025a82cc74d0eb21d4c1d1915101421f5c12d9059286e1f042c88629104217d42f894cca0b3454403487a51a7a2fc49ee88250e8a3a1c314505583da0e8c00987d51b722adc034905517e2065c9fe8b8506ba21442ae8dee9b731d343a983a322a250dc3e0906f0b224c9c3148231104217dc2fa8db8a0af01dc7e193daa0a31f2c3cd8811208716043bc502d82d619f27fcc79b0bae20327eed19308b6128a7e8c7d30fa2004a7cdc875167e12825b8cb710abe1b542fc8677033a1f546c489ab27d22adca1b4f8f939e35144cc8597256a28ec5e38d1f0abe25743ea8d890f063f2442186811f3628c49b98a2b15fa3e3a7cdcfd10be605c433b900114553e3e93e855f02e21b3433f40b39a8a179c35e896f1a322ccc0598aa49bdb14546f64f53954a223c562893d0f1e1f244218f0b8aee3452775ca09143e298c537903b14f93b769f693d09d1b0b4419f4e77803a01e42c8913a9c530d3c5224e039bbe) (ReplayFast.packedGroup 6 0x2e642f881410bf217f42fd91f1104a20ac8ab8a5314ae297c51f8685195e29648819164a2af47c4412832122ae4a6c33383eb152a361c15994ff2afa48fa8b2c74915fe50ac106957d19e5455e2249284973317c42fc8a8914ba29dc4bd8a968ccf1124237463da9fe48fa240c1f7068321ec5cc42ad8ec647d2150ca43289e28020fbc34116c61d3c1a0882b10f620e41d885fd055a266c8b282a10da207da150c48123e22094009825d042e199c150863d1a76455c2469014a2cb092ca45943e855b0d0443d8481105620e41d88b630be217e42fe85fb23e220943a4944d0c7a1b440099335055a1f5c8b2544d8be217f409385f923e220944f481f70e52004ca8882ad22cb52fc5128a4b151a35c451c4481813e07b43699156855b0ab422c83e922ca0f821a0c82b068218f436983070eae20ac2408f8d90ee3e32240c3410da21b4c009863d0bfa17ec41594c5266a1f5ca9e43418bfa47c4412882b03ee51345868ce310760edc12c912d0f860d04a7b87d9051641bc24083e12abd0d068f8882b289a20ec1db8259225a1f0c41280531572338c58685fd03ee52cc1a08295041a12048cb955ea37f2acc5274481850646fc240544d8bfa07dc2f891f10bf220ac3a787490eae53741db883910da543c394953d247e0acc8c3944d0d0a4beaa9ec82b076e20e4436925f152a54ae52d8aaf1471543e3ab874f0bfa07dc8f8882513d2049c7cf809d03a2543c829821107d248fc947550f8f861f64601955e83ef027ca8741a38346071c8ab41a3a2ae068c0fb4f8d906a3e3441c5511a3e2186491f550f8a3a049c4f44d838bf6007400d882b0a1e190c32381d31b052c7612c8b1caa130d748f091429213126c484883897b72f6c4fe54f38c86191caae81d3228e189a68dd0851455306e60d86ad1a365672a6eca85144228d4505849714e1534e51a85e114613bae7758a32a89f2924a278a16a99b295c2218a46a97725bc519430d81b2025a17fc30d05fe203a556c7550a2e2ab42dd8e50a2070fac43541a3a2ae01dc0d19102a96307d4aa354818eba5202a2bc811092620328acc5931caa4562a09c1f50df14dfe356937ea6e30ea49b85411a5d636ec2da9064a8031f0c56553fd8dfe2a329fdd081124a3954a9553ed9c1247c29f4c51b23fd4f9600e9456a7c713b403d53df867a20429edc35b06ba025a9e9c35d01f20e429e8c0f9012d4ee63da9512a40f14cc90353b799a6433a9cec3ad17494e6e25e9140a72312842538301067d4e363ab948ea6f71d24a57436186c2025a99dc5b703a6004a71bc01d1c6d4cb683285b50ef54c9e159871d24f6419484f40ef827a04fc05c80eea64716e43a08e37250e52ea3e7c01d003250ac395871e8f9b1f343e780129e2f44bc78b531fa0660dcc81f8377069a10047ec5309a3e2331297ec6fd04a9268e88a90c513454be64b78a80a5af28d45548a30a56b47c432244d3910a134c56252a386b20f9a81ace55206949ee3bd85b50efd36f63ea8dbc96e349ec5b85289a3e20acc8cb527b90560d6405082b107c20c3c67a923f8bf617e4917c77b0f02161c2b14b7196e220ac1ac9197056636ce8f8882696e30d646d98413074e23cc1c683e11fa60f9c22c8013019206645b8817ca3e317f42fd8096a39704040d4862496270eb458951c990561474123919aa2d731249cd916b1e95470e8409529124902461b08090a3330dac30a519787ce0f840e68460a30b0d7c8b1ccd315ed457e3cc8a86a2b30f8c9b1819d00f53b2e6f786251d9644ae07d809695c332645708096a22f1c8438f8591212d00862f08c790c1e430407280df00412d0e2ff8b42a2170acc9db50e390fa4f8a868c5f70bea025c27a9196957308bc55c932ca14b1444273853c8623004c12e86190fae0c42475c6d311d541be12e8df90e79412e28d9007a5de1b4472843df80f20a9c84d83de9ca34894ac892ee9bdf44fc8e14d2d8e3e1c741208c0d89ee01ea5dcc10515571abc3124291905a33146e4829092531e1455446639772004a31ac74b060d0e0e1708244860f091ca6d42978e9a4572148d5610c690a1e412904a850b478428e80130826116c0b98b8484ff161c899829684f321ec5ae417fa0d225e2020c3a3050e03d4020809706b64612020c041050e036c034811f013205fc7e494850f06146c26284c304fe0b841c19437050a1e0413c8f17261a0ac45554279843230346af829104f209ea148cd5f181a09e483742858e66209a13fc0410a3202640bf8fc9074609fc3e187d70e521cdc009829303d20cd43e094370b1a24a213fc3a320b20104143827f0e7a0e2c2618519003a02641d183590f0226ac6f7830705220cbc331427f8082130c00e825b1ca20d646f742798c2631e46964041850e03d4034811f013205fc7e49485074609fc3ea827920b21d1412c80410aba55141c5427f850e03d4034811f013205fc7e494850746401c13c90590e761d1412d828504fe5004009506f93be26a44b68a7714e221645214d2d9a5a2a1282cc823071509e6170823104f21f0404b88210b0e1322803c28701ea01a408f809902fe3f24a4283a30f861dc43eb8013200e208441184c9071608c404b50078746401c1c588252a8a4b6282bc259042d401e0f483a31a020a24a9e4fd388b60f826f1c7d517e31f5c009428783ea)) (q (ReplayFast.packedGroup 6 0x3e404b85ff1932158495686bb0d964c3433e94a10fae066c0cb835d13664b6c39f435d82161e8c2b08bed0f3e1e5c3d0850306ba1e0c21a828b10464cc48d38362886b1e0c38b839326620e941b1d54f1e6a2cbc53c435d897a042c3d1856117da44dc1b1835d0e5a42ca1aec2fd1c92377c6f08d09252903e63d192d10c0248ec7e4816f0cf219f43b8879f0f2e042c3d08783086a41b438b86cb0d7605bc30085b906ba03e49e980d907d62d0a2dcd29b259216e42ef884515b20fac6f381f11ae510d60b792d10c0219e436780130d961aec21a882320ea03e406c812b234e37825a1c6cb0d7621145a150759d161cfc12d8e4925924a6426585df18ee043c1fb80d89d17140c7454fe195063cd453c4e8b8b723cd4570d42710c916e66ef8a44886b004c300882729b64a041ae850325923cd494c41a98f464b440858fc90f3e06a400d860102de19e491d86cb0d9e20a43a48fe11b32209c5de80cb10f61b9421a81aa83531e8c96881a9012e32642b092ad10521d241458bec835306a43d192d102163f240b588290e92546c41386751d161f548ce85b883531e8c9688fc915c220842fc874920ea19ec2af8771235233cc71a81a90416005439081e7272941d636786cd0cde3a2e0068c1d8c322fb2570c7a325a219f433c923b225e1dc436580130353007412e95208217042c36786cd1f9205c43d192d100262b8435d81a896872a0c0878c7719de29e2570c54f24ee19f22a7cc0323ae2bf20d4c5610eea0d8464183e882173f240b8854f221606a43cf87970f46307408587a1232621fc745454f9f9205c45a183610f462b842a780971caa069c30091068a9f2b8493e855f0cfe06740bc807b0a9e025a80bc5df17010d861af83609f8f13a491c4fb583ea1bc25f7c0130faa2fba75fc6ff152537e640c88430c0e1c2a6a5d1fb23f1341e0348f149627040c1d6805522d232a458981c51a962ffc0968d0706ba13dc7e39447071d2ffe2f88bff2b1d352e58983ad1952071485a91e9025935267ae8c4912a61de2690c09d232d258e1da8421159e34f442943b590ae1adc441409181220ed451d8aeb075a4e744b180551a0e0ed451d8aeb075a258c02a939d151e29ac0488a7724a6136c30980db02b6055c0f5812d00320d746074837821e34621dac3b510f620da611c08901161f225e2ca5d13e626f44c093be906f29744f989bd130220dc9df8a96906f21b41dac9f3137a260441b8a5d22b62c645478bc5076a0eb45138a3b1e0e440c54b48379052387a2fec7551079053e4148836812317f40488755155902462fe882901222f3c4c9805517fe21b40a74bff875a42b43758ca8829f0244a498749152e17f453b8bff14ba456c611868515121b2c0a792ef149a1ca41a783f327ce49d2611ca9726a24ffc5474bffa0ea0246ac08a5d0bfa20a49c6930f29de02448f08bc10c852fee28d8e508bfb17f41d683b322b612045dac7550c7f33e458245fda3e217f4412882913822ed4091863f17f61d141058211090255641c781a515962a4a5fdd1d315252ed64e0938d00aa20a441c883b02b21b944f4851d0e5207aca888a9296b73f4439f4aef889228b254dca9b1326549c67793610d32483a54dd52715352ab65568b049537264c33881091ad6283c54a8a7521e228e4073933e92ef0d6ca8441098d3a126c6a588290ce204244368b1910722f3c1d98976821321b4084499390522d6a084c109132618044f68d4893270424300849b1a9620a43388bff132621bc6a68857167e2bb47da88268213126c6a588290ce2308c0848bff132621bc44c8d4d10ae2ed47da948b104e17fc04b8a9b0eaa209c2ff8d6917f6531c3668df915dd2a6e24d8d4b1052308c338810917fe264c6a68fb5104e17fc04b886f10ae2cfc2c68899176a522c8378a9b269e004a54dc09f048e4fc2084cd4b184620a433881090e922a6c5b68fb52616216c38f88272a0a34da54dcd4b02121d2441486711536091c6904a9b9a96308c0848a9b003a1d24414928b10da2ef4a6b4a9b8e9220a4a7c867d033621b475f41098936352c338810910da25da084cc230936352c4148671233e04247da90171536455a8cfc0771a9a4e3a80bcc231a9620a43388fb5202e455e8598096a02f308c6a586711f6a0424028882915ee35a46fd807b202e215c42d838d072216442c688330416151c71b50179a96042461186711f6a2bdc6fd807b105235a400e91570eaa50f435d86cd0d9e147c99a931b202d455e6a586711f6a20a46b4801d26b216344278829177a50f49a786cd1b312a6e1d58a9a98474d6424d88290b0e455c3a487bb05c6308a8abd157235e552a8b2c51b0e75455e2da87d92836027464d4d4b992221b46a54fe3834a0b7c1c48432992321b47f186709733048c36989e8890307dc9c6882b09022e6424d8ce310da32445138749151e440e8818a4d17962a4a881ca3b1c222972648c86d0936440c6488141142e2f2c5124c91a2060d1c415886d19c6455c72c8a5b124a0fac6485157a20617e4436849b0892050464683eb124a215c69d919f1495440e4368a2d142a28e45e5892514560fac7f64b99890217c42fc85fd0bf647c4412882b173228d451e8957147628c4342884710864bec1f5878522ca28da5ccc5f10bf22e6450c8a1d144225ec5144b9992ae) (ReplayFast.packedGroup 6 0x8543d18a4a842b325c1d38957149e4e343a493c927a61c8427b88290f7a085403d8a47177217c44c58a44a7a70e1c120871b279b44fc31553c98e3e34b412082390e2d4e56023882918f6093467c8cf2a71b082495f5385888e076c2394c9792ae08244148ba5107221b49fa8a4e841325844e9899d192e21b443d8a4f147e08249df8a2a841308245218681270a17c48568290a70b08245218c9710f61a044148a45149637844c586bb148e32642f98cef26bb377404b4c978412290c4ab868110522ef441a8b1914821d5c50b8c9716263ff45008047269e4b2c9c2935d0c554e169c285f509f601dc2c481c8a70b011c312935d81b604ea9a7cffd0be23d2c5dc81c921df16248444c978412290c41488350eae2c643408a2b21e243bc64b8ae51a49325e1048a43145620a441a8757142e255c5268c97149e292c37f83b5147e4c6c1f58c8c992f29141048829106a1d5c50b8b191492255c526896113a643ac5588845147e10240ca95812596325c2bd8c7e992f346476f42a18416090a104c8290542255c5268c970eaa338c1048a4f26361a1452392db148a4cd651f896113a626748b4915709a2390264bcc9705424c564148ffc992f0a8464b868110524c345278685148e17e436592ef0a364f6c6b4530d90da42045254c978542264c5208605147e0a844ab8a4d1052285c190930d0e924e745008047174209c410c824d15fe325c3904e4193462a924c7c047131e39045d0530d942e291451f8957149a25844e9899d14924c344368a4f0d1e1a34875901b24ee507456287c722d22a92986ca49142e0a8452286052492136c4148bcf14024b3c4ab8a4d13a626743098193008e2e8462b8e6f0b864102967c0df0c250a863028a2b161a1d3c3a487570eaa29345248a170542560451f8ab10642293c4368a4b124a0fac3334b0da59e28ac302882912c2274c4ce8ce3149e4c345868a3ea61b38f443d883d16320ec415052cfa59e238c51f52cf9052338c9678a4ea5b7145c2fc86cb25dd4b3e2328a2b12c2274c4ce8b0da6363c1a3adc75b16194a9e2f98cef26c21a649ae529590da2422604c86f1811449ea2a94768b5b176c04f85ad224d4a2e10f8e611f4d4a162d382ef1a3d49f69ed8390a4ef1e241118e8e97cf155c05b454390562e340288bbd192a1d5428b854317ce1b848cd408b8bc2196c32c951902c2022c2a64c099c4a292a01ec33b0bb21dac59588170f321ea43d88bad1812438c0f985bb1cf2128c187803ca4cf2ebc3d48b3f1cda217491cc23d1a75483e6738e019c0208e407e51fb8da6048caca51f58d1e47860728610a37b1a349c28c6ca35f1e241ff82271f5545a62268d42a2af1f1c22588628c831aec32092cf10c10da61b48c78a26f0d3407083729cc3206440e8e6089a73acc386870b043e134a897cfc91a59441e89f8620a207074c8e950b58c4a42ce62f80f6a113176c2d586d119b941d607e88269cfb00dca334b839cfa2e0a001c0032aa13b2e07e8ecaa0db4f6ca17471781fa1c5a156c01d0559417e00e91f486070c0ca364d6d8bf635b2825d1f1262932f665e83608c030d6c30043df86be0f7a816c5fb2095302e35695168bef4f34a1e417d9816042207ec5f502f9025e07e809682db05b404b416782ce025a0b9c173012d03ce079809681ef03dc04b40f581ea025a0bcc179012d032e065809681af035c04b40d181a2025a066c0cd012d05f62fb80968193032404b40d381a6025a05bc0b7012d006e00d817c8253006c0944019803205f2093c019024d04b600c812c9f1f28a48dd8a6c9ef32a5c5148a5f174229b27a1ca210d0a287278bd56914ad3a2e7e4927a9bcf08e48f84dc98bc23d0a2bac5e10d0615d43074bd982021abc5ec4d7386c2209a684d49b14f1307651a8141148d2df60d0819722152d0e0488a109683036c63c4b2f8d0a30c256cc981137a27cc54b8a3b22b63c1c52e4ac782d2300a2f4c5e902511cb608081528e2f1abc76546018472085a2ffcdc91bb6025a2dcc6bd0a73112452a443586b20acc11c8d8724ce465a1b1c3ab18810d7697c8a88842b17cc1ae8dc904290ad66d48bee855f4b4478b42159bba025a0b7c7e308a2218454c8862821705bc04b40f9a1324f441c640d98466095a00ac7970f464b440858fc90f42036407c82150abe1dd43b882af002a17e436594630cf2176c0cb86f0802b005412e801d00324b4484488211046085c096823904661c5c964873f2532177c281851f1d1618e435d86792152065c08b82b50de214e40a942b5a59605044ff42af842a1dc42af80f901b200743d192d11f921e843cb81e70d9e44bc41085f92112082c1578aff0e424e5439d42af8e9646f210ac0f901b200643cf87970f464b440858fc903021e0c94582af06c61e0482d8eab042a10d404f85970d9a19ec15a905f0e8a479c281929b25924c3c94c94f512ce1b7c42290311e6a06fc5e38f8f028210245634435803a0054953908886c703643ea940d00290abe1578bec81f303643d192d11f9217cc91d80f9205a03ee60e801481f31e8c96885f3247603648978775002a097431092db0e36546c10b40d98f464b440858fc901f217cc7bc93c924760d7404b816f01f619f45a08ee91a4a44bc96d8d991bd2208c06c435d8be615842778b7c81f31e8c968810b1f92))) (q (q (ReplayFast.packedGroup 6 0x5ee0439233288e2e240bd807d00fe3cda0bdc0872466296c5f0817a896f028c1fbc82d261905eea238dd10fb6021c52d897d158a24442e388c718662d3c45e8bbf0d7648cc5c4886302f60224042893705ee0bbc40e834f06a60d441cf846f08e622040b0810f1082077c099811714fe1b24aca865f14d212b4298417b810e296c5df86bb24662e244be94471ba21f6c79b91690d8625440df8e5f14fe2a1c239839f06a60d442fc817b28c629a20bdc03918662b1446a8881122209542e382670a5e12ac2984087810e05ec1fb81ed1ba221f43e181ad288e1e0c559886110c6292c35d845508c61bd440b86810672211c89f92d114ea2a1c63c86c103223cda231c1ed10fa1fe42eb8fdc87ef05ec0d6809d010e37443ed878310fa429c406880f144a17642eb833900f626e44f783f722f610fc2278a4b232605a46cd417b810e37443c18d04810f37443c18ee5010e02c40bd86bb08c63f442a8801288c72a343c8897d13de05ec6e887510ea62894534808707ee118ca2387db035a51342278a4b096e28e489e83470816089479b8fa506e61b145a3912301b629fc8398a74896f05dc55a417b9ba21d4c51287511dca219422b886107ee1f6c4dc89ef02f6004c2cb8c2682f7021c6e887531dca377c52588610f86118c04f8177156a44f41f583e30c62208c1b0874509864ab40bd40879f123b942b48013035a2a1c6e88753144a1d4453494470fb62ccc4308ddf149612dc79b8081010e2d1c2d28eef141e25f454687912246226c53a92df147244f41a38cd9108217b487a44b780ae1a2c42381870cba196c25b85a10a9a26e475a4f899dca15a400981ad150e118c6e88753144a1d4453494470d8221f40f683f71e6e2bcc3458a39108e0fac0c6819109420e94a1f43f7926e11541a7886307ee292a2b4cdd10b2e2a1ca23887d0ad22ccc43284571e6e1a2c42381870cba196c2a485e7210e29fa2b4cdd10ba22a1c35d86bd14fe33ac84385690b0a1bba66ac4db1f1115462e885510b623352231cdd10ea628943a88ee508c6116c7e88013087e21948a488630fb627bc1fb944ca29337443c18d450d8629fc543851d0aa10fde5468a69126e094417682ef103a0d1c13882190e1228e40238413141e0e9496f839307ee29d2231c43f1ba21d4c5128ee50fb6292c4dc89ef08c6383c128917a88c706b42314ee59ba2511c3ed82e71dca10fc22c8b8914960d3c72f8f3700ae5132772cdd1066602843c18ee514fe20b48a48457161a219451c887d26021aec36185d719d62a1c8d185650bf2128c67a86e903e64a7aa26c9b922f545267728a7f105a37443a9833305ce02743a88a69144a511c3c1887d2602175ca268f3703022bcc03d8a39084a4fd425183a503b21b8c3748a0f2292011c8e2813f01ca29d2a26cdd10f064c042eb887d0ea60ccc050875114d228945c4944d089e1aec3608ceb150e15942fc8a4b275e1ba433b4ee59ba21d4c19982e70ea229a451294470f06351498085d71dca3cdc362944d9ba221f41998ddf10c23bbc5078a4b03ea4eba772cdd110fa0604579807b147210949fa84a3074a076450781171dc9511e3c78a8ca87f2fe4507543d8da21b4c00945239fa22e9c39f40ed81da148aa17c6ab1a4950ae19c913e9bab0e948d180ff1baa1282682c87d1fa234147e880130666203aa0ec82d153e191aa0dc2310e614ffe4168a9f244a190c0918306953f20b454f91f0807f146c28e882d007d4ae67e888109e6f2a343c8949e8aa321f42e892b90d9a3cdc2a893fe99ab21f466a8f3727ff01ec96890e2929f1b1c4a753f590fa468c250849f03e64fc619c807aa71b1d442e7880c83974e340e58018a71b033c0e5801aa66b29d45548a86a61b147432151c3986602541138712a01b163c27d406d90e201b2449c0650afe15dc2698c7f11253ab626d88190e1e30bc1128227043e396c4488c330afe15e430b853101ce0122604c95103c12c8651590f106e12c361a38e5e93171d4c88c48798d861134432484b83ea21f459043b58e0e403210ac86d1779082643691c282fb255c52683b50eae285c0be8a3f06424c6c5258209149e21b459289248413255c52683b5042a290c3aa8a410e92292426d820929c905f61da884b042a290c3aa8a410e92292426d8957149a20642f08cbb148e05f4527484b842a290c1da875514821d24524820915b50ed641483b510f2212c5ae4879842a2c34521484b90f60ed61da8a3f1676293c43c931b1096262c59cccf91e19262e59d83b5147e293c4ab887910962ce498d8a01149a08544148a412abe1f0c6798ead2afe08fc9ca8a169097255c52682151486082452490eb109628ac2a194e7148121e610a8a43148a255c59d8a4f149a4c6c99a43b590520ed4a288a2a876b20a41da8ce3149d0ed671e898b147d085643c8a3f042a28ac10483b51811325e35d8cc2876b0ed43ab8b3b9052338a1dac3b5042a21e441483b7167621e451f821514560824604d51d149d21e6604882910f22c4e3a48b6090f308541da8829162629343a788791c9643c4965839d049a3e2c5254b139492293c3c2820910850ed64148ec9147e549c50b82151456255c52683211316293c436866714960fac1da498b841230aa1d3caeb1625085610a86ad261908564ab8c97074e293c9c687492792) (ReplayFast.packedGroup 6 0x3f5c4b78de10f8610fc1ac8c07168a38246ab828b04bd0df62fb895706f917de6ef817d299e19c21beca5514ba20a44d0896513ae1aec36286c70bee297c5818a3f08a2347c9b98a5319de17cc41d837d1bba17fa581c359136f491c33847938f264f6a35bcd3d085e1adc69e8b6d048226dc1c893db09de1c8a4dbcd3d04821adc5b6861f0e45201e28b882d0e961d0464491428a9720b475481230c6a4bba010c9ff145a28544e7895d133226dc5cd8a3d04ea28cc5779179100e2efc43c8b8913aa0c6c35d8021021e0e6c1cf881d06a6094444e8aa511862b1444281610d12152c32f4021905a273c4ae89992b2a28bc0108b03146132661268dbc973726dc5cd8bdd94662bbc4b74b9b945a26cc5cd8a3b142a20b44db89ff139e26645778bdd22f21f0c3e387c510ca21e435d808f11a6003c51780471742475463d822d049a1c043b7873c801f145caca800f20a52e6e4db8bdd145a2bbc3ed89cf133221e45cd82f722f52e6e8698d1a936f28544db89ff022e2f743e18a2d15de273c4ae8999197245e41cf881b103a0d4c12682f71702351431c8aa51a3e140c442873f0956141451787510e9628ec51b83210e160af404a49b795de28d4519882d1ad22e6c1a28cbe93670edc5168829138232645198aef17ba1f0c6638a3512ae28e46b48d6102fa19c41b0851b22d626dcaae89b29ac335a41a2883910da4f9c51e4cc7876e326466389571475331e51989c10fb6331c5d2848c998f19344e08a2f105228c4a698ba5107228dc4368cd5147932664ff8c9914622704577896f146a2e944e28a38993328b408b860515de25bc51a867113ea05f25eecaef10c52e6611b80530e922e9438f83b705ba46ac12c8ab88c7b08f414a448d8be200cc31e848d17321b7435586af172a466c79c8e4f0c4d2e6631e848d10f617c4019882b1e9634945cc84bd09f601dc08380c7172a559435d91cd17ba52cc6034bdd973218f42468f4b097a21b466385f125cd2e660198d250be220ac962864713771b4c8a3448d8be200cc415848d258a191c3698663228e50ba418c0af020e412a246ce4b091a17c4744448d905620e4725863d0be200cc41884bd21463a1c4a98077242e16243ab81c9091a21749738cc6906320ac31e85f10066372c28d81070dd7032c413463d8be200cc415863d269e1aac9f486628dcb4f6c41346638be220ac96286470da6451ca1484fb0c4d18f62f88033105618f496286470da61b748a38d248c7b18f481693db0be22bda31ec5f10a364f6c41840339056198c5e783ad292600cc2f890ad23d2040c37586dd0d56486c743919a8067198c9ce8032868355bc54340338cc620ac5e7886d06821b9431e8033152918f6a49863d0fae1f543948b99002500ce33194930eae20ac5e7886d0dca0d641a0809100661e144dd8a750c7a21149a887d707d64a224ddc7850ce232bc7a18f170d0a2a1c31e87c318e118f69a891f1056618f470440338ce20d641d68a73150a1a14421886b0f062a341f59039071600cc8cb46e58cc6524c4158bcf10da05f41d6834101221b9452c8a5f0f0a297c4218ddf0d023c5c35d8a5b0bf22e6c64c8d691bba0342372c75700aa1d5c0be886d012220ac372925b1c162a42372c6e506423b5c51446e5a63611bc1f98a95069e34c4776824d021e36f45ee81590dca07ac4f487292a21198e1a08091105612040a28d790cc621b441c94871ac238640be8ee7145a2854190928f124a0fac4dd4ee79fb605f270cc86d2aa63244a428bcb25ce146c9778e1909921b442b34d6190da20ac44386ad02961be48778f4a8cc735e41a08757028a198c663c17d253605040b746639af205142408055012220ac8a4866310722f74091913d14b21e1452d884525ce474c1f590cf0a3633ac1bd8ec30d961b946b0921f02b60f940cc81ca8cc712040a291490cc6497ca95466390564b9c867851b25de489435d86cb0da6198c0a191d31ac240e43c190791dce2efc6638a56a293297c89ed2e70a362f049774d79890205145b1882b19c6523c6bc906fa05a4b9a6bcc09102fa4a6c89c878528750516240809110561d245b18835200e40b428e8f891af2051436e913f0c8a048c9eb8013046e0974931957919e505164158ce3107640b424090070a3a2d8ca528d25028a036c08080f70da637bc009933d046e09743c1906f24c633cc1a287c3227a28b46388a14a27b4c6c0be933f14be3c945144d798e9220aca52902d090235e49a38afe828b20ac32281450de12f765ee8644a2371a2c44d510d861e4ac2843d18d0c56052ca99507386b6458a7c4cc170bb536669918e3f0142027412e8d99298a3cde25e8e489c7f38fc99140218d0a00826e1ca0b01ce29c20b7ca3b146e1e1442283fd1b863d8c41689cf133225740b78f3725b6216451a4f37942a28bc3028785139e26644ae8859146a3b7c990857b0b86140c38987eb04d214aa0b7ca3b146e1e1442283fd1b863d8c4e7899912ba28c43468aa9158a28d496d8a2f02de1f1c3e28c2f154a206c72f4eef828228b2772cf130c4d0da634283689d6b101c34588468aa325442a84dd18d021bc26cdc6d12235309e22694aa91ab48cc4b7465d90fa0cec2ec910c8c631a2c55345c783a6567a2b4d13f1d3905ee81d8a24810f021c52d923313aa05ea2a8c32508e5)) (q (ReplayFast.packedGroup 6 0x25cc03f807d00ae0fe41a4844f06e24db45e180e10c12058c40f88c316160b0a257c4af1d31389643a8e24a3b30ccc43e81f52962129472a91d8a3bf01e403a86b8a3ab2b142b9857d22db12e430a516ba072004a8b1cfc30722036c30b5149816649fc735867c95bf05dc56f513d99862c9c0e98126a1d312b42a650738e3a52a43de503b802a51da720c10516d90d5637e8355103d2fbe34c817726212bae0c68191027d150e00e8d7885bf0b7c0d2807a86fb238c0d48aeb0a860df457bc35d0ce219be415817c86fb06a4575854300a2238c3aa8bbd1e8620a483987c3003e1cf41be86712076117457b85e904ba46745f784370cea19bc2a386ed03ad0df683987c50f8e06a4575854311c61d541be8e41210f4d9c5f4437d90520df2720d0871c8229f44948a7a9c8345a472086bd15521e146884e41936255b44ba89e71c81421e5298a6f19d229c2839c1a915d6150c4718f339e6616e643085b910c53cce338955e9c8f4d9c4314b699fae29fa597cb4314ee2a245978a808353238c066c1a9019a10d61db8ba4835306a400f84350ce22b36559817c9057284452e8c53150110d60d480cd00a210d441587612b1510d60d48435150e16f635e8a7e8b7316e4ab6435da2b60d7221acc07035310d42de81a92af238d20d4c76104721c7c0d4851720e516f63b08215086a4c6c0be80cd00a21c0c41489af177a3d0c81d91410a2214548998acd16d20e442de824100f6059c00987d719e609348694cd399d2297a5b4c38727a23f2438f45bd80a21c0c7a185bc959b0e14ac987210e3e481c7e481a113a116f61c8824128aa01ecac386e70dda06aa21ac761019a0144381882926a2426c21a91410a22035c2de47038ba613cc2a345bd9e86426c9da83e304be10fc67c912084272b3453740cd95d62da43b08829019a173412394d90a2a1f542de40cd842a3ccc4148b6901221d840668cf31c8e084c0be929b02823bbc961931c842719c49db90650e06097a066c76116d23ccc109851110521f0c3eb801303d6334c33880cd1ae5334e0be8cd71ddd033666980cd1c92441429b8152842720a48a087411c6a531410987cf281a458a799cb690ec220ac799851723f61f548ef507ba8be1e7c4d3871d20f34cb43bf504ba8be1e7ca2a871d20ca13cc27480a120b635e281dc0b315ed3d9606d862a955b1d542f88aac9e8745b49ed4e89846e01ea63ac5f50c4a18840808ab718e91e4e0818792928f07b44a34e4f83da3f72716c1cd003138661ac85ff05662b2c8854d798ef61dfc2da856284231d0410891429ad30f84abe919706161cf26b0c14102f9331e9da80129793028404e86d896d3007c3b08e3d2466218a59dc87b16d126360509286925b20a4890913509ea03f4105872091ef298c5378adb14f90eae1d9883a84f347c439d873d0a3a48d200fca931052007c47b8a9504f220ec1d9892d14b62ac41d58a8c925b20a400f945114710eae13c801f1c7a20a43e1939d131a33ca13cc92d04f2264c5124279803e20a4496827914b6283c1d58a7511ee2a544f7897d13721f143e392330642268c9c28aa4925b0eac53a8a0f11ee2a5451c80e7125a1a14543867120f605f2496ca3911ee2a544f7897d13722cec47b8a9510f62c644964b3ba77e296a1d5c8f7152a20a400f8b61167637c459d88f7152a0eac496d25f10850eae00f882910760eac5128b612466296c507892d272a29a259dc01f105220ec5b08a5b141e23dc54a87c50f8e2cec1d59233144a0c8488a846f1f5e4e14a4f8d330d120d644db8a869677007c414883b16c2296c5078a3911ee2a542018829003e1f0c55792750f063d5c679871f14d209dc10c8ba1144923de59d801f9792007c6638109150e23dc53f86bd105232fc6f248f7998e358452d8bc9003e17c447b4d619792007c6638109150e1d243aa8829091a29fc35e8cbf1ca605f265fc86d10721ab497b8e2f210e24225e4ccc702122a1c3a487550bc2179c65f8a7491ef1d543a4875710524adc47b94f3251e21be28d92e6803f29d46b0886f14722f245078749151a1d545348757144a331c81d8a39003e0d3c0be4d6194ea1d2454687550eae331c084886f14722f2454989b912fa27bc5438a2514d2283c26d881f24ee184c37d86fd01be222430780e50d06226a5e4ccc710da2f22437ccc71ad221bc6b04d698eae1d243aa8a75144a2a34534903b141e20a470f8d618eae1d243aa8a75144a2a34534903b141e296c0198cc702122a1c6748a7e9a8703dc0a94cc78e92331c546925f0f6e1d543ab8a93152a1f1c3e290e914ea19c40be8d43141e56046768a5a9a8719c40be8a6909b628944f7897d1372011c68d8a7f0bf21b2c96285030a59346e686868d0d1e4dcc7b68d1f1c5a350a663c74924be20a43aa8cc7152a2a4c5438ffd14721f1c3e288450816102442186890d0a527c53a848d14fe115c4b74cc78e921d54546925f15262a545438a5b0f8a1f1c42189e1266a1a2c344848d293e45a453f4cbf891a29fa644c86d179530f62fd882b258a191c3699428973720ac6b493db12ee158428d8c3d2a892dde26a870e95c705dc5714b4588123d947494b35874a2a723c9c79304822ddc313838d09de4f6a3c9c38f0f260e4a581c7e30fd60b141778ac28bef51a4603437d966a29541be8a570d7a) (ReplayFast.packedGroup 6 0x2a406d80f5027e271a157c21705520aba568c2fb0156029c4fb8e1b0e7927de05580ad0f861f2c3f489f293b30e940fa8ca8925740b428b85f119864b6418348a1815602b44ec482f89963b421e6c20913f202ac040807f00fa016c02b80ad00b220bc4f983cd13b252721e6c82f13e60f3417d80ab015a355438f482f879a20bc73989ea8c331e5c8c143cd84323a8a104c20913d60bec3cf83cd2772186469d8bba8c33517c30c93b90f3e1c74a2a904b0b064a8469e938e8c334d4c56843cd84c20bec10489eb0f3e1c74a2f89cf20f6269c6c4877b0efe1f2c3eb858306ea004c4e9869d0d9e32f41e6922a841318644fb8209105f1c041308f7e8c3322844f9870104c202ac05686190fd638ac7bf87831256215230cc61910ea275a30cc82f114227cc38082fb04c202ac05380ad08ca51841f587eb1c563dfc75182710f061f0c10c824d0ef21dec42d873d0e7e1614410882320b2130c89985b107220efc30c80f491430bec13088a110e63bbe4eb8e7f815602a4224847291431f2c3cc877b0ef2203c4068dc705fa160419e8b3f11410bee05580a71c360bea3f3c7c31c550bee17d89f70eaa1d3c4f9805900b601f403f808100ae39fca4e87e71d453a6643689248fcf276c05580a7015a3b4429787090a063b0c3e187e685f7016402d807d00fe020402b8e7f293a20bc74c82610156029c7bf82711d46093410c82fb1de627cc3b78f0507220fac7774f0586b24f6c4e9851117bd3bce05380ad0f961d4478287449ddf02ac056946113ae10a44ec89f8996b139c31342fb9d4639fc1308f7f00b2016c03e807f0102015ca4e8cb505f64f6a765c51b0e8a190c881864685f7036c05380a9027e271c08189df1d961e0c38486170c261a042f082fb13cd32d606d8ea3014e39fc1308f7f00b2016c03e807f0102015ca4e8e99015204fc4e3810313be3b2c3848cb50c253b2e05580ad0022276c3a887eb13e53a6602c805b00fa01fc04080571cfe527413080ab015a20844118727105a278c76589db0ea227cc71587eb1efe3a8c3c187850e1208644fc892b0722216c34080db1d32185c4ef492b81520fac214892b13ad3b2e02c805b00fa01fc0408057293a098405380ad1efe3a8c29882190996136c4ef8e99072218a472a92cd0ef21dec2c282d500f53a6605480db020640f44e34e7f8e96276c3a389f30156029c0568ea30a6208642658d550e45396679b91449caf218c43081c11cae396455289e71fae278a72cc9b11fae26b272bc6c50d8229ea659d09306450c5e3f28d39062d2f0e36786788c333a04157c2af0c312e469ed8072970f07b437487cd24c12ca61d294b096170aac1f34b098ac20bec97592d095a70e8c5d9493192621a2c3448d909263211c42184070f1e3642470c33500f5229e4108b908ed301ec89f8b8e8cab1c7438f84f7046608f438b807a879308cc11e8eca85e31ee43d693488007009c6c889311866086c72d80e1103e000c74242c38d323a720fec3f9108e0b0c453834902c62c2401383f9108e25cc2bf83b1103e0b346c888e506e2182476f81fd0caa00141e442c3961225cc16683f9108e15fc01380c302c635c44538e9083fb2c244b982cd07f2211c2bf802702c61da488d41b983ea52c42e88dab102a36d481a40c387f2345c06183f90fb6404442389730afe058c34580271b222394178865511a60d2440f83750585030e3ed89730f0a40441fc884716120dd40618189262e0bc40fe806f11c1030e01389730f0a0fe4423857f2022058c1a4888b1b220ec446188d311ca207c11582f1018607f40dc476987f2211c34589730afe058c1a4876915a50bc61fc8349078a4c5c17882be95a70ec440f48d994ee1e14539484994e61a1454247698caa17b40fe931687630b348e782c2829f1da443d8b190ed221ec4ab814f10720ec40a0414f829e0fe41a4837101b633bc41086250c4e1a04227884926da1e0c043829d20f11da64ab88d914ba25cc3c2878314b20d9458482190e3e1d8c777414f8ed220a41b2887b029e2b4c53988e311321d245b18d9895a7053c3b4932b14ee1d3c71e8ad31615053e3b4814f26562ca443d834907f239fc3a78b86829f1da443d8b29029e0d945e1874f0eae50ea5e1c87b029e38f48098a0c96530fe41a483b107662c241b88b0b0432039c50687490e42238c594476991b20fe41a4836514a62f0c1b88d7101ce28643b48a0297870fe452c8e5919652ca657f801d27352c2e1fc834906e22c241b28d711cae344a46ccaaf08861e0c9b6829d11b22c2c3809183010d2c2e46c87db1856110c5e18189155e15fc1a48ef702c62ca474848d99856110c5e18189155e15fc9b683491dee058c1fc8371004a364446988d91d322ac468b81fd161608aa74cca77170f30a45a14b0b88860d941e082611e4a4c3a46ccaaf185615fc2218bc303120d2477b816307f24db41b880251b22234c61980db0d02349458481fd06ea08ac1618785137a4d94540416387f20d2446c816293b31e143f54163970e279c02d805700fe020402c807d13b252740b189df06922c2474c881f0bce2c2c4f14e998e0a25ca658c753214d2e1e0b189df07f217cc88f884696172e1c69249d982c6277c4ec84cb09ea3b420b1c16319611da63ab87691c7a02443c2913885871c1477941638d0a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c5f14137934a00d401b803b026e26b42968639099617742f389b116a20e8209bc9a5026e0e844e589c30be22cf44cc8bb9105a0b0c3408caf136a37ac4dc42c3874200d401d8cfb0c4104de4de89db1342269443e83a1006a00dc01d852b135a14bc29686390c7616fc26585e70d7626c434c8ee905861bd406d899103b204da295c9db1342267443e83a1105a17c429581ed0da61bcc3f3864519ba44fc357812303a2146c19c84a309f604948d181070c4d14ae63e852b002531f61d089f18be21b441fb452b934a26744ed89a11a0a1d4c4ca83a10be200d401d93010b7e175c4f886db0c42132c29549f1874217c441689b51396270c01c80350076337474386210d02210c13787090a5503e69ed80f893bf44ac0b381aa933b1d1c7368219133a26547d889ce93a70e8405191349397276c4d089cb074126a61d080a30bba3a6a4cec039006a09ba1d0c9df135226444e98995007200d401b83a1167a0e7409d899d13320d1406d8cbc93df0cec3a99266935300e401b89f11352274c4ca94f513e626944f789b5006e00e41d0899d13a626546bb89ce8f9f1f3c3a04be391163dea4e9c035007209bc01b83a11aea0e741cf8999068a112410c899d1342104c01a803707223e844e949f98a2e1d6454f946293e71d6428b93fe93e331f44d049ef806a00ec75e49df9342276e01c803718f9275e3af823f084e2c024e9c0db027626424e7cb3d1331272e71289b8938f040c4f889f7009e0ea40f593db2a6e055a4a5c74b105a145c58287410a7a1c8410585af23e23942424c35129051ea602b86c10d862aa443582cf0d0a1784552890b0f52018c0c881870c2a43a432f47a980ae22fc2f091d4872b015c63b8119202e219459983951c89124e5418a790e723cd2104ca43149e21ac523413f82d24f1a056c2b3055605cc0b4855700f502ae22494bd14b1029e8998dac8103124c14c829b04b2459a03fcd031e2e2ac4424407d929609243bd405b8e4212f457f40598d1a385a011c05700463d54026405780b2016c03e807f0102015c053949e815321f4251881503da276a053c0a713e63bbc09f824d0152434c4e940a98412272c3a9833b20a21f2c09f825b04a601ec43e81f3102a3f744ed40a780b2016c03e807f0102015c053949d015602b43f5878513de27e473f86ff13ad029e053820913961ea43a68be31da1029e10489cb0f523c544e780a701523d5c4ef89c70412272c3d48f15139e0d1c09f824d073a043c5fa8eee9a1747c42a5c5170a951ea63c187a913e602ac05687ea8f533bbc68589df0412272c3af887d06762ebc3d489f9027e09346aa87830f7207cc42283eb273e128cad089ce9aab21f410489cb067604fc8538dab102e1f0c86e84631566274a3d4c7a9167e4dfa685c20913961d7c09f824d014e02a473f89d7067621f45d790d313a635dc8c989cf2012271ea4a89c697d747c4105871e93b7174400947e78d563e0209fc7e713b604fc10489cb014e02b429785030e821d4c4f98e2b0f861d124f5c6b70c5213dc2778fc324f9279e86891348fcf279c4f987e70412272c3ac813f0e79279e02c808100b601fc02b807d0412272c3ac813f1f16527a4f1c10f2b2922868688ece905f1d9411f838b17d64f6a0b1c04f075e07d45fa90b103a607442b4833527c100f632e803d0f5e2cfa09fc13f13a6058c4ed882d13c6113c43280a7015a342c7764163827e274c2278d55027e274c10489cb0eb22acc3e18b2b13e627bc37f89f9114227ac0b19333139d04fe09f843f2726275c22c845b002608244e5882d13c625bc4f38d89105e27ca6c4c0ab015a1fac3c18d8913dd20be3a98fd110fa532a09fc13f104602ac054882d13c611cc4b789d713ce27bc9c58559105e33e43bc4d55a726275a65ec41327f12e1e1f18ae382da01ea417c077010201fc03e805b00ae01647e487a50f3652744fc88a113e504fe22489d70412272c040807f00fa016c02b8059197a27e409f83eb082621144e78783068e0dbc10c882f293a1e1438489f30cba3b42417c20913961c7c3918765105d04fe22489d710460f8c1f0815d170e21f44f98d550412272c65e89f9114227ac6bb882307c60574410813f075e07d424e93f7065e36844ef8da51c36279c8458ae300f6004c36693ea9c3722844f5868523421784554860f0a921e0c4f784cb0ef21c9c38e4da1904246d40808dee970f208c1f1844913ae32f44fc820913962e1c70d89f3114227ac6bb813f075e3ca209fc9cf014e02a44e38f13027a368409f4e1b8412272c05380a90676212c24f89c7074604f409f89cf1e26368608b80e713c634944ef4b8790460f8c0ae83e10892275c65e89f90412272c3409159108635544f9833b09462e1c37480870ebe205a6aac68113de0aac89f92d113be279c7a2885f1c5532f641188750832554c8ac885693ef2b444fb494d90fa0cec431843f129a4fd424f81ed07d61f344228087194b1d7c5d74ad19cd208c407e49f7820639a411d91b4879b039c5fc4209810201fc03e805b00ae0164104949e85f7139c31042af8a3630f2104c0ab014e0bec10489f9079a3bbc5688821104620b44f18ea3043227dc138824d0e7e140c05380ad0a5e36844ed89e70a2a144465282af1979329694e8ca5072217542ac905107d6437c4224cbd814e) (ReplayFast.packedGroup 6 0x1402b88b8801700140054885800a2212444c005111122060028880913b001402b8aa49137001402b8ccc911f015c0028d1e9117001402b888e8f53001402b889c811f001402b808e8c77015c44545a780ae3642033c05700cd14f602b889a8a5b015c56244a580ae30ca249c4131fa50de684f85850a850d0689f8d2485871e042d9922e856b291479a8a42845b4fb467a42098eb20ad2052c82d1b7a2fc2042c085045a481405283eb08264b6c28b882d17be0822052c085105a145c8fd80a50d761b4400982c3244a043c1a0834510c21f0c6cf87448683331404242c38d7620b499291f0814b145c8fd92db074a00dc0fa811f27764bbcaca82c323e20e2c8a78235003223cc05283e720a60de47e691d3068100de0fa803720d50b0e9dd82c285734f6c15c44778396191a1d0c057000a0d3c5598ddf089e3bb449b8e5f0b4e22e404780c111ca26221bcc0a124ae56321a0d4f709390ae607a838c825b0bf474640d3920e1422042c11f03ea0de4116892900f2174c042887d025a3ed435d8bc9067e0ae401d80d285730e941d08413190612720c3ca890d0a29da096c08510fa08b449485d30ada0de40fa811f074a0d9423286810d56163c1d083c108260d640c3853d0a0604b4249421380ae2de4296418787821194290812d15061d2c1a0412d80ae357c4238843025a25b41098a7122ea061c32d412d80ae0014423863b12e229ec5409175178e061c3d48f44810b08b449485d300f20de40fa811f074a504c35580852722104c1d04085874a0de411689290ba6251404288fd2826164c0fa92170dee04b4a2b853d267605543e5838107120ae42888737042e03d2096c3a5045a24a42e994130d5607d437b85850b261a0408f875d094a11dc06d815503a654dc096906c894b1de43e687f303aa12924a2c3a511fa08b449485d303ea1bdca0985930826128422d80130b764e32116c875045924a68d1852b06f207d408f83a50a4224a42ec906b010a477c1ac91a69253468c1d283a106b251e41a08a6f14f62a04541892914f90d0600280571abe35141a08b79202e25145108a8b15122a148de9383178e1e1468f890f186626562e28f6e928b00145bc8d450d7a34641ca810f15222d040aa434194f229dc1098a7310c2219465783410f8610fc6ab849d05623a321d0d0db071e043c0aa80db0742509c4b78a7087432de480b83a1148e31e452743a1800a015c6a2834f1bbe24dc35e87391a3e4dcc544438f9dda3464523437983ea26541c791a306f2480c9b5811f0a4225141d08d45132338a472f494583ea26544a28521023e4dac1c7920323460de44c880130b9a1bc434083a528f2269406d899913532a0c6338a78934b0d641c9815511e648741f34999a5a21a0400988430f06021c2af8afb16124e640bc867e9323468c0d683a106b22b7a1d0c00500ae26445278a4512c2285c5218a4d178e405c8de888f154a244c2e293830741264602b80050c9a0e941a78eed126e113c4d290d2928b07d44ca838f23460de41d2809d216201140fa838f24064dac08f852100ae00141d291a3128a0b9c3268365132226641a78eed21a6113c72f89a5821e2e247578155113a023c70180ff1186239440f807b040e0aec4d0c29f133b0f0c1e58187036d266602b800505ce11945278a45142e290c5268d45202e46f444789130b8a266443187c31496267424e92650f06210c42287eb032a0c74a02499d86260bf45db4999887e217c731849c9323377c4c88864932b1aec36686cf0026265455086ff1bbe293c2098459056236024cac3a50d9a1b3c00988fd03ea42c402286bb26d6047c6ef886110ca1f0c4c883eb2346104c42290eb1bca1d2c2ea4991887e251424e8a45142e290c1898c77072e09c24a2c4591257360417e849c91fb07d42ec91d920d518ee02b8bab237a14b681391748a5700ec92543a19ee22b12116c429023e0e940fa822c871f174c34d86f0858707d41d2838b071a090411c80f5234e47c4272850f0ba613242c286f081a707d4902810324962cd421281d32a6e46d409680d2845b304442a8137894e0b749c8408583ea21f48359219094200dc92b81d50db100ee9ed8825020632d201cd1fb28c656548e99510806f176490c91d9287900d60fa906a800b00141d08037007600d44e991350bba18e201ac085132a276c4d083a1007200d447e899904de09c410c8313058608b409b88251322040c1d2838e858726d400289cb1386276c4d080870f0a26f43a887cb1ab908b6042899511fa26644e589c3074204dc4c88cc1215904de0428995136a00d401c826f044608641d088fd133200144ed89a1025e014409b89ad0a2e2c9c6618dd90da6468c8a38c19072104de02b89cb13860e843028035006e251474d813d027620642f3818b10864e2476f4085800a0e844ed89a1006a00dc01d8759167a266408f83a3132226a45dc8085135a18ec09e813b0d76076406d8d8d2a7102161d08005105a24aa041ce790ded001602b89a5026e276c4d083a1167a2664034899501061e0c4e589c3010a00e401a8005006e25141378271058a0c9c47488cf045a0e7440d9077158a210c0ca88448107273c4d2813713b626841d08069132a015404189d91321020e02b89db007200d40418037128a00ec79e91bb04e214bc09e82c50b86)) (q (ReplayFast.packedGroup 6 0x1b24456892712420c5422588cb120a0c6c431847300ce1f0c0ef868d1d76210c53285791e551fce6aa8472871f29c453284db03ea0e944ba8a7b1abe482c6a286130d020c5c06d86bb02aa1bbc08785d10bae0e3c8d193f524e2348a0d1c925150d03764e687db105203747fe81a281bb037441a8c1c8347068c06e817d106a288452b94cd150e3a64545871787e632320d1c1a310523ff451a89cd01ba05f441a87db0281068e41a8c0e81bb419c54581a3146a417406e83eb0e2e2a148338a8b20e203748c9887b150e343424587f30e9e3fe23f9c87b0fe620f2686c79b10f6343271ec7cb150d03764ab80dc9c2f49842e885d71c9e004a686c74f0f96203a06ed06715161c5c54281a3146a2a245588a5710f62a1c686843f1b0e385c5de8a0b20ce2a2c0d18a35106a288438b8a8515121e14422840908160d1c414897529ba03f42468d732aea12a41ce824f01b9385e43d81f521c934368338a8b034628d441a8a210e2e2a141128a890f0a211420489751a1a2ed45328e8f12b63a444214d0da0ce2a2c0d18a35106a1c5c5428a891562295c43d8a7b016a282c71e81f507661d54250805508b6516a0d1ca870e2e2a148338a8b106a28844ba931514ae55b40d18a711f5a2dc453d895715120df48b48c8d14ca10142038b8922ae385c6864fad906a4c54607d56d14ae28841f58c8d139b255c54441a38e2e20d4543931514ae2a148338a8b1442255c54481a30f0a0c847d68d628347303c54383ad139a4c541ac88291f5a35a48cb83e110661d540508bc90345303e38b8835150e4c5452b8359150a419c5458a211052303c41c887715121e141908fad1ac60e349518d2120c1358e20e94010fc9303e38b8835150e4c5452b835920ce2a2c5108a85105241b420e9079181e0acc56587c3107221dc6b18a88a0f31c5c41a931520da10741f5906710520e2483c90a1050e35ca83cc717150a2a2c4148bcf10ee41c66b28a88a0db0d641c6838b11e64a8c69094450332006400d80f4a0cf3224543505d94ae25d4ab68abaa0971f1444e48358e2e2a1441a887710da21ec5448a8b14ae1e144c98aaf146920d6414875710692c6637f8a868e2f2c6438b887b14ad407641483628e2f4074232871710521f0c3a4939d0e7a28d4126956d209d4076232956d10c51c5e80e8a21163221dc5448a0b10521d2438b81a9131e2992820d1571c291c5e3a4901d08ca2e9438b93c9076d1c5e5d28749203a11941db93d30e4213dc543912f0f46041438b92ab2af2464281ac9a721ed40766728a8b203a264c51a501d92ea32d2809d45f150d3faeaa283609f9f0d647e74883a10254a44414fe383d644140a94fd99aaa12927dfcebb19862c9c3a887d12b211a4e8e4825904b61a4c009812517293de67bc8a129f6b019c47f4fad90520d6415990749f4b20a494a4fa181fa18a27c0c015224d3dfe1d491ee9ef7025c312479382061e4c8d980fc9ee32f8c44e4bff97fe0a462f882909eaf1f543c0484d909a4d3455b4f559ad20acc16b87ba9ea718ac3138d3d284203f2568c82515a13d1e28d8e329e6f208478280fc9e532f846d24ea389ee3a8a792c8290eb53c1e32291c11e7118f616e863c9e0b096471b4ef380ea505416c8b00925b44d42f98a8b125a1f0c5568fd715053bbe082941f00f53ba682e80fc9583223c5604edf9fc61c8a769c75d1da53b4608081aa9833074c60c4ecf87960b041e24ebd991a288a759c01515293abe84987e49d5b05e48a44ea38f561c92569c23115a53a6e84d93b49d23065447e4e8d8286189a743c08710853a162f984ef1ae539fe9eb86449cfb08e47d04e79855201ea731c8891135397600588c2826f21ec1d981f5201204da63ec65b0cb2377c63e4e5b91021292722c4db160e1c2c1668c329c571124857896f1469386e50390af1461385e3468e15911e12926f5c971150632d45194dab8556212684a9196872b208489f87fb00f50376112895b06e614f406e8888800b00144244317800a0e5202bc00500ae0c5a498c0571261000e002805700050ec602b83b09b4b015c7484d9f800a015c7564893800a015c4494d9180ae488a1b4c00500ae0da2581c0571605362602b91c29b03001402b8eae9a37015c0028d1a89a7015c00284d29aab015c002928487e3015c1f8409580ae025266cc05719b1268e02b89a29a3f015c0028e8499f7015c002931e999b001402b8f529623015c0028b109897001402b8c4a997b001402b8fd8996b001402b93be991f015c6474c7d80ae558a4a1c057128506be0028057035d30ce02b93388b47001402b85a297c70014a6a4ba380ae0014a834b8380ae4dca2f5c0050bd52d4602b8e7c9587015c561479580ae1e525a0c05728e12cf600280571f7d246e02b891a966b015c80e4afb800a4952456c057000a22b256fc00500ae2e8a562c057000a45ea1abc057000a0d5a55dc057000a3c1a552c0051fd5216602b800510b12a8602b914c9533015c8ba49db80ae001488849d9800a015c87a441180ae10424e9c00500ae38522f6c0050bd9273e00290669397015c84849c3800a41c24dec00500ae41024dcc00500ae2aea4dac005153126c602b80051f5926b602b8f46934b015c7d24999800a396a4c4c0051d65251602b8005170524a600280571cb923f602b8ede9173) (ReplayFast.packedGroup 6 0x17f63428c2b186229522fac8290bfa20fc3028b250bea05f44718b99146e28ec76b8a2c973317d45c6c14f02f917d647185f4965f03743428605165e210c3c28a7d186228322fac83f0c0a17d4592867101ba1a145c68a3b185629725c6c6851a052c964148b8d06f9002e075800b11692c5e01480250c292c4ea22910a959b4c9c8f849b39c5a0f9a4c7cfb509c125fe51780e7140924be05d818502c1242645f889c90db039c1b4482f905e336c27991a28c470c7c4cf45ad8ce200547c092a123110d8e2288d80842b0b3c6d2410981b208541b18623121204222c4cd0f0b1216b2084c86d1052338c3ab810908ca26ca436c86d27f6126c496c01f15992426311890901b124964b78a7e921305f44148fdb19c521a65ed8a1a8c470d8c06c849b1912007c5e943b3a58a1aec434436381b208541b1817b13364ff406c417b90523ff4084886d1052242437f8a750dfe042450786ff14d221b444c86ff02f628e21b1c86d06c64fec52d43638212296c5168a031f4a188c529410990da20a45e78ff510720ecc6728363021224b450c8a2d044a296c4928c8907d6345c0be410990da20a441c83b3179e126c34e8109192231949ac8d37156e07c437986f90d9a176a496c49b012221b44148839076600cc6718ff5179e24b46449555003e1e0c6388a24925b03740be931b1fb652ea1b1c86d1052338c5e78a371dce32245464215842a036606c85f506c517f643b8b9286c70d8c06c8bbd176a21ec9b3436386c617f43388a8301b224b41be929a925b0d8c3388fef01b220a45c6876d25c117f62fe8a13150609d406e45fda10e21ec06c9087076617f241dc17307c51d9e26e868318d9199e43c8b33113903663b380d92a4e28a206cc0d906c629e45488987107624b433880dd125e297c9b38a9512fe2a5c1908bbf1ee6199c36186c107fe100444e8f310a5925fe414874f1f1609346eb492fab021d9a496c83b0ece05f44968a5f076605f443d9024925b03647088a9090771d9c1b18a3d10762a2c3388fef06c620a44ab8a9704c204bc54a8b9b1506406c7fe8a5f0642244e7b98473057a45a439cc73903bd20ee32688290ece28f44ab8ffd0066421a3b3ca130ece297c9b38a6d06c629e406c95711522261c41d8a3d12ae264c54b8a9514520c8448980dd125a293c497896f150524be5928b70925b011c7608f73125e21e4496492f8d82377a496c5e1113a223c04a8c2f259e2622489ca1301b20d8c4ab8a95152e297c53c95711522261c3388b9b02fa2a0c9698e472892406c8b492cf0f8e262444e483b94261d9c9b38a5f06c629e406c8a91092e28a43ab883b0c9a19c40be892f152e02d48ab897f03b6360241dc0d906c629e450980e72ae22c5c06e47679ad60364548836314f220a451484971ffa28f22fac767125d0d8e4ab80d906c613f6556848c875720a46618c950eaa13f21b1c3ab142603645488829150617d41b18ffd147a250408b834706e6036c6778d1901b91ce63d488c886c72a0c1d580d910522a549b383630eaa25bc54585f3138a33d439c4363a6ce2a0c39c836317d11ce652f83ab1426314c0be45f595060eac50988290eae264c5b08a3d26ce02d21eac5c500ce244a1d5d527075628a41d3874f152e0f5441285f301fa17d454a958114be0c8494d866705660facabe8d870c7f53fc91743d590523b241d38a3d068e28a41d5874f152e036454889411052297c54a83212536199c6b984010e9e2a5c06c8a91130e20a465083731032036c31286270d02132c6248c7f0e561e0c04a8ecb01622a9406e87390176196a1d5ca2901b22a4441483ab1076297c1d68a3d07aa2a0c2f88e11149e35cc8e48bfa87ab20a441d83ad075603649b39187152a45bc1b1c82926c21a642f98bef247635cc25e94da81b320a41ea80d916461d241b1939d294a28f49919367049a413a1b1c8291e4a2a5c1ea8a6d14262c8c52f87490c7e0364541836316461d2432a936712de3acc5454363925a284c1b1867102fa03645418b2318a6297a496c3630ce2255c414939d294a4a6a1b1c36301b22fa21b1cb2326cd0366414875b01b22a5c1ea8a6d105200cc5098749205a2d8c57f8a5f04320d8c31fc98f14510d8e41483631a1103664148b130e9218fc1ea8033105203645ca8127013e07147c486f1227e52a499e8b990c3e264c4bb916081b320a441d80530da21b4c009828b0cd2097430083b72356036231fce4b105218fc36e8d2518be032c83a463fa3362e544149367205a049406391cd1a4a0a2c3578863152a1f0ca5c43d58ec20f5468693670c7d0f56414875b125a1d8441481a928a60f549b3899325c524b63b0892c9a1b1d841ea4c0f860a3e624e6c4bf0e390d6e1ad8f02924f03840748e5a92435044a03483d820220f204cc4290132216a465cf5301b6186c391885b04320fac1bb483d875e550a41ac153032e0c322e7c0fd0c49113628a85cf0a8906d6224844d10e22a241908473036a2f4c3e387c51159113606e8465151621fc2248b89063720d4226916912a20c6c432886314f611cc2388841037e1f0c1cf839b049a098c40d870d105a4494542431b889a0c6c4ba90c5157621940df8951107a18ec45a84a508e645e41cf839b1332099c1a98611027a03aa41ec68d108615f4921860e906b431453d8975177e))) (q (q (ReplayFast.packedGroup 6 0x2f6c4d3882504322ec40a486d11e26186c1f4899b21e22b9401041498e962f6c8688bb105be3434ad18149076e05340a581430e5a3f2216fc4f5279e4344410874b0e422f6c15091211f9a036c6a380fd104a2ec430d81490f423f2418882df0202067c56383bd21e24a6c24e933f0041052641090d109ea4f3c3a5872117b60a848908d470be217cc07e8bb10fb251fc8398bc9020e1c0c0a48d8c8c37186c86884f5279e1d2c3908bdb054244846a38bb115ea0c3c5f4854700a204046708fc90fb12fa60e680db0f86269c3c185bf182e1fbc16f83e721e2117480a929b0fc63e8a5edc4f501fa08e43904099874602625e7c2330e9a43ea5cdc7cb10212e662ec87510f964294129877b05662dae07e86210c4a13c4895807a967703f47bd4b2f809e0a54a1c825900262c0e07b8fe295ef0cec24f891d214e071c7e849afa7b617fa4a4c6250c42040427b930a8e6f1cdc344868512da14b239bc97514e21a342964607888e3c6c23843b194e21a3c3468975103e0ec4422406f8d1e1a34309837306e20ed4100840900de14f21b3ca7118d629c407389750c261cdc07386110d1e1a34808853d11f6234429688c7094a0d9c1b88f9703fe22021b3c0e70c221a3c346861308060d9c40f83b5040213841158bf903f73c3c79e418792ea29c407389af150a20742f185e5184a0dcc0fd8a89030e135c3038d1f0ebe2882303c2190996562439241fb94e2039c40e8373043230942f285e312ea26bc5429031030e347c26586071442210c3c1874d0e49061e53880e7107e25d43098617103a178c2f2951f0d021a343478f2f06e60fac42084091e2e347c29e8a21111207ec4a4818714e21a3434789750a5a23a42528b030b8232cc3f287c715b32c34447494981ce0dcc10c8975135e2a14290812f00a621f419d875f175e0a541cc8949087e1744251830503da43724d7c4db135e184a566c5d10bae21f49d191a3123a071c0f98ba72a8126be67b868f1b3d252619d80e703fa291c43e8949135e2a1426d80110c262104a8f49af867621f43af88170f7207cc8718fdd275e36d4009494981ce33dc542875f2b12205a24ccadf094a14b44318d55118e42ea0d9c949064212644e78b1b135e3cec7218c710a5a210446384750366077c4308911136a166c17a8e750b8912662038498935f273c1908b1b088e26ba4e7c78b1e1526be17c87c5111e3dac2524949864211bc88a82bd08e621046388d150aee16744a4896d1efa14b44638951135d2526190846f108231c468a859d0aee100c23982bd222a1a144ba8f7d0a5a14f446388b3135e076c78d881d06a6273c0758948935f0c840ef892d05ee39d24bdc52d281d24b63ee859d108a23de44784050949030e0618859146922865058a471de2113c1a7876d9fe6360204ccd77047e4ccc7d8915d0e421e0c2c8882527b64b1c27484ef097e12f4a2290a30cfa026439d87c3237e1db4a1388628edb2aa45598a468ec30ce47ee475b811e23b239bc347095d1c5e3ae84f50bb217f42a3823d00a11b465b681011ea517f63ae84f50bb244fc45095848beb4634784923928bd16f61d78db68b5b49e469d44818676402221ad0d3049e0e82182c87d0ebe0ceca6490a6855b0acc6c382830a8501fe4148e8526c1005600a931500fd00564ab807f0c0a005415680dd0ce2264c0be8b9b06090ab6342807f12ae0054156882910d63a1c95f83eb19ea2dc492291f086bb351444740ab94aa1c5c50f4015855a0054302835d01ba357c34288f70d7a02ac432435d92ae1814338817d06ba007c66b8a5a86bb18141ae843514aa406c79982ad14b200545288a5512ca1814338817d0f8e346a21ac6050ce205f41a7931b086a1f0c9f344358c0a3cca1aec9570c0a024457b42ad92ae01fc00a8605203a0ab421a835d0b5a2a4a21ac07f002a1d2430293e5105210d2156c07f002a1d24302901d27ca20a4156843592ee36ca185cf9f024a473457a828b07c90ab600a874900fe181480e93e52282016c10c939d055a29545318a091742287a156c0150c0a255c15680dd0ce216b44964305803e2aca156c01500fe1d24302901d27ca450415686bd1d290ab6302807f002a4f944ab901d10523ccc3e1801f19e6097c18583050142355c943817d263646244b787832a9909de2de8c06814b004c2e886d1243101fe414807f10f6387c03f887b10522dac4ab80a5002a181413b814102fa19c45978481055e4b9a13bc60504ee177ca698a330ce205bc0be4277802a28bc51d8a3712ba181456d868501ba19c40be816f08a23bac80d8d1a80ff255c0528277107e181456c807f0ce22e3203fc83f0c0a01fa13bc0a5146e20fc302895715b21e1496b8671227205f20d4c8291f19029641485f50c0a10d459d8c41002a0ab43b1848103520374816900704ee1cdc2fe80a5024a55922fec6851be110d600a85f510521d6c0198b23086917d63028015035203742fa8829167652942fe45f58e9220a46cc42778e9220a48f38e3504ee016a0d4c6050ce205f400a85ad029e28e200ac605105217d44d7875b035234343b080dd25b63ccc41487c3003e479c00a827728ed1d8641f85f51a1a20a43ad8605164a06a43b687610c9a1a142fe8d8325f6210c3c18df1159a35ca2fec64d0bfa28b45198e2b13fd17f62fe897b1405) (ReplayFast.packedGroup 6 0x2adc543448590ea10fc59f847b0d622d2437a41b7887e078451a8485068e1bdc52381a307d62cfc2eb8a8906e2353c72f8451171230ec0c28909036d1cb6358858d10b91bde22c8d22834721d40d1448590ea172c59f81a288f311e478e84850dee2a242df8313087e078451a897515160d1c8088af30fd62f1c5c48e5f0f16385237bc30103c21bdc51a4479890a16fc23c8301090e078451a852f0def174440588050026442422d838f151514be542831315121fac3c18785150e2a2c42e877b05a234ea242d241090912de2d6915f10b9121624284870ded0e3e0fe8a4683c312dc544887d163207843e18ab3148e218435d838f0a5e210c0f6846318dd0e3e0f087c31566291c2098b19096e2a24431843f10fa1cb4510852f071e07b450583a509411cb61d1894c871f12dc54481e10f86218c22a88610d761cb443e838f14ca176429781ed0ded14be3e68a86871f011c7bb8465115a32441648afa83c31cb425b8a8910fa2c641b2846512ea07841c78b29141630dc1e089950b7e17645328053159a28840238e6f0a5e140c64a87831c2e49c40ec86e3027a043c4f49574992b210c422857b032a2cd41cbc2cb072d265658c84b715120e3c5948c3706b20f04505887d08ca20549308783108621144ca9589150926560ca836512ea265410c82cb166a10349c488ef1032206c37e86fb117a22040b28111268203124cac19512ea1c4c2bd87510ea62cd45328a21072f0b1c6ff438f87d6468c42285d70f0649820f0c4b7151221f4189833906760ccc510899514ca0e5c0f08a7b1922282c1d2852b071e2a143a393e5101a097c3d591251046469a648c12f1bfe045c61b82191e7a0d642099340872f12dc544833b132a0154199833910fa17442eb8013234601ec0f68dd5186e05a422d8b8483c312dc5448333287a18b44ca8a65067628841898b190e5a21f423289752432282c6ff80471cea09341288d81072e20b409e8f3d224a07640c58a850dea07841118681118e210c632c78f0a59265625b8a890bb221f44ca8a9d8ea220324cac4b715122c643c188430d02265413e8a86932b07cc835472d896e2a2422b8865037e218c3e181ad1dda0e7c523824d150e1cb4009845905624d6a396c4b71512115c43286bb0ba248646328a0a8bff07cc13e44b78e5a291c54385ff087e116422d8865002612dc6a281bf153912de58c872d150e17fc21f8a4708b2116c00984b714e2265450581f510ca1aec5e389751b02177c9c1813b0f1a210c4228681058e4f0c3f54995a0622e245e3897518ca3604447808f11362b7408b85df2706243c46d800506a20e7c09d82550a0a1e344ca4c659a8a045454eca7b073e20b464c44b796321cb42ff843f10ca1aec523845908b6004c96f8a0b153a351425b8a7a953b2e245e389751b02226c56e81171036207400286390a0a12ac532814919762a12396cb1912ea0f04227834f1dda30dc5c48e5f021e0e940fa8a9d182e29c22ffcb19178e0d942328a47150e2ad47e782ab0bfe20844168a7b243a406c6a2888f11de243c48a8c65108621140ca840d00ca0b1c16586910fd6177c39685c5150a35dc51082731bfe149c5058613074a07d406d815498cb2c6453d901b178e351444789750f0a1e343c58a85094a06049c18def14e117fe523846516322a1c7e782b1156a104c6c38359178e25d4632862d2036351444788ef122a32443c6878b094a17fc9c18a7099230d945238359108621140ca840d00ca0b1c16586910fca1cb43e18a85104e47e426280d698cb104c53d8a8706b2361c6d94c419e360782417c3a3105d2c6658c8a8a9377330c59389bb1a4930de52388a1069e24da618c6ab00f220841ca926b0c412dbe07e8b6f167514ae0fa87e71952468c9cf852b00a9305e2288bfb911e2e0a4a6c7c312992fa64a7888e8fb31e143ec8e8e97b71a042ca4bc9867652c25d8d0ad1415119e223889c83ff1e142338bb11d4a32bc2bb81fe976327741a88d3088cf1f145d841ff92ea1e144228405195e06540ff8d8b0a5a235c5e482550732119c22387e5125a1faa5e4c78518e234542ce8bb083ff1e1440d8caf108a1c340ca81fe976325d423287851aca101c20291572ada2b1c5d8881b03fe1c325d8c3991cbe3334572cc3711352b1e4ee83510731276e4ee825483ff0b2c3c28975103607fc1a98caf0e1632f49c48e908883064459a42e988820fb4238834906e2062c3248c3507860ba494847ef8d1a1fbc6158a348fdf1a345b98a4706b2210c2be860f0bba3312383c4d50e0e001440f47d98f0a37e410c860512ea430442284db002230bc1f582cb0c1e4cdc06d836d0dfa1bec51a8c33137a0e4c0d980df14ae0e94505472d8d1e54ec53d80590f0a25d47479215108a1bf440d861b0e42142416387eb0fca2404560472190361bec28485a28da3169c4ed88d3133e142230dcec71a71142608d839b038231da132c613266e03aa09dcb81237a3852037c347126e207c5a290c3073a0e6c0378a09237a18e44d28c7680df0d1c0738c6b0c2204ec132806e86bf1424255861285bf0d7c9e042b7963a145c8f8864a8293052489a42a19fa244920a6c28b056d05260a484f5279e4f320a4c82121a213d49e7874b0e422f6c15091211762052427a87b90fde0404ac241499042434427a874b0e42)) (q (ReplayFast.packedGroup 6 0xe430288fd0de2317c0c0836700f212262c08def213e03f21b3d3871af100e6538828d1512030c3e181b710c22a2c4318975060a1e343c5868f0a5a210423c8187150e078451a834708aa0dc44da8e57134a1f543068529007229920c3c1e1146a030c1468a89150e1e14542838f09221e2c3c689751416061c24483eb2326211c24e8a71185220741b3449d8c0a13dc47e872304323fa20c3c0c303c228d4340849d030e361c89f80fd05564bac1f285b520ca3b920c3ca0b12ea29c46e186110bc6061c30b90c3131d12763408caa8913078451a80c3051a2a245438785150a0e3c248878b0f1a25d4505848914e2370c1b385cb2186178ca8f8067108223fc2708616891307842448a3489231f5437b44899b0e03f4244849109de35e41b082ab170d124639186290432036c7898373068a0f8a244c0fd00ee13dc31480af1e26032c1f1442ba202004a1c7c38f146906de23c81e1146a21d40db81f5141610ac42e83eb0832291c1a48c291c7629c2215c87508f234ec2158854836f21d423c828d03c206dcaa98c1c836f21d406187c3036e34ec215833519fa128a0dbc87508f20a3454480c30f86217437a84190b7e06dc3f48863062643e223cc783060a2a2c23c81f3121111e63c18305151621d41468a8901861f0c23c93c50de911e63598908860b0a3454480c30f86078451a8843202221142058478854b0c3c0ea85bb00250a3671e80c285130cec65241a3868e24da061c1e1146a068c0618a8905122a2c14682a5060a2a1c3cb81fd148e361c3bd8779134e02b41f1836115461c8a242c5d90eba2032152ca8703c228d41448a8b0346030c5448a8503fa291c146887d054a1dec24282b1055617442eb8e17002601ec19d880b02d20f8c60788231f1512163bd8d87150a204c189833b14420894136824d0ef202b41f1882306c2130c3a242a583c228d40d180c315120a2454582a514ca0a347d4887d12ea1e0c13e8845108607cc251833b144208944ad8e8f1d210a960618a8905122a2c43e81e1146a25d42ec8b2b144208944ad8fa9153a1e0c7d5870d18fe210c40d83b51d210a361448a8b01862a240f08a35051a175c8c9838e851b0fac146878305122114545428d87d6030c5448289151621f40f08a3512ea2034409833b1442211c0fe8a47232621142b68747150a08947d4906306ee23e4387860d11f90a261448f1d15090a260d180c315120a2443e82a5090a0a3437188050945121615280c3151221f425b42a581862a2443e81e1146a0fac20c8b3f148e175c3d78813067626fc510428990fa0a2459f86b10bae1ebc37a849110250a2643e8289051a2eb44028bf2851b175c43e9109249e202c960428990fa16b442e90e31759030e54380c30dfe2a2a0dbc3af186d030e0f08a3512ea2a1c0618a47051240440db42898302102c42388452186064c3c1878514e20ddc54282190e46447460641b7950e06dc0d181e1146a25d40618a471c1212143c18785150a1de43bd82b1161a122442383eb015a0f8c1b089cd0aba2a8c009872303da0a941468289093902b615882ab015a004c2a9913115c512264ba878b0a5a1a045e3889d0b2e1f1400988eb1cad12160f08a3508ca210c34084790f8a1f1c242857b0d1a15dc5388b0d011e23b47a080fd12b62a140a48a651cde42d4505448583c228d44ba8ad9094911e64ba886110c6363c757852d136a1f8a0dbca8703c228d40db8a8b12ea030c52384850dce404437087db034611e442283eb0816127c297897500f612244d582ab013e42fc832877b07c2176ca3190ed0f460d1453d8a711abe2a148b991bd25161c82297c58d2085127e2df81e1146a06dc54581a312ea030c52384850dce11e43f583130fc61f1c3e2884508160fac4218e0920221bb437087db00ee01d424f80a10b5216ac3bc852f1b59172e0c383668a5f47e45868821104622741f180430e6d127e03b849d1c12176c24f8013298640e4158820929460f84917874b1cb1127e0d68169113a0f8c0d581d70e6e208c0a18cc30bd1121654381b7151607844ba80c3148e068c23c884507d612140f981ed0912172c2c6916a891301ec4d582ab0b52158c00d83e4890b06dc545884507d616fc0d184a306261faa23cc7db0f061e143bc8a850b52160483295350bb506de0d18479036e121420c8c36890b21d439684a303e61ba403d885d0f4e2a1a0dbc7db0b7e21d40db8f1d0a5d06de0db8b3e88f31f6c2df848503460ebc0db8478890b078406e88750346307420c899b0a5e49a223cc875167e3e6c24f81f311c106de2c685810ef22a1a0d1c1e1146a068c54581b708f22a242e886f7071d11e60db85bf03462a2c21f81e1146a25d43ed80c3148e218c4328b890dee2a1c3e385cd0b52172c1a38e5f187629946d683991136360431987010c5e207c2948207095e22a20dbc485036e11e4544448583462a2c21f81e1146a25d4241848910fa2a240618a472022218c4328b89150e1f1c1a38e5f18760e6444d889d1b02043c1268dcf023218bc40f8207131222a4254815515e6036c09d837314e2086416f80f688f310fc0f08a3510c621943e386bb068e397c61d8d81221e373a0dbc1a3151611e421f81e1146a49843c188430d02218c43286bb0dea0d1c72f8c3b120207d46e78d80834706dc24281a29213) (ReplayFast.packedGroup 6 0x192405a8ecd205225d429688c703be11cc2688b3c8713000c18d803914ae01f453d911522d2455c23c431b807255b217dd33701d21c2467d41e595821faa0e3d05b1cd9061e63390330c2615ec26a84a511120d3462340039512000c51a818718222a2a0c3c03914ae112403e860512ea43144318bbf1712061c20281c70c5a35148de847909320bdc4c141c78072295c03e8605151211248628187080a2e245df897514f60c6c3f784a50a5a2d3c47486c9011215420c3c471108a11bc4238be10e6e270a001c03914ae2a241748a4700064214545409393c630ea001c03914ae100c1a3807d0c0a30ac422868f0d1a024c6538609059a000c1d84183a13613dc391823907123e8206ec5791e5901f601c8a5714e225d4224818701ba2a140ff8a8b12b22a1c0e38a3500fa2adc9e38bbb271e0fac523856d08e211bc6a7834f1712397c0c18b3c80fb071c51a803914ae061c06e8a8503fe2a2c03e8a6514e225d40c08105110e29ec0f28a471bc20d3c7768e030c66046440f91130df62d420f2c03914ae061c06e8a8503fe2a2c53881c7146a04144438a7b150e256403b938f0f0601f40f089851416086466441c78072295c224818701ba2a145438a7103fe2a2c4ac87db00fa06dc4ba82e9235e30ec523810f038e4f1c0f095751a4a27a428e91c083c301dc080862b18ea13ea098cc3b068e11c41b88607026202e40ef84d3118d071e61d834707d6463423883710c0e15b4098818b12f5037601c8a57089229c44ba80dd146a0ba41a38a4715762a2c4ac8a870f3e3c241f5918d06de13dc57440dd830e00e452b844914e225d40e38aa1148e07941f588630f862a1c06e8fc90f46041423040dd86b201f453280dd14e200e452b8f150ef6288465182b305560c8410c80fd227e37fc5d841c794e22a2c4ac920f150e1e7c5dd8c36830f00e452b8a89030e2a2c8428a4705d207820c3c03914ae29c403e8a651512071c89f8187089227545df8975157628d443187c306b2079417d88430f0610141f58b8909122a14543878f094a14f42488d25072229ec10c8d451a4e223c0028900892344fc082807b1bea175c04b855715461652244c9750e021184082807b0ada3692230c35b068703f48da42fb8072295c20283eb14e244fc03e8a6512ea21047488d910ada15ec03d81051a4a0e4453d82190e2614a454285030c660e7c3a3951483cb00e452b844912ea211c17d8be11089061e01c8a57089225d45238187069e0fcc77b82fa838f00e452b81e507e6071c52341e583ca0aec01c8a57089225d417dc9d522ee23f20e3c039038e295a0f2c03914ae061c42381c787d6100c51a8359150e094c155957c830f00e452b8b73148d04fe07e82fb16d501f65388149150a00e452b807d0ea21d645448a2103fe04fc545407d94e201f40c38a8903ca00e452b8149150a07fc5458959036e1174543885b2072463423081c71b19079601c8a5702922a1454481ff151610fc0db8cc314f611745438bcb159e1e9455b81e51772213451a80b51415079641088251eaa03f20c3c07d14e206dc2ec8c0b214a2a2c0f28039036e29c46058a8b087e05245428cc308ba0d840c388630f06021c3e18b9904a644fa03ec03914ae29c40a48a85036e330c53d897500fa288409f8a8b03fe2a242ec90a52ada32d46a2886313c227545c48a350f864f6c0c387830f1e204431d8ac50626232474f8f6708e6077c0998c4a830f037401c8a57151625d465a8a3513c255b45388db9108a3a441f5857b0686328a09fc1b718162a2401c8a5706421ab40db956d191a11cc1f581d910b61bc43c1950a80fb00e452b8149150a06dc66184890bb22a240ff8a8b2ada01f4087921d13ea30ec5238b7b146901f601c8a5702922a1424485d9151207fc54581b719862a1c03e8963030d01f606e803914ae12242ec8a892ada05245428a8703fe2a2c4ac85d30b9a16fc0db8cc30dda12442378313027e388c188825b0fae0e3c03e8edc827f075c0ae8d4f148e463409f44918072295c1f5885b0f061fac3f1846d0f8612444108cdf01f9124653d959d109a036c81e8a0a891300e452b81b703ca2a2c4ac86f103b255b42388a8707d64f1c0f3819f04122084ace41e58072295c0db8cc314f625d4ab68cb510c628d43e189c7141655d465c839f103a09346d781e488f329ec4ba953b218a04ea1c7c0fd05f62cea1b3c88b1ec10c1663a80f6851b203c370881083c3304451a41b780722f0452b41878072295c52382e9146a29ec0ff8a8b18a6282c95d8883150d030e2ec875d102902fe201904f068e02fa01cc0c3127e0a3454480c30f86078451a8975036e2a2c182878d0f1600e4553852d10c6078406181b715160c14543838f092211e40c3836723261f5c6c3848886cf00e423c81b715160c140c381f503c228d4061828d15122a1c3e18785150a0e3c248878b0f1a25d41b38a712186211c431852d07d6361c24e8585260e12263e187d500261154244449d83c228d4061828d151206dc5458305150e1f0c3c28a85071e124401c8479030e07d41b38a71108e0fac6c389750f1a1e2c861852d0de216fc2d78581260e004c3f490930913395c8f8882d21cd0d9e03c8077227e1224378403988f206dc5458305030e07d40f0828d15121e145428a87071e1e2c3c689750d02)))) (q (q (q (ReplayFast.packedGroup 6 0x343ba83db07b20f741e8836106b20aac719954509ce13ac03d855d1a9244fc0d481e31da111ee23d81cb05063824155834288f720a465f81cb0eea0f6c1ec836106b211ec62485191fd511ee6f981010351117e6f58a5487b7072c1ec836106b20a0c70482ab01fa4654414913f16c221ec76486210c4a02bc6248aa30ffe411a1ecc8290506382483a42a583960aac89f41cb8506382441481cb054a51ac1b042a59bb605e41f441cb8506382441482a503960b0e6ed80c907d1072e0e582831c1203f41b08781097e18820e5c2a5050620a43408fcb0c3e0f6403d877b05c62adc13e8fc907c20f9406c835903963c4c3c080a71d922c542fd8aef0c0d0a9616182a507b3164c2c2877c854b0a0c1618fcb05490b0e1418e090b9d0a961418e0901fa20a403d8d732296094c6248626850720a414183d920ea0a9437b87d51052433c15285f3050638b41ec86f7033a2df46ed83db15fa0b0c2d486f0854b0a0c1ed8829219e17cc1ec8ddb039a01c431f42838b5a0a94159910b06f20a0c2a1909f1886499493d858123ae489c00942838b5a0a94885837905660a0c20b847d232611ec565858d23ae1bd2141c2a522162b3c2da948916fa0a0c2d6837905660074a7f8563245e153c3e586f1294605242ed4379856639541bc42a58b6a20a407e82a50b96376c1eb860908be01c43c084bf09863d2c6e586272336191c41886dd02863f9a304c829197e20a42e58ddb07ae10fc42880d91052172c6ed82a501fa16d42d6843f097e43b46e586810c0f000ca5d85fb9856255c9bd85cd94b232bc52e455d905232fa152c5cb0dee20a46ed855d07ae1e0415285af10f64aba2e5c0fd105235ca2dac829087e4d4407e910b083a33e470c45ad905217cc34c867d0ac235ca156d489055916ae84d952289fb255c27e45518ce24612270cd8500f512de012802706ed127e4d983e0893b2cf423a947307fe385209fcd3d027d0c1618291c4893308948028c2106de064404a44918c5227ac27b871b271d1226950877888f302f475b43c7916e223c7a482f7073d0ec65c4834f0742001c45c43898df614321b1c819201d0c6e29e8cbd11660992174c103250507fe1a68888837741344ce41b7905a10fc37b8d7b1b7906d60c88610818b104c1ac8391071a0e8c122407d9b0e300c0e7819b003101ae0308401188e03a41bb881d06960d34309861109b613340c7888108ea2334190822a807346bc0d940038072295c03e8003146a25d465a83471bae11243248c47049a0314510803914ae01f40018a3505d2291c0358605036e25d44fc882d14ca06cc54291dd23ee146c1b093088367136c6cf8fbd0c26183c070889312350316035803914ae000c51a844900fa2a1c1748a4712ea32d4545862d179606d44324003800603140dd8a2080072a1c035882d018a2884316807d0072295c0018a8b083e2f2c67a81b523e217ec64e82b31b0e1f0c31f400386b201ac41680c51442000c03e8605036e00e452b81b303fe2a1441393090bba51f4159831b2b2a3c3491091d2863700e452b80c51442000c03e824d18f60c843028a6527ca183c3958527176d06ee523803914ae000c190806b0c5a53341b1816592a211ca08ac2ab1a75044e0ed811502710316035807d0c0a06dc4fc8a65018a2a2c0898a8519b63c542c88ceb09f1044e00187d900f9031603e806b036e27e4532882d018a2a1426d81130d0234ec358860f047617748b191f30c85044e001803914ae2a1c035862d2102044c5dd885b148e53341f58e5319ae0d8c0dd87c31df60f1a089c07d000600e452b8a870f062adc4278e8f0022086406d915726e2261445040c5847e1d34809406b80d628d41c48a8b02262a14062856d1f8601f453d83b1150d044e0358a3507122a2c062856d1f86019403e8a7b2a7600e452b80030f0e137463686810aee34543f1870b0e2628847638a8710361bf410c8229278e23349b88dcf13610316244878300fa29ec01c8a57000611e4542831b2a7625d4814861b0226031438686030da1031603e8a7b0072295c00184792a7612243c1861b063640a4542897510361bf437d915722d21ea444d889d167a230c464888917c60314239411380fa29ec01c8a57000611e4a9d84890f06186c18d9029150a25d41908c711a2a11cc248881b0dfa1bec3e391690f52226c44e88c3119222245f180c583be037c0898165018912463868c2f0c060f52244c07d14f600e452b800308f22a14035838915160c6c4ba902909221a0469d8c6d18ce0aec26a852d0a7a231c459848914420c8423990b901be04d44de8272891301f453d868118ce036c1c48a8b00d628d469d86b10072295c244823b2556373c4fa8a46892300e452b807d14f6000c18d902907122a2c0358a3512ea2eec52384d108a245a47b844898d0234ec633842f01b63dfa23cc06b146a0e24545831b00fa29ec01c8a57000625d42689029150e45a459e846f07d60ec678486811a7631b42658e7080d700e452b807d0636000c53d902918763b3405a83b1205611e49ea88c509a2223c18c806a88f300e452b800305d2291c1c48a8b076215b48c6807d14f60c6c1a3864918760464766902908e651cc1908a2109a2227454384791e121e7c4908d3a88f325d4542878709a50ec603e803914ae000c53d831b068e) (ReplayFast.packedGroup 6 0x1fe0068b8c80fb00cc0848015143a00340be8a5307e6110c4ab8c8d14ed00ce4ab800d02fa0424414803300fa264c0488763294a01fc0a78a2d1c160c4c4f38053055e1954349863d052a44fc1e44091806601f44c9800d0eae4c6c051807f091a145c58287c3076501fe084883f08bd01f601989930066003403e931b0156549c41485f319de1a6454d8f13138a2f0c104407d8066003498d80ab001a33bc34c9361079240ec9ab4033801a05f44148091006601f40a0807f147203342f98cef0d3240ec62f8827041e032a066c00d02fa110c055c96f000501fe03e800d02fa00cc2218091015601fc5a1800d18ba05f2055c00d02fa110c3a4896f000628942f98bb9225d01fe006817d1ffe042203ec0ab001a05f4084807d029e28cc03f8a38815701f402a80ab17fe2a02055c07d0156287c03f8a24815700340be81091ffe00ce0558033000502ae048800d02fa17ccac18141145a2ee48978a5a806701f4048800d02fa20a40558a550be200cc0a08749055e401c8ff80208157003486c817c812301f4006817d091a024452a90d9001a4a9c0014091812201f4246800d02fa042422183f30156000c81b8c8d143d02ae006807d254d024603e848d0122033203ec9c1015601f484683ad07560336006866e8157003403e931b075a05240be810901ae033405540d780fa42341d540cd819a3ffc76b8a22819b3bc4501407f92ae17c4246807d17721d24897407d801a05f4084814124da28545168fed1475010e1069502803f001429e400d80fe00340218957003e033403e80d702922c8c5d283b7028a16e206bc07f001a010c4ab801f09fa2da400140b1996e283203fc04312ae20a465f800d0be61a649b0807f29de49fc75687b70d9a12f405894e2819b0d6406689b70005033600688291ffa301c32686bb1052010c7fe8957001a007c03e83a700a216e443185f107560abc5ca83f7233610fc5dc848d1f3e37bc3a4841b07be0c2a03ec75710522d84021807d019a2ab402185f10eae549c006805312ae123415786930caa072c31e87bc819b00344ab801f0b72003454d407d8aba010e02180150211010e53a800d9052010c3388109002a00343a4828300fa09ec43d88e316ba2d8c71f407d8086003403e8109002a32244148a530892035c0668b2528a6386c5da8a6e81af010c006807d0e92035c019902d20de2bfc6f381f681af010c33880030892042400a80a792de29ba03ec8290f961e5c43b944317261222006c109002a010c006827b14a611244c98a31209e093467c912c801b042400a804314e619c46448829143a0ab453b800d10f6294c2248ab1191a28c41f58cf506fa41b45b888330aa20a0c12f8016801b042400a804314e6287433882ad14ee1e1403e87d50fae003405380d706b24c545298d210642358a06bc00d021200540218671055a29dc3c28c8914622ac44228a5307d61bdc0f6900309460cfc5de807923be48a2053c0430212005403e87d70faa00345398671055a29dc3c2812d014e4d445188ab1108a294c1f586f71df1029e021867102120054159807d0f86000c8f88fd714dd01f60218671021200541568a73191220a406b82b305560ac4607807d0e7a029c3aa852f026e1de4a1b81e323e2131428f85b70ddd078e0218671055a04b41588109002a29dc3c2882926a228c4558884514a60fac6b988270a320f5c4a3800c826f20a42a98557001a078c09286d32569035e0848015008629cc50e8671055a29dc64488290ef61e04a51858704fe44cc56587c10eaa3b0c16e8a61049a035c558822514a604dc8dd8a0681af042400a80430ce220a4518835919ea4a8c24f84c701ad0ab641487cb10ee1d3c7fc873b0e7a303c899878085070ac481c827f17d9078e41490f28387303c69483e480fb20a403e41a98232262203ec37b0e75010e141804301fa300c2f98d87033600640e1837900fa20a465f86f10de621ec0d4909b0b1a160484f41a99806361c0cd82ac808720a46b982c3050620a46ed83dd00861dfc25f81a91f963c420d4c2c31052376c1ee80430efe12fc1ac83db0c4d010e16188291bb60f74141878300863f2c55b8cc101b1010e4148ddb06b2010c55b8625015e3b241ac81e303521f0c22f83d917de48ec5f8404385860f741418042858720a40d482831ae60b0c3b983e505c6395431084eb20450b0e4148d731bb60b0c23b862709d60f4403d4477905235cc1618ddb06b20f6e05788291bb60d640f181a90f8632fc5848ec908be0f667eb8002858720a414181a903c61f0c55581a5034e04040cf83e50bd20ac4152801316ce075a152c5bb0b5e1bc20f1c8290be2078c6b985f11b9601d403b84e709de12f49a4866283c720a42f88d7303c601ec275913f1e95078e0f188290be2433c14182ab054a188469282c307a30d8425f92ea854b20a414185f103c60a941e88fb706c24bac49984c30c8e190c61e8e8d0dba20e21e8c829050617c40f182a507a6376c97342a585560f841f2836125d62afc261847683c720a42f890cf03520a0c3b9877122fe41d46b983e5008609f47e481e31fd6143c24641e389ce1232021c0751f96010a0e5c5930ff506a60e583d906c20a0c70482ab01fa06a43bc8aa30aae372c03d41a987b20d840d484bd0506382407e82a50c4106a60e582b108f6)) (q (ReplayFast.packedGroup 6 0x13f427586f70026464c06648998f8e412a3b1c7d50ec5224e35d837a910710fc37b89f11466219435d86bd098a1504894837a90ff2aa442184d30aa61a04977837b0de21474a18487b82c61de21bec1f506f9074e3bc825302c713ac03d4081a162074c0e88d8d00f6058c04093f690ef50f4a924851898a1a6c6958748907721d42a7885c9073405c6a2889c90671c2c38986fd05960f7a418c82d27fe00fc322442d86762eb4439842c90531f1c19140f382e2442c0d580b301e613f40014813858e21121bec04f175236745e780c70a220df2405c16b0b951fee2c685da8fdf0cd417190088fb3417c05945bd8e9a14749ff442d885a16f23e7c07b02e2172a3ded1a91e0a26ac059872d06f51ebe3c5852c8f5b1cb405987a78a561e962ac837a8efb1bc42ed85a9054a1df23bacdef02020d023b9c415082e37ba3b7c75b06511d96275837a8b370cec90c882d0bae1914379859b167e30523b1c52b0ef11d5e0b880028eab1bdc1f146a18a9e1a823a7c6811b7e153a3a4c1790b950c3e180830f05191ce634d89de8e6f007428d91f109911cc6373880e8e5b150c2a8807a8e5707b47e8428990fa0a22390c7471a091c5e95094ae8ddb21f42ae91008dd717442ac86f48dd305dc2ae86e387c620942e546e183ee128236cc74716b51b5e0b886d5a7c605e2368c54f17750b46168832d232d1b3e93880128d9b176466846cb8ebe21f419d81ed175e3f7235cc43f10951ade0b583788d63130c79046a98d76172a353c1f30de51a96642873e8d470e341c8823f04fd19f641691428b0b0cfc2e585852a950a2e1b0801315ce0a2c33e46a181660dea0bec33b02fa1cc234fc74d0fa6096c198873f0d3b20441d3871c890f0cdca0a411d9aea31ac08e416d82923e0c3a3869b232639b40b6845b08b23f446428b5b236e3504243880c82db1d1c34d83611cda327c34d8361206a0f8c0b68d2c8d3713bc38e45a38e9a22922b0c5a30ac11a660bc830c8d270e341c59445008519fe3a5882d1a163c3428b87ce8cfb05e41f4467b89a6331233cd3ad06b515862b0807a80874a8c9da80428cef0274021844c8a1f157c28780128ceb21544298561167d19ce1bd930300050f0e7358d1d26aa172a0afc3c307960fc40af889c8ce33e3c50945cd87e621042e645fd8bfa2f6467045fd8e2e17f43d68ed28cdf1a142f090b68cdb1c743918765134d199608c88848b370ebc25381a502a90a865d382a08aeb166c81585751159198e3f285790fd108be49c8515009e17648528337165e0b84117881101ee3f8c7e8465583e2154437844b794aa45cc5294137903204da02fc05f096d0ca665983288c9b17c4a7944938696124a247c753091d0ed640d83b48c8f1784ab9463f80f24de203fcc4300fd11ee700847a8c7b208c4bb461fa502352a304c82d23b5181e4168dbc8bf701d4a5a45f98c9a1b622f9c64d0d71006632680188037193400d45678c9a159a2b1c64d0ac515ae326856a800719f400145cb8cf2000a0bac175000505e60bc80028217042c00145b98cca000a2adc55b000516d635080028b5b1a9400145a38d52000a2c9c66d0005163e339800282d705ac001417182e2000a0bbc1770005162633a80028b031a8c00145558aaa000a2b0c6a70005157e36b80028abb1b3c00145598d9a000a2a9c6cb0005154634f80028a9f1a7400145438d36000a2a0c699000514ae2af80028a1f1b5400144fd8ac2000a275c559000502ce059800289a717e400144c58be6000a25fc82d003a146c8a14137903604da25bc57b1125022e342808a893f12dc647449b96362d02249c00119b1123e1d18af68103123c0404491a0d2134a157c6852a3102ae9ed82ae80d700ec055405d80ba01aa0dcc87d037112364388c1a891320b49f4447d8ebe537a23dc6b7092111de0128926889b3f4c69043f7805232f21efc02718650f7603c921087b70e9429543d98be23cda1ebc75108990f461ac8492802f208400b4279904209e21e4c74b1f8d00f643a803c877f1f446f643bd8b0639da1ddc3a32a710ee63a595488657116419543b780f252da056c2b301590ece35a8f90875b1e8ca8943ab905a45921d3c4bd240d0df62748f9486f719dc00143798cf6000a19fc67f00050c2e9eb864685871bac18642af80f64f4494e92bd048900360069236855b003476e4283801a328a13fc00d077d098e006887e84af00341dd420f801a0ee20fbc00d0779078e006876e82fb0a541d7805282f708c412b414f81fa025c59d900d0c4d05165278a911c2228a2019c03323d504de37d86fd0b4504b604388448213174c2a040d981b606aa066c361107501fe3bd80ad0ef100ce8f4858f05d239a48d2909b22a90056006887f0b1100360199315001a0424066801500fe00cc43d88992591035e088888480ff033424d80d9002a01fc518402f84c600ba066c033105203343ab8b60819b255c00680cd1ac22852066c0cd0a4200cc09b817b026e00340be80d91ae204b451980d7019a1484019800d02fa20a4764844f147225bc4e28002826f035c0068d61146d04b627e80d7964600ca066c033001a05f441480cd02123ff40fe8a2e819b238c01940aba7b64eec2878c19162902469778c19244901f615e8473171221e439c403382120054019807d0122264c51840918212) (ReplayFast.packedGroup 6 0x1312083c621129213dc38a918e81831ab413b84c50c423d744f6837a815f1ab405780c110e217640e486f903423c9a060c0af00761ab406088870262041c64b8de08263325c60340c1815e052401d82e9018202bc356842121e24c6c415866b2abe2cdc23d896f1466295452291af16fe0fb461c81308843041c31291c501fa04fe35e9468820f3c4c24681a50842041c09f448da78e442c03a813e85d3030405786ad00761314310959d09ce3c4c00185cb0a561aec2ae80131bc20ba40afc3612769030601d82770d5a1314310959d1e2628d2057c6ad015e01b443890850182035e2f8848c81834c6c43286bb124a131444640af8d5a057c2c080c10be2221c31080af1e121e7c62f84f7034a01ec16a877f24f6158a057c5f10c4200ec32681a5015e13ec9738d36818316040af86ad01823c241f5879f0076035c878931b2abe25bc3e18efd1489035e94b8538818300ec2c0815f01820fac94b8539263619ac415896f01ae28cc52a806500c61e1c098453987d64634567856d01ae456c70e85390ada0f042f38fd70d7a253c3e182f9113251a44858b1117ce1de206bc47b12de4be45c4843114a9030601d92970b02057c35693c710b606043c180d72636060406080d7087e361c2e740d7969a11ec4b792f910ca218c5198a550d8622648d78c3b02221242060c18101b63c4c885912b0952035c21f8aef22b60f8c1a2837106e60b2c29c85e71fae1af468c881f129e226468886fd110a14b4060857081af2d3423d896f25f221944318a330d86226481f80d71875160601d815f04ee221c2f88c0713e220b435d8f0682bf00ec35684c502be1604784879f05d23784aaf86bb0f86172c3bd819b05aa10ca2c0c03b098a1ab42c082e91bc21aec2e5837b1e2625622c0c15f098a1ab442b93c70b06378435d85cb0b020dea2c1c4c50eae05c47ae91e50b9510be26281a5033628d431442e9898a1ab48c6858315da3f047ac800282bf00ec174815f14fd0ba626286ad110e154c78985ca82bf28e45078117246630ea01dc03b1f861ad40af91eb134a040c4e2842f083e339c4ca82e913ce2dbc315882118a23d740f182770efe3aac71b499388862932218c46f086211c223dc96f141110c60ed8992870325bc051415f80760e0423d806d1f861ad42b68431083e26cc98d882b252e218c5c4896f0f861f1c52a8a451c522b2c14e815e88f73f0c35a841f098a13ac33982e8878713141e18624870300ec23d85f1110e20b41c0882688f700ec7e186b5083e277c1e182e98d6a119a01dc6ad132e26dc01d81030722086417489eb08f647ac856885b278e18ac1c788210f061e64265820b0e2607c452c8a8f144606ac638921d0f86567c29b8744936f1ab44db89ea936b20944da80fc93d7265c4f58103141527ae4cb89eb141528d60018e6b0b95282e3568a0b071e18943158dfb09e230443dd885a93d727ac4cb86ad1375288615394fd089a0062505ce012b3127ae35689eb13be0f0e2628673078618824f5c6ad132e0e3c08289eb0ed2131446a80a293d700749ed8235054e271e22691970142498a4cbc6ad138d1cde40e865e8b670e4411a89ea8acf1cdc2b3809f0b66265a4f5c391047600324e3c9c71e12216c4f389b7a78e04144db85ce93c7394c52d49df94fe4bcc4b747a5803a3ecc00d809d1afa11322adc55b0f49271e4e38a5b10b630444ef919f13c6279e0818ce7137e18aa4f1c78302fe29fc46a84c514fe301c36286c70d7623541bd85cb1eba2bc42c3862913ce4c6c92c809f0aca12a4415915713c6226a415c82b1499279e53f8c070d8a1b1c1ac91972af602841738565113612a44f1c0052831277e720847a938f47ac4e3864d8be2188442d8953097a20b432649c7910e04146fe49a5820626924e2cfc3083e38043d984f71dbe18a24e0cb6f00f526fe2608952936f00749ed93c7020a26d61c8838d046209fa4d9c5f116de26c64168ddc934b13c4315499595a2339a433c1c110cd264e0ee8b3c8b0713142338f130006172c2c191e488cf13143124445888a119a4c7c7bb12f5260e8c5837092f701ec69e8625034a216a185c517105a1f4c3a885d9075648b46fb82790a8a0c2c028497789ce368a4bac00315e20f922c0c581098a4f1c784819912b33d7431449198c762462017c02f07312236429885705c60dec2e58aed1119255e295837a929b174400e83611bea2bf41598b7d082e16cc7dc86f4928f00746fa8afd00ee158a49fc74b0a2e450a499d4550ce60e4a493d24b104a42b2490c4eb0efd073e1c5882527b61c8c33984e925410356001837b039e035248fc07f1569212e209876320721bdc0098177170920f60b8859b1bea05e22cdc4fd0ef106e63a9833b03ea2f2443e884b223206e47e8910d0da6166a040c83d13e61d6402781f501022fd207dc76309d644ec001837b039e03ea484c2ab25d61bdc2c98dc091c714ac37b48e1988640e48f8887690a321443ec945906f50a4e5e38861136a218a119c23304b20a4a466c23304b20b7a45bd43d23e240b44168e7e915307d419186f7114a10549fb48a583ea1cb436484eb232603cc03d46c9a60e427c00980b30aba0dea191c52b0bf6427c3d6408d91d2247c1918089011a1b220f4d03911421f5437b801303d2048c0bb81d6914340e462187790a56))) (q (q (ReplayFast.packedGroup 6 0x40a45d192fc80731f0c01c8a7d12de36ec2a7858108621aec2118d7f0b1a283201cc7c30b6200e408d8a62807321e40d69169107e25c46dd8581086215640c0842302e2004c01c82b1254628ca08dc6c7023631da2d8c7c70f8a1f0c44c84cf14c625bc6dd8b490b01133e44784cf09b6223c4b88d810bc2372499b8b3d0a5a362404a846f24ee20ca267cbab0bbe40a4753809508f226246174431956e21ea174ca7314c225b43e285b10c5a20b41748a43069e2f7c72f850311320ec4889853885d320b43168a7314c225b43e387c50f8636ec2c38d3b1136223c59685cf099e18cc40c85ef0bda0ba445c8ac708621f7c04a818d08e5133e4b6881b000a133c98246338732207c6c992fd04c2078a2e7c5530b0116c64b687c314de25bc2d88a43069e3bb47019169103e04644c488988b63153c6dd85810d7615742ac8d7f0026281c158903922962b3c2c6c1f101e516062a7858d09d613f48c6807b076605c48854571829600ec2c08a4d132615c43cf8cd70f861dec3bc92a11e020864169820d186a34ec51d8f09271e0dfc275930925f115c62c08993149a00ec41f8a771712335c4328eed0ae206fc1b34581a2b616040a5458d95fa1a822c0c03b0b02218c3e1858c8b531e7c191854f08661b24275918c8b1b1e7c6dd87791a764a847848bbb1e020fac8638a3a8b0329dc41f858110c62a3c535883f0ae2161c9d483668b0f21e42c1c5530a9e134c1e285cb09d605c48c693c68ae32a3c53582ef12020af440d881d0ae22b6a2c0ca6b14ee2a3c26d8a8124a6141c8148c6d0ae2206c28488628ae32a3c5358981160e529c9c486030f291426284890106cd127640d834706a24e24722414b8076052c5348a93149629d49798b8914b6455c431886512fa3bb41a78e5f113a12cc24e83b109ae14e61f88430896740a43198eb117c512765c491571b0222742f08dc9266e2f8a246c989103d0afe7478c2f057e206c79189888867153c42d43d38d0e47821e2c5530a9e0a9e269837a82970a9c01d8a9312fa296c5348a7502962a341e285e11b9221e48ab836b1472017470e87a911362cf4a4f88c907fe11d40ef8fbd185213340ff436b88660daa0a5c03b14ea2a4c5348a5b12fa20fc0a58a3900ba46bc01c8dc910f23874820414b807629d4534814b0bc22b6c753868101b62eec4c2878304323a3a1e7c85b1a761acc51043c58aa6153c26983c50b960f3c0b88dfc878b2af42a784d3078a216c2e583d31989052e1ac841f054e154c2a784d30da20dec2e5858700da1eec31f82e102960e2a1b5cbbb16da0d6420f803b261247dc1ad823906d50a9e01d82a7152629d451c8a5b14d229fc8b4915720361ea44648a5b22d201744be9233180e30ec05a863327aa3ac424e43c596da213c0b886e280db01b436842a7854e09dc1e244339a761d3c12094ec878b00ec1ac841f0da21ed45b68171092a010c8fb835b06d70e2c07f827e854f00ec41f82a714722a341e28a7516be17841b5881b14fe1d9c35e901714b6199c7628c470a590dae40f8a69160e0dac75343c594720f1440d8b3714b629a45498a7500ba00e21e2c3c514b629a453a8b0709b6009c1668a7f25e2177c2bf82fb12350f165348c2f14e90a9e01d82a71a76153c53a874f01b62f4421f892487874eb4a228fb2854f107c42d878300760d9454682a71032206c53f8a5b14d248cc5498a751d4e0e6c6c5902910722b7408c8e12854f2a3420f885b0f060d64386821904ee0e2c4c289ed0297467c20f885b06b200ec1e1814b0de216342ed85a90f76028435082a7232d0f0e85093ad076702cc3a443818e9a3c120ffc34b03fd0c162d8856285d31e1c62c41e189fa25da004c0090966274a0d7cbbf14a904fe43792ee8263155c3bc410789d6000c060c83d02ee1f32057c75304b21cfa036c17116d900ee35680af00da00ec43885d90df207c45d68852807701b4057803b01821ab46928f4b09ce03dc08083b300f62adc154877f24f6158c2a98cc2818300ec098806c807701b4057803b0d5a05240608107027e43c498d83810d5a567406d810112d64f1a09fc1af098a03f409f80a2835f258c5c7884d231d041e057806d02920304097803b0d5a28b451d8aef14662f7426884c52b3a2e3c06d8101278e0fac8c68471164243c48ab81af0789030635683c305d201b405786ad2b3a2e3c310918d131e139c42d82e105ae0d844e380f680db030405786ad1e9a00ec03686ad1472041c312862b137e3142083d085007643c406d8101175a25ac9bf40c1815e1ab401d80c10c5a17c46928f4b0202041c9e38ab7060a34dc21982d503c2317c3bf927b0ac6176c2a986f12742172a0f0cf5d0efd041e35681070076030469280db21e228e44c18a4a820f1ab40608f4b180e1aec2f892ef097a4b9a060c6ad015e03040f08107263612341c0c3810989123601d86ad1e1234dc3cf8c5f2b3a25ec07b82a92af21dea083c79f1e1200ec083918d098a03f405184f718861f0c4658a2d0d7a32720f0c0c1015e04bc35681e12636378443186bb08ce25bc36183b11489119e26284219ebe0dea0f0c6ad03c231d49e38ab7231a108418286bd28d203f407b959c860b1ab49e3918d01460c141598c31219d10862758467213e03da060c0af0d5a03041748107078709dc1e142e984ee) (ReplayFast.packedGroup 6 0x177c4b2805d0d7a253c2b840d38bc2207c0ff84d509761c3c328919880132f4c0a183c10212001c29087c50f8e04741e283cf14fa177c02e86bd1e6a21e44b7888b0012034a1e7c7c70f8a01742f088791132023c46d8ce912e228cc7d383cf143e089489b898916ee22121e7c26104aa375a1e2c03b14de33a402e43c3943a344c7f2411d821204741e18ce914f90f0e0a183c3021204740038521022a1e0c55b81810f8e1f1443c888f0bc205fc12184dd0d061c4ca7886148787042408e803b06ab33a45374143821200ec540925302863f5c02e414395023b1c8b4805d06ce112c97c4109800e04241aa814286ff134ca31436b8a2e48b4a1e89f886ab292c18cc517105a2f7a0a1c1090076050c52d8a7514fe28e452592f307da219435e894519ad0b4e3f58d15063e08a20a1c10902862a4c53f803b14ea296c5d5901722ae45a44478a8d012a4bcc8144143821200ec549836512fa296c53a8a8d14fe292c97985df10ca405c1aa86c708a22274467902917c6019426e902b09661c4a084c007021200ec0a18517058a0b4c52d8a7514722a4c5468a250f121e1c19082251fca09cc126804520a61f0c72185bf0a7e132c38790ab0dfa0c2637d847685a72a4c53a8a5b151a28e45129293235e40141128f3109aa206c37e847706e50b1628b89f9163a1d64369943d205a50749168361019e0c2403883e88287001c084803b083e0d641628d4d05a626141c583c3028647ecaab8ea924c647c2169c2c51a9a107c1ac804305c219dc03d8d950ba616441e28c8700321d6412242c5883e0d645dd86d12aa61b741e791f128c5042653f81090076001c1628a3914ea296c5498a8d16f2177c3c4878705f6405c8ab9169293d0b1653f8a5b1526148454682d314ea177c3f287e320920c6481582c485a72eac53a8a39030f46bc2ef87c70f8a4a2c8b488991136223c0c380e901c21242162c61b1581042608482770da1042652d923302110afe20f83591a76153c8b08a210f4a03d41e141098f06001c290803b1526042453f8bab14ea177c30d8a8d20522894638811b1a2a1f1c815888f0487243c30141099a9a107c1ac803b02120f0c4c285b3008608c403d8d9514fe23540bc85910166368a084c75906b20ea4941804f0716482402182e101ea42a428884e5021104561ac841f17760454424422da2ae01f20dfc82d06b2107c67a822d23e20accabe414b903e4e94583405d8a9e06fc02e855d0ab236ec2188013084605c415893b50f0213f41b0411d883e0d642a781bf278e15742ac8171198d00e62e1857f0fd5001e0a5803914a20afc162931b029600e452882bf058a00ec5298a5d0b52090c43081c10d8211543d488bb113a222c7eb8a550d7637242f0843f0f3e25941b58539207228b43ea83470026207c003860f266e3ef4340852d14063b840f593c2800f1c0426584cd1e0222ac10c8007040e0472121c03b04860b163cf803b10c621943e186bb0ef21dec9508f0105a6083469d83891e1225bc1bf8a54857f296415f931b14b20afc01d8a5314ba136c4b2845508ae133c43085cf0bde17843609337111e129404a87e5058a3a3a2e7c6bb037d133e22b845514ba00ec52989650f861f1442f888f1b7615c452a882d099e08b42f785e1145a4cdc6c445718bbe0c5a15fca5d057e218c3e38571147e21945c4803b14a6136c4b2834f0b0217bc2f086c315b64cdc44786531d9e12922c0c34f1cbe36022b8c863057e295401d8a5314ba25943e187c50f8e20b46dd822d099e28b42f08b0d210630ec753889d0172262215fc03b14a6136c52e89650bbe406c4b78ea7266e218c432894f0f8e226435d888f11be06fc04a82bf147d14e681c882d1c1247e48f8851b1ae5090e3cf843f0f8638243bc807f1b764a845bd8f010e3a1d3412144cf9a76154c26983c50b9613ac0b8807a8073112401c405d8fae1f5402e83b18aba004a01cc571029600ec01c88630f3e1f0c3bc877b25423c04169820d1a763c241d8837fa612333c1bf824287631e7c3e1877b0ef24a8478082d31a763c241f5820d191a219435d838912de333c50f43898f3e166c21880b30216172a01cc03910c50ba61ea87e8837f153c02e8dbb0b0101763eb87d5002605dc1bc84eb0ee2463a01cc571029600ec1748039071201742c38a491ca606fc776405d8ae200ec0a582e900720e245338899105a25e431687c70f8a1f0c02e8a491b020ec46e4853880bb25e46dd85cf1b9208b451b94e900ba1924296422d99ea08b48f894ff056648fa1c4c4cf0b0e37840df83891dda29021c4c9510c5a1f1432684730712240c6a9863e87131f843ef9123071230ba326c62d00023b541d089608c7f22440b284db0fc21f7c1908531185e004402480df13110fc62f085ef07e22f8c238868703161842301c0950b6117be2f08e668b63171459e87ea899f1f143e3889b165a226444787c30b6218b42678a41069e20b46c085e10c6516c63e287c711362cb444788990c5a1f0c2678969105a36ec69d85cf0bc218cc40d800509aa4c12267c4db1b0217845af8dc9266e14b404a86031d1d00e601d814b0ae200e417444b39a2a08a201cc03b0f8a00e42c68899099e25e45248a6714fa0d3c72984b32921163608d8990899f1f1c3e2889911362cb42678a4114c60d3c6298d2f22e6)) (q (ReplayFast.packedGroup 6 0x2624385450b91362274444852d0d062b521bec3af06f90afe003899b057d0dd617a8e74857f001c37f82be82870dd40a190d2884727fc50a8ffb145d106626d8ea71b12038455242c5a8823a9c53442bf951a108c54982bf179a0b14285881d083229d42f0848d1495106653a85e10831142e54982bf179a0b1429990f11472292c586848d1c3a142a299c423057e2a4c53a82c5083238742f78a39041a2f341a38b0d178e133e40f889d111e226c4c48d890e0e44da20cc007083221d42a7855309a620eca31878314d2004474e9440857f2a3421182bf099e2a4c1628a750bc2133c6f286c30d82142e6f286bb105a292c228889b089e3bb45598b2d069e043c3e195950c650afe0038875057e435a267c0070a9e45f2069ca810d7a29dc069896f1e6a31dc17c85a5037a0d9a219ca310bbe28ca162c4230866153c16280070dfe2a345498bcd099d10ce00386ff0865139637f8006899f0a3c70e8bc7099d0a3e2f0828e899f13941a38b0d103e22744c484b7099e29ba272ca311466046c18b44cf81c20d8c89b448d88a2397c2278ddf15663bb46c08899023218bc2464433899e10cc29082c508462a345e68a7f147229d426ed01b068e046c8b98bc725161bec44d8905111212d408c8966899f3afc0034433800e1bfc21944b78232346218bca3114661af418b443388460b145e68433124a29d42f08a7f10ce1af418b8a8c88670b142118a3915262f3421990f1151a379435d800710ea405444683eb167e177465383710ada3e9c40f8227061229d2219c00710ea106442e878314ea2a3453f8a690bbe046c2838ea7185e3e9c5e3889b01c21bec44442c5800e1bfc21184b70a9e10c415fc6b3000e1bfc43a82bf0589108e35684230be21884443800710ea435c71284330be220b426792ff0975133e0fa86f9242e4224299853b200d12ee41689f10be2330c78344b7a2fa001a259c99b000d108e211800710ea1ab486b8e25086110ce00386ad22f910c652590d914fd108e00388750d5a435c71284c50cea266c71782e31b2a2cfc339905482c30584330441f88ee0d8c1b943f1844e0ffc65343d58c7a1cec39e88270a3a303c91f43cf86b209fc34943c5917a12e217dcad50bc2183c26a8fa71cba0bea1e1c44903350e263e5838885f7178417d4389905a449217dc611125e3d12013c029004a009c855895c85d32de44b842d38a42004461784791032206c4c488d70c650b1620f885484230d241f68e97186908362f08687246106fe26d802c8353290c81b8a6e833721e40cd40098a9e134c2a9888c800f002498d8007182243c43ed81a19cbe066e49b8ac4823b1bd408ad37d0b9500ee0bb855d0b9500268428007822a00ec0048007023a1e7c786874b0a2e20b44a587d528be40b40c384f30ac6515208ec007001200ec786874b0a2e20b43a0900729c647c45f5809f2aae049c3da8b6d1a7607c41524115800e00ec004874b129640b42798361231a1d2c28b882d058a08446b44109a0560f52069cfd7150100ee069845d001200ec3cf80072abe37843e186bb0ef21dec084874b28be17544e6905b0142158a084c79f0ef61de42a7843309d614ac16a8fc300f60e2433681a103364c4c10685cb03ae517c41085e90a761952069c03b00121e7c08a80070e9654d4a2f84f309d246342fa8361134e2122036d15b25f100ee52d8009000e01b44ef955f00764c6c53a8a930f8a1f1c069874b12fa29fc52593b90bbe046c1a78d591132207c0c088bf11be2f8c4fa8d2f133a0194103829e80db09dc00380090e9601b4549803b17a6034e53a87c50f8e28e453f923329f60d1c08d889b165a311c05a8dd71746050a036c54f06b2107c9dc806d0da22dec24a93b50f662e2ca7f801d001f15941bc4009801e29640038109001204741698ab3147e160c70e8bc710c621840e0889d113624142c1803b14a625943168521058a06fc2858a19145a08940d480d285a7003c52c803b14a625940038109001204743e1836b0a2e20b40498a1917be303c51f877b037e1e0c5168b0d044a401444c81a9a26e26220c3c4d30aa6190a049c51720a5003e049800700124c6c6f0955f0d761f0c0074093821200240df8007030e344451b86bb0892024a0c3c0070212002416281bf0a2e047401d858322ae387443c888f121e227445f83c10a422f54829824d181e1dec8a587810f0606042a4817f0b620f0c2f084dd0d0645b208eca5d000e002408e83191499047600481090b060474360915b10c9047608e915b10c5047600481090b0e002408481bf06ce068c51d40098012557c004803b023a29cc53e8a8f0f8e1f1452492d514b245a47298899011e236c52c8979030e40a45f141878bbe2964a8685751a2a0d3c697881f0287081c12a411d801200ec08e8a5314ba295451f85df129e226452a8965069e3bb40d484b6823b002401d811d150229bc52284430f8e1f144b8858d11320fc46c0411d99d200ec5d59169023a1f143e38899111e0b4c0a185df030e0bec04a41438286290a169c11d05d245a42a780070a421f1c3e2888f121e2264467803b17564c6c6f0902916fe16c426e85750e261c2c37e82d285d345a444c803b14862eac0a1c34f1c0627d40d4881e823b45a45268993158a0bdc697405d8cc60ba2004c1090012296452a803b14a6) (ReplayFast.packedGroup 6 0xf6003805f14f228c4539896d007a29d40fe8fa91486094450e8d1312b623e417684a501ae29bc0db8055196a2c345ab8ca714a6223c06d83eb10fa07d42cb815324e247b206bc007146229e40fe8a4304a204bc06b80e114c109460038a7912da09ec65a8a5281c3001c53c8a311f5225b450e8d1312b623e41768493094a17ac2838be881af001c3e58a7912da1d442ec8cb514a621f401a936f1019017e1328279007a04bc3ed805f036e038406b81fd04a229241bf83f884a3099401e805f036e09e407080d703fa06dc416812f0fb60dfc2a984d3030e0a0409f8503021e29048789123292216fc90c40d7800e2a4453695712516035a070c82d0f961d4c6d48cdf116d035e0038a29128238e463f8b071d42349c749857f059e11da02fc26500be035c53e91bd29f6046c80b9383168a068ca4e40d784a2017c13282790f9600f45e690c31f52038443e80d70902272465840d7a1863ea406b928b00b2068c2118a1f14c6089471c8d2708ed108e4a7813a84a3017c1328279007a04bc3ed825112f20dfc272826f996a2962128c12f0fb62f341bf84e51f52430c070c0e101d332d452a40e18bbe46f480b894f0a5a068c44e405f800e099401e812f15062a44969834704a229b4ab88c6d1f4e207c30986fb01d2038402f8477044e3a4c167871284a309e413287cb007a04bc29087510bb2094402789390a8e144421b8d5b09fd094600383471522261c5148941103e44dc55289891122012c1378251107109960038a3d146e257413c803d025e1f6c1b48265105a154c2698281027e043ca254265800e1f6c4ae812f147a0da451984332706253c02c849704c215c435d8423145e136c13287911066211224bca15000e28f402c8a33129e4e0c3ed895d025e0da42b886bb084628bc26d82650f22088c38942658a7a04dc459803104c9108e3e587db0bb2139432a8aef04fa074c4318ac521e224021fcc55309a604fa1bfcbcd06d10a062a984d30c8909e654682c5147200f413c8281010e21141f5840314b60c5e1d78bc88503021ca758281252509e601e8087108a100c7438681006a296a0dbd1fb0ea247447e88278807b001c01e8317036e25b45398a0714f20d1c53a900b14c207f465a8fa9184a290c529827b143a344c4ad90cb2376349c2e741b7800e0c5c01e837f0f96108c5488a0d29d2039c7978c2914b20fe452481b704a631e4704872d0aa6134c22fc37b085b13f41d94423807a0dfc80587cb062e20b43ed8423085a25540fe8369196a28042698a03114235cca42853a885b20b40738bcd18f23ea4861903f09a6209c1a28c9306c6207c2f289991372129434686168847001c80587cb105a284cab880e7092e28a43a98da919be39941d5943d23e2191c30b91cd02ea160a1bfc03d058a021c554855309a6518c2a44317800e00f441687db147a28dc5188a390f96402c51793a7062e1d4c66f83ab1f1647c41268d7321a628aa18bca2f09b627fc4ae862d142a108c737802d0a061664487891120a6354c126850d2376178c11193370a5906e62a9837e81b3105c2af403d800e00f43e58317037229cc5038a7914de045c857834714a621f40fe8a43016a346413d8253114210fc0fb8a1d0e5a1e6c13e88a31842464c0f980d88373001c18b81b912f210b454841b9800e0c5c01e87cb09662f348618fa90ac2039c0dc834718d6117c1b191728ac328248de8560837321f47d490c3179a1f2c63c84e5037232c43c180111086298c3468561a9f62c3409b44e590fa1f2c3a885d91aba3fe46e3833300f61cb40f990e30dd60ec2259c0071506284c969811709664d9c61d44b3800e284c0738347000e30847538a29165629b218bc03d12ba28dc51889ff146610cc08b8639023631dc28183170d763bc451584b300422bbc678904489671f2c129872d10fa22842ff86f2807b28e453a82c5010e21145e6840908163a1c34684a5007a10b65068a7d0bbe045c037403d941e039c81f89990c260ed401e44298a7a349c44443f5957628fa184c08726bd0b160038a94857f05dc3768fb70e5906e600394bf21864a5c06b88691f5201647758225094a253c5c082ed111d00f640f91f506960d341fb40078966001a004ca0104ea2912003c2bf182200240038b65057d002615f80070dfe00f40048a2503722a320f7c6f7002607b425041b9a10a43c453a8a39149608942f0928b1c4217bc1fa830906e5035e49182251cc1002615f90850012139453f80d709ca1af46f240d7807a0afa004c2bf01ae0024003887313dd035e00388730852225c48e403d800e21cc33a87b1175a15845fe4009857e035c15f81ef14ea0afc0f78a8d057e06e4003803d03de21cc16280088373001c21683af0371157e37b84a2858b178416241ef800e21cc3e587991961056e1d281ef01fe056a183c4ef02150ade15b87590a2e20b42af83068b9f093c72d45b3921214ac2fd45b18d621d5a1eac82d07a916a6269850f0a9d133e5868347178e1b042f7820d0bc2133a2d2c4d3105a209c04893da8b0f17c466245838d02172a0ddd0d31dda0d3c22781ba856f134c58e882d056e08247cf812509fa0cfa2a7c9570b9605dc0094549951a29a4a2080108a7f29245218c2f148114ee26984fd0a36132229cc82d25ce209c048c51b0121078626281e08a67))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196c256844b0d82398a1bbc007130e1e520c6c007130e08140c642fb8f0603c401e8465004e0bec04387910f1e07f431881a30a5a0c9c5138a170f962c3481c8c4300fe2b1444e825f087e165c0098a2705a6286c0a58a1f0c1250f40f6812503ad0c9e3c886310f1e169c47683270a7a14b4112826d194e2c341278841113a17b436089d885f7001c0138941000e2d5c6538191059e2c340d18a29152e1e0c169879514da15f42bc814b152a2b147378a830f963fbc509882d13e22382169c87d0ea207a42ec8ed9227d092e3a88fd4840b064c0ca8376831b246434b40f1800e00f43028a3d12ba28dc0788261031a1e146578681108a0164262820508ca11245df8a3924da218c35d87c306f6172c2a784eb09fa05c40bc807f159201ea102c059195e1e140d0884480b332bc3c28845032a2f1c70e8689040a14b417d887900b108166578689178e1e1416582c70e1a1f9440c881b0df6397c02c889b12162624596854d25fa0e641ce885f1c4d06360788205031a2bbc125422f8bb213143a9804f045e151c278934a8497001c516803d098a28ec51b895d049628f20c6ca3b0ea60cec0c68007147a21141f58843147628dc4ae803d0c0a21f4128881b1472397c49b87cb20a22b146e3807b087e2fca102ca3b01e2098451b803d05a6001c5778a2d12ba28f44f08bdd177e218c498882d0be21aec46d8645021e0e7c1cd82f7040a0952169c0f10ea6098451b833b05a60ed2206cb27024a3f421fbd06b0e562caa1dac00708ca257451e88430d121a2c43e884505f60aec7b18a2b14721f2c1abd051102a01ec1a6c5d101b307cc06c42fb8a5a2cd446b834f089e434c49b82f9958e0952169c00701e21d4c51e82798f06021c3e5911881e3001c51b895d147a00f43028a1501e21e146578265108a065413c89e11b22345213cc007147a32bc50a8785108a257413281a1978e06543c2825110361bf472f8059117e237c47889170d22019414f840d089e267477640f1800e28dc4ae8a3d007a28ec07884c5034228b4577824b93c22efc4318b8913aa1aec3e1824b10862114340926d0b9605c451c827d00fd092e3e1803d098a1e0c043878f094a24d43e482e7126e43c40e985ad0a9d0686078818d000e28f451b884507d6210c3408a3b12ba00f4302887d04a2206c51c8e5f126e1f2c562843f089e28ac45082531b0e1ba413e87ad002607cc938418d800e28ec51e8783010e1f2c4508a2b21e203de22781a081e300f40788a2d17ba2bbc0108879105a17c44f8887705ce2b12078c007147628dc50a895d147a00f4302846501e2210c42286810d121a2c0f48a2f029628cc0c682bb05963d8c6e682c704961c4c5158a39049a37fc16f84cb0f9618244ff80f70c55063613c8b3481e3001c51b8a15147a00f404387910f1e03c4423800714761f2c3c1846512ba28f4302887d017228bc0a58a33105a27c416983fd031a06445158bf911c227fa169ca9904f305bc21a40f1800e28ec3e5878308ca28544ae8a3d0c0a1a04420868b03d214f451788b3029628cc41689f102de27fc078843511c22c820b7c04702dd09966578785108a065470e88590d12099459a84a522ae21e4447426585960c7438987eb04e6149c6b74251832a1c349c482cb11f907a63a88035263201447e883d71aba0ccc009416f8a5a14f446388b3181203ba0a5c5e712de3f5c4a7850705f20d9a05cc5d91539016644e8899168e3a9201ec05914e600f453b800714f228c45588a530f0a25b465781fd1f522114521840b04f62874689895b200a0bb447e852d094a206440d86fb154a387444e8c1f011b30842a680bb0d86198202cc08d00b228dc0038a59152225e465a405981720164003808d017200f44c38a9714be4a2c8d7915726ce0d1c6eb8b0d1712311c447808f094a236c79882548173001c51e803d14761e140468a2d12ba32bc34686850d1e27848ab852d15de20e44318a330f8620b40dc82d3145d02360038465007a052c548816f0172299c8618a8f202225e4818852d118e30240fe8a4904a218b45e38b0d293a22642e08e1d10c21fa43f18553011a1e0c04383cd03d22832128c007152200f48618a8f202225e453e81b38bbe2f1c211414b807a05bc05c802702960164003882d152e0d1c12884d3091a154c4138a4f19d60d820a5c007007a009c02c8a6d2ae22a5c9698251266e052c0d98065083105be00380b9007a05bc5488a8f2186001c5488979202240c45e38b0d0a5a20e4a4e889914fa218436081b88213177c80b81091c62108a0b7c0b9007a05bc0dc805904a3001c5af820d0bde178454b84cf1c3a068c58683471bbe0bec447881f076a36220b7c03d0a42016400382e9152e137454140b9800e00f42328a3d12ba28dc51d878504a228bc26d8caf0d1a1a3c61780111d1e211437e86fb059620cc29684a5166a09844de88dd08a205bc05d80b9053e28cc63b8967135a0d5a128c0070a4228dc51e803d14761e144ae8caf0d0a1a343478df9037228cc06bcbc7108a046c80b8423111e0b1c4878fde80b33ea402c802701ad016640d88190dfa1bec02c841e83ff102c73d40c182e209f406040e1a18643046168fbd103e13341a5834d03fe220429e8409093e211206bd28b1f52430c9c084a51332207c1a683f7274a1c3a02fc1fd1495) (ReplayFast.packedGroup 6 0x204418190fe8153001c01e854101e228a44a080a925da1c4c06ec81b09963d9461040a9800e297c0788145007a15043c182c5004f1f2c3b1859b2072310c1d883b2801f02c4078802701522a3c3a9803d098a150443e800f000e00f42a083f71522062c43e94e906761d4c4bc860514fa21144b983eb081229248048843141a2d347488117087e15b41ce86e90946093468281f305d605f2054c027016202a407840bd889e434c5c48ac715c902a605480bd007a15042628605068e24dc58680071f5226040fe8a4d01ba210c4228e910ada0fac5498ac5016e10fca5187c10dd2361c4ba82d71bc605e4096c4fd0f0102a605e803d0a8213143a9887d031602a4007c82d0aa627c40b0902d050220c43778f9f0bae003a054c54107ee0cec3a98605108641a47d4884507d609447488819103615ec389821902fa093412d80a9034604b2054ca7f07321f2c21f80a8825b41a44a78b81113a51bc29940bd800e00f42a084c5152e1d4c1fb80bd0f06068c58681af105a154c0b0902d106219147e28953025906be0038a6d068e1d4c4c38261150606bc12689dd02fa095410c88d711b6349c1b98885011e1b1476d41af800e257c35c8398804f00f405880f1004e2a3c0038a23152225e426286050a8221f40f48a6703fa292406e8843108a0fac204840b1d2236442bd8e6f141a07d474e86eb24e20ec206ec783016e021a013c0b101e2009c06e412d9e7218aa06ec007007a02c42a084c501e2181454b8981261e289c1128fa912b62a4c05b8783108602ee10288fc816f228481c8de30aba153a013c03d0a8218140f480b703fa03744218fa903fa009c43e80bb108a0fac748856d09b2256c9498a170f96094c03d81f30dd603cc93881f703dd037601e84c50f06021c3e5877911423d7450b862921e23c6205dcfa903fa286c5348a41044a256c3e588f9114223f465640b7800e009c2a081e9145225045368d27016e037450986711bfe432c05d89dd18fe3eac44484d9058e14f206ec00710fa15040fa8e9d0dd61aec2ae8ca71bbe004c1f59271149d02ee6ff82c901ba1e5205bcca703222d5a058c0bb016e02c40038a9124de2a3c01e80c70be2058409640c794fa1af468840b1817602dc547803d016229f40518161151902c6003887d1522062c35e884507d612040584081807a0ebc04040b7818e02ec0788249178a00f405b85f1061205863a9902d105a1f2c7328da919be4734a1e81250c8902de0fe803d004e02dc074c161029603a20b0ccb514a102de3a98fa90c62176485280b7155e063452a40b7810e1e3c2d3863b1276230c05b86bb0d7a32d47c240b790c22ccc6f081af28d2308c3e485e7016e16840b04249818e03c405d80071f5218c40fe803d004e09245268a9303462c3413c85f113e20b7c42186810d1214b444e86c110c21f0c1b58d490c410b7e41687830f1e40e42968013287a227432186450d82146ca34812484f306345404249807a1d4c19d887d0316210c42286810d120fac1fb852d07b209e441689f104921aec36086c30c8a22745fb82e70025092619d875310c221943e1843f2232337c054824904b605f213cc87d031a29fc52287cb04a60d5a0c6c5e70d7a3f5c5c0894f16660d9a0c5c75304f1031e05d80f1007a062c0c6800714be2a5c1798a830146001c41688790ea640b45df86bb0d8220c43228a13021e2b5c06381a3113a12448658f97016e08641f68259152a0b7c52740c787fe031a179c00719a5063605d803d000e2a5c05e818d227e1e7454a418d800e2a5c3a983f714da0f640a58a83205a254c310418b817603c401e818b000e297c54b875310f20fc40c682271506028c416826f14da2efc35d8643106219142818a13021e2b5c1bb857d0af214a20c6c57f031909be3a985d9214a2c74206836a844f179c35e89d8831b001c52f83770802063c9b384708317001c54b8783017b001c19d875310fa446440b87c31fa2118c8df40bb800e03c401e80bb152202f40c5926f1089062e003846514462a3c548897903fa210c52486810d121a2c42281e907d6102453385a70a5a23b44638c09029629f4051882d13e2062c506804717f20db47c3418b90fa07d49388876817b001c5488979007a09bc0038a91010e1e0c54787cb03fa292412990390f062a3c89f82d310fa299c0a58a7d13e250f421540bb81e200f405e80bb0315031e15d8227206644fc74980db23021c4205dc8430d0207f4557884507d602ec50b8a19144e28943e5887d03d2286c0a580a3143e20b44f88947031a4bbc32286ef0a36031c2eb84fb0c55063643e90fd287902ee421868b20d21a247d484a50a5a089480282ed10322a945868b57113a02ec36084df10c1062e00380bd01e22a5c514894125da1c4c40c881b152a1bf437d84cb18423eac0c6818b0786297a0c5c0db08ca062c0c2418d800e15ec2b784d90cb229b435e900b1505062e01e82bb279906160038191130e169c25288e511ea220420780bb089e0f2c43182f3053d02f607882fb017a009c65a8a1903460c9a05ec00705f603c401e8605130e28a44a08a5f028a0f040c280bd000e297c9b38be0830b018c2be857f0ae61c3c85588190dfa1bec25c865f118202ec44440bd800e21e44c3818d06ee10048318c8106de1c3c05e8185031620741a5873708e2)) (q (ReplayFast.packedGroup 6 0x1c21e4211800e1efa104c0070f8107a60038a908397001c3db4185800e28a20bec007149d04663c88c6481631504083854f09fa13ac15880b0820f13142a0837a81bb131406080dd11c6000a06ec0bd0182464c6e083e305560d8403d84fd0b5a000a05ec5b50f36041a05bc0c107c64ed437b850f0a560cfa058c36124e5020e361845710c901262278ff0807b51d403d40258ea217640f482d3227e0b8c16e88151fa207b4041400f81ba25e405e803d004a150405882610092131400780f10c0a07f48088a490076009c3c18843155e21142058d9129d202dc3f140dd804a02c41308049001e03c401e860515621e14657817f202221142058d911d4a1fac3e387c506522b6447340bd807a1814078800f004a01240588a8d000e1f6c92f8261156232bc0bf901124ea0944748881b0aee3a9405bc7eb0f8e1f141948e5f0eb502c60038049007a0094262800f0fb603c43028541016202dc27e855b06f6000c2ae8de300261de43c094a305623d6a05bc00720221f6c0a080b712f2292401d83611bc6009c3c18aaf1086211452c8e910ada02f205bc00720221f6c0a08785195e41a40be88451d2215b42bb895b0fc6285c3e180b706c202f66d687c10a561bdc9b140b1800e40443ed803d0c0a497c93a8e8702fe3a442bd92a48103001c718898708ca0d1c72f8ca716ae22740c8852d12863dba024c00f004a03c401e80b10102148405e901b009102f60038541098a2a0c2a984208093001c130854115220b1426280bd000e09842a08a91058a261c2628347178e397c246808f113a223c52788db112202dc3c189db1aea045c08c804913121c3410f8c571109020600380b104c200f40128541001e2a443ed84c501e229b40dc8a8320360b1404080bd94be455c8b4808f11b6239405e803b004e4d9c3c182f91bad02f60038a5f149e4bd41084081800e00f40f081b90a82131404092e31fde10fc01d8361016e4d8c10494a3072902c6003803d004a150400787db098a03c494d803b152a009c3c1800714522a4401e92ed01ba31fa046c2930fd10096012800f01e200f40588ab1011902c60078025014603c480886311c3a25e425294e9178e397c44740a38f161a24421408da02218c470e86050f0a32bc0c290690d1214b425288e9011a0ca411787e4811b307c8348225200a0bb4693881910362a94046888e804b001c078803d004a297c1798a83014620b42248bbf16aa30ea012c007001e1f6c0128a6d058a02f454880f1007a02c454180a3105a27c414c8a4f0592072c3eb8729287a33720e5c007007a352416f94a30a72072c09f91e50fde01ea16fc9f1105a40e4470877b287a12ec15593cc859320b48168da906c250f40098645024a0acc9104299889e369c43240b1800e261c35e8f4f016102f6003802514da2a4400787db01e200f40f18a2912824a6c6938a95017a3de452f812f04930c848ab844900f902f6003898701622a0c05189f1205a394437b8361194e0fac1f183e11b0e05cc15891cc8163179c7eb896f1f4e219c68c86651131009600780f1007a181429080b10eb200940c28249017a49bc52c8979001e03c453e86bd0c624044422901b0f5e199a124c03d0c0a03c40078521004a061405887590102283410280bd8be202f2102c27514f9009600380b10eb200f401282f31506028c05ec9f10a2e3942012c007007a003c5488e1d01621d6413080f108ca02045098347178e2c3444d888f004a02f452782751506028c8374025800e261c04a8c3901c6009481f87050bda207a058c521001e03c401e8605016206145118979202218c470e8521040a210c344852d122217143f1822f961a2262102c9790f16129429689110b8a38c456c4185a02218c470e8ab10f0a32bc83486890b4e14b429e88ed122223ec2e28d511d4a1fac11288288163001c0078e1d0a4203c44c38a91145225040589157064221e444d8273111e227444a804b219626241a384988163001c548800f01e228a44a087db028200f401292ed18fe3eac40c881b0dfa1bec2658c2101b606443158681227e0aec207818511de15bc1e24025800e261c3c383471285003e0128007152e03c40078a5d080600f405884c50a8207f44229275149a1e0c054c03b004f1d8c8b54025804a003c0588027015106be98d8bcd03fa0fd2013c753007a13140788541035e00ec7e882050612009c0b0827d0eae14ac8d48c4d0026148ca614205807a13142a0803b1fa21d4c11785d9022a1564009825b066248b46008257053214dc8f241af807a03c493681af263643c45a48541098a0dec7ae920c835f08bc2ec931b169204562a084c5022a1bc2054c0f10162003c012803d035e08142a980a8840b001c52f8a8322d24d9c0d18ac4835f08bc7df818b800e534205dc00714be293c97a834907da335c72993ab184e0bbc6aa88e70c920c92012c007001e02c4078803d004a2a44547926f0176211205fc449017d02ee0038a91010e1e0c2a0802703fa2922012c007001e02c4078803d0c0a009454b8981144e29741128403155e211c3c8878f0175009600780b1004902a62a08466804b03c401e8605015200940bec84320d22abc7d488451432256c7484025807a15043028783010e1e443c7802724da43c44238371113e009447e41458f961dec3a885d90172) (ReplayFast.packedGroup 6 0x1d1c41685f1205a032c3698645038a04949a380d18e8e39b410f880081971d1c5cb882d15ce4c243a3882d172e2b9c7e8902d0be2032c06883411a4a191436d8ef281b300d400782ff047a0bf438087db01b2257416f8a2f14621a142f08611108e064486082151085036600782ff0da607b404e82fd10fa1d1c5cb830f0dee1b2c06c8c05092615ac0fb81ef07d6105c8c985d721c20cb43dc8bda865b211c169902105b90c3e00782fd0fb6071c09482c48613039c30990d519250bfe17e887d0e8e2e5c416801329b62b9cab38f9d074e392217ec87d0e8e2e5c4168f830be20bf47e8801315ea1cf41998f9d05fe0bc40fb83c285fb17c443e882d0e8e07b436986f30c8a44fc10f81d128490afe2be84051b490ab6529896d19690a2e3429020851347d454c419da3261b8206cc6d303da21f409192190de6075c2eb819d0831017e36981ed10fa1f9c379942b1fb900de11e875d10fa017c14480d900a200dc14591930916162a06cc05f0bfa1d742ec887d0a8a1c0c289841900260ccc06c428b90fa480c0fa927128790a2602f85fd10fa0a2419d8b2b083207cca9880d8847b07b443e85d9163d087e3578b00835f07dc253412983fa258424b8a4280bf176443e906b0dde07cca1e87b906661b3201ac00f0e8e017c0d78129043e15740bb8035057e00ec19f854107d100d60bb855d013e003c01a81af0bb2052414586810a861544396836d108e1ee41f594fd01660cfc11e8051028a0ee42b2423d8e8e0cdc11e8b9b1a3a1c92145c1770aba1d1c01d8379104202cc26394812a961e5c4668144843f04a40d787471fa20ab415f821f0a821544396828b0f720d241968012857f1d1c41080b3098a304c184421f855a014c7e88035035e1d1c15f801305fa095c18784930662087c0b88757085e46a441193b48663172c1bd817129c10c3e12d9496857f1d1c2e88559057e172c7c181711de601ea156cfd10e8e1764187833105590c3e41083bf061d0ab62ec8fd10e8e0dc402883b92902124c779807b02e21d5c15685ca86e305247e8837100261a7c91687970f721eac2d84371a2e215642ad8259076504a601a81af0e8e0dc4094809d0aba05dc1db830900760cfc1f4c5510e2d0c263ec8308876f07ac0bb855d013e1d1c2ec83c90caa1bc41b087b90a861cb41688b9b0aca0cfc99e80b282530dc43a38fd102520a2c1a48013061e0bf42a8872d0f720cb6196880f0dce2042187c82115ce02ca17ecfd10e8e004c1458035035e0afc10f81710eae46a462688230e7e148c60783e8843f1d1c3dc828d061e19a419682fd1046087c1f04349835e1d1c05085d10ab20c2415f83319de61cb2168c2db05a10c264108e3e857f172c1bd81710e2d0a2e7e881af0e8e1f64145801304b61a7c5ad87b9189a15443ab428b8e8e17442ac828b090e1cb2145c74710a2172c0b887b882533f441b880350e8e17641e4812905162084a408ef309261cb403d86550eae0ab62ac856485170efc14541298bb21d1c49c804f0a2a151c009825b0d3e0cc438d82ac806b06bc01a830903da157422d8177057e075c0948360861321f43a38fd1061207cc1a4403590fa06bc3a381f5006a0c241db85430ec21cb21dbc1770aba00ec63183791042118c8d4430990fa1d1c7e8830906931ee4406880f0bae4fc2184c87d0aa2105c37586ce83a721f41449193090106be3a3882d0aa6134c5cb81af097e0a2c0bb803b0b0a15443e5879703a50a2e3a382a1051506be3a381af172e134c2a981b9105a3e74009817700760cfc2a8872d25421ee4a4641af89a620b42a092a90c41017e00787010fb6017c4ae82df145606bc1848a2d24da110c1a48605108a275497d8be10afe23f21a4c44314660b7c4ae8a31237a21144ea8f288613003c0e38a38835f003c3a3862d076e27fc05dca2b21e2113c49b876c80bf1f6c02f8349035e0bac112817d061202ec8b493ab062a2b121b8cf83098a150417886251cda42d40808e888693017c007874709a60edc0d782dd05d605f41f6834918520dc416980db0a8218920d7c05f035d0ede269882d076d017e00781c7058a003c0e3805e876f401c01f8280838f1d1c30c879728ca071a01ac87d240607d401a85590aba1cb41db8012893f150c2d9872c89330bc485a875f1a55125e34285e110da1842249c619134e39ca248c0c1067e13f429583610ea911de51c92331576296a22bc5ad00f509ae1358954887b1fd4378443b84a61382215c4c50a8200ec3d38de300261bdca61842a869b1f2c43e833b0ea632c440a834d04f910e62a080dc87331f1c44c89db08ae0e62215c2b117da13f46b944218f8a1dba20fc25b0fae11641589018838720b40e187450c0e18248e686f70199001e00386708833001c2f9440d800e3f8200ac0070029100e00394a28803001c4d443ff800e34221fbc00726cd0fd6003956887e3001c32343e3800e55c21e2c00725a50f0e003843a876b001ca01439b800e4b8a1cac00712bd0dde00392e886e7001ca3f436d800e4fba1abc00722a50d2e0038438864f001c92f4325800e3fba184c00725e90c0e003929a85f7001c7e242f9800e36b2177c00718290bb6003898684c7001c13142eb800e297a16fc00714790b760038a1285a7001c53c4251800e2a5a117c00714d908960038a82843f))) (q (q (ReplayFast.packedGroup 6 0x14450a8859145628e45e382a1145e011c07280cd03de1a2c0e042a1905a1d2c786893f0e0640b46f182b323260d84226421f93fe2574007846510b2028c51582a1043e09ea150c74d13e217c41648a3885370a6c05440bb905a27e428b86d30c6902a60da822b037208545e680a9145e27fc5188bc7206202ec50a8047019a0a84072852d0d1e0706575884681cb1e3418e8845059637fa066c95113c902ee00781b5042a18b405489ff017608ac5189031178e2f342328261059a218443182ad038210fc34780e5115a28e442386170b2e233420f83eb0996004c29d80cc859b20b43e18a39250222842d487a30e590ab65e381d7007902a60da82150372134c115901103fa2f340078465048e2c345e38af3055a067c0d788c7113222746048861052631a43f48783059a0b9c0de8a0f093e02a2173ca0512fe311463542cd940206f452042ad940e287453082a5808e0a8429682a38f16170c421857b1cdd0a8644c889d1eee2182123cbcd04c207f423281d3848e074c13d42479486074e5868bc715e606ba0dac22b001e119412382a112ba028c42c8a2b03a628c42f08685155221ac0da8a988543091c14dc28b0455022e2cf808a83a727c403a86f703a50a2e808863116b22f1c58681ee851320b414442578e9a27cc8fb88b6848f04bc007882d0c5a134c0c382810a3614749eb887704ae091c50a8435219e28aa123c0210372003c41681870a360a049eb84d30a3a21dc12b8b5903ea091c173810f045605041fc8b0d1aea290450b92c9033e226444e886105263ddc13387e884af0ebc3a6832f0465091e2a985411e9643bc378422b804228ec115824714220a2c53b85f103fa14e45264247804208ac007812f048e4c3c03a8256851347ec3a58f0d0a2e152c4a5867f1bc6536c279837305de0a9203ac1f5105a05244f885f10eea1dcc02a86f710ee01d4151809d07ca006400d80cf1a85091e0978021045628ec007882d075e16f4123825786fe29da123c1f50be21dd40fe887706562932115c021147607f41fc8a4c843f17844358289155107ee7718864837b039c0fd83cc8273231c604886110ca04e40de8898842b154c010854109763492107c2250a420524169840d096a53ea09fc4d3105a0a640be90cf25ce04fc04685b91e8d07de5e3883883df38740518e14835f40440d741d38be21dcc0e941d78f1a204c3f241d585561cb20e9c5f103ea0ebc9fb8774838f10544848d87076506be818819f034b226401e419fa02240c4861852c833b00ec3d3801283172a4c0b4c3af03ea22a43d18fc90e5a105c07941298d8e114c43240e98b4e14f4469822b21962222068c409108a0b341b7409b89a61d92046d0b31a4900f62968ac3011900d62da84f709d614bc2ca402181a200f401080350fb60434074809a821b0bcc11240e9825e1f6c1bf819e81a300f401080350fb6026c0688035007a003c0e98493058a04bc3ed837f14e9034601e8021006a1f6c04d812f01d24c6c068805a8137063404d40e9801e071c01a803d025e1f6c16280d186fe04a4518409b851e08945198a0914de1a14616405b92de089201ec021001e00d43ed8149007a0344107809b0292015402d40d1807a003c0a48f8300421d1c01a87db07b211f4357849901372f345ee80e90315016e02d81eb0135016e7c187471fa242c40f887b9160201ec99e82d91de603f439890b4807b003c7c1802110fa016c0f680d1007a1b2c22d819c807b003c01a802100b6034408681f7019600f43e180d8807b07b404e809f10fa3e0c3a3803d0d5e05a43c1884507d6129c250880503aa438a0b4c1490e8e1a6c736851f0d4900f63dc803c821b003c010805b01a20084065800f038e21f401a80d90f8632c43c19369108903667eb93ca81a307b443e81491f061d1c04d83d90902472c23e409b813a05243a380550136321400b932305e2368434d933d1605026e3a38b010b8e034202dc87d001e3e0c0108747006a016c04d80d9232605b43dc86af03e649c40d78013100a438c35d85b7048e1b644118c0f19060f8206cc09b001e008401a805b03ee0084007887d0e8e032c68287830f7221140f983eb09422d4c25340cb864a0e6a04dc00f004200d47e8887d1f061d1c19d847d1962205435781f30ba217e4400405b9fa221f43a3805b10423684178947480b73f443a3873b00b616dc2fc405b83ea21f490c856901a2174415094248043003c01a80d9019607bc02d809b105a1b4c3a38c050042082c04e87db252e04343e1873d190a2bfa086c86307ee125c156409b801e00d406c80cb03de016c3a386d30416014c10a8257179e027404d87970f721eac6be81690f861fc4086829b0e36159a0b4c16923e20eac1b08125061a0694226409b80a6095c5e791f1105a087c3e187cb021a146c04d864b1f3e168c7368d3f04320f941ff83eb10d6067e1568a30821b47c41b0812502e60c34086819f19fa075a10fc747105a0eac39e8cdf06c205cc5f58125061a043403b84f91995085600780d90e8e20b4abc873d049a4c6ca05420b8bb2145c4fc91c680b71b4c04e8747105a06dc0f58123116e27a48fb805b00aa082c0a9912513f6069c21e86f283df003c3a38b97105a3f4400994db15ce3c341d58f9d0cd2003c3a381ef0f5613e472441ef801e07163a3869c8197) (ReplayFast.packedGroup 6 0x245c176852d0d2a0c741108c6d128609cc29387ea805f08941a3808120362c345e3889b120a2274478888f05da1484107807500ca54342ba840f0fc61fac653885f005d02068138e7a80eb126c18e852c80c7008400b82510046061402b822520360b7c5868bc7113a242c458889b0282003c1768605029208bc03a86bd04ea25bc25b8f4f1622222403180ec80eb005c010802300ba0c0a02bc021002e0944011818505be0bb41a38b0d178e01d416980571c3a178404082dd07fe3ef4110821b041a12bc28540818042005c1288023030a2f1c16f8b0d00ae387444e807505a617840a0800f05da07d4144822f00aa3724106852d063a08840408b5704e609b42df80db0a4e09340a9860f0c82374203ac021002e008c181800f0be202a403a8538815304fc10a4023801e005c010825105be09841a38023044a02a416991730236405c5e3889d011e242c46d814302fa0b14058837d02d208bc05ac96f096e372458840b187fe0e5410082548153005c112874d02920f64054827512de0b7419281d3058902a600b81b50196017621582c48047005c16f802104a2003c1a382ed017608bc5868bc700460b4c02b8e1d041a372444e852d00ba0b741ff82cb18510176416874d04ae36a41624057802e00841288bc705be2c343168d8107f20c92011c017001e20b43a689f10be20a640be82c90589005e0808017001e02a4010802312ba28ec51989ff142a01340e08a2e809b039402380e315d6211c0c7819317f1008e01180a90202008406840238152005c080804d001e1c0423281a3252e02c480880e700ba03840118af300ad017680d9011252e14843a58347161a2f1c44e888f033e23145038a1d18aa14d405a8c25049a30246d8813d04ce0172073d297001e282450f8a6f068e2c345e38af303f2067c0738c6b20621d2c44e813912520c243c18c6880af4a5c0718a070bbe46f4211894f094a1f1c59990932192218c02b86bb0b7e0bd43c18a0f04e2009c29381ed1ba231b2071d01b008e0a8c0c5852d038d008e0118a6081c327f450d8a1d124603845ba91bd2186206c2588c93040203a2026c0212532013407141a38202005c00780a908ca052494b80e3085607dc80881f92036068c5868bc715e622742968a690546283a0fcd011252e28245318a1f068e3fcc5e38af3054907de0108a9281c74a5c0108141261e4a6450b8a011482404480d804703160a8c0e3852d0816038c423818f17f1071e44c889d10c6424c1ba418b8d8e07ea080c00f0152008423281010316257451d8a330bce1af443088590f8628e451594690cde28c407e90b50d0231f20c5c10105160404054802104f104060fa8017001e02a4010818b12ba28ec5198a1520362f1c6a2888f020210cc51893831706108c51582bb0f1a3cec39688450f8628e41f581f6820300840c58a3b015228cc80d800f1a8a2f1c44e88df117e13142a08625216a04040fc8def057608dc0e3888325c9071e8788a2b089e268477641c1829210cc51891bd270604240d2c78d01ad062e0fa8017001e02a40108141034a07048088b59068e2c345e38af30316071c010929925924924211418b80422bcc5e38b0d16b2404402a814103ea003c26285410c4a188485a80db0202132c27b8b5700f608640ff803b25ca062c85841ff80424a6450b8a4120362274296878b0b86316c3f541c1834a07d400b800f015205248088b59068e2c345e381c1038f071c80d889d033e227c296856d0f16464c42186810aee1f8c3e18a7503ef22840798fc8838f2f1c5868a6f1b02067c21f88990526227443087e30b2e1aec3c18a7f114a4bac03c84fd038d0706010804d253106960fa8017001e02a4010930f01620524262854100aa42d401d90cf2162368411b92e50317498c2ac901e81630d1c0108a811302494c53b81ff29f6046c5a2893702750136010930f0282285c8088961001e14840a492c90047430c08440178152062c0118a3313fe09d40108a3b146627fc80d895d001e1d341308465178e351408b8ef1011e226c51588db009a28bc282800515ba0e7421f824d04aa005c6d8820710c245cc35d8a31016228e2026c02114762f1c80d8d45111e231444881170a4205240268a31027a4e0c6044023831602a4010802301a30a2c037ca8104ea2842011c00f0e9a098423280d1004601bc0d1842b048d068e5e38b0d20222f345798a6903461e2c2e187e308421faa0d1c52d034901be80881fd179a43c45008a45259624dc72f80b5203630946ba808f113a0934476852d1b620ca43314023801e034413084650a4205245e6901100de09ec0cf90312186231c0118c09292a07dc504406f83fa290c965924900dd0346007874d004226045408a1103fa29341a38117161a02d40d18c2501a235d41268db110c21b1444e852d237a29dc2158a92831702a4010818b12ba28ec519901b178e3514445890d0382028c42c896f096e2c420e0c021031628ec054800f14662f1c80d8d450f52230c44d8b2d04c206ec51581691471062e054818b051607020e9c8cd216a44fc3d185a28383062c007826108ca06d40fe8bcd03a506965868bc7034906d61be83af0e9a0f642a090b5070208cc19a8da083170084540818d0042003c0fe818b149903369c184228153003c11581b501520a6c4ae89ff043e)) (q (ReplayFast.packedGroup 6 0x35142c68a6e83f3003c05c8f1503f206a20fdc3f50d0a52b20f3c00f0bb21d441d4804f127248241eb851103ce03d47f141f983d602e42ec87510fb6402c5cd83371bc21aec0fd872d03f107ee0c680f927b107e65cd83370f961d8c3bd877903ce3aac2758f8b00f6208440541eb801e02e42ec8751029242949ed81f903f607ac17d81fd00a209fc12584f1276608420fec00f03fa0b841718b9e83fb003c89f89a500f507ae00780b903f207ec0a480870bb21d4485293db263607ac028824b1f7613c40fe88110e66209c30e8d67136907f600785d90ea242949ed81ff001e1d4489f81fd268907ae2ec8751040220447e881eb19822742100c00f020617643a890a527b650b489f91b503fb0cf406888211825045600785d90ea242949ed84c50a822ee406890ad0c421da411a827f022a13c414190970aba0b6c95c41fb83f607f40a241ff85b60b6414141fd801e1f2c2ec8751214a1e6c13e8bb910423e2c1df8563233907ee00784c5177209f40a241f9801e17643a890a527b602e4aaf87c303ee44fc11d833710220b5c8b09057012d07de00785d90ea242949ed80d104b202bc66f8821114e18849a285371571079e7e891ad0025074e00785d90ea242949ed89f7098a150408a8bb901a21574058876904b23f4410b833705ae0a320e4c00f0bb21d4485293db0f96070c0688097227e50b48b08b9a8387003c9ed825919be08c441088a7042e0aa49a241c18e5a157435b41a9810e365a07cc3f50d0a06a206cc5d920fa072437c81e70bf1030e007875128f6520403d8551018502e60078085038221f401285d90ea202e4417947b2902014403d83b901b21e0c421868121c61aec061868515c1030e007875128f6520403d81f310fa1bb43758fd100260ccc06140d9801e1d44a3d948100f6468c07c81f310fa12146828e6d0f8608e41c381670356036439640b9801e021443e80250172021c74388450d020fac0e18051039e55bc37641cf8ea23f446828d5d05f60ccc19c807b002616442e441c784462cd20e1c00f16561cac9cf40b990fa00943e584e501721e0c13e884303e61a0434286f32002290a0e0c751047a082c185943c804b003c01280690cb906f6031886b0d0a210c16785e1147e4314308863b00ce22d448682af01d506d65268b7314b906be00784f502063cfc31580fd1dd239541ad41a393020da453b419f92c229345219031017d063e900800e83170214007418986d2281a0b4cced07e9057e9be86f482b329fc5258ef1141d055e00781f5074a05620a9c00f09fa24ca0a1ca93182e29d20a0c2e912d904fe27e93da827304f409c87b9027e03b600784f709de1c64076413f801e150426287230c523bbc04b85d70aaa3e4a09ec00f0a8213140f98427020a06ac314835b060d04e600787b91a59041e07a8156820351142e540f1801e073c1c940eda7b6025c94e40e9801e0e943c940e7801e13142a0810709fa13ac9a286250f3a3a0404b40e196e602d40708f6319da25bc3c788fc81c7291451f9249148643148b4813a81c3110c4ea40cd948a49240668a4281a30e3c00740bb889e0d3c6ef8937171202ea065d4270b0102fe031886b088231e205dce5f115902d61f98b7313aa1a347b18e5319ae309c7ec846e8163003c11d8231227e2702054c1891a9d0236007810323d616b42da83ba80c70d940074021a18a005e8ab8422801f003c010801701e228ec51682df12ba455c0468a150642018c519916920361ea446480a9029228bc577804d13aa42ea054c00f00c628cc0108a3b002e28b48ab82df12ba28c421990c51ed6108a031c017001e28b40108a3b011a2854190915705be25743168aef13aa44545c4886508e62544031408d8042003c51d8017145a455c07882df12ba02345199169203622745778bdd10c621944d18aa10f8628e435d8a31145644744668107227e10b2046c00f0042005c078874d147628b48ab82df12ba18b44168aef10c6275488a8b8910ca1f0c940861f19be47340d6806383de22b2007c063011a0b4c00b8021001e089412882eb068e53ec7668c472036112465c8dd717463b3480d91571bae3a0c44d400f80c6005c1758449068e20b404682d300420944176800f188e192458688631bae1f0c44c824d1e1a14b43a28eff045d0236031808d001e05241128021002e0bac2248bbf04c625bc35d81070a8250d2046c5f1105a018c00b8021001e0bac2248dd710c609343e1860923ce35cc181406380c6003c38080be8103455c0f740638042005c52e828b002e008452e896500c6294c0cf88c703fa28fc1a3889f001e2f1c5868839035e226444e8a5504c20a4c2cb882d09a6201c3f18a510f0606f423b8a03207221da031c017004229741458017001e00840fe8a3f14ba40441a3889f12ca13145e38b0d00c6150401d8a552036227452d852d004e06743c58fc9108a05c43ab83eb09fa057a03ac4150c9d019607e90b480c7134c4168541042a433c04640578a861e8427583230d9100be26985530e5a026c3e74023a932070a00bc0170042094416f8465001e008c0c2814100ae089480d8b0d178e2274485806305a60f1401780b500c900be11294fb20362c345e3889b120a08bc25a8c3f005d01961a3808111e201d4032950d2056135c20787eb0a6209a465340758102) (ReplayFast.packedGroup 6 0x1e0c13e812510861a0499886bb10fa1a9a04fc00f021201ac0a180ab0f961f6c3bc877b0b3613ac62688f3181e4f6c8d1809f0e8a20841c880db288a4cc435d85cb0d0203dca0b40ab801e01ac1d18753067641448d181c30f3a0c5c029921324123aac57c84fd0155070e3e5898a8287003c3e584c50286051c13e81050b5a18920a3c00f02d21dec2cd88f327b64a740828e79012d050e00787cb00d2262a084c09d02121e0c421800f0d0209f43e583d510fa154c0f987fd0de904968a7800e8213003c269882d0f9603e62cd86e481ef0d3c07b409f801e468c1d2839301ea03fc73c409d801e134c41687cb0ea63e7466f8e65075647349ed812502ea0b0a035c06b0292027404f810901f205049598a750d1e07844f18a7f24a22e0436381428213003c07c806b0e96027c04e882d0a2e3c34a7185af0b7635b49ed8cc526122a7c84c827f2362051c2a240f980d6052404f810903860a3c07c88430f0654d426580a08387003c035874b013e20b428b8f0d0e821f5c6f181c31e86321488b91fb04fd070e0078f0d1bc6145c416874b19b62a7c27492d88213003c035874b075a052404e809f01c24c6c0e18f43028207e43c1810927e507e6007806b0e9654d438f84f309d208e403d80b327a2042c0c0830d1d7207860358149013a083c52641c3801e027c035931b01c2052404e8f1518c21e0c7e4818102824fcc5c4820f178e02ec0948bfb28b90386007874b0cf6070c31e406b813a027c103809f013a01ac0f092bf01f201ac0f0809d013e05040fc93290f0a03820fcc06b03c2027404f814103f20d3c6768a5d091a29620f0c06b013a20b428b821f0371070e4f982b680d7003c04f931b013a070c03581e102064afc340896f2389078604f931b013a4be44b78971044501ae007882d00d643320e1c00f013a027c26281e127b6209c41681c326524afc34090ad04fe20ac3c28de1108a1aec1f5837b0b960a0c1c684eb161e03220e1c1e1013a027c95f86812abe1f0c3ac81c301a1042604f8843108a0654290820f19da0fec50c8a550212294a107c09f147e290c52292491ed6005a070c09d149a027404f8a8f14ba2a044c980e0840f34cc93a409f801e027404f8783040e083c0a480850421083e0078207013e1e0c04e8085041e084642192970d0a059a107c00f010a081c04f8783013a210c34089bb02fe0836111806e840f003c04f8783013a083410381cb06e620bc042884507d6210c0ca8217041e084210bc679001d081e007820d013e1e0c103874b105e3f243d187a11e8606048d3867b04234a5c421809d0a4208045268a43148a492434680d6840f003c106809d010a081a106c00f013e1e0c04e84650c0a052426284030396078442193db0d0203443b482a9046a085c0d4c24d108a05fc42190d302b3018c52681a11491027e04e818b0352056494b809f02ce17843428e870c1e132ca9a416782ce290a04fc00f02b206a40c5820d0e9620bca9a871f1e8613cc2748241047201ec05993d102160c341078de90256027c68e833e841f20b449f415983520524043818b02b2003c89e8cc1071d06a60c5809d0352083c94b82110442034c111c85900110886007809d105a145c10f874b0e3e08e449f421f97be086e52190eb15510846007809d105e0844069885903f108463ac8517163a47c4803420f8352062c04e820f00a20844037800910b209ac776421590b21b7c7764211801e20b428b8cc30be22c9c6cd8dd9287a1b4c5dc87692852158c3eb8e0c841f003c3ac820f104a208c9ed8bb90ed214444bb873b0162109419a877705c9083e0078759074601cc70288a70d5613c42e98b6f0162165412c940919bd06a6007818b03521d2c41795350e3e0eb47a184f309d208e403d80b32612042c9e8830d1bd215442e541a9831606a4106c09d040f4a5c0dc81f9040302ec09482012036305c7788a0684033bc450840fb840201e407d4201801e0e8c8d1838b02a608c411d80aa83f302742908a4d148643ac5229249237a4e0c06b41eb801e02cc11882868353003c26281e127b6209c0b493450a820e3c15482350ef61cd410b4169898a01e42da80fa82cf216453b40b990b243aa04ec0b9013a1e0c4228d33001e02e404e878303d6059c4218681108a0fac0fc827f26361d4480580f92aee09349988f8b0d76208408093dc82cf02743c181eb017206dc0b4800f0bb202e40f581f90ea23d0c04e81b702ce1e0c0d487b9079207c407f8551108a0fac0d5835b0215059e3c1816702d303e44214167801e09f407f81f10f2e1e0c22e86550aa215742ac86f910060c441c1802a813b003c3a881f91e8607ac05c8145013a09fc0b38169199642642659309051e03e40504169810e292c0b492b282cf003c05c809d03f209fc02881450bb21d440d4948102aa0ee484c8de100f61cb4059810b0d51027605c81f9028a1d4404e81a902ab51ec007409d801e06dc05c81f9028a07ac2ec8751035252046658e6d079201ec265823904020a3c04e86810143183c96e409d801e07c407a86f1013a0cf44088fd1220a059c0aa838503550276050809d0bf1080639680b303fb042c51a41f9817207e43c181fd1b2d07fe00785d918c20ea402793430a8e164410841fd801e07e40f580b926361f6c805827d2576557cabb82f7158a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ea076c00f1a5a13140b48673020201ec27e80ed05524d7439786008203003c2628e711dde115c31440b5801e02d43dc81f310fa109c3a381550e5a1bb437580130666128c21f8b490de503e60318a430426291205ac7470201005e05a800900d600740858017001e01ac004801d02161d1c05a93e50fb61e0c38e84cb0e4206b4ab780f9051e183c1138a6e81f3003c07c874723e20422085c0090216210c422868107d621f437687210f7207cc37986f90d762014645410b816a01ac00487470f06040638e92a102010426244867c82031d1c38e815510fa1c842ae81ed0382438403d40fb80c6211c220861681f3003c3a38f15013208fc4eb93710f7102e612685030db102d600780091f06468c3a3815500f604141ad80fd1a0e02d43c188430d0218a483f84ef23fe450a05ac00f1f06468c3a3815500f604141ad8721227e07cc39c4091801e3e0c8d1874702aa01ec082835b027100763a381550f9618647398f1f1d56416c1c4898d0e7d005eab7884280130024043801d1086024400b80ab8d0a023204fc063010e2a3453a8a69274e02aa048c0170122002421840918012021c0488842802f0024525808702fe005c0738a8c813b003c43e83a5165207d419983390dd6128400981d10aba054463180ff26ed0246007868100d617c44d891eb029e02442c3401d8fb6005e00480f7149500260358009003a005c95f86810d0a023400a809f01aa216404e80b5142d027600e806b002e002495f86810d0a023400a809f04c2027204fca6b02962a02046c96d02cd005600785f123d6349400a8620803b002400b801d0fb64c6c4b78dc48013023405c8009002e027c10d40b9811a002400b8021001e035405c884507d6210c340892704450356598817e816b018c4b082651491027e0a0885901a5027604e8859089e25bc4b8409d80c6258402c8a48811b00244168017011a027410d408d801e0234004806b03c618f42c3408d905a01ac0048261011a03ec04ec017042a0082046c06b0012005c010808d0d0232bc42189790171023600785f1177202c44f883a3105a47ac310805321de23ac009825b23c5008607b8a4c801300743ed801700d60024147818d0042298c66a8a7c804329840a58a6e8013003c00e87db002e0f6c07b8008803b005c3ed801d00d600842f08685011a1f6c07b408d94822b6c524402181ee290a00ec00f003a09f43ce81050681007600e87cb001e17c441689b10ef626bc6078608803b17c40b0401780d6027400e92bf0d0200843c193f302fe21140ca808d01aa027c05a8a3f14862914524924913c2005a06ac06b013a0074010878302fe4fcc130932901aa039c07d40d5813a01ac00e92bf0d02027e6f086bb08cd0236340826309a6154c3d387fb0ddd008604e806b003a4afc340808d013e03540a080b5147e29345218a45149249244f08020816b050495f80b527e621146768f6d08a2065452c8a5314aa37e421140b58b9a02d454792d51d7a296205ac78514ee29744c980b4813f003c0f1882d09a6027a046c09d00d6007495f868104c2023406a814101f203ee87580fa81ab003c3b18263098a05a42ed90ad1bc21aec08e408d8d02098c2698553286a0dea00ec09d011a00743c1817f0202035404e806b003a1e0c421808d08ca0404422860502fe05641fd8e910ada06546c881e301ee1f8c3e182f9189a06a439f4101801e0274035801d0f0605fc130806901f203ee0318843108a06545268a411486292481880ab89b620ca00ec08d013a02ac0a0801d01ab035407cc0bb025203dc80d8c1714e6039e1a7848c81ab01ac0a08a4d1482290c8758a45149214fc50b858d20624e0c93b8136803b003c04e808d015601ac3b183a3003a035434085430aa2210c1da83bb21d6036c63380ba803b003c41088250166007412c82310a3e1d141c587c307d64cbc6b2937481ab003c1d180fb001e4f6c27e8153084e0352055c09d0c0a02ac0a387c3265e4dd465787851d4a075c0bf88450aee3a42055c00f02d2468c26283a3172215040a9408d801e01ac41684d3011a1e0c42186810212003c8f585a4811b003c269882d013a01ac04681e3013f18f4413408d801e134c416806b011a1b9429d83bd0a01023600784d3105a02340b4882701222e4204ec00f013e027405580f901ce1e0c13e88450aa20fac0808825021609fc99893bd0d762002085c00f104a15440f880ff03560e442c488f315f10406007809f00d6027405580f901ce1e0c13e884508ba4c6c1f585510f3a042c13f93311ba61aec080410b801e09f42a887a7290a07c407f81ab02ba042c00e84fd07062be4264837b07220a7428186bb068a0f2c15a410b84fa05ac00987cb0a3e042c12e83110ffe1cfa073c00f01f2027c04e806b0f961d8c3bc877b0b36313447993db181e1d1441080c901ce172c966872d06960aa482c839101ea09fa073c09f1fed0326007859b27b61de4275877b01ce01ec1a582a901920e4207cc00f00d602ac3e5882d09a603e4084d4850a761b9207cc0f9001d039e2cd816b2626042a055c09f0f963fdc073409d813e1f2c0358753013a378435d87bd104202ac13e85510b96065c40040ab8f961d4c3de88210ec61de43bd859b189a02bc822825b1d56004c19b8dc702ea2e6c37385ca813f04240a180ab013e) (ReplayFast.packedGroup 6 0x1e14818868f1bf2035c43f8a62808325b45398a77195e1e144228063034100f6007800125be09ec08f8099045e0f8c00e825103d20bb413083a50826119416280410bc237241f8933701b60e4c10c8e8f1a4e1e2404a8bc70a5a00f46a988390f8a1f7428691228133003c00e811f00024b7c13d8465025e02640d180a18d0a178400083c1195e183c4bc8a6709ae02fc3c68aa88133003c00e811f00024b7c13d826101323a1c93a868f013d026600e80010083003c2098041109501264238843059e00041e0878f09b603ea00ec00f00020e942098099013a062c02a81f510fa2ca493884a108b60294112801d00910276007800101321f6c96f83a5082604bc0c5805503ea21f45949271094210fc22d80a5028201241b480a68133003c00083a508262f22049c00f09a6104c1ac80b6811b183c0148368811320e450f406b8faa14ac4d540659062337c8f84061801e1d4c95d81e704fa07fa01fc82d024600fc7e8873a80b7003c12c941a803b20dc00e40338066003a024c00f06660ce4012872d013a508c63140258ab20ec2010c00f07460a5a00ec00f07b607d4169815101b60fc200bc08905ee39d40ef4001800205f400b8251003a0094192802100b6018c5c484510092222c48387a9119222d443187c3113a20b41a7822f21a63bb45ef824d0a06479c0c28055049e0184175832100fa32341f78f6880c3018c087862d05da11940ab82dd008e044467f8e4d110a1f842668f6900c20472010c065044a406c228812921a63bb43d4808f118623940104065801e134c416848917bd0096000801704a200740be82ed03d21144192834f1bbe2acc8698eed1cbe2e243e187a9011e226c46188db11ca00844b78225105a18cc32b85ed04060f2a010c34f133a080c14f82c100c23bd200ec00102fa0074012832500422ce408640258002007400b825102fa0c9401082eb001e0524169874b08a2335c5c482c50f860eb407085d5044a01ec08d81811132023c45f88db21a6314c5d181ba8043003c04282dd1de20c64112401d800205f400e83251566434c4b787c3049a024c112401d8002005c12881e902fa0bb4073401780021f6c07b817c802b21f4012400980ca003a000c00f0012005400b801d011a1a1442180010f063c540da878b10d60b3c2f08b1710b202a40de401d80d6002400b800104c6007442188450d020fac699800f2abe37843e186bb286a1de41bc837b1f9206641ad80b2803b005400b8001004203e4aaf878d02821f1c0718aa10176294c9c18124802f00540008017003a07ec421401d801e01ac00480150e8e007400b80010f063c5466584cb2ade02842ee828f0c7a331200bc00900d600740008d97001e002403580150e8e4f940aa80010f06332c950872d0166224c6f04015800201ac00b8099019202ac4218681002a277a064c00f001202ac4218681108a0fac064806582060d6c03240c980d600040558099001200ac9f988430d02005c00a929710b2042a015c00f0e9a336c11f912f09de041401540ab8132005c000806b26360084432896f10c61e345e386c30fbe02ac064885907e62592064c00112c228fc15e81ee8157211c2378681002a2952054c00110b228fc50b915706423ebc43c81ee8133003c004874702aa3e0c03d81050132003c42283eb08c1026600780091f061d1c0aa807b020a1e0c73682390685005e00b80990002365a00bc00f0012131400b8099000201ac3c18f1525661a0453490ad002a283c94b8a7f152601345124099801e13140008009263602643c18fc9020a16b431484ef0e3600ae9ed802a8133003c2628009000201ac78a81690ec6040427793db0cf6218c6f0851f0f861aec3bd8c0f0e7e1c6414180c905aa0d5c2e54017801e1314004806b0e8e055400e8f8300f604142d6862909de07f411c835b139239b2000c01701d202a43c18843015603a404c8a4b019600044b68b791daa0e82065c0e901521e0c4218099108a032c52583fb032a0332065c099002e2a4a04cc0a901d2005c004806b1f9203e40a0809900aa032c100810a8197056c0074099801e3f24213874d00820262054c0e9002e1194054808d0d0a21ac42182cf033e1a142f08b1710b20082054c0cb12fa005c07480a9108621140ca80cb14960fec54980cd88a204e453a40cb801e01ac00b80091e2a02a442280cd07f603a407c81410042210c0ca80bb08a2032c09284a514c22874a138d910af600e47ba8e0e819b003c00b80091e2a008407c80a910861a0442283eb01d2042c06683a503ae03c43e182390b360ae2054c0e90152292c6f28ab3069e02ec6a286c514ea24045d58c1706cd02a600b80e900421e2c3c680a9108203b41fe80f90282005c01089cb019703a422880cb027302ec092c5df084503e6007882d09a612240c340cb88a2509c06584d106b903b6007884101d211944b08a4301f203ec33d84cb0a764f6a054c017004203a4423868101da05040668451017604a480d888f01521292066c0e902822f1c06640ed801e134c2a9867b027e0dea074c00901d2005c94b80ed041a0a44007411d988203ba084c00f1dd239c488340ed801e00242628541027a42b40768fc90211042e0359297149a290450b8a01009a2912076c4c50a8218940078009027a13142a090ad01da04265258eed1c0e)) (q (ReplayFast.packedGroup 6 0x2ad400740cb80c608a2064c391001d02ee1c6800e816f0d6400740ab80c603aa054c41b001d028620e800e813b104c00740998482003a032c235001d015611f800e807f08c400740398746003a00dc3a9001d002e007801d00020d6400580990072006c3a380a9021a06dc02a93e5007d006e007800b000201843a3801b28f64f9404e872d0166332c02086d7146900e6007803900020d64005809900aa00743ed812f01421d1c05493e500ca00fe007874706b202645cb882d097e22dc8f8803f1ca203d43e98669106a1ee40e240a9801e1d1ca3d81031f06426c23040a7801e040c8f485f10eea13dc92e40a1801e00e4000800b0e8e51ec04e8e6d199608e4030872d01664a840208a350eae1b5204ec00f0f2e1ee420e817101fe0d6c7d9409b8892294a04cc00f0752063a046c00f0f2e182c1d693de807300e4005801d035e1f6c09781b700cb05041b4804f86aa294a00dc75d02aa006a025c72d008100e6007800100161764630801d0eba0d64025800f003a002c63080010bb21d741ac803910c621943e186bb0caa1ee440882d1067a0c04a608a5a8073003c0058c61035e1d7400085d9003a013c01c8a552706046c2ef814108aa04ec15d801b8e5a010400d404f801e000400e800b06b2294c025c449177e218c35d87c30caa1ee4408831305a211bc1f5952c8073003c2ec875d0aa61954a40947b00f5006e007875d290251ec84d807b02e203fc1ad84948017018c00e812f00360bac0f4804b05a6002c1f183f71712218c01c88790bc20fc44b7933708f20f1c457403985a608bc02788650d760004269882d25de191428d93d700720b12027c3c500ca2b6a005c01b009600740f4804f07ee002c0db810c8017018c00e818505d645e416982ed025e06dc112902900ca1004636847909aa002a032c0010d020104162404b801e007400d8001020601841fb896f10c608943e1834104a60b1200dc00f01320074027801b0fb604bc000804b00ca211c4218e8707d61e0c3e5807f170a10fca7f896f01360234537409b905a2382032c01d025e1a1434583f50d1225b453989e110f218ec2528449177e232443181df0fe5012e007800100ca00043408041151a018c00e80010d020104043884514ea1a340ca817f025e296c6fc801f29d6278410c821d0636026c0258011089211e204dc55309a620b401e81870b9600ec32284c30a3a498c0674099801e007400d80010206026400783590d0244fc743841b22c236aa04cc00f00c2040c00e8001215a18ac8e280fd1eba13044a986bd213e301a030c00f0a821314856401b809e018400d801d036e0264342835507e9006e007801d00c2040c007800106b2026c340913f0d5e1aac743841b05560f848cb844d07ce53fc9d8801b0ac5026e00080d1238a1af42fb4061809e007400080610a4206dc025809990863a1c3c18144809705043ed80010d0201040438845032a29d43468a8d003a04bc52d89e10a7a019c44a893d009611244318b89144a3d9c3e44065908e3a1c1f580c100ca01060078359018200e4020406583aa4a8a030c00f0206131485686270b5a16d4273807b255608d40bc83dc809f003c00e812f00020d64130806100ca0bb417581e913ee0b4c2f0804f045e0f8c56d93370c2621e41fb896f10c62e2423c849d1171013e007800106b227dc032806107520074027876b0bb24aec49c93430a8e01ec25e82c5021a10dc2c8909f0242041a032c0610fb604bc032868501190196007875300020d644fb801d14a611245df896f10c61aec53787c3105a0192046c5e101190186000806100ee0b12030c061001e000403b808706b227dc130817f1d0e29d4042ca8d003f018c3468845032a20cc6fc94eb09aa18341b182cb003e207a03bc00f06b24e5c06080390e5a01060598003033a13ac74d403d8aa60a9a01cc00f01820acc885909b0f36248200ec00f074a00041ac8413003a0e34a8094791cfa03d401c804103ea00f41624041801e000400e83a528f20d64209838d1cfa03d427687ab199500e600783a500020d64209801d071a036ca8094791cfa03d496f809d007207d463c8a75007b003c03b800108260d641c58fc9212a04c48dc87c31a0100e600783a500020d64209801d071a39f407a9479016607d42a1803b0ab61bdc4958012803b003c00092df074a00f402081e905a600742f081f5010a015411791fd1d4d0076007800125be007401e804105a607a40c283a5082607d404282c5045e0f8c01c8c4f1d4100e6117825105a649dc17680010d0200e448d8193266e00442ee83c50f0606742a9809b05621df201cc7870b8631cc01c4041801e007401e800125be119409780850082068c050804980c625b450e826514e5010600780010082210c04c8e86808301245468063001e119400092df003a00f4020868f0d0201240428a8f2062288c05281e303ea0e9420983c101e6029c4228b3505763cec6e6807b0f860934275873d15fa091482c40a7801e02663c1884a8093003c00e803d0002021496f8465008202940fa80490131029606a89808093018c9d384db08ca00041e080490d1e02940439275014e53aa052c063274e136c2328001078202943c288451d1e029e0e38832814b003c03193a708ca00041e08a2710961e0c42281c71d1d02664b48a6b195e) (ReplayFast.packedGroup 6 0x21e48ab8bbf1c3a218c03e808f0d761f0c18f88d311b627e4416899f0c65006e0088009003a002c12882eb025e0fdc8ab88630fbe01f2008c261003a002c00481e904a20bac0978001016e0fdc8ab82c510c62e243e1801b002208948b4815111361ea416988d1165a232481489db03be34c4311847280230004005801d00120b141fb88630f86006c0f480b706d600cc11782d3005e00440548080803702dc3c181a90b36310c03f9105016603d418640098036012400e812f000202dc0138009051e029c0368aa91756294c42180a30d1621141f584050c7614b4464804514e6060c0448a1c808b006c00e8027001201b45548a5310861a2c5d580a701462114202863b119214f459688d10a5a1294024828f025e0114044cc71064234542ce844508e6077c0d886bf0c6d01164228405133e207c6c58aa525fa2f92004c0270036012400e800b000202dc06a815110861a0407f862b108a03f426583eb0316002410c88f30e2604e41f08a8f24b6288c90e81cd04e60064022959e80db009c00d8049155229ba030c063143900c60b3913f02e9009e00d80270d7a01b45df8030804f009c3c287830036012400e812f14fa04c4030406d804e1e1400d8049003a04bc00080b701aa054413b80c700c21af47eb94690f8603f488e91b480c329541248a1e8063009c3c5801b0092007400083c107ea29545298153108d009e00d8049003a002c036401b8002007400d802710861a040308049108a0fac06780ab028203e48188195006204448ab84050a5a022463883210f8a04ec44c41118782042c15d807b00ae296a067c171019e07c40d540f9832a294c50e89cf080a23f2013c01d0092018405580f90f1a050401393830365009e3c180ab003a01240008a5514fe11248ab8027035a360207cc78d0f1605045298a6f0892455c80d916913aa3852055c0310e020124030800b003a050452e8a7722b62a0407c91bd17c243146d24031806202ac0248061001600740a088d90f0a1e34088403180920184005801d003605040978a5d14ee289c8ad8a8124a62a3c07c91bd129e2f848629179026e00c40be40ab823603e400d806102b62eac2ef8845202e409c818894f0156056c00e85df129e40c44229027202e00041e08a591432042c93b831d1e761fac3e38ac082b7012400e8a7d14aa25c450f8caf06421a3434789e118e234548ab87c5125a04ee56f8164823703e400d8061003a294c4b68a1d14e6210c42289e1139e3a4207cc01b00c2012400e800b025e297453b8a2713022a0442191bd108a1a3c2029017024a18ec56f9169062a42f200dc001016e006c0b0826100c203e409d815b02362eac2ef8845202e409c818894f0156046c2ef801d129e40c44229027202e00041e08a59021606845e382c709b6079208dc049003a29f452a89710892210c4ea868d134621144f0886311ae068429e811b0731056e09d80f9000202dc00d816104c20184024801d14a625b45378a730136210c563884513c2218c8b48e91113215ec46780cb0e2504ee07c8001016e006c0b0826100c2012400e800b14ba29dc4c0915b15022a3c43289d5237a211436284050a7a068443185090237135400240f9800202dc00d816100c2012400e800b11b203e43c2878d12f2044652c8a7d089227548ab812481f3000400580b7003605840d481ad00c22364024801d025e29744c0915b1502494c54789d50f22046409d88c717ad02ae8ab88f6814f002c09781a28103036c0ad40498002012407c8081014e007400588430d0a0fd453b8845080a0442040c0490f060004053800b003a04c409780f903461e343c580ab108e0204088c01d14a625b408840ab8d0a0fd44208a1d01363232040c5e1162e02aa038c87901010126005807101f2046c0da88430d0a012453b41b58236210c09780f900e2002c0d182610d0a25b402c8a72822321e42038110823701c407c800b11b21a142f0812f03461e143c5878d12f202ac4234111978e07ba081c0b70f060c9c01782ab01522122038c00b003a000405b80d502a234941a086810d56046c07d88f310860c9c0888103039a01c43bd41af803605820d4c783004e0c9a0c8c0b7098a209a055c12f0c220644033853d121a22cc15780aa80c7018c132405980c601620b7c06302dd003e1e7800e8343018c41940438086003a0cfcb9d001d065e425800e8327247c007418f8d46003a0bdc17b001d053e0a7800e83172e7c00741879696003a0c1d501001d05f6031831a82eb060c007416b96de003a062c0c5001d05a6247800e82cf11840074161852e003a0aecad3001d056e7bf800e82b33f3c007400d801a003a0abc35b001d054e031821282a327dc007414b87a2003a0a3d12f001d05169e8800e812f025c00740f581ea003a0a1cbb9001d03be03180ee827f0a14007413da7ca003a09cd2a3001d01a6034800e82633c54007407380e6003a094d08f001d048e83f800e824316ac007411f80c60f7a08eccf5001d046e8b0800e82230f74007410fa8fa003a085c0631669041e9ee800e820b1254007410397a2003a080d2cd001d03fe856800e81f74aac00740f78506003a079cd35001d03c68a8800e81db018c54c40eb80c61042074d09b001d039e84e800e81c72ecc00740e1820a003a06ac103001d033e07f800e819b))) (q (q (ReplayFast.packedGroup 6 0x1166fc8e8f14fe035c5494033800200740cb87831086007e340819c802f098400a80171d0e2a34ab780151d0e002c04380a50372007c53a4017802e09840058015014a00cc0148a7300b229da00bc26100160054000846504f6006c00b92751d0e06540dc809e802f000400a846504f6006c00e819726de16a200ac605002a005c021c001016e161a00ac015010e002c0048001016e010c022927507d6029402480f704322a4c5078a5b14fe28945d0901b1ef9012600a800b008a021c42181cb0d02010c2628001010203440a1876900ca202497280e3004a407a022c0150016000402282630012021c4218681098a301c35d85cb26fa1bca022c0b702ba01cc2da816a808701dc00040158c0a000405b8587002a005e0058009014a01bc00b806300b1009e2028070802f081450640158002002c0068015108a0fac2158001001202dc13f80f711e655f4424878109d6048200ac4c5000202dc2c380090a8200ec0ce8de302560ac40bd812d012e1a62006c191098a02dc3c181a9032e40e40bb80030b6a16b40748dab00f5000e2a78003171613ac094400b8016005c743956f0016021c00b88451d0e06540bf80150fb6003453a868d14b610142968911004e010c005801714ea00540068a5b010e2114743868d032a05fc5468521108a101429689031bf200245078a2514fe049480b844b062a218c2398f67026604d41af89668087002c043801702fe3a1c4228a750d1a065400a800d14b6101429689110fb606e4013ca8d0012283c51281bf14d100360058087002e3a1c0bf826114ea0214005801704c229d40dc800d0047021c4228e87032a05fc34684050a7a23442248a8d0012267ca0c401780161f6c01180430016021c00a8017108621141f58681000202dc2f88621099603dc10c923c8047002c04380150012005c42283eb000202dc13f80bb01b6161c08a807c802f002c04380150fb6002400080b7002e008c02980270087063453f40278ea60f64416902d0286053c058825919be304c55c8295287a44fc3fb87f90ddd008e3a98009000202dc13785d9214a210c34081f701a221143e8803f04b20fac06c856b019249343f680e10ed201ec30e8594802f1d4c0058015000213140e9854100ee00ec7e88c070d760dec2e58c4d015e1cfc0bc825b0ab6004a006c01514b6002e00a87db001200340059297004600a40c48a73143a294c0c689e110f229bc8058a61008e3ad40138843108a1a24296853d118e22cc077846908da218c00b8ac4804f1e3c02381190a7a2444459802d01de1c246ff846b1385008e02080008017002400680150fb6098494b800b005229cc529809b009e27844ea819b2016206c1a8835314c241dc08f8428801b00043e58253002a0024011827f0092002413f8001016e1de4621800d048a025c2ab80e68047005400c8001016e161c3ed800904c2031c0e4818d252e295453189e1089224c44ea819b11a6206c1a8835320ee032c21440198002002c022401588ca005400c8023003629d2011c009002a00640118051010e211474381950d0205fc232800107821bb453a868d02160b1c16581cf29d628345118dff14cd008e0048087108a3a1c0ca817f0002027423283c10ea600e413d805b00361a3408582bb020a51140bb8179020e3f4439d814d0e7a14645d38158803300543ed80010f96094c00c804b00520634537401980321f2c004801508ca0004049900b005229844b68a07143a008c3c1827d108a210c0c08689072e05ba011c09d00fe310c0114019802a000413d8029004d0056000809d08ca02dc1e0806d010e01a400a805f108a05fc743819501021a2408582bb00fa036c06480bb018a23cc43e809d016e010c33b81591fa2006422c847f05f6385a040c6810002027405b84c500fa036c064862911e63d740ac837b08b2009202fc01510fa01a40438001013a002402f89f10026210c938868103b2349406d8a0f144a2fe4534407d80124a3203bc82d032101a6000809d00d221f40b4406d800202743e5825300da1e0c3cd827d108604840708681018a03746c3894709062532036c2530326310c37b80c501c210ea033c02911b1010606080410e5a02a4155813880931e6c0904045816e131405e80c101d204e447980f68053178434280010782006c423860f080e10140148c79108615f4033863b121a230c25c84ad011500ce00080b709a600cc42186810b520ac42a9817b08bd00ce081800080371a1400d8842804f00040048039013a07ac06084912482033200ec4590562056200dc5e10d0a00041e088470c1e0b3c014857d017d00460048a0304ea2952005c0770001002600d801100120074005825105d604bc00080b7035e06141908032803700440048001016e006c0d781848037007400482eb00160944190812f000202dc33d822507ee2e24022401180120074005825105d604bc00881850642006c1bb8d150b3a009c112804585d60fdc4894027803a0024175800b04a20c84097862d004e00ce17583f70459009e17583f722ae2efc23989511159006e0048011030a007400581e904a21e1c3c483f7003a0024175800b04a20c8417680010782323415e80ea8023007400482eb0022006c674822480370044004801d000202dc01982d30bc2006c130800b03d20944175812f07ee) (ReplayFast.packedGroup 6 0x74006400f8042003c00880030012002c94b87010fb6005c75a802914e9005e00b8a528043003c00880030016006452d801d803a2a4a007c0110006002494b8465001e0084006c00900020f045498a0f14ea028c0064021801e000405b800b08ca00443ed8747002e00e401b813d2611003e0058149000202dc01080110006002494b80230086003c0374023800202dc010809d0e8e3e0c0aa807b01c2055c06480fd004605b438d952e804702743a381551f0601ec0708157016e4c22008c0110016000405b867b0006002494b8023004a296c53f8a9314ea48cc5e389a3107100960058001016e19ec3ed8a5b0012283c53f9233022e007c431839f05ee2b12011c0090292131400c8c070d76150401340198012000405b874700323e0c0aa827f01d201ec07080ba8023000400580b70cf60084001801100462a4c53a8a7f2706177c8188009252e283c5128bc7009a069409240238022002c06180b48023000400580b70cf600840018009252e05240488a93001f29fc0078a25009a29a2007c003001d00364358aa9001a03b2001c00b0026000401180030022009406986190e8e061c3e58c0f1e3e02341d3873e804b00041e080a3003a294c52a886b02a62aa200ec009252e3ad401640118016008c001801300124a5c000802b002209fc75a801d004a01bc016cf6b00e1009600087470f2e051c070803080070024000802d000609fc079801d0166015c39680e900f605c40124003816e015409888cd0f423f2405980e902e2040408e93b5000500b60008009016e0644015827f003a00b405080e1031d00b67e4814700f61c9c01a402b80561e0c09840238016004c0008009252e0f04232802f004601bc0518033005a00e60048a6f04ea281a019c0230016004c000846500124a5c017806f1c3a028c05b80210e0218140a48033087e11ec431886512de1f1c3618a1f14c6222c02380e502de23fc271868b0fba210a019c09d016e361c03a9075227e00cc0918fc8806702dc04e83e1019a02b46c381090ef213bc0b98de2805f02dc01086190e8e1e5c3e58c0f1e3e065c3bc873f0baa2a8c18240138002002405b93090b0e2334079810f0566097413f814b00260274745910b0332055a016c86b15520b3c05f40298d0a21ac55482bf1ea1009e2e5837b286600a200fc009000202dc0ed8447022611c41f580db031d007603c809901cd006602a875f033e3a8c3dc80e101f5005e004929700020f0434285e110d60da44218f5123ea15f4076400f8012283a006c5e107a5002e00582c500160034169800905ba003c17581e905da00641289157003a21e42f08e1d0bde223c44e80170a420f4c121401d8002002c00482dd03d20034169800f05d60064128915705da006c0c28321003a08941e2901722d2223c48a801f012a3454815869515b6090a00fc1dd204e11d200ec0b7105a06e401781e301520aac6b4401b80020fdc019886310ca02cc3e186bb08be1cb405482ab1356164c09c401980160034169800905ba003c17581e905da00043ed80410bc217bc0c682250f96402c11783e3266e00640c28cff005a140c4889053205e14b200cc00b001a0b4c00080410bc2003c17587db031a089480583e3266e07a41178adb10f20bb413083f7158a127449b400f80160b14000809d0016002416e801d001e094400a8083178e09d470e888f113a0894a1e801728c656548f88f9f2215005e005800d05a6178400482dd03d20bb41f183f1266e037c04a8532802b007405b801b032e06748ac872d00d61bda007c001003a0274005800905ba1f2c43e8015069a003c12f8275044a04fc8294015816e0304585804a801b002c162800b002a09440f4800905ba005c17582ed000202dc2c383f7044a32e408b835106a6218c4b78d451036207431c8899001a2214255870a802f002c00c800905ba000405b80168033002c02e8000802b002c162800900160b7400080b7002a005e2c382750449005600084390031003e4a689468017002c00a80a5002e007c743800f0d0a009a007c009002a007c005927507d6005c000800f003e00542328a75002e002c00f8e8724ea00e40ca80a500020f04346810b00922a32012c0b7276a00942e5403980021a04004882d09a606e42a9803d0076078c2e58c9b02f2049c140402984c6057a00fc01700160054052801f0052009e539806114ed007e00b8009002a002c00080b7004609fc00f884510860fac01380b3162602ea013c681000202dc01f80010012172c2a7837b288a40e427580f10411007e00b80230012002c13f8001016e1e0c0d490390ec605dc00f884707d6465c292910b055602cc22f80bb067e069c0b1401f8f061a0400f86c9016613ac074910a8047000400e81970f06210c340819d0037027405982b32216361c2c48f570ded005e00a80270036005c1308a750046296a013c01b0012002c00a8017014a00e4033806f0022211475a80268073000401980b7016600e4422884307d61a0422f803f8a4a378c0ce82b1276a163c3c04039800200cc059801b001602dc3c181a92072007c42383eb232e1494155872d08bd00ce05b803f04b24f0200dc0170016002400a80a500020f04232827b0072006c0f58033010e49d474381950d1a042c16580451519012693a82cb1d0e1a340ca8087014a)) (q (ReplayFast.packedGroup 3 0x1f0c162889b223a004c112810d1972006c02b800504fe03a403d84a901e6051405d400f8012000c16e800b001e09d411280130589003e0008003002a0b12003c009000600340058747001e0bac1fb8bbf10c61aec3e18011021a20b410583ab224a2bfc126821900aa001a008c00b0006003400482dd05a6003c1fb88630f861d1c0aa8001016e19ec11281170e861cb41cf8967104200ec05c400f800200bc162400d8006002416e82ed00160524117800d05d600641fb8251178e2e2400f82c51136004c112811719721414002400d8006002c162800100120b74009822504ea10aa001c003002200840078009252e) (ReplayFast.packedGroup 1 0x16002400080b700060bb416e800d000e09445e3800f05d60fdc00f88631712)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2430839 : (runProg 6 (evenMask 217) (s2430839,get4 s2430839 0) p2430839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h63 h64 h91 h108 h112 h113 h115 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2430839 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2899,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z4018,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1493,(R u121 Z2109 121)⟩,⟨⟨(R u7 Z287 7),Z3317,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z985,Z4128,Z985,Z985⟩,Z1619,Z2329⟩,⟨⟨Z460,Z3642,Z460,Z460⟩,(R u71 Z1144 71),Z1745,Z2541⟩,⟨⟨Z633,Z3931,Z633,Z633⟩,Z1301,(R u70 Z1935 70),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z35,(R u121 Z2937 121),Z35,Z35⟩,⟨Z856,Z4039,Z856,Z856⟩,Z1516,(R (R Z2164 u108 108) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3380,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1031,Z1636,Z2360⟩,⟨⟨Z504,Z3753,Z504,Z504⟩,Z1181,Z1799,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3953,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u7 Z1974 7),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3178,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z889,Z4078,Z889,Z889⟩,(R u27 Z1535 27),Z2214⟩,⟨⟨(R u1 Z379 1),Z3445,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1065 6),(R u65 Z1675 65),(R u63 Z2396 63)⟩,⟨⟨Z554,Z3866,Z554,Z554⟩,Z1213,Z1848,(R u115 (R Z2644 u113 113) 115)⟩,⟨⟨(R u7 Z706 7),Z3974,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2017,Z2805⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z4102,Z951,Z951⟩,(R (R Z1585 u91 91) u127 127),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z431,Z3521,Z431,Z431⟩,(R u70 Z1102 70),Z1716,(R u112 Z2469 112)⟩,⟨⟨(R Z601 u5 5),Z3911,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1261 121),Z1895,Z2687⟩,⟨⟨(R Z763 u48 48),Z3994,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1476 u125 125),(R u57 Z2070 57),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2903,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z4022,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2124⟩,⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z4136,Z990,Z990⟩,Z1623,Z2337⟩,⟨⟨Z469,Z3661,Z469,Z469⟩,(R u71 Z1152 71),(R Z1769 u51 51),Z2560⟩,⟨⟨(R u6 Z642 6),Z3936,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1312,(R u70 Z1944 70),Z2766⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 (R u115 Z3027 115) 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z4046,Z866,Z866⟩,Z1520,(R Z2168 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3386,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1037,Z1640,Z2365⟩,⟨⟨(R Z524 u91 91),Z3767,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1189,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u115 Z2626 115)⟩,⟨⟨(R u70 Z679 70),Z3957,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R u71 Z1988 71),Z2790⟩⟩,⟨⟨⟨Z162,(R (R (R Z3183 u58 58) u61 61) u190 190),Z162,Z162⟩,⟨Z896,Z4083,Z896,Z896⟩,(R u63 (R u27 Z1541 27) 63),(R Z2221 u108 108)⟩,⟨⟨(R u65 Z399 65),Z3472,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1073 6),(R Z1687 u113 113),(R Z2404 u48 48)⟩,⟨⟨Z564,Z3897,Z564,Z564⟩,(R u57 Z1223 57),Z1852,(R u115 Z2675 115)⟩,⟨⟨(R u71 Z721 71),Z3980,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1453 u61 61) u157 157),Z2038,(R (R Z2829 u51 51) u53 53)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,(R Z4108 u53 53),Z963,Z963⟩,Z1590,Z2307⟩,⟨⟨Z440,Z3546,Z440,Z440⟩,(R u7 Z1113 7),Z1722,(R u112 Z2476 112)⟩,⟨⟨Z609,Z3915,Z609,Z609⟩,Z1275,(R Z1903 u69 69),Z2691⟩,⟨⟨Z771,Z3998,Z771,Z771⟩,(R Z1480 u125 125),(R u57 Z2078 57),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2908,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z4028,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1506,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z301 71),Z3351,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z4151,Z998,Z998⟩,Z1627,(R Z2351 u48 48)⟩,⟨⟨(R u27 Z477 27),Z3690,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1158,(R u115 Z1775 115),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3943,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1320 u122 122),(R u70 Z1950 70),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3083,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z4052,Z873,Z873⟩,Z1526,Z2185⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3413,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1045,(R u1 Z1650 1),(R u112 Z2369 112)⟩,⟨⟨Z528,Z3816,Z528,Z528⟩,Z1196,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u115 Z2630 115)⟩,⟨⟨(R u7 Z691 7),Z3961,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1419,(R u71 Z1997 71),Z2794⟩⟩,⟨⟨⟨Z188,Z3204,Z188,Z188⟩,⟨(R u27 Z903 27),Z4090,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u63 Z1549 63),Z2278⟩,⟨⟨(R u65 Z408 65),Z3491,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1086 70),Z1698,(R u112 Z2413 112)⟩,⟨⟨Z574,Z3901,Z574,Z574⟩,(R u57 (R u27 Z1231 27) 57),Z1880,(R u115 Z2679 115)⟩,⟨⟨(R u71 Z729 71),Z3984,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1459,(R u112 Z2045 112),(R u115 Z2838 115)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u112 Z3304 112),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z4114,(R (R (R Z976 u28 28) u52 52) u148 148),(R (R (R Z976 u28 28) u52 52) u148 148)⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),Z2315⟩,⟨⟨Z447,Z3599,Z447,Z447⟩,(R u7 Z1124 7),Z1730,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z616,Z3919,Z616,Z616⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u6 Z1914 6),Z2729⟩,⟨⟨(R u112 Z778 112),(R Z4006 u53 53),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1484,(R u121 Z2093 121),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2926 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z4035,Z845,Z845⟩,Z1511,Z2148⟩,⟨⟨(R u71 Z309 71),Z3373,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1002,Z1632,(R u112 Z2356 112)⟩,⟨⟨(R u27 Z490 27),Z3746,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1172,(R u115 Z1784 115),Z2583⟩,⟨⟨(R u70 Z664 70),Z3947,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),(R u7 Z1965 7),Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3101 u108 108) u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,(R Z4058 u53 53),Z880,Z880⟩,Z1531,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),Z3425,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1054 u69 69),(R u1 Z1659 1),Z2380⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3823,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,Z1204,Z1832,(R u115 Z2640 115)⟩,⟨⟨(R u7 Z700 7),(R Z3969 u53 53),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1423 u91 91),(R u71 Z2003 71),Z2801⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3208 u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u115 Z928 115),Z4095,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1562,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z417,Z3501,Z417,Z417⟩,(R u70 Z1095 70),Z1705,(R Z2434 u127 127)⟩,⟨⟨(R Z578 u108 108),Z3905,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u121 Z1249 121),Z1886,(R u115 Z2683 115)⟩,⟨⟨Z739,Z3990,Z739,Z739⟩,Z1466,(R u112 Z2054 112),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3308,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z4121,Z981,Z981⟩,Z1615,(R Z2325 u125 125)⟩,⟨⟨Z453,Z3633,Z453,Z453⟩,(R u7 Z1130 7),Z1741,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z625,Z3925,Z625,Z625⟩,Z1296,(R u6 Z1921 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z792,Z4011,Z792,Z792⟩,Z1488,(R u121 Z2102 121),Z2895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2900,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z804 1),Z4019,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,Z2112⟩,⟨⟨(R u7 Z292 7),Z3318,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z986,Z4130,Z986,Z986⟩,Z1620,Z2334⟩,⟨⟨Z463,Z3644,Z463,Z463⟩,(R u71 Z1146 71),Z1746,Z2547⟩,⟨⟨(R u6 Z635 6),Z3932,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1303,(R u70 Z1938 70),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2938 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z4041,Z858,Z858⟩,Z1517,(R Z2165 u108 108)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3382,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1032,Z1637,Z2361⟩,⟨⟨Z507,Z3754,Z507,Z507⟩,Z1184,Z1800,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3954,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1412,(R u7 Z1976 7),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z4079,Z892,Z892⟩,(R u63 Z1538 63),(R Z2217 u108 108)⟩,⟨⟨(R u1 Z386 1),Z3446,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1067 6),(R u65 Z1679 65),(R u63 Z2398 63)⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,Z1215,(R Z1849 u108 108),(R u115 Z2645 115)⟩,⟨⟨(R u71 Z714 71),Z3975,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1450 u61 61) u157 157),Z2023,Z2806⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z4103,Z952,Z952⟩,(R (R Z1586 u91 91) u127 127),Z2303⟩,⟨⟨Z433,Z3522,Z433,Z433⟩,(R u70 Z1103 70),Z1718,(R u112 Z2470 112)⟩,⟨⟨(R Z602 u5 5),Z3912,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1263 u91 91),(R Z1900 u69 69),Z2688⟩,⟨⟨Z766,Z3995,Z766,Z766⟩,(R Z1477 u125 125),(R u57 Z2072 57),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z4023,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,Z2126⟩,⟨⟨(R u7 Z296 7),Z3323,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z991,Z4138,Z991,Z991⟩,Z1624,Z2339⟩,⟨⟨Z472,Z3663,Z472,Z472⟩,(R u71 Z1153 71),(R Z1771 u51 51),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3940,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1317 u122 122),(R u70 Z1946 70),Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3028 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z4049,Z868,Z868⟩,Z1522,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3388,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1039,(R u1 Z1644 1),(R u112 Z2366 112)⟩,⟨⟨(R Z525 u91 91),Z3769,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1191,(R (R Z1822 u52 52) u164 164),(R u115 Z2627 115)⟩,⟨⟨Z682,Z3958,Z682,Z682⟩,Z1416,(R u71 Z1991 71),Z2791⟩⟩,⟨⟨⟨Z163,(R (R (R Z3184 u58 58) u64 64) u190 190),Z163,Z163⟩,⟨Z897,(R Z4085 u53 53),Z897,Z897⟩,(R u63 Z1543 63),Z2222⟩,⟨⟨(R u65 Z402 65),Z3475,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u6 Z1074 6),Z1693,(R u112 Z2409 112)⟩,⟨⟨Z565,Z3898,Z565,Z565⟩,(R u57 Z1225 57),Z1857,(R u115 Z2676 115)⟩,⟨⟨(R u71 Z723 71),Z3981,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1454 u61 61) u157 157),(R u112 Z2039 112),(R u115 Z2833 115)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3301,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z972 u28 28) u148 148),Z4109,(R (R Z972 u28 28) u148 148),(R (R Z972 u28 28) u148 148)⟩,Z1595,Z2309⟩,⟨⟨Z442,Z3547,Z442,Z442⟩,(R u7 Z1116 7),Z1724,(R u112 Z2477 112)⟩,⟨⟨Z610,Z3916,Z610,Z610⟩,Z1277,(R Z1904 u69 69),Z2692⟩,⟨⟨(R u112 Z772 112),Z4001,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1481,(R u57 Z2080 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2909,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z4030,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1508,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z302 71),Z3352,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,(R Z4158 u53 53),Z999,Z999⟩,Z1628,(R Z2352 u48 48)⟩,⟨⟨Z478,Z3696,Z478,Z478⟩,Z1163,Z1777,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),Z3944,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1321 u122 122),(R u70 Z1951 70),(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z88,Z3096,Z88,Z88⟩,⟨Z875,Z4053,Z875,Z875⟩,Z1528,Z2188⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3415,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1048,(R u1 Z1653 1),(R u112 Z2371 112)⟩,⟨⟨Z532,Z3817,Z532,Z532⟩,Z1198,Z1826,(R u115 Z2637 115)⟩,⟨⟨(R u7 Z694 7),Z3962,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,(R u71 Z1999 71),Z2796⟩⟩,⟨⟨⟨Z189,(R (R Z3205 u122 122) u125 125),Z189,Z189⟩,⟨(R u27 Z909 27),Z4091,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u63 Z1550 63),Z2280⟩,⟨⟨(R u65 Z409 65),Z3495,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1089 70),Z1699,(R u112 Z2415 112)⟩,⟨⟨(R Z575 u108 108),Z3902,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u57 (R u27 Z1232 27) 57),Z1881,(R u115 Z2680 115)⟩,⟨⟨(R u71 Z730 71),Z3987,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1460,(R u112 Z2048 112),(R u115 Z2839 115)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3305,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z4116,(R (R (R Z977 u28 28) u52 52) u148 148),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2317⟩,⟨⟨Z448,Z3602,Z448,Z448⟩,(R u7 Z1126 7),Z1731,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z618,Z3920,Z618,Z618⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u6 Z1915 6),Z2730⟩,⟨⟨(R u112 Z781 112),Z4007,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1485,(R u121 Z2096 121),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2927 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z4036,Z847,Z847⟩,Z1512,Z2150⟩,⟨⟨(R u71 Z310 71),Z3375,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1003,Z1633,(R u112 Z2357 112)⟩,⟨⟨(R u27 Z493 27),Z3749,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1174,(R u115 Z1786 115),Z2586⟩,⟨⟨(R u70 Z667 70),Z3948,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),(R u7 Z1967 7),Z2782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3102 u108 108) u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z4059,Z882,Z882⟩,Z1532,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),Z3427,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1057,(R Z1661 u161 161),Z2382⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3824,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,Z1207,Z1837,(R u115 (R Z2641 u113 113) 115)⟩,⟨⟨(R u7 Z701 7),(R Z3970 u53 53),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1424 u91 91),(R u71 Z2004 71),Z2802⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3209 u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u115 Z931 115),(R Z4097 u53 53),(R u115 Z931 115),(R u115 Z931 115)⟩,Z1563,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z421,Z3505,Z421,Z421⟩,(R u70 Z1097 70),Z1707,(R u112 Z2463 112)⟩,⟨⟨(R Z579 u108 108),Z3906,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u121 Z1251 121),Z1889,Z2684⟩,⟨⟨Z745,Z3991,Z745,Z745⟩,Z1468,Z2060,Z2859⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u112 Z3309 112),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z4123,Z982,Z982⟩,Z1616,(R Z2326 u125 125)⟩,⟨⟨Z454,Z3635,Z454,Z454⟩,(R Z1132 u151 151),Z1742,(R u57 Z2496 57)⟩,⟨⟨(R Z627 u69 69),Z3926,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1297,(R u6 Z1923 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4012,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R u121 Z2104 121),Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2901,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z806 1),Z4020,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,Z2117⟩,⟨⟨(R u7 Z293 7),Z3319,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z987,Z4133,Z987,Z987⟩,Z1621,Z2335⟩,⟨⟨Z466,Z3645,Z466,Z466⟩,(R u71 Z1148 71),Z1748,Z2548⟩,⟨⟨(R u6 Z638 6),Z3934,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1306,(R u70 Z1940 70),Z2764⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,(R Z4043 u53 53),Z860,Z860⟩,Z1518,(R (R Z2166 u108 108) u122 122)⟩,⟨⟨Z315,Z3384,Z315,Z315⟩,Z1034,Z1638,Z2362⟩,⟨⟨Z513,Z3756,Z513,Z513⟩,Z1186,Z1803,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3955,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,(R u7 Z1977 7),Z2787⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z141,Z141⟩,⟨Z894,Z4080,Z894,Z894⟩,(R u27 Z1539 27),(R Z2219 u108 108)⟩,⟨⟨(R Z391 u137 137),Z3469,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1069 6),(R u65 Z1681 65),(R u63 Z2399 63)⟩,⟨⟨Z559,Z3895,Z559,Z559⟩,Z1216,(R Z1850 u108 108),(R u115 (R Z2646 u113 113) 115)⟩,⟨⟨(R u71 Z717 71),Z3976,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1451 u61 61) u157 157),(R Z2033 u48 48),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z954,Z4104,Z954,Z954⟩,Z1587,Z2304⟩,⟨⟨Z434,Z3524,Z434,Z434⟩,Z1105,Z1720,(R u112 Z2471 112)⟩,⟨⟨(R Z604 u5 5),Z3913,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1269,(R Z1901 u69 69),Z2689⟩,⟨⟨Z768,Z3996,Z768,Z768⟩,(R Z1478 u125 125),(R u57 Z2074 57),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2906,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z4025,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1502,Z2135⟩,⟨⟨(R u7 Z297 7),Z3324,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,(R Z4148 u53 53),Z992,Z992⟩,Z1625,Z2346⟩,⟨⟨Z473,Z3670,Z473,Z473⟩,(R u71 Z1155 71),(R Z1772 u51 51),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3941,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1318 u122 122),(R u70 Z1947 70),Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 (R u115 Z3039 115) 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z870,Z4050,Z870,Z870⟩,Z1523,Z2170⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3390,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1041,(R u1 Z1647 1),(R u112 Z2367 112)⟩,⟨⟨(R Z526 u91 91),Z3773,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1193,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u115 Z2628 115)⟩,⟨⟨Z686,Z3959,Z686,Z686⟩,Z1417,(R u71 Z1993 71),Z2792⟩⟩,⟨⟨⟨Z164,Z3198,Z164,Z164⟩,⟨Z898,Z4086,Z898,Z898⟩,(R u63 Z1544 63),Z2276⟩,⟨⟨(R u65 Z403 65),Z3488,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u6 Z1076 6),Z1695,(R u112 Z2410 112)⟩,⟨⟨Z567,Z3899,Z567,Z567⟩,(R u57 Z1226 57),(R (R Z1875 u5 5) u53 53),(R u115 Z2677 115)⟩,⟨⟨(R u71 Z726 71),Z3982,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,(R u112 Z2042 112),Z2835⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u112 Z3302 112),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z4111,(R (R (R Z973 u28 28) u52 52) u148 148),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,Z1601,Z2311⟩,⟨⟨Z443,Z3550,Z443,Z443⟩,(R u7 Z1118 7),Z1725,(R u112 Z2481 112)⟩,⟨⟨Z612,Z3917,Z612,Z612⟩,Z1286,Z1905,Z2693⟩,⟨⟨(R u112 Z775 112),Z4002,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1482,(R u57 Z2081 57),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2910,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z835 65),Z4032,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1509,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z3353,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,(R Z4160 u53 53),Z1000,Z1000⟩,Z1629,(R Z2353 u48 48)⟩,⟨⟨(R u27 Z480 27),Z3742,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1168,(R u115 Z1778 115),Z2579⟩,⟨⟨(R u6 Z653 6),Z3945,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1334 27),Z1952,(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3099 u108 108) u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z4054,Z876,Z876⟩,Z1529,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3417,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1051 u69 69),(R u1 Z1656 1),Z2372⟩,⟨⟨Z538,Z3818,Z538,Z538⟩,Z1200,Z1828,(R u115 Z2638 115)⟩,⟨⟨(R u7 Z695 7),Z3965,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,(R u71 Z2000 71),Z2797⟩⟩,⟨⟨⟨Z190,(R (R Z3206 u122 122) u125 125),Z190,Z190⟩,⟨(R Z921 u51 51),Z4092,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u63 (R u27 Z1552 27) 63),Z2283⟩,⟨⟨(R u65 Z411 65),Z3498,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1091 70),Z1701,Z2419⟩,⟨⟨(R Z576 u108 108),Z3903,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u57 Z1234 57),Z1883,(R u115 Z2681 115)⟩,⟨⟨(R u71 Z732 71),Z3988,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,Z2049,(R u115 Z2844 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u112 Z3306 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,(R Z4118 u53 53),Z978,Z978⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2320⟩,⟨⟨Z450,Z3603,Z450,Z450⟩,(R u7 Z1127 7),Z1733,(R u112 Z2485 112)⟩,⟨⟨Z619,Z3921,Z619,Z619⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1918 6),Z2736⟩,⟨⟨(R u112 Z784 112),Z4008,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1486,(R u121 Z2098 121),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2928 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z4037,Z849,Z849⟩,Z1513,Z2152⟩,⟨⟨(R u71 Z311 71),Z3376,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1004,Z1634,(R u112 Z2358 112)⟩,⟨⟨Z496,Z3750,Z496,Z496⟩,Z1176,(R u115 Z1789 115),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3951,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R u7 Z1968 7),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3104 u108 108) u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z4061,Z884,Z884⟩,Z1533,Z2207⟩,⟨⟨(R u1 Z376 1),Z3441,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1060 6),(R u65 Z1670 65),(R u63 Z2394 63)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3825,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,Z1210,(R Z1846 u108 108),(R u115 (R Z2642 u113 113) 115)⟩,⟨⟨(R u7 Z703 7),Z3971,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1425 u91 91),Z2005,Z2803⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3210 u122 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u115 Z937 115),Z4098,(R u115 Z937 115),(R u115 Z937 115)⟩,(R (R Z1582 u91 91) u127 127),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z424,Z3517,Z424,Z424⟩,(R u70 Z1099 70),Z1710,(R u112 Z2464 112)⟩,⟨⟨Z580,Z3907,Z580,Z580⟩,(R u121 Z1252 121),Z1890,Z2685⟩,⟨⟨Z751,Z3992,Z751,Z751⟩,Z1471,Z2064,Z2862⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u112 Z3310 112),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z983,Z4125,Z983,Z983⟩,Z1617,(R Z2327 u125 125)⟩,⟨⟨Z457,Z3637,Z457,Z457⟩,(R u71 Z1139 71),Z1743,(R u57 Z2497 57)⟩,⟨⟨(R Z628 u69 69),(R Z3929 u53 53),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1298,(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z798 1),Z4015,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R u121 Z2106 121),Z2897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2902,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z4021,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,Z2122⟩,⟨⟨(R u7 Z294 7),Z3320,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z989,(R Z4135 u53 53),Z989,Z989⟩,Z1622,Z2336⟩,⟨⟨Z468,Z3651,Z468,Z468⟩,(R u71 Z1150 71),Z1751,Z2551⟩,⟨⟨(R u6 Z641 6),Z3935,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1309,(R u70 Z1941 70),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z4044,Z863,Z863⟩,Z1519,(R (R Z2167 u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3385,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1035,Z1639,Z2363⟩,⟨⟨(R Z521 u91 91),Z3757,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1187,Z1812,(R u115 Z2625 115)⟩,⟨⟨(R u70 Z677 70),Z3956,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,(R u7 Z1978 7),Z2788⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z161,Z161⟩,⟨Z895,Z4081,Z895,Z895⟩,(R u27 Z1540 27),(R Z2220 u108 108)⟩,⟨⟨(R u65 Z396 65),Z3470,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1071 6),(R u65 Z1684 65),(R u63 Z2401 63)⟩,⟨⟨Z561,Z3896,Z561,Z561⟩,(R u57 (R u27 Z1220 27) 57),(R Z1851 u108 108),(R u115 Z2674 115)⟩,⟨⟨(R u71 Z720 71),Z3979,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1452 u61 61) u157 157),(R Z2035 u48 48),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z4106,Z957,Z957⟩,Z1589,Z2306⟩,⟨⟨Z437,Z3545,Z437,Z437⟩,Z1110,Z1721,(R u112 Z2475 112)⟩,⟨⟨Z607,Z3914,Z607,Z607⟩,Z1274,(R Z1902 u69 69),Z2690⟩,⟨⟨(R u112 Z769 112),Z3997,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1479 u125 125),(R u57 Z2076 57),(R (R Z2882 u52 52) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2907,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z826 65),(R Z4027 u53 53),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1505,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3328,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z4149,Z995,Z995⟩,Z1626,Z2348⟩,⟨⟨Z474,Z3689,Z474,Z474⟩,(R u71 Z1156 71),Z1774,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z648 6),Z3942,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1319 u122 122),(R u70 Z1949 70),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3052,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z4051,Z872,Z872⟩,Z1525,Z2183⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3412,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1043,(R u1 Z1649 1),(R u112 Z2368 112)⟩,⟨⟨Z527,Z3774,Z527,Z527⟩,Z1194,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u115 Z2629 115)⟩,⟨⟨(R u7 Z688 7),Z3960,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1418,(R u71 Z1994 71),Z2793⟩⟩,⟨⟨⟨Z187,Z3199,Z187,Z187⟩,⟨(R u27 Z900 27),Z4088,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 (R u27 Z1547 27) 63),Z2277⟩,⟨⟨(R u65 Z405 65),Z3489,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1077 6),Z1696,(R u112 Z2412 112)⟩,⟨⟨Z570,Z3900,Z570,Z570⟩,(R u57 (R u27 Z1229 27) 57),Z1879,(R u115 Z2678 115)⟩,⟨⟨(R u71 Z727 71),Z3983,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,Z2043,Z2836⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3303,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z4113,(R (R (R Z975 u28 28) u52 52) u148 148),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),Z2313⟩,⟨⟨Z446,Z3598,Z446,Z446⟩,(R u7 Z1120 7),Z1727,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z613,Z3918,Z613,Z613⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R u6 Z1912 6),Z2699⟩,⟨⟨Z777,(R Z4005 u53 53),Z777,Z777⟩,Z1483,(R u57 Z2083 57),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2911,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z840 u113 113),Z4034,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1510,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z3372,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z4163,Z1001,Z1001⟩,Z1631,(R Z2355 u48 48)⟩,⟨⟨(R u27 Z484 27),Z3743,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1170,(R u115 Z1780 115),Z2580⟩,⟨⟨(R u70 Z661 70),Z3946,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1339 27),Z1958,Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3100 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z4056,Z878,Z878⟩,Z1530,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z368,Z3422,Z368,Z368⟩,(R Z1053 u69 69),(R u1 Z1658 1),Z2374⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3820,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,Z1202,Z1829,(R u115 Z2639 115)⟩,⟨⟨(R u7 Z697 7),Z3966,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1422 u91 91),(R u71 Z2002 71),Z2800⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3207 u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z4093,Z925,Z925⟩,(R u63 (R u27 Z1553 27) 63),Z2289⟩,⟨⟨(R u65 Z412 65),Z3500,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1093 70),Z1704,Z2421⟩,⟨⟨(R Z577 u108 108),Z3904,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u57 Z1235 57),Z1884,(R u115 Z2682 115)⟩,⟨⟨Z735,Z3989,Z735,Z735⟩,Z1465,(R u112 Z2051 112),(R u115 Z2845 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u112 Z3307 112),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z4119,Z979,Z979⟩,Z1614,(R Z2323 u125 125)⟩,⟨⟨Z451,Z3613,Z451,Z451⟩,(R u7 Z1129 7),Z1736,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z622,Z3922,Z622,Z622⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u6 Z1920 6),Z2742⟩,⟨⟨Z786,Z4009,Z786,Z786⟩,Z1487,(R u121 Z2100 121),Z2894⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z4038,Z854,Z854⟩,Z1514,Z2161⟩,⟨⟨(R u71 Z312 71),Z3378,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1027 u5 5) u53 53),Z1635,(R u112 Z2359 112)⟩,⟨⟨Z501,Z3752,Z501,Z501⟩,Z1178,Z1794,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3952,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u7 Z1973 7),Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z886,Z4077,Z886,Z886⟩,Z1534,Z2211⟩,⟨⟨(R u1 Z377 1),Z3443,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1063 6),(R u65 Z1673 65),Z2395⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3854,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,Z1212,(R Z1847 u108 108),(R u115 (R Z2643 u113 113) 115)⟩,⟨⟨(R u7 Z704 7),Z3972,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1426 u91 91),Z2011,Z2804⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u63 Z3231 63),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z945 u91 91),Z4100,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1583 u91 91) u127 127),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z425,Z3519,Z425,Z425⟩,(R u70 Z1100 70),Z1715,(R u112 Z2465 112)⟩,⟨⟨Z596,Z3908,Z596,Z596⟩,(R u121 Z1260 121),Z1892,Z2686⟩,⟨⟨(R Z761 u48 48),Z3993,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1475,(R u57 Z2067 57),Z2863⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3312 u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,(R Z4127 u53 53),Z984,Z984⟩,Z1618,(R Z2328 u125 125)⟩,⟨⟨Z459,Z3641,Z459,Z459⟩,(R u71 Z1142 71),Z1744,(R (R Z2511 u51 51) u53 53)⟩,⟨⟨(R Z632 u69 69),(R Z3930 u53 53),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1300,(R u6 Z1925 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z800 1),Z4016,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1492,(R u121 Z2107 121),Z2898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2430839 ok2430839)
