import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2466004 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457321) (lf 286725) (lf 286725)) (node (lf 11678310534) (lf 131953475846196) (lf 11678310534) (lf 11678310534)) (lf 96716463925156082222497824) (lf 7181475939)) (node (node (lf 1433735) (lf 3440987) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 136355548954736) (lf 12819226791) (lf 12819226791)) (lf 109964519030918) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 10200743941) (lf 1253401) (lf 1253401)) (lf 1396149973103722518) (lf 7449731147) (lf 140203907735759)) (node (node (lf 10805829783) (lf 10201735192) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 5839167513) (lf 1720444884026638398))) (node (node (node (lf 172037) (lf 3359031) (lf 172037) (lf 172037)) (node (lf 102815948431523) (lf 116561118134336) (lf 102815948431523) (lf 102815948431523)) (lf 869299194305118368) (lf 1603340847750594596)) (node (node (lf 1543675923) (lf 3539303) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 1044949476249747652) (lf 68727060930637)) (node (node (lf 828750302635262088) (lf 14630469637) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339638497305) (lf 62127843434573) (lf 132507192107185)) (node (node (lf 12953329823) (lf 14630920282) (lf 12953329823) (lf 12953329823)) (lf 103916399665309) (lf 14967070923) (lf 3293443))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 4094042157) (lf 138551887888456) (lf 4094042157) (lf 4094042157)) (lf 15235375299) (lf 7449894951)) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (lf 12148170915) (lf 129206509478091) (lf 132507057823949)) (node (node (lf 120409073868947) (lf 1187975) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399019) (lf 6107619411) (lf 203416228479026)) (node (node (lf 11476983971) (lf 105563317338136) (lf 11476983971) (lf 11476983971)) (lf 9298023808193998979228) (lf 1745101) (lf 3293453))) (node (node (node (lf 1286277) (lf 3244363) (lf 1286277) (lf 1286277)) (node (lf 3288719403) (lf 17046683734) (lf 3288719403) (lf 3288719403)) (lf 117111747322053) (lf 61030211084363)) (node (node (lf 6641530511650192507012) (lf 3441021) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996995733) (lf 13758980293) (lf 8523751535)) (node (node (lf 1319069) (lf 1106006) (lf 1319069) (lf 1319069)) (lf 105015911276699) (lf 1531270608053633044) (lf 136905708339384)) (node (node (lf 125905692565667) (lf 704552) (lf 125905692565667) (lf 125905692565667)) (lf 8523341855) (lf 12913148743045081579550) (lf 3162395)))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145828) (lf 105565599039546) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11806208974138999439392) (lf 811075)) (node (node (lf 1695919) (lf 3342687) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (lf 44535120453701) (lf 62129722712165)) (node (node (lf 2214797335) (lf 12080021509) (lf 2214797335) (lf 2214797335)) (lf 3825639465) (lf 14027448523) (lf 1144046262788374734)) (node (node (lf 14966579355) (lf 12080783412) (lf 14966579355) (lf 14966579355)) (lf 68723839311917) (lf 8120868937) (lf 140203773386943))) (node (node (node (lf 1220741) (lf 3506487) (lf 1220741) (lf 1220741)) (node (lf 129204361715875) (lf 128655746220096) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 128108474425541)) (node (node (lf 1812127763) (lf 3457387) (lf 1812127763) (lf 1812127763)) (lf 1080969475564880016) (lf 1044949476249747592) (lf 110016382146554406048989228)) (node (node (lf 50029859659795) (lf 15704342533) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023593) (lf 14027448521) (lf 132507057856721)) (node (node (lf 12953329817) (lf 15704662122) (lf 12953329817) (lf 12953329817)) (lf 106115557138605) (lf 14698504347) (lf 3449251))) (node (node (node (lf 900799099506311300) (lf 3522881) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686315) (lf 125358553464916) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 196819158614054)) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (lf 837768498751226002) (lf 129206509461699) (lf 139104127590605)) (node (node (lf 2214830107) (lf 1105960) (lf 2214830107) (lf 2214830107)) (lf 34638576115739) (lf 6107586579) (lf 1859795)) (node (node (lf 1351717) (lf 119856968712216) (lf 1351717) (lf 1351717)) (lf 69823350956091) (lf 2072733) (lf 3244303))) (node (node (node (lf 1679517) (lf 3211601) (lf 1679517) (lf 1679517)) (node (lf 3154468903) (lf 136354072559706) (lf 3154468903) (lf 3154468903)) (lf 7822338331541218279556) (lf 61030076801067)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 1712333) (lf 69826572574767)) (node (node (lf 1302559) (lf 15301927012) (lf 1302559) (lf 1302559)) (lf 855787295844221082) (lf 117112082825364) (lf 208915598770236)) (node (node (lf 1026915284114751620) (lf 16107044904) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200686117051) (lf 17114587343) (lf 3178785)))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (lf 106115691389105) (lf 15772459235)) (node (node (lf 270353) (lf 3424613) (lf 270353) (lf 270353)) (lf 35737416605737) (lf 5436416069) (lf 68726792478821)) (node (node (lf 101715631349911) (lf 12885426181) (lf 101715631349911) (lf 101715631349911)) (lf 4362543129) (lf 13893198023) (lf 1144045712696787118)) (node (node (lf 8191210140627843104918) (lf 12886089792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 95507501207548606221221916) (lf 1794139) (lf 140203706269886))) (node (node (node (lf 73735) (lf 3440955) (lf 73735) (lf 73735)) (node (lf 1053937981860438178) (lf 139650862661696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 130307766132901)) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 58829174300739) (lf 132507057873101)) (node (node (lf 10404368998033204142098) (lf 16643981317) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184565) (lf 16174948557) (lf 1085498367919587504)) (node (node (lf 6644080675) (lf 16644186232) (lf 6644080675) (lf 6644080675)) (lf 139101174472861) (lf 1794253) (lf 3383707))) (node (node (node (lf 368645) (lf 3195205) (lf 368645) (lf 368645)) (node (lf 11879686309) (lf 138552693194836) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 136904835899593)) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834773) (lf 1053955576194228418) (lf 8855504637150434525356)) (node (node (lf 4093911069) (lf 12483354682) (lf 4093911069) (lf 4093911069)) (lf 11584825526706189451290) (lf 14698569923) (lf 17114800375)) (node (node (lf 29140078370853) (lf 136349643374616) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 1826911) (lf 3391763))) (node (node (node (lf 385041) (lf 3424597) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 13355938164155175485482)) (node (node (lf 5838675991) (lf 3506559) (lf 5838675991) (lf 5838675991)) (lf 846777897163456660) (lf 1941709) (lf 69826438324303)) (node (node (lf 6375612447) (lf 16107233392) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 6376054807) (lf 16980484285)) (node (node (lf 2751782947) (lf 102266661453876) (lf 2751782947) (lf 2751782947)) (lf 140200551866527) (lf 1144036915530023070) (lf 3522851)))) (node (node (node (node (lf 1597603) (lf 3424565) (lf 1597603) (lf 1597603)) (node (lf 10994520702001000833058) (lf 136351925076026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171361) (lf 15772442787)) (node (node (lf 1319057) (lf 3408231) (lf 1319057) (lf 1319057)) (lf 91880723694654925561987088) (lf 128107132035271) (lf 68726792478765)) (node (node (lf 720660063086346376) (lf 14227767301) (lf 720660063086346376) (lf 720660063086346376)) (lf 8120639513) (lf 16040714439) (lf 1657386792661942320)) (node (node (lf 10625473221738958618640) (lf 14228267092) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557187757) (lf 1558297154224275482) (lf 3195139))) (node (node (node (lf 1122439) (lf 3277117) (lf 1122439) (lf 1122439)) (node (lf 3288703019) (lf 125357748158536) (lf 3288703019) (lf 3288703019)) (lf 15235326147) (lf 1062977070778040484)) (node (node (lf 10403111059) (lf 3457393) (lf 10403111059) (lf 10403111059)) (lf 417811) (lf 12175328513094859710530) (lf 130307900350637)) (node (node (lf 120409073885339) (lf 17046683653) (lf 120409073885339) (lf 120409073885339)) (lf 136352328261812) (lf 5839167571) (lf 1085497268139327664)) (node (node (lf 87650737709102135901454371) (lf 17046839422) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401697964) (lf 16980336853) (lf 3178765))) (node (node (node (lf 9887797121271134814212) (lf 3227975) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218149) (lf 15704342614) (lf 15906218149) (lf 15906218149)) (lf 125907571876035) (lf 131957033566408)) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (lf 11363446580124630417428) (lf 7315497035) (lf 1957999)) (node (node (lf 12684861595) (lf 13422878792) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 5704933445) (lf 136905775456441)) (node (node (lf 88253503491431971867082756) (lf 12482723880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341883) (lf 69825364451407) (lf 3227925))) (node (node (node (lf 9961593105864873607174) (lf 3473751) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819243183) (lf 131957099724906) (lf 12819243183) (lf 12819243183)) (lf 5839052867) (lf 131407411962027)) (node (node (lf 84023517438318590189256710) (lf 1106053) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3422871575) (lf 6376005711) (lf 110621361578709332567638062)) (node (node (lf 4228112407) (lf 16912539772) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 52232641372183) (lf 210015244632158)) (node (node (lf 335911) (lf 12080300084) (lf 335911) (lf 335911)) (lf 1144019871287591070) (lf 1712289) (lf 3309861))))) (node (node (node (node (node (lf 286739) (lf 3522857) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 136351522422836) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238779568176) (lf 6778806339)) (node (node (lf 1695879) (lf 3490139) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 113263121064070) (lf 1062978719843958954)) (node (node (lf 18143619768341) (lf 10201636888) (lf 18143619768341) (lf 18143619768341)) (lf 1396149972701069334) (lf 6375989319) (lf 140203907735727)) (node (node (lf 12819112095) (lf 327697) (lf 12819112095) (lf 12819112095)) (lf 35738221977645) (lf 8120885321) (lf 140204310388959))) (node (node (node (lf 303109) (lf 3408183) (lf 303109) (lf 303109)) (node (lf 129204227498147) (lf 12885606464) (lf 129204227498147) (lf 129204227498147)) (lf 869299194305052832) (lf 1603336999258325028)) (node (node (lf 1812111379) (lf 3359083) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 936859236700815496) (lf 68727060930605)) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 62127843434569) (lf 132507192074449)) (node (node (lf 106113677893785) (lf 15301640209) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021045) (lf 14967070875) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267629) (lf 139651399532616) (lf 7315267629) (lf 7315267629)) (lf 8338874188302428700867) (lf 6644359207)) (node (node (lf 29138736029715) (lf 3473779) (lf 29138736029715) (lf 29138736029715)) (lf 12148170899) (lf 129206375243971) (lf 132507057823917)) (node (node (lf 837756402579759250) (lf 10200743943) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638710399003) (lf 5839151171) (lf 2023651)) (node (node (lf 12013854883) (lf 109961363914776) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 2072789) (lf 3326221))) (node (node (node (lf 1417349) (lf 3293515) (lf 1417349) (lf 1417349)) (node (lf 3288719399) (lf 125358956118106) (lf 3288719399) (lf 3288719399)) (lf 125907840344261) (lf 61030211084331)) (node (node (lf 7822122132367603810436) (lf 3473789) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 99517816152213) (lf 1679563) (lf 7584211023)) (node (node (lf 12684861589) (lf 14630469639) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 14295916741) (lf 16712007864)) (node (node (lf 125906229436579) (lf 14630469672) (lf 125906229436579) (lf 125906229436579)) (lf 96114251527134608856825886) (lf 14967070927) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 1335429) (lf 1335429)) (node (lf 10920724715757726105608) (lf 109963645616186) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691421881) (lf 811043)) (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 35737416622121) (lf 139654889193596) (lf 35737416622121) (lf 35737416622121)) (lf 40136939708425) (lf 68727060930667)) (node (node (lf 18143619751945) (lf 12080685108) (lf 18143619751945) (lf 18143619751945)) (lf 3825639449) (lf 14027448519) (lf 1144046262788374702)) (node (node (lf 12819095703) (lf 12482723857) (lf 12819095703) (lf 12819095703)) (lf 68723839311901) (lf 5704851481) (lf 140204243271902))) (node (node (node (lf 1351813) (lf 3522871) (lf 1351813) (lf 1351813)) (node (lf 129205167055019) (lf 131954281152576) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 128108474425509)) (node (node (lf 5570224147) (lf 3342701) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 1044949476249731208) (lf 110016824881924623630434348)) (node (node (lf 50031738740763) (lf 15704563818) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023577) (lf 132505178595529) (lf 132507057660081)) (node (node (lf 7084274890716363292816) (lf 16107044881) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138589) (lf 120410684874907) (lf 3482023))) (node (node (node (lf 237585) (lf 3547567) (lf 237585) (lf 237585)) (node (lf 11611234469) (lf 128657088397396) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 196819963920422)) (node (node (lf 83417800140907063963435012) (lf 3375481) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 129207314800843) (lf 139104127590573)) (node (node (lf 1946378261) (lf 12080021511) (lf 1946378261) (lf 1946378261)) (lf 94902964506261946789871642) (lf 14698586323) (lf 1859763)) (node (node (lf 29139809902627) (lf 125354526933016) (lf 29139809902627) (lf 29139809902627)) (lf 4362592303) (lf 16980287693) (lf 3260687))) (node (node (node (lf 1679533) (lf 3244369) (lf 1679533) (lf 1679533)) (node (lf 4228243499) (lf 138553095848026) (lf 4228243499) (lf 4228243499)) (lf 8412634141899923931268) (lf 13355938164705535475786)) (node (node (lf 1677910035) (lf 3408255) (lf 1677910035) (lf 1677910035)) (lf 846777897163571348) (lf 15906513101) (lf 8523735147)) (node (node (lf 2214846491) (lf 15704342535) (lf 2214846491) (lf 2214846491)) (lf 855787295844155546) (lf 5839151175) (lf 25502392380)) (node (node (lf 1026919682161262724) (lf 16643981352) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 140200686117039) (lf 17114587295) (lf 3211553)))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 125356808634426) (lf 58827831877675) (lf 58827831877675)) (lf 106115691389089) (lf 15369789635)) (node (node (lf 401425) (lf 3457381) (lf 401425) (lf 401425)) (lf 62125695672361) (lf 4899512329) (lf 59930565189709)) (node (node (lf 101715631349909) (lf 12885991488) (lf 101715631349909) (lf 101715631349909)) (lf 8120705081) (lf 14966972619) (lf 1974385)) (node (node (lf 1318945) (lf 13422362641) (lf 1318945) (lf 1318945)) (lf 95509714830349899919622172) (lf 52232909905995) (lf 1148553160883421374))) (node (node (node (lf 188423) (lf 3522875) (lf 188423) (lf 188423)) (node (lf 1053944578930204834) (lf 116561655005256) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97322144410151951708749891) (lf 128108474179749)) (node (node (lf 10403094675) (lf 3375473) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 58829979639883) (lf 132507057873069)) (node (node (lf 102815008792731) (lf 16644087928) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280857) (lf 16174948553) (lf 8892402629997261095088)) (node (node (lf 2886000675) (lf 16912449553) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 2072795) (lf 3178761))) (node (node (node (lf 368669) (lf 3227973) (lf 368669) (lf 368669)) (node (lf 12685025453) (lf 139652204838996) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 136905372803273)) (node (node (lf 117108257235091) (lf 3473785) (lf 117108257235091) (lf 117108257235091)) (lf 29140480991253) (lf 1053962173398221003) (lf 9298240007368015970476)) (node (node (lf 4093878293) (lf 12885426183) (lf 4093878293) (lf 4093878293)) (lf 11584834533905444192282) (lf 14698569875) (lf 17047683319)) (node (node (lf 55528357437477) (lf 138548666662936) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956063) (lf 52232909938767) (lf 3490067))) (node (node (node (lf 647185) (lf 3490133) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 136354743648356) (lf 7449600047) (lf 7449600047)) (lf 4899528771) (lf 131407546245323)) (node (node (lf 2080563219) (lf 3539327) (lf 2080563219) (lf 2080563219)) (lf 3825623063) (lf 1695823) (lf 69826438324271)) (node (node (lf 2080595991) (lf 16643981319) (lf 2080595991) (lf 2080595991)) (lf 35738222026805) (lf 5839052823) (lf 16980476092)) (node (node (lf 2751782947) (lf 105565196386356) (lf 2751782947) (lf 2751782947)) (lf 864796144299262110) (lf 1827025) (lf 3178789)))) (node (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994736874783114616866) (lf 138550948364346) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115288670369) (lf 1053967672365564066)) (node (node (lf 1450129) (lf 3424615) (lf 1450129) (lf 1450129)) (lf 91882494649641645491191824) (lf 128107132035269) (lf 68727060930661)) (node (node (lf 828750302635278484) (lf 14228168788) (lf 828750302635278484) (lf 828750302635278484)) (lf 35737953542185) (lf 16040845519) (lf 1657386792527724592)) (node (node (lf 10805829789) (lf 704529) (lf 10805829789) (lf 10805829789)) (lf 106115557187741) (lf 1558295504352788506) (lf 3219847))) (node (node (node (lf 1237127) (lf 3211583) (lf 1237127) (lf 1237127)) (node (lf 3020251173) (lf 128656283091016) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 1044961022799544484)) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (lf 3959840803) (lf 12175328519692063703115) (lf 139104127639757)) (node (node (lf 102815008776339) (lf 17046741118) (lf 102815008776339) (lf 102815008776339)) (lf 136351858458776) (lf 6107603027) (lf 811091)) (node (node (lf 11476967587) (lf 10200875032) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697948) (lf 14698586269) (lf 3195149))) (node (node (node (lf 1286289) (lf 3457353) (lf 1286289) (lf 1286289)) (node (lf 15906349229) (lf 16107044950) (lf 15906349229) (lf 15906349229)) (lf 117111747289283) (lf 136355080077512)) (node (node (lf 117108525703317) (lf 3375485) (lf 117108525703317) (lf 117108525703317)) (lf 11363464594523139899412) (lf 5436448837) (lf 7584211051)) (node (node (lf 1286299) (lf 14227767303) (lf 1286299) (lf 1286299)) (lf 103916399648939) (lf 5704933397) (lf 16712122600)) (node (node (lf 88255274378863047984037892) (lf 12885426216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705583) (lf 69825364451359) (lf 3277077))) (node (node (node (lf 1302673) (lf 3490135) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 136355146301546) (lf 16040468655) (lf 16040468655)) (lf 5839118407) (lf 129207851638955)) (node (node (lf 83573018345606) (lf 1187845) (lf 83573018345606) (lf 83573018345606)) (lf 1396149973103820838) (lf 7449747535) (lf 140203907735787)) (node (node (lf 6375596055) (lf 17046683655) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 12617996332616565440534) (lf 210015244632126)) (node (node (lf 319523) (lf 119858847760436) (lf 319523) (lf 319523)) (lf 1144019321196232862) (lf 14899871904) (lf 3375401))))) (node (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (node (lf 31338833174565) (lf 138550545711156) (lf 31338833174565) (lf 31338833174565)) (lf 11806208975238779568160) (lf 6778806307)) (node (node (lf 1433759) (lf 3277151) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 113263053914246) (lf 1071985919098699946)) (node (node (lf 13745439023113) (lf 327685) (lf 13745439023113) (lf 13745439023113)) (lf 1515577) (lf 7449731143) (lf 140203773485263)) (node (node (lf 10671579287) (lf 1187880) (lf 10671579287) (lf 10671579287)) (lf 35738221977629) (lf 5839069209) (lf 140204310388927))) (node (node (node (lf 565253) (lf 3424567) (lf 565253) (lf 565253)) (node (lf 129205167038635) (lf 119859653066816) (lf 129205167038635) (lf 129205167038635)) (lf 869299194036617376) (lf 1603340847750348836)) (node (node (lf 3422724115) (lf 3391851) (lf 3422724115) (lf 3422724115)) (lf 864788446912544912) (lf 8560226109437932765320) (lf 68726792429645)) (node (node (lf 50029859676187) (lf 15301640197) (lf 50029859676187) (lf 50029859676187)) (lf 66524279119897) (lf 62127843418185) (lf 132507192074417)) (node (node (lf 10805813401) (lf 15302008932) (lf 10805813401) (lf 10805813401)) (lf 139100906021037) (lf 14698569931) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094009381) (lf 14227783764) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 196819964149830)) (node (node (lf 46732801122323) (lf 3506547) (lf 46732801122323) (lf 46732801122323)) (lf 12550824099) (lf 129207314784459) (lf 139104396091597)) (node (node (lf 981871590655615122) (lf 10201653272) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064487963) (lf 5839151123) (lf 2023635)) (node (node (lf 12013887651) (lf 116558433779736) (lf 12013887651) (lf 12013887651)) (lf 4362592315) (lf 1745053) (lf 3162383))) (node (node (node (lf 1679493) (lf 3342667) (lf 1679493) (lf 1679493)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (lf 125908377215173) (lf 59930565173323)) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447573) (lf 15906480331) (lf 7584210991)) (node (node (lf 1286293) (lf 14630838362) (lf 1286293) (lf 1286293)) (lf 102816351084699) (lf 117112149942421) (lf 2072701)) (node (node (lf 125906229502117) (lf 15301640232) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 17114587355) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218145800) (lf 116560715481146) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691421873) (lf 7181459523)) (node (node (lf 1187857) (lf 3375461) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 5436416071) (lf 62129722712141)) (node (node (lf 2214797333) (lf 12482723845) (lf 2214797333) (lf 2214797333)) (lf 8120639541) (lf 14966989007) (lf 1080995317913600174)) (node (node (lf 14966579351) (lf 12483436602) (lf 14966579351) (lf 14966579351)) (lf 68723570810925) (lf 8120868889) (lf 140204243271870))) (node (node (node (lf 1613957) (lf 3359035) (lf 1613957) (lf 1613957)) (node (lf 129205167022243) (lf 136352327729216) (lf 129205167022243) (lf 129205167022243)) (lf 5570601027) (lf 125909316706469)) (node (node (lf 3422773267) (lf 3285391) (lf 3422773267) (lf 3422773267)) (lf 434227) (lf 1663051) (lf 132507057873125)) (node (node (lf 50031738707987) (lf 16107044869) (lf 50031738707987) (lf 50031738707987)) (lf 66524279021593) (lf 16174948559) (lf 132506789224625)) (node (node (lf 2617548835) (lf 16107315312) (lf 2617548835) (lf 2617548835)) (lf 139101174472885) (lf 999919527894007962) (lf 3514795))) (node (node (node (lf 368657) (lf 3424579) (lf 368657) (lf 368657)) (node (lf 12684992683) (lf 131955623329876) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 136905372803301)) (node (node (lf 83418980732527781374738436) (lf 3408249) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538930286643) (lf 129207314768067) (lf 9298240007368016167116)) (node (node (lf 4093878299) (lf 12080701492) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051498) (lf 14295916739) (lf 1728691)) (node (node (lf 55528088969251) (lf 128653061865496) (lf 55528088969251) (lf 55528088969251)) (lf 4362592287) (lf 16980287645) (lf 3293455))) (node (node (node (lf 918828892453732484) (lf 3342673) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449468971) (lf 139652607492186) (lf 7449468971) (lf 7449468971)) (lf 8412670172895966150788) (lf 13355938164705535475754)) (node (node (lf 47830433718291) (lf 3441023) (lf 47830433718291) (lf 47830433718291)) (lf 828761849185206420) (lf 1679557) (lf 7449960527)) (node (node (lf 2214846487) (lf 15704580202) (lf 2214846487) (lf 2214846487)) (lf 846779546229620890) (lf 5839151127) (lf 208915598770236)) (node (node (lf 8412526040113556504708) (lf 16912449576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117023) (lf 140202699612367) (lf 3277089)))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 128655343566906) (lf 58827831894059) (lf 58827831894059)) (lf 106115691323553) (lf 15369789603)) (node (node (lf 663569) (lf 3539301) (lf 663569) (lf 663569)) (lf 62126769446957) (lf 12101424440460528091144) (lf 59930565189677)) (node (node (lf 101715094446217) (lf 13422362629) (lf 101715094446217) (lf 101715094446217)) (lf 3825541145) (lf 16040714443) (lf 1657386792662171728)) (node (node (lf 35736342749209) (lf 13422960712) (lf 35736342749209) (lf 35736342749209)) (lf 95509714816837451367415836) (lf 52232909905947) (lf 3162371))) (node (node (node (lf 319495) (lf 3178813) (lf 319495) (lf 319495)) (node (lf 1053944579064422562) (lf 13422477384) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 130307497435301)) (node (node (lf 12013707411) (lf 3408241) (lf 12013707411) (lf 12013707411)) (lf 483379) (lf 58829979607107) (lf 139104127639781)) (node (node (lf 102814874558611) (lf 16912449541) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184537) (lf 8855378520966094717072) (lf 1085498367919390896)) (node (node (lf 3422871587) (lf 16912621692) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 1794205) (lf 3211529))) (node (node (node (lf 630813) (lf 3162439) (lf 630813) (lf 630813)) (node (lf 15906250925) (lf 14630469718) (lf 15906250925) (lf 15906250925)) (lf 112713432342723) (lf 1117024664621449416)) (node (node (lf 99516339626131) (lf 3539321) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608782372) (lf 5436448843) (lf 9298226494919463764140)) (node (node (lf 10805813403) (lf 12886007872) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 981901281160872082) (lf 2039929)) (node (node (lf 55528894308389) (lf 139648178307096) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 69825364451415) (lf 3522835))) (node (node (node (lf 647199) (lf 3359063) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 138553766936676) (lf 11879702699) (lf 11879702699)) (lf 5302198343) (lf 131407546245291)) (node (node (lf 5838659603) (lf 1105925) (lf 5838659603) (lf 5838659603)) (lf 4228325415) (lf 5436465227) (lf 8523735119)) (node (node (lf 4228112411) (lf 16644104312) (lf 4228112411) (lf 4228112411)) (lf 35738222026781) (lf 52232641470487) (lf 2089087)) (node (node (lf 3154452519) (lf 109963242962996) (lf 3154452519) (lf 3154452519)) (lf 1144019871287689390) (lf 1826977) (lf 3195173)))) (node (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 139650460008506) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 1876069)) (node (node (lf 1712273) (lf 3457383) (lf 1712273) (lf 1712273)) (lf 106114751783085) (lf 128106595131529) (lf 62129722662989)) (node (node (lf 828746454143238280) (lf 704517) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953542169) (lf 8781650092566125297862) (lf 132507192107241)) (node (node (lf 106113677910169) (lf 1187926) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472891) (lf 12765570287405265141786) (lf 3227907))) (node (node (node (lf 1368199) (lf 3244351) (lf 1368199) (lf 1368199)) (node (lf 4094009387) (lf 131954818023496) (lf 4094009387) (lf 4094009387)) (lf 15235342531) (lf 1062975421309026468)) (node (node (lf 14161240211) (lf 3359091) (lf 14161240211) (lf 14161240211)) (lf 3959840787) (lf 113813212455107) (lf 139104127639725)) (node (node (lf 120407194820755) (lf 1187847) (lf 120407194820755) (lf 120407194820755)) (lf 136352328261784) (lf 5704933443) (lf 811059)) (node (node (lf 12013838499) (lf 98966247473176) (lf 12013838499) (lf 12013838499)) (lf 9298023808194401632412) (lf 16980336845) (lf 3244301))) (node (node (node (lf 1417361) (lf 3162443) (lf 1417361) (lf 1417361)) (node (lf 8707709976289488486564) (lf 16643981398) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 136355549880520)) (node (node (lf 117110136316053) (lf 3391869) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608667668) (lf 7315529805) (lf 69826572574827)) (node (node (lf 10805813397) (lf 14228185172) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 46734814781461) (lf 136905708339384)) (node (node (lf 88255274414894044026257412) (lf 13422362664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705567) (lf 69825364418639) (lf 3211543))) (node (node (node (lf 1695889) (lf 3359067) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 138554169589866) (lf 12819226795) (lf 12819226795)) (lf 98530627489893313900199942) (lf 1071986469458690250)) (node (node (lf 86871620378758) (lf 1089553) (lf 86871620378758) (lf 86871620378758)) (lf 1396149973103820822) (lf 5302214727) (lf 132507192090831)) (node (node (lf 6375858207) (lf 17046757502) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 5839167561) (lf 210015244501054)) (node (node (lf 385063) (lf 125356405981236) (lf 385063) (lf 385063)) (lf 1581121) (lf 1859683) (lf 3408169))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31339370061861) (lf 139650057355316) (lf 31339370061861) (lf 31339370061861)) (lf 11806208975238511067168) (lf 876643)) (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665) (lf 1941613)) (node (node (lf 1677910037) (lf 1089576) (lf 1677910037) (lf 1677910037)) (lf 4362543157) (lf 7449862223) (lf 140203773485231)) (node (node (lf 12819095707) (lf 12080021521) (lf 12819095707) (lf 12819095707)) (lf 68723839311925) (lf 8120885273) (lf 140204310257855))) (node (node (node (lf 1122437) (lf 3473719) (lf 1122437) (lf 1122437)) (node (lf 102816082649251) (lf 125357211287616) (lf 102816082649251) (lf 102816082649251)) (lf 869298094524989600) (lf 130307766132963)) (node (node (lf 5570207763) (lf 3441003) (lf 5570207763) (lf 5570207763)) (lf 1080961229026328720) (lf 1044945627757707400) (lf 68726792429613)) (node (node (lf 50031738724379) (lf 15301910628) (lf 50031738724379) (lf 50031738724379)) (lf 35737953443865) (lf 12396576851988690042896) (lf 132507191877809)) (node (node (lf 12953329821) (lf 15704342545) (lf 12953329821) (lf 12953329821)) (lf 139100906021021) (lf 14698569883) (lf 3416479))) (node (node (node (lf 684626317392527492) (lf 3440961) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315365933) (lf 119860995244116) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 196819964149798)) (node (node (lf 46732801155093) (lf 3539315) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 120410416439491) (lf 139104396091565)) (node (node (lf 1286173) (lf 327687) (lf 1286173) (lf 1286173)) (lf 34638576115755) (lf 6107586627) (lf 2023603)) (node (node (lf 8338730055520019054755) (lf 10201251864) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244511) (lf 2072781) (lf 3211535))) (node (node (node (lf 1417373) (lf 3178833) (lf 1417373) (lf 1417373)) (node (lf 7449485359) (lf 131956025983066) (lf 7449485359) (lf 7449485359)) (lf 125908377247941) (lf 59930564976683)) (node (node (lf 7822230220957885309060) (lf 3359103) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101716973625493) (lf 14027432133) (lf 69826572574799)) (node (node (lf 1548445) (lf 15301640199) (lf 1548445) (lf 1548445)) (lf 855787295844221098) (lf 14295802005) (lf 25502392428)) (node (node (lf 810742502000967812) (lf 15704342568) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691405471) (lf 14967070879) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218129416) (lf 12482953274) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691421857) (lf 7181459491)) (node (node (lf 139273) (lf 3391845) (lf 139273) (lf 139273)) (lf 62126769446959) (lf 44535120453641) (lf 62129722712109)) (node (node (lf 2214797321) (lf 12483338298) (lf 2214797321) (lf 2214797321)) (lf 4362543145) (lf 16040730831) (lf 1144046262788145326)) (node (node (lf 14966841503) (lf 12885426193) (lf 14966841503) (lf 14966841503)) (lf 68723570810909) (lf 8120770585) (lf 140204243140798))) (node (node (node (lf 1105927) (lf 3391803) (lf 1105927) (lf 1105927)) (node (lf 837765199746654370) (lf 138551351017536) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 130307766132933)) (node (node (lf 82814444134824463330082835) (lf 3309935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959857203) (lf 58829979623499) (lf 139104396091627)) (node (node (lf 10404224882845128286226) (lf 16107217008) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703129) (lf 14027432137) (lf 1085498367919587536)) (node (node (lf 2885984291) (lf 16643981329) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 1794261) (lf 3547567))) (node (node (node (lf 630801) (lf 3457347) (lf 630801) (lf 630801)) (node (lf 15906218155) (lf 136353669906516) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 132506789388489)) (node (node (lf 86321931657363) (lf 3424633) (lf 86321931657363) (lf 86321931657363)) (lf 33538661834789) (lf 981897982156300482) (lf 9298240007368016167084)) (node (node (lf 2214830101) (lf 12482723847) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051482) (lf 14295916691) (lf 135255098540210)) (node (node (lf 55528894275619) (lf 131951596797976) (lf 55528894275619) (lf 55528894275619)) (lf 8523358271) (lf 1135026967093543068) (lf 3326223))) (node (node (node (lf 253969) (lf 3391829) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 8412670172896167501956) (lf 13355938164705535279146)) (node (node (lf 2080579607) (lf 3473791) (lf 2080579607) (lf 2080579607)) (lf 846776247694688404) (lf 15906480325) (lf 7449960495)) (node (node (lf 4228128799) (lf 16107044871) (lf 4228128799) (lf 4228128799)) (lf 855786745484361882) (lf 6376054855) (lf 208915598770236)) (node (node (lf 1368103) (lf 17046683688) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 140202699612319) (lf 3359011)))) (node (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 131953878499386) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171377) (lf 15772442819)) (node (node (lf 1187977) (lf 3359079) (lf 1187977) (lf 1187977)) (lf 62126769446953) (lf 128106595147973) (lf 68726792478797)) (node (node (lf 101715631349897) (lf 13422862408) (lf 101715631349897) (lf 101715631349897)) (lf 8120639529) (lf 14966972615) (lf 1657386792662171696)) (node (node (lf 35736342732825) (lf 14227767313) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187765) (lf 1558297154224275530) (lf 3187075))) (node (node (node (lf 581639) (lf 3195197) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 119860189937736) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 1062977070778040516)) (node (node (lf 14161191059) (lf 3441009) (lf 14161191059) (lf 14161191059)) (lf 417827) (lf 12175256455500821782594) (lf 130307900350669)) (node (node (lf 120407060603027) (lf 16912523388) (lf 120407060603027) (lf 120407060603027)) (lf 105565532881048) (lf 1728595) (lf 1085498367650955440)) (node (node (lf 6644097059) (lf 17046683665) (lf 6644097059) (lf 6644097059)) (lf 7084401006900703232156) (lf 14698586317) (lf 3227913))) (node (node (node (lf 630829) (lf 3211591) (lf 630829) (lf 630829)) (node (lf 12684992677) (lf 15301640278) (lf 12684992677) (lf 12684992677)) (lf 117111478853827) (lf 136355549880548)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782356) (lf 5167996997) (lf 9298240007367613317292)) (node (node (lf 10537361557) (lf 13422362631) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 1744981) (lf 25233924152)) (node (node (lf 55528894341157) (lf 12080021544) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 52232909938719) (lf 3195157))) (node (node (node (lf 647215) (lf 3424599) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 139653278580836) (lf 11879702695) (lf 11879702695)) (lf 5839069255) (lf 130307900137643)) (node (node (lf 5838725143) (lf 1089543) (lf 5838725143) (lf 5838725143)) (lf 4228325399) (lf 5436465223) (lf 8523735087)) (node (node (lf 6375596059) (lf 16912449543) (lf 6375596059) (lf 6375596059)) (lf 68723839311931) (lf 47834326425623) (lf 69826438225983)) (node (node (lf 3154452519) (lf 116560312827956) (lf 3154452519) (lf 3154452519)) (lf 1144019871287689374) (lf 14966988961) (lf 3227941)))) (node (node (node (node (lf 73733) (lf 3522869) (lf 73733) (lf 73733)) (node (lf 129204361732267) (lf 109964048269376) (lf 129204361732267) (lf 129204361732267)) (lf 869299194305118384) (lf 1603340847750594628)) (node (node (lf 1204243) (lf 3506535) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 128107132035209) (lf 62129722662957)) (node (node (lf 828750302635278472) (lf 1089622) (lf 828750302635278472) (lf 828750302635278472)) (lf 66524816023605) (lf 1712209) (lf 132507192107217)) (node (node (lf 10805829785) (lf 14630469649) (lf 10805829785) (lf 10805829785)) (lf 103916399665325) (lf 14967070931) (lf 3260675))) (node (node (node (lf 1630343) (lf 3277119) (lf 1630343) (lf 1630343)) (node (lf 3288703013) (lf 136352864600136) (lf 3288703013) (lf 3288703013)) (lf 14161633475) (lf 1062977070777794724)) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 120410416455883) (lf 139104396091621)) (node (node (lf 120409073901723) (lf 1105937) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 5704933395) (lf 679987)) (node (node (lf 15235063971) (lf 102264782405656) (lf 15235063971) (lf 15235063971)) (lf 9298010295745849426076) (lf 16980336797) (lf 3260685))) (node (node (node (lf 1679505) (lf 3195211) (lf 1679505) (lf 1679505)) (node (lf 1433647) (lf 16912449622) (lf 1433647) (lf 1433647)) (lf 125908377182403) (lf 1925227)) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447603) (lf 7315497029) (lf 62129856929871)) (node (node (lf 12684894365) (lf 704519) (lf 12684894365) (lf 12684894365)) (lf 105015911276715) (lf 5704818709) (lf 16712122552)) (node (node (lf 99517413499043) (lf 14227767336) (lf 99517413499043) (lf 99517413499043)) (lf 8523341871) (lf 69825364418591) (lf 3227927))) (node (node (node (lf 1302663) (lf 3391835) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 139653681234026) (lf 16040452267) (lf 16040452267)) (lf 113812943986883) (lf 1071986469458690218)) (node (node (lf 86871553228934) (lf 1187973) (lf 86871553228934) (lf 86871553228934)) (lf 1396146674166186006) (lf 6375989323) (lf 132507192090799)) (node (node (lf 10805829787) (lf 10200743953) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 8120885333) (lf 1720444884026638398)) (node (node (lf 11208507526) (lf 128654940913716) (lf 11208507526) (lf 11208507526)) (lf 35738356260913) (lf 827491) (lf 3424553))))))
set_option maxRecDepth 524288 in
private def p2466004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c38b4c4d86e20b52625c6dd0ef1312636c878a988f2b7c3104c458c021882449c4d10b591eae3d588930c41186e30d874e909323cc20287af8f5e2122621c88d0c4131063758644987f23843d488910c4130a654c8c28987b03c44c04c3b81e230e615a82fc95332a644484c3788ee192261ac6eb0c8d112e225861e9867150c3cb4c3181e230be1e282fc985b07e43244c2b8c021a4c227861e98531a443b44c2783f20bfa612c2b50e81308e3008c218d12187a3ccc8d90f311f1e3e38078983f03c417f4c1d855a0bf260dc6710cda136425b4c198d222a9260bc6eb17ad30561b9840495370c7c157837305a91ee63dc8058919f2a6c4674c13889a187a608c77b157b0f0c1b347978f2e2af2607c6910ecd30361c3876a9817031c16b4c098c3e301e54d8890980b084c10b85990b2e049c09684b5095e2ada42ec8d710b90eee21b84e108d90ee61dd80670771300e60085cb167130063b985cd17052ffe3b588db0f62239c5544b9d8a622e725fec4eb09ce18da5fdc5c7169a2fe63b98b398b922ce25fbc4e3099d2fd63c5878f07da2ba25f9c4f100da172436a4bf189da11a25f7c4ed08d9017602e805f013a1b5439c4be997d22fb63658ac697d72fa43638ac697d31dcc1d78ac78b7e2b1a5f3c1a9023d2f961d682ea97c71d242b44801841620043d58be191a61d5a5efc739176709ec397485b9176216a40bcbb3102d2f7612b806c97af0f3c3bd4bb38f4e2d864668756960f0ccc3af490186661d7217bc93116c20c145eb8bd905ee24044848309120924063a88939123a2ecc4808b07123215f42b889150ca62f344968bdb911a1b843d888e70f012f66182875e97af0c143b14bd58ae6192a5e9c76717a32cb446d4bcf8dc22cea5e6c651176d2d865b08930978f1bec5734b6196c224240118021120a0ab416c88170f4e1ff45e34bcb91d222325e4c3cf0ef92f1e011801f178d21de468887696c324745d98b6112012db6474887496c30ccc3af8763160e24642be891516da2d825e3c1f904152c1e3a388fb003a037458382eb04ae0bb25e2c297041d2ec6584888c96c319445d88b60978719345db4bb19762249241fc7cb115a20fa41bc8d9106d2f063038bbf88ee19125dec6110e9d2e3627c8b8c9777159c1774889857e0e5c17447cf91121e9603c87a50f9d2ee63a5867e976f2e844924bb5855a0b625d9c0f112392ec65c88ba0975f05041b74bad8d8201b2401c7af10052eae37a87788fff23443ff4ba9965a22325d3cb9b0ed52e9641087b10ff6082a5d1c6870ed12e86012802316452e7e2328636973b1b0439c4b838d8a2e0a5cdca9910312e663708b978bfe19125cac5ff0c912e4e2ff86e10c8d2e4644787fc971f19343ad4b8d89f61de25c5c83507252d86011801f16c12e26198875e966f2cdc3ab4b8791be205a5c2c5d116e32dc43bc488f91be223a5c1c6c700d92e063ab86e116612dfe58b877a96fb1b843bd4b7b96e21df25bcc6530eb52dde41088e910852dd63d488ce8fc3235c3f04b738ef62dc647387b116df232c3ab4b6d83f224125b5c7a9119e1d5a5b4c77d0a0e1dea3f1c8d90fc52d9e34d8b0096cb2cbc3be4b638dce1de25b0c20b12092d7e47387b111661c5a5aec70116b714b439a4b5991a622743234b5788ce01b25aac3770ed52d4e3d5880096a31d0440a88e911792d3e26585ac969b1b2c0364b4b919a2d2646f88dc968f1e9c46e876a968b2cb440a4b43955a20525a0c3e915552cfe4478647167b1e9c44c4b3b8f62239c3bd481f8f5e207a59cc3af00d92cde46688df102e0b62439c7ad10e521be46f886e966b17fc16c862316672b4440d4b318ef62cbe4658b2d91d2239a595c69b12492ca658488ca964f1c64592c8cf11a222da591c5ff0c4520b63d8882c96430abc58fc02300420b6258ec64f163711942554b198d6a1dca58bc8d111d92c56198875c90b31f2446488589627181c3a04add95ba205a588c3ad0ee52c3e23d86070dda1912405c7e7115a202a586c2af06fa0b52585c2ad061207e416c8649102a2c264748896960f1d1c3a2856905d6059c582c4ed00d92c0e2268622960317fc3104aff8ea21d7a57ec3a900d92bee29d874095f3098410c4af78c7618e427786c300d92bd631d863909de11a2574c51915d12bce116868495e31804344866c95df07241774aed8c021a443354aeb8c021a44552866b11b6228e47488a295d30a140454ae78ea21e2a572c4e5049e01b2571c209112e23a43fd4ae18e021e2a56fc88f15bb237c4664adb81ee03d45504ad985f6191c56bc827113b22ec44e4ad5839218f2569c61f15a31eac4494acf81e20bf2566c1f905f52b2e3d3881705ad2b260f3863c956b001c0eb8ab4958f16f40364ac5874e1aea561c67f0d0a096c272806c95830a040e347c78f8e1eee02c879b8f361eea55fc6db0c8d2af63ca80069577185c26686829573032455bc007156b01643ca88d70f712ace46b879495630bec557c8cb155b23a441046bb8d7a1aec0364aab857e0e5c1b44aa987b21dea553c69b154b0e1c3b44aa388fe131c2214aa183f607f454fc00700f21e6446c87c6953b1f1c03c4a9b8ece2a663d488e0952f1d043ab88bd11d2232a54ac439086e19f2549c0dd0ad12a4618b831313b52a3e186831313e52a360a1800900d9) (q (ReplayFast.packedGroup 6 0x7ec3058646907f1b8c3728079107e0f8a686c6eb0ef1342e11683669a130afc1b34d0788b218da682c47119f9340e0d0813f032134065228587138933fe1088af099fb147c2514c9d8d3633da44bcc9d112d33ee2a08a4699f314cc39b4cf78e2e33d63b48b49116933ce2318636975b0dbc1b3815915851b3e3618bac8d9b1b3403586ce90ab235c42a489b91a2226c32343f780d2019c36843f587ee02141fa4cf187c233be2ef877c993f327c5544ced8c962dfe5bf889a99d709fc1184add95ba0b52674c5cd0b9601b2673c5c70b9201b2672c06900d60eda594c75716521922671c2ed05d2058c0714ce1942a0ddc5144af595ea337e016863a99bb0c3c66dc2b519b30f1417d4cd7917e1d02612c60715b122f647488bd184933560fc8cbf0c89334e38183ef0f193346014802d0ad1333e326863e95f7102c3af4ad3889a2b4c57d4cc983aa332463e4ccd92ea022a665c75114b92cf623b8741167a19123e2c8d70f892b4e56988c299932ccc16a4cc7886e1342662c6451762187a661c2af05a933060fc83090c9632fe56b82fa997323843b64cb58ea21d6a657c2970e3521c64688870912323444484cad879e314a62cc67b0b59314e1568c0d060e304a61ec69b197a2e62613c6070dd631ca609c8e1104a0bf2415c84b10552e7e476877a962f02ec0a14ab38bfe1a6c60949b58db219fa4d8c8990d3632c24d4c2c90e9d26963a08779162e23024cecc8f16a9265615f8bbc932323bc38c88b9917622e202dc05b013a02642fd498d85861d3a49ec64f173d23ee1e4877a90eb11dc5cb48218d1231122aac015003215523e4c64f0e711ec639e82fa8f5b0bf456d82fa8f531f2403c47a78d161d9a32ac0170282224a0d8cc8f18190236060856880fb115c32a405d8e9a133455d83650b59016e2e887ad133a32bc4da805b136232b43a8807d132201744d6875b0ebe0c144108981160e26244c28387055a0a5c2d789a10ed6236c46e88e10f621e9c3d4887d117a211440c840308120b5416b8541127a23ec04685990b2e1d040ba843103620524051800715660662410c99d00b626c402e89ad195e26d43d685d1013a025c0788585132a19442d789a513421a6c2ff85410ece236c47087b10f5221d4448857b18b2187a03eccad00b626c43a88caf136a267403e83c307d2263415a88210f061dac4c483710662314a410c8db0f6220843af8305066a30f417e407d933a016c4d8809b01321094211830506620cd44c4898513020ab4078807d11b61ec44108c2680fb0dc4657876b1369016e4ce87ad00b626444d4807c98a7026c04c84269353026404b858713020374197812080fb262402d8991195a32bc4da807d119a1e9c46e8783131a0fa404d809918ae108a3c1c37d0ed501f6186875680f70c7c3ab405b80b623743d388cd00bf0c4c3ab405b995e26d402e89ad195a1eb403e807b00be016c5aa898d0ece30343b586870d361a2c4c48371134a26a415f8611196a1e0c33e84cf002e15340a2874f0f0e326a3c1c2bf0f061e243a78c53193532d62a585a10e9e1e0c33e4cb38f4e2374606405d8f5a26746568caf136a027404d8cbf1362017439a8cb916371a1c467405d936a1b6437d8cb31352017465c88cb119a1ec43d3889711ba19143b384771969017604e809b012e01742c18b1a997f26d43a88cbf0db21bec65989a9130a07e43ad864d0c8e269465dc8970d2232ea65fc9b5013a026c39b87350c9a194c34389a5130a26540fc85ff08ee192465ec89719771ec446d876699731d5c18b8984996f03c46134cb58d22265432789a499671bec30389a899631e9c46e8766995f170c3d64ab395661fa2656c7ad00fa01ec2d785f099571d5c34d88ce9953323c3b54b1b96362652653cc670c9532962ff8c2c99472c2446d4ca18ed60754472881f05a9327e38a88e791ce327647488b299370afc1b44c9981ba048264bcbd10ed532563b38c9397a21de2648c8cf0ead323e5b588e0991b1b6c303864495e718645794c8b855a0b52644c1230b31321e343877298ff030463f4c8587861b643c64c8381ae0bba640c33901ba0cf263fc4450ad131f60ea8b0097972f2c4104c7b8cf20dba63cc89b0f5223b43bc4c778e1e19f242cc47d10b201e263ac0c705b131ce0fc864698e30ab4637c1f90e82191c59ecb3d117d31b61e78bc918d70bec634c8ed104b23444124c6791da3196468889a98c7075416a8b331605316e3a088bd0f62205444682d90abe188a62ac373069d314661282fb117e237c41149998f6222f43a047ad933226746288999012e1eb404c8c55023e26042c0899c98af0dc43b54c558f5a26744cc809d0132025c03e894100b623fc62a858113020464072801718b612142548c5698b726644ce809d012e01f44a0805f11fe318c236857d18b62652631c65118ad31860ea8b2298ab0ccc62a4c5f83f2317614b820c98b3111423884a28f5b26644ce8c511332174462c899d18aa26240748999133a14e404e8099012e01ec4a0805f11fe03fc1568017016204841828985184e20a43d6887b0af615f423889950952194423684a298b3026404b807b1282316462e89b101fa0ccc0904c5d8afe267262dc4850945316603d8941016203fa62bc57d132931562c0898098a701ec02d80bd028931462bf89b0989f) (ReplayFast.packedGroup 6 0xf6417e49a58c0e1bac4d24dbb91d61de26dcc60714dd36de3758a6e9b6b0f741ed87c69b670c8c3ab4db1825a2ada6d7c7d90f7936b61e28a308b9717342e58bf98d762fe24d0c9a10026003c00888829b570a5c47c4da9855e21ea6d3c3350ebd36963a8878e8a03140454e47df8fbe1ea26d1cd651b4321ec4754d9f8bfe31ba6cec79d10c1366e4668d998bfe21ea6cbc8ed16ea36563ab8d93862e0c344eb494986e625226c8c2b505f5363e10f86809b1b143428b84a89b170f141bb84029b1308b45d64d87942a28a41e2834e9b0b037c1d582ea9b070c6418b89ba9b0306240a24d7f865a010c1074d7d8d9e01b4233863c9af708b4699867e9af334cc33e4d778112144c3428937045d35d60c680fc9ae7145c2404c358c0e30d26b4cd651ad135b66b68d7194fe1a4453b4d6f8db619aa6b6ca7f1ace29da6b5c5ff0d22187a6b4cbc91411359e300861e9a7334e453c869114e1337e0158cde9acb0f643be4ca594ee32944f74d63810a1c3a6b0c02b00520bb26afc61905821d3a6aec54d0c2e1d3a6adc457094535660c680fe9aaf0b043a781bf05d1025e17582f1058207a2024c097009135561878311137534e6345869b14dd335e004800b0591331607889c897eb05942b44bf18586153c3a74b77813609544bec2490cfd25e621b845b12c1254600a82c312a125d61be869b12aa25c65cd876892db00ac01482f092d317fc0fc896590f619242bb82fe92c319f449b86d692bb19fc4acc63d124706ec491495583aa2c324a8c0d7129b0bb4175825703d12526157831b03aa0b524a2c3c5061e100a4a0c4cd088524fe3288760926f19f412786849247092c0f348f9856a0f1418781f905f623d65bb840291d3074c580401b925e006a46fc91f11bd236648d88d891af244c46b48d1926e2342464c9331191231e49d88c6918b24ac46248c3922e230a460c90b118122ee48188ba915b249c456488b920e222a443c90f110d220e4918882811723fc045487f91fe21fa43ec8fd10f900e60138038805f23dc0174841803a21020e1c02b038501260138048808f009c023401f811e00c400f408b91f2022a009c01301150046008808a801f003c045401b92e2006a46fc961003523664ae801a91af255400d48d192f2006a464c9750035231e4be801a918b25b400d48c392b2006a460c94d003522ee4a2801a915b25a400d488b9292006a443c9510035220e4b2801a90ff250400d487d927e006a040c081003501fe03f801a807f00fc00d40398072006a017c02f0035210647a801a8107020c00d403b8076006a02cc84100b1001e420800680f3221c03c47a1910e1e82431c88710c51efe45687be8f4722b43d1479f915a1e7a3cec8c90f391fde46487f68fbf23243ef47d991921f623dbc8c90f6d217e46c885e900f236440347f591b21fd23ebc8d90fad201646b88048fab23443ea47d191a21f4243dc8df19ad02be46f80ae909f237c43f482f91be20ba3e6c8e90f99212e474887c8373212c0dc47cb90961f2a419c84b10651f0e44587c2909b222c44147f1911621ea219c8bb08651d0646387408fdf23143a047d591821d023e9c8c30e8110ce42784328fa3213421941b98fe206e23e6c7ef037102be3e880ae8f971f5405747c38fa602ba03cc7cd00f11efe3e5807880b31f0c02c47bd8f7a01623d1c7bf00b1001e3d180068f431e84003479f8f3e001a3cec79d000d20fe370883e97df17fc6624adb80662b6a550c035154119562a98654965300fc5fa479580461e5257cc5ff16512ba63088d388a4f1b6c5e040f9806603e214dc093053506660488198819b0084066429981260a620eec02303b9076601181d883b7008c0ed447d806e11f2229c02508a511460128450808b0254293401f803e0112065c0210195070e12581c28a6b0cc44444485805a2fc2241c02d17dd120601f8484855300fc24042a7807e120a024c0390091027604e853481c300a407040e38052038a072c02901c9026e04d82a6854b026c15241ab81360aa204cc0990355011e01c8046847308e457c4201807e2ba207ec03b01f903ee01d80fa807b00f410040ff807603fa234c02d08d1039e01480e683ff00f40ff446d805a11b2235c02d08d511be016846e83d300ac0f441eb805607aa0f3c02b03cd07b601481ec998f138466343bb805a0eea3cac5ff0c12182c00381db0f2a235c3f94d538c221adc31c4d5180d60f026a7c4cb0d052c4e473877a917f237c45f8b129a9b132c33e4d4b8a36143439b4d498e62143c39c4d47899614726a2c30b159d22a645d88a89a870b5440cc8d1103135062ea8a46914b237c4524d3f82aa108269ec7510f1934ee10e82869a731adc33e84e10c6d34de0c483689a6b15045224d338d621acc0364d318d761dca697c22506cd1f163e280789a5b093c1184d2b871e1daa694c27304e20bea693cd2714651f0602c88870f81349e2c18a449a4b1a2c3b444eb8e6213ac39b4cf599ea1c52691cbd10f4d34860d384229a3f17fc52447998f32001a3cdc29900b21e6c4084bb997720d9a429c8c910a53476132826305f5214646c88509a370e743b94d198d12292a0f6c0b302ae03920e1c1bb03d907060e181c106cd345e3a586110c2a08c41b34d1581e22712689cbd10ed1237646f88dd0ed1344612583669a1f))) (q (ReplayFast.packedGroup 6 0x2a7276ec2fd04de0bfa6c2c0c305660b5a5abc56902ce2d5a57ecd8515f93b6e53f8abf8c0e2afa76cc011002600ea76bc1a902413b562ec8baa9c070c8c7014ed38b1e161452e4ed18b0e28d2767c5ff124d3b362ec87789d97175452b4ec98a761662763ca6b0baa297a75bc6d916e138761518734963b14cc58e45cb8b9609b44f483d91c3938ce1a6823b835e08ec10d4e119d6e238a6e6c57f13c109b62e58dcd04da0f647084b3b9676236a708c3091c2138767188b7d91d62df2708ce110dc22c4c7344e1186fa0abc719878311c2236c40c8825105a2cb45868379069a0d3c757877b039605dc36e821b101a01e401982fc84db37341ec89ab125a25bc708830906fa0abc3c188e111b620644168b2d161a0b5c1bc834d069e1dec5b481cb018a05dc13687a900f21e744068e1c9d3b09b454e4e11861229344d5892d12de0df4157878311c2236c40c882d165a2c3416b8379069a0d3c3bd8b690396028c0bb826d0f5201e43ce85af101a299c10d85951c213a1e5268e4d8afe296a703c8db1096165a4d2c57f12b520ce41988e490870c8c72145cb908627b44d285ca981717544f049a5934a27825e7c6010fa926962ea85b313c5261618e8c0a8b97172c4ed830713c2172c4ed837307920abc3be88eb105e0d3c1a688ed1032251c16b8cc3014608ec2e189df0a721e543ea45cb855e278448389851d4e279c2e589a5135b14e44ef4843855e37344d6884312ee26cc5418a2f07920dcc18d8e4c90873a742d983091c0e288c1e48e87179e210a703c2af0bbe17742ea8a2512c6267c1e4837306363a1c4238845108620644178b2d19860b5c1bc834f1d5e1dec0e5814b153a1b747034e9d8b66299c2ea8a5a935b26b474e8a8288d7125c21a846a935b3a744d647cf8f9e1782762c37119853a761848df511da2094747c3d91cf526b649789ad1d4e29e415783d91d3a29c43008a5b0dd63a3c6d0877a9d87162c5104ec18b8211aa410c1d510413a5e02d8e9699bf016c328875b0e86337c2e48bfa9d7f219c0224ea78b923a9a75ecc231752312a74ac57f13bd172e48389850b72172c4f18e9513cd39367268e869d770d043bd4eb995a21f4a75bc8b90e293ad651c858914913ace0ea820a9cd302547344eb1947616245254eaf87b62d36374877a8d931b245a64e219c4207544d14ead8afe28ca755c5571d52172a74bce970c221ad4015802d0c793aa62e1891a9d4f34c41d78ce69d4b1b743bd4ea38f8a3a863d9801e9d3f083c105826305353a762e4892f135a2fea74dc57f14993a66022805910d938be157837b1c5d3806227869d1c013a361918e8c9d2f2c641d88bfa9d2b15044d24e938b0e296a748c1a108453a3e29c8541149a16e45334e8d8eae393e72788ca9d172a1c52f858314813a26191831b145939364238845108620644178b2d06f2330c1a78e4d06993a1e1b98dda9d0b25245314e8387021daa740c37f1cff1a8c3b4499193221dea73ec2bd069d39ee0fc8d909cf3182c0f986469cb7396c33f4be38ca211945f1863a81f3028407c4e559caa066273bc81905ad39365b4877b039605dc1368a9d0dba393273acb491045393e5968e4e9ce718e431e865108d12e6e5cd87829ce30c846054e6f97360b5a736c4650ad139ae14986a30e2d39a604987189ccf215c23e4e658792370e1b98dc29cc70f243be4e618d5a18da72fc63d1cbb248c3414e5b924618e2346ca7b0c0229ca292c5250d1a1c5272cc6190e9d395e25c859c9cab1efc3f64e5382ae02cc0704e5183f21d5c5578d909c9f1b843bc4e4d900e086a725c2110cfd39261ee83db1539391e35388e89b7b0ad46de4ab183f22ac43ab49899312003c0098011118139165e8877c9c87323c3c14e4182e602a40984e3f84ca083271ec7e30261205e40b82d69c7700444454e39802223226d7cdaf019938de308863c9c6b1bac53d4e3396d223ac718cb490f0519a6334821a9c5f032416d4e2d818a04c2715c89d0fa538a62ff8c629c4f1b845004bed97da1dca712c6050c061e6229ec53d0a7e1e626e4c1f91b921dea711c53914c1310e4cc8c429c43023c049820e9c3f099c13882088fbf0bf469487df01f13876709821a9c371b84515480b8262202c10d4e19924e1ad435f892b0dba24ba70bc60114b13856328875a9c2714f4708c60d0fa9383e07889ba9c1b0abc1bd8e0b81920b5a704c66d09b219c2703c7e3100e086c1a880a30261381630886b90c7937ae0ea85ff18fa1bdc6f54e0383aa205c6614e0183aa18925fcc5bd0b7e2fe26ffc1f918d937f63048dfb8c162a7a6fcc6dd155137de1918379855e0de22aec2d90e7615743114df58dc22aa25a1cb43129137ce29e853f0f2d37c66f1887b1bdf15243ce4ded86522dea6f5c623153a137c3dd4de98d5601644554de7951e1d5a6f2c1d518ff223c5c3862318fe0b626f1c60d1bc3151c43d4ddf83ee07cc54f4ddd8c7618dc12c81e69bb70a5c201437986f237660e882d49bab37546744dd78a92151c0958a9e9bab1b2c308877304ae093431e867f0d06117c28a8bf69ba712e442e87b89ba320c44408c050699373e3d788f29b9b35941ec830903f237226e5c6110d6a18e43b9825719d137266348d909b8f193431c4dc587b22b326e1c2970636100a6e0c3350ec536fe3ec87e49b7b) (q (ReplayFast.packedGroup 6 0x3cb400d8f35032604646ac80ff0bf6021c0c5809d0f1e3854571893a9e5b193479689269e6b3c6c0058009001a25b446082df11a20cd4489838711163c7c79982ab0e96019401582970812211c422881916920b540ea8f3492db0b7c01480271e6e240c4b683331dad3cde78f8f371235251614b89449e6f160448f4f35924e2e8c7394f33860a3c6a571c48d124d174e2c088ba85bf247c3a3800d001600242e185b31236220c78d83051e66249c79a88c30eb6194c00d888b0bfe3cdc16f84790b02240c19a8333122623040fc829703aa2b8c32442df8bfe0c1429c82ab001600242e9858112060cd41998913059207e416f8c6d12753cde0168027001a17cc6b984a28ba70c143a382ab11fa23dc00e85d30baa24ec3c783c31e121eb279ac91f0b8615f448d4f3392361d2c016802b0c7619442be89169e4b1ad47394cd783f2222a16fc7470f1e0b7c4898ae7050a0f0c36c82ab0e96018c016800d00160194004802b057e0fc41aa88c101161dcc18387010e0a24ac36886070c76194448b888b08ee335216fc3e919ae0b7c7924f3187d21e3a797c69b00353cb6006800b0012194c4458e29122d25b60318061057e0ccc1de896c9e57113c794c449156d3c9e4cc88da9e4b0cc44b642df99ae0b7c78d4f1f8e9a334278dc7470ebd3c4e35383890edd31160eb8c449e0b1ae435b806c9db707e430482ff01ea1e7272dc0dd05d5372e03480670da92cfe32984aa960b11e423d8a9e93730ecc1da806c87631dcc1d983b51609010653087590e860c144dc893b055a0ec4222804113de07e459f8a530a723c1453b8f291486118c6e58a7f0c0e2f7435f8a851c563b6a5eec7730c72059c5ee4dcb8d6a2c6431c825719cd2cfe4f781f9088a0ab44dc893b0b7229b42a08f0514ee372c2328a7f1486181c23b887b11f3226432440cf878a3c2417e40418762298478d8a771e261d0c78d8a770eb20104343863903922a2c15682cb0e8e0c1419a89ef124628c40fc838705aa205455682fb07860f1450e836f06ce095c59f40419e3629dc54582ad14c21d643a38743060a26e44db897b127624e472d8a851e3e1ff44118845113222d4792833513de28c40fc8387052e0bfc17d8edb11f2082438b820d081203a407a80f707860f2c50e81c903961b64371804103262eb431c8d531b122a7408c824f0f3201b421480cf118d3c9678d8a7707622984789c9d51e463c4a78fcf1b14ee2a2c1d88a611e3e27547938a311e4a3c4e52184651e253c7e5a48a8b066a2a945184e5b9e3629dc54582cb14c21d643a18f1f148611dc7928a3113de07e472d8f2711313ca62be8a529cb7192c32486d90c0e29fc3568e5a9e4f0e1c46e4f2594c20cd4791c58513a93c7e78d8a77076229842328a531e3e28c419a8f218b02275278fca6107623c6c53b846514a614e454582ad0eb21d0c18283871e3e07244b882d49e3f18e43568a7f0c0e3c763ea8cb89e370ec42228a61060a3c1278cc53309513c5e21a84809e1715043ea4f0990f6208a782c5ff0c3a0ab44db897b13de07e40ea8b23111a22545848aad1006329432382ff041611dc23d8d2901ee03c475143b1855a0b2c3ac87470e860c141d88a8b1e0a0cd44f78a3103f23c2c1c382d5103620545a9889d155a0bec1e183c5143a3c2453b85ff19921a1c34d82090c8e2a141448f158db21cc2784c63b1bba0784491836706de2cfe0ac83c087630ab453087590e860c144f781f91e162cfc50e8f090d0e0ec478a8a77199231f41b9888d14622ab419a82ff01e2275278ac9b912761b2c58c8bed0d7e33a453f8a6d150a294c303853b10f61b6c788c8990c8d0ec634381f9055a26e449d837105aa332440a8a77155a1b2417d83b11b593c264f78f0b03f20ab43b9863706e20b5440d8b53113a082c7848ca4967f26e449d8b3f0ee60e946734b3f93de0ab418289b912761a1c59f8371074e33243648a76967f1d0c3a28759059629843a389b912763c5c78a8a5314ee2fd46008f111a622a1459f8a7e9e2f1a1c29c82ad059626e449d89ef1e2a29dc2ff8eb99d7231f278ac63b0d92248c0ad836c9e1707240ea8f0a9e2716045294f118ad233a4729824f06d93c3e17e8acb9596208a785c63b14ed3c163a289d51e0a298407882ad060a3c2c40a8aad05fe07e44f74f0d8e8e0da41b7824d07813c2e15687590e860c1416c81c90c7629dc0ea89ee9e1311c423b8041094e290a783c369049a0dba782c0c1018e15a45294f03855a17fc63e8cc903f222341c38b09155a191c17f82fb02f220fa780c3771b553bfe38a8b250ead2cfe36d86010666281c4f7882103f22cfa134c2690366086277ecc9b06da09f46964c13879e0ab46098aa49df7180436e861f1df3313c77bc88f11693bd63008eb910413bce1c5819708113bc644888190c423bbe39e82d49ddb135c2284dd39d72187a332c84f10f616642cd84310cca176426c8dd29dd7181415887d4956b073c55a4ee9871a3b9e3538768987b1814158887a891b30f434d8ee909193b8601b8ee0891b1b8477587790a06123401b877b1dce05f42ff869b1cd21c543e288671812140c26d80449dd71a6c5e9448d8dc21a6c775848d0e293bae34d8ee9996222d2770c7bb1dc13b9e370869b04de09945c98ee5912e1c5a771c32f11113b862818edf82fa) (ReplayFast.packedGroup 6 0x39ca767c38708053aa6084891b001a002c004857f1191382e1568307079a03dc17e4d7f870a382a60ac307078a3052084c00d001600242ab8ea911a216bc441854102123342643c11d02422f8e0c080fe8213041c4898307055a06c44998749070e303447088e5104a1f543d78ecf055a041c4898307005a00340058009005618ec326801b11160a5c0fc840902120bfa546c77d16d21f3a045cd81011609fc1b7492b923e24ac2c08ea89257041c489800900160034468806300c20b2c1e0891f01e20b7c01680290b0223642b485af0e8a314c1e183c5079e221c49d83691b021e3a48bc3370ebd221634d876e820f00340058009020e24cc44288d11d522a3445d858111bd22160058009001a041c4998885127624ac46c802d005200340058009151a15a445d87450eb6247c5f18585122d2f8e014802b17c6321c493492b820e24cc48f85811255321e006800b0012194c2e9492b951a240a41ac1f91e211f2e31d84518e861d6a1c9c6530ec5041e08382df005200ac1c9890b072e0bba1c9c8851276041c006800b0012222c1c9892708a21f2c46846f18de21f123e5c30d0eae234c44e88cd169200b4006800b001200ac0fc8c35118a184431e86658d0e1d9a228c2ad061a0034005800911160e4c228839d0eae23344658b2d190e22941ce892705be2c643b9892b1c3219b43bd821115791146493802d001a002c004802b0bfa1cec31e86bf0d6a006c7a8892a87270cfc006800b00121144468839d0cca20d40ea830d055a0ff43ab88cd111e2e1c16c82d502a60e4c1238c7c8ccb0024005800d11a2075418682ad11ee00743ab88cd170e0b643328f390c0a180c3cb80c51d511996004800b001a321c468445183aa0c34156833f07fa23f400e8757119a234c46588d5111e2d245c38b53165a2ab477482d905aa0e3c73f87bb0f721ef440887e110a63a5c33280c7018604bc3e5873b1e72188c34d842d08a235fc68e829a9d2f0f8417e817b0ef939fe35287668ccb0c340ea82ad0eae23345c382d5071e0b6419f87e10cca1f66051812e8ccb0c343ab88cd16923ba400e82ad170e0b541c788fd0ece1a943de87d905b23cd447e800d0016007400488d9019a029c33285af11051f2e15688f7003a21ec61e86030f2e03ac06187ca96df0e3473f4b5987c2243e07782fc90730e4c3efc7a31071041e08387df001a002c00488c911a23cdc75447df8012002c006810711a2221449d890f07b20ad43ef800b001200347af88c11e8a2a3445d8b5910f6208c79e82fc96b3002c004800d0c0e231474b8ece951b0cd47a547df96b23aa2083c90f110a041c48587df151a24ca3efc88512763d5c5b783d9056a00340058009155a335c17d410792760ad41be8f45020e2e6c16b410786fa0f6415a88fd11ee1e0c5ff88e111b62094596882d05fa35945b4834f0142041c0b985710fbd3d2e01480271dad3d160148027060a0c2c7a248859eca3d2c442440b85da102c1774f69885612da442c009001600344428d3d11921e347a0c7451e813d9e41582fe9e970fac1f68f4a9ecb22140058009001a3d743c5875111923d067a0891e9ec70cd457f4f5d8e8a1e2a7adc7a310720e42442c00d0016002446f8885001a002c0048f5b11920fb42f5878f0e8a3d060168029001a002c004857f1e813d6e1f687511eab17ac3c74a8d85be00a40158f5491ff315c177488591fe1c0c13f8707110a2a325f0c89d17c1221629b800d001600245ac88849ea726644654a8d801a0024005892b151a3d4c00d4b59801a002c004853911bd241e0fc831716b21d5a47fc0630016022c380851b0a32143c382823111fe24ac54686070db200b401589070f1e1d0c7ae863a920f1b641e1890715b307e47ad8ad89ec30e741b34f5f85be00a401583ad05dd3d5e16f8305061a3d5a7aec00d0012002c0168027111607e432388a110563d6c17d83c30f1e1d44251865c9eb70b7c18283091eaf35844854f5586620bb2546c00d0016002415a8f5b07d2221a47fc08b0e0a24ac005800d00121c0400d85150a36018447f89330ea22a343c78f5707d2050a546c7510f1e0fa448782b51ea923fe04587051256003400580090e02006c49380630462145428d88ff151a3d547adc2df001a002c00482b5055a221c4858f59872e0d9a546c53705be0184006800b0012247c29c854111b2220c2dc85ad11a2050c6558367061a0e5c48548ff81161c14380806500c60034005892b0012006c28a851b11fe01841f4890f151a0ad47aa8f578a6e003400580090b5a220c2a088de9eab3d444834f5391163d4636d860718dd3d3e084840482a3101c0a884029e9b232c5968bc89e9717a40454f498e8e0fa47a3c5e50f1d3d1676b89029e870f7c694877a9e8315a446c4f3f845619fa79ec0f111bd04260c980e90052009c084811912053cee1e782fa85bf003400580090e9a0b7c4424f3983aa311e623875685bf0034005800905be232479bc57f11bd221666888d88bc31efc442857f0bc13cd62bf891e9e67180c3028796966b075459a4f2d852e07e477286469e3f0a5c1044ae383f208224b8c6e119ed174e246801a85bf00340058009123e3c7c48d82df0ba525b64b882d685bf002c004800d12da230478f891b1e660b7c4688747055600a401380651e360cd448983870eb6)))) (q (q (ReplayFast.packedGroup 6 0x188c39e82d89ee312a478b84aa9edf120421e843b0cf93db635b845d0cfa14642214f6b874634227b2c6890cd53d7e50e8c2714293d5e00b80e29e9f08b43414ac185da0ba40b18ac09e970afc1748f45873e0e840364f418582185417682e90c7218ec0b184ef1583096c03646738c3219cc12c8ac117593cf61f7822b0e0e1e4c3a1867e969b08ac1b382850cfd09961328b4c9e4b1d9c3b586a107021ee2788c74706d20dbc0b3824d00d93c16199804691e321344784b25852e1d5c59287169e07185431e4eef89e2059c0364def8a8e37ba76fc2bf1cb53b662e48ce717063aa61d287729d4f224440c8eef0c45112e352844a9c3f0fb43c74df18ef62da40168267153937665178cd91435189601280230c491aa602c88ab0d51308e3ab8adf1845260606b80df028922ee4c080110026003c45d4dd5855a0c1c17d4d898db627fa1d8ce7b141d002600483b095fb002457e49b9801226e26c0c0091db11b2600486c89afb00247824d31801234c25eec00917b92d5e0048b5697db00245f64bf980122fe26bdc0091af935e60048dd49ac300246bd4d5980123622040c009010134ce0048d7880ff002403f403b801200ea041c009010500fe004803e99d3002467446cf80121b3a673c00919cd2eb60048bac99fb00246994ce38012338a600c00918012fce0048bf2970700245c14c038012300a5f4c00917d12fee0048bfa9673002459c4beb80122faa563c009158d2b960048ae495ef002457b4ac980122b22036c00900d92b0e0048ac28d77002435d4ac580122b12668c5ff1331314e0b3815b06d52ad61848f029277160c461487f8baa1de2420c4e1099d10b630387d4820f092c11740ab801202ac49d83ad01021dcc12a809a815700241d680ab084e21fc6298d3112761dcc36484f10da2096417881a90b86038a055c009075a21fc6298d31118a041c1e1893b003600bc43e8841060a0cc419788c9111622ec3b986870d922ad445688c707d2221c15a86010eae233446988cb111e21ec45c8aad0c42187c2168d9105fa080c0e681f501de02ac38b879d0dbe1ea2629c00910fe019c6734107875a107c21183311192069c004893b075a0204041887f1a621dcc36488ad020e231c2fa8c118e1a1e4249dc3ad12762e7e36387729277002449d4b8d82b6051256ec30d055a24be56e8756892313e476f41078036231436e8687005e21f4420861d0c021b340838c4b0ef605f424887571dfe23344698b8d111e229445c86210c3e19ac5788717035e136c215826b0f4a01e454e87a910ca20343cc84b704720af46f84491918a1b743bd83d9079e0c3444388d711820afc1ce892e820f002401f803911da23bc44888b90c3e1c542228491020d2ad655a85c90012231443f86c9170622b400d86010dba2e6e483888a96e70f3c5b94ab783d20bba55ac0090d7a24ee43f8ce692670024753492f801202046968c109257113c2248ab492272c044748912924f07dc70f8646923f074c489c1cd156d242e0e782b105b123fe5cd8b0c91fb175462548f78706075c16e47cb86e60abc664460387161daa29fc5db0ef914f62ee8baa85bf1bac3bd4195888e180c311417187a61f1a086c5d50ef9041e67e88c280c3146c33e402d82de05c43be402b852e0e1c67b402988061da4013cb49108900760da81ad05a9003615c853f10f5002e2f4878a80130024005800d004e242c00e82b5110e00a401688d080530b7c014802b07460bba016c02712160b7c014802b11fe00b4013890b020e244c16f802900562384472882516ea1ebc3ab8933021a0bbc78883711e9e0c0200ec00d0016002400e810d1192041c48983cf12763d04030410d820e244c1e7893b0ea2018200ec01d005b009c48582df060a358200ec0271216041c48982df00520034005800900563cf44118827104a20ac447886f113a211c46a875712660bb4177833306e2222c45d840508060a2c14b8291032a065c4978f11005a249c2ff8649003a247c46c401d91fa23dc00e86490c8e141454e87bb089e2c8c0e6853d021a1582016c02d005619343e5491f801a00240058cd1123e1d1423b875b0ca6230a48dc3831bb1240e1c182d5110708fc20141098a061912045ccb3108901964128b9e80c70a141fc40278012003400588df055a00340058065001200ac0848ea91116220c49d875100c60184013891b0bfa17fc30389271e4a2312013c92b1206002401480271ab217d408c4061820e244c16f8061001a002c00483c3078a1e3c3c688870bd217ac2f2808a95b308ac1f7836e92371d443c586d915b1018e754888312761d44165810700c60184006800b001223441e0891b020e244c16f8061001a002c00483c3078a221c3c783690bca360248dc10712260e1c754800d0016002449589031116042448d8539055a0c1c01480271e8a10140c9811901d2314a7a2c387001a01940158847108a20643ea8b4905aa17f455281d50d0e39cc4934883801a002c00482ad020e244c18383cf1106234479a8f3d9e220bea79ac387168f2d1c4114f11801a002c0048cd69d9f0e1c1e782ad060e23b44798e19903220943d782d505f6080c7674883820e244c1e7800d00160024754888b0212246c29c82ad060e019401585b3110617540fc82fb1046209443d88ed0bfa17fc3c089271c32) (q (ReplayFast.packedGroup 6 0x41b451150ab84520042854c7451eba1e340c785e907d60042853ceab14b142962e589f8a1471b8447d50a1876633a26cdcd9b0ead427e52c909d8c0e2a5a84dc36d030e051284cc2df14b1425e4fc82ad0c0e266284ac39b073201b21d3c3a7074a01b2849c4af0f8d358e1e78a22958b021c6b144e58e922bcc33f8ac504b6139436b50919802423e1d28ce899030ba464082eea11b1b6c52d508b86522782844c3291445421e23b85d5146d220e1228882a10b0c3c15b81f11e753bbe18282ed1b25016e02d8eee9e0b016c7824f1180b63c42560c05b15813d2e02d8f4a9db3016c76c4f4180b63d02499c05b1265002602d80089373016c4dc46c980b61b226bec05b1af934c602d8d309d57016c7554bdd80b62f725abc05b16ad2fb602d8bec9af7016c6bd4d7980b635e26b0c05b1ac1356602d8d589a67016c699401180b60042007c05b001d004e02d801299d3016c67446cf80b61b3a673c05b19cd2eb602d8bac99fb016c67e4c0180b630025f9c05b17e52e0e02d8b829807016c6014be980b62fa25fdc05b17f52ca602d8b289673016c59c4beb80b62faa563c05b158d2b9602d8ae495ef016c57b420180b60802036c05b00d92b0e02d8ac28d77016c35d4ac580b62b12841c2471eb52e361b68367030e2e32840c24705a941fe02d85bb0b6e01b283ec2af063e2a5a1dec0dd07793e163008f84a0f7184c30a88c8a0f3016c4dc877320ef09641774e3980b6004c71c4ccd80b617b42f78ccca0eb1e643dd82b1123541ce2bf8a60a0e32a141e78a2aa0df1d0c3a2905aa0db0c4c4ce409d8bf613a404e4f45991a2b5c17e4afd80b63d121dec05b1cb60bb457e825702ce0ef2835c25b04b20bc271dc0271f2534de06c832f012d1f5e3eb87ea9717016c35d867e924f016c0098e3a87ff063c69b4241861207e42ff81d50c46223444a8b09155a200c40f8fb50c920bec17f892704120b5416c850502f209041ff81530f8a2e2a834c05b0b82171403650678efe319c7da5065879e1dfa831c6830cfa09fc117506180b600440078013110d417633e905d0d01417e3a187850cf9417630c827d045d2fe602d8bf8a0b7016c23286370c762fd4278825900d9416600c84c90461415e02d84c50b6a01b282ac2c7058a2302829c68b13fd414609c836ca09f089433f5023831e408a7a9c7570c023d4a826c389052a100a825c1a90bf54126466904796922d523ecc59b0b2e05dc3ec504587da0fac4c450438546109a820c05b0e620a8c673503f831602fa7decfbd008f016c023503d87b20ad4181503b8ece2f445e45039891a280281bc731206b0924152503380b617dc0d38cfd0e6940c6056812ea05f23ec5e88f9297df11345f7502d87b240ae43d88eb0f01324e6498c0ea053409450350278bbe1df40bc857a8ce7016c26684c50272050403686730101409637589fea047178c4c450219f26407e5e88e62a03b1bac7d6501b80b6194c2998393066a011c59f84a9086a120a80cc44d08ee2fba80bc6530941405615a89f0a0270c1c61750119e4e1d9a807ca17142627644c5894f1569403650981d513b1402e2d6815b0285402650b869b1425401e34d900593fa30345135003940227dc55989f49b03016c0078d80a00317fc30f4d899b1228027ffc5ff089a30227fece2b19193fee0b183c09ff31c143c54ff78e0e1e327fac2850e192b2e5658ace9f17016c0088013001e23427b6c4a70952139c2364efb8d123bea25ec617097931161888f8a8d2b1a54622470b80b6055c03647098e120224385491f8046247a495c02312552c1601b8b049bbf00d46ef44bd897a3db2609c30718253ce61918f3892f310e44bc4f658c023d923e5c31b0f95246e18d891a9aef146c6bb4c418c0e3102248c09509213d3e30c8f4e9ddb10ac77640418ea20102083c1bb020d142e253850b09553fce02d8011001e004c46b4ff18032079a7f7c1c9088a18fa7f6c2b505fd3fae1ec8d9099c700540f18ce29fd30e1c645c30719153f9e162874e9fcb030c16c4fe392460d9a21fc43f099d3f863268b149fbf193465a4fdd86fa25b27edc0c706160b5a7ecc37712893f5e1be87689fab0f3c6ea4fd3848a09041044f679ece22823efc1bb03d10e563ef83949fa308b433f4fcf802a039261cc3c518712ad634d8ab49f9b0fa43c64fcb8ea22e227e4c2ad05fd3f1e30281ad0c413f1637b877b04de3ed2773c37f1dcd2e965d282fe9a8b0ab46a240e1802e03827e1cc670efd3f0629c89989f7f325c3bd4fbd967e3c5c25442438486091c2044fbb87a61df27dcc7b5003d3ede0f482e89f6b17fc3234fb383920ba27d8c3290ead3ebe34f87b89f5b0f3c2ff81f916fe191a589c6dd1626313a7d5c1f911352b563438ad49f530e1c15682d692f3117c4bc4fa78242047c05880e49f4b0c4c1804fa38d460a5438b4fa18622031c1c382ad15963e2a7cfc6e907be1dea7cec0c705b93e6e0f182ee9f330f447cbc6f70ef52f16021832717893e5634d87669f270ddc3b44f9181c60bba7c7c4f90a0e1c527c6c6dd11f53e2e1e78ace9f131c3c33f4b7386262dca21ec43d09013e1e0a0836c9f0b1a443104c098d3630227c1c02708093e0621c846c9eff0c246644f7d856a38aa7bdc87b1ef3208c5674f778a8236840864f758242047c05880fe9ee7) (ReplayFast.packedGroup 6 0x29f45458a870c0227b485e912f040a454a722c279050a17441e1873522d6445c3b38e45232d48661dd8483002e482c2a885aca42f292c2bf8a58a42b45ac1e19128a42717ec209875ea25336e4894521194a2297c2bf8a86a2531d9c47088db11222cb48c3861f2251483e00b920b0aa217942d6520d911e2d243b38c20a417056c0c38142a4132bf4177520793d228ac7678a00a40b449c54252038f0a1d3a900c6530e1d47a600791e91c7146365398a89231a2a1a82ec2851b1e41728ffc8c7118a006c44591fda33e47ee63382dea3f3467c772c2970db61a2c772493b9276237a8fbc8c91e6f3cdc46c4c83a1960b0c64146638cc60d328f9d1ef23e547368a38539239947d653e8c2713d933561848cd4a3e7287453f8a53150a27bc5038a61055e464a8f7d1ef23e347b44fc51ef855a172c50a913913b23d4450b51ed940227c44ff89f7232a275a8f5ca1d056a45628f4c5e30026003c8f3d0db23cb15fc46c515b94322a248ad89ea9a4f454469351e3a39e294a8f0c4e1086e11a28efd0cb05dd47768a88a20a3b7286c54585cb140942968528a0ea3b329448ebca5f23ab15f452051d3947647462be8a58a39f290c2be8a60a39b1a2c52c51cb951229ec51f8a5d23930b7c23b8c671881471e50a868b142d471653f868b1509470e5228a33238316144e251bf8b0e26fa8deca23143e149c5154c55855e31528ddca4f143229ec52e8a03055e14e46d0c6071b420b7a590cb21121946e616f8a28a36f02241f951b5998e10dc04151b394c2290c2c18a88a01b40344f851b19122319430f9132a35f1bac53e51ad9472295c2c289caa35707ac12e51a98bc6004a8d3c00f0035469646885d3118d468e1948926a34315fc86d519f83f22afa8ceca8f060e28b28cdca7f150a461c5308a43111a2c2429351518afe162451a512fa2a2461c3be88ed16ea1d5c89751998aa2154c041519794c215fc544514f8166453a8cac2b5232714e47a851918c3e374c568913911c63e4a8c7c5510aa60202610ca7514fa3084541518d891a2a028c5ca51231315fc52f51879ada2a2a273c49b09ce11ba8c2d0cd1491460e2bf8a4aa303289c1c389fca2ff29dc50389ef146235c41568309070e33228becb751bcd45ee51f8a5d0b0a27428bcc297144d45de0d48f74a2eb290c2c18a60a2d734e48b58a74a2e70b141409171844e071a8b7c3ef07e200428b6c5d11b7245948b3877d11da224430f8d3922d729f43448a82a2d329742c089d095bf2a2c56f9160a2cf279453782df18ce309a8b2c9ef151629fc5428d6d03f222345848abea2c727847d88a22a2c327bc7d88a30a2bf2ac44dd515d850a09f433f515b84da280a8acc9ef1512281c19189ef15622a228abc3771a4945564f78a8b14ee287453f8a31150a0a5c36d83771939454e2e88623111a2cb43be9073a0e6294a8a8c88d15a22cb4469877d0eae2a228a7c157028530de5308c37148545364fc89ff0a4e27d28a5c11d023e057407251498c0e191a8a3ca4d0a72296a8a2c6071495450e5438a8314fa27b48a0c6db227f181c483513d9416283c89dc585137d44e65078539141944de4488c65226644d66dc9130a26729bc52b8a3908ee3102898c6231ad627fc0ea89e6a25f29ec5398d6b150d44b62088734a2570cbc72d4ba994f629cc54382df175235aa56fcadf1ad944a66db877a848329d44bb89b313da28141568240a24f26dc4bd89ef14ee2ad45034f239e462982892ca85217a29e2891ca4114be44862c289d2a23f11dc51e4f239e46290a88ec03d038d36e62ff8db8a2372a2c85e8a7ca2331d4c3a751179492294c5258ebd1499445615684771ff9444e2c189f4a2230c7c887c2ad156144361568f50a2172a8417d45d38ba622b2884c4f10cf9441e15f867f0d6233f4828cafd20a106160c5818506dd02e60c280b901fd441634486011ba50efe034806b077d440e0248120a203075418d820aa1ff2f847da50fd858e0dba87dc3d507ae2a7287cc66d114a22625fdc5c917f543de0fb86ef0c8d438e00890e29ffb181c7fe4b9f87662e7a81ac73504ea40d287ac06d2196433a879c085010e1c32878c5330bf536c60938db0a1df0ca46ed50ed8d1600aa875c8210d123be2874c833069d439e1c38404a1cb09e439a50e3801e004c46350e18e6e1cbc12a82a4a1bf1fdc3de50dd8d9e1cca67bc29719ed436e009800f0022237a86cc0470951435e128809aa1ab078c17650d383ca2b0431e50d18352046a379c4f10de6108c0b0806d049e0dac1b3817f058e16cc0a246f389e20954036815b18a60da413a82c501361abc11846f18de61bc2867c0d905d543362bf8a56a1970eac1d4806ca1870f3c32090c2a193238460647ad904a1f5430487aca18b0e943a68773049e2e3405e836c98030e94697431986320c4c4e046c598021b1486250c78ca632d2862d0a10ee5430e3bd90c1996623aa599c8211666255285fc3ad0e8e0ba43b9825909e21b4285ec6eb18f230d285dc5c519f91b1636289b8a17325242ff8b5087630ec44f050b783c618f2766c8cd11962d245968eaf216e42e43738ecca1730f7474090b4a16f232c5968eaf119a2d24740877d16d2176c85ac7c51e4942ce18b89e0a1531d1485487030e0200447aac3ed1ea942c63038a58a15f011c25150ad94be))) (q (ReplayFast.packedGroup 6 0x3352102c4ed0b5e11b2089c2bf241901f6089807d0c6602ec2a88b7d1c8a10e421b84ed040a16d403692030ea61d3c1b083550b5a46a4921c27d04f20972901c55107de0fa492a85ad06c60d640d5825ca0bb1a2c515420580fa18cc05d81130aa22df47228435086e13b42da806d248615442d6836306b20974396925080fb02ec0898b7d249201f41024b7d887210dc2a8868322ba2a541b185ad031e4172102c5b30176044c2a88e4509ce492421c8435086e0f0c222916b040a480c6dc912922a62a0c5be8a8a984329cc53d86011841480e2a885ad06c20fbc00992030a3949665248a570afe29ca92bc61f15a2223c47188b50e2e2a0c6078a78840b081492ac3ef0bda004a926c5ad06c21d3a924c5af2491492e1128682a49316cc05d8113086e10d4273924908721544925924d0b59494e5d88c26a4a309748728725249f1474009524d86c24462925c0bb022610dc21a84e7249210e4222818f040a457454a86fd002508160c785e3040a004a924c3ef07e2004c2f687010a39044e2d78112a47f0fe4722c18f1c89385e70b8a56a43f443c4f35159940e0ab48ac520d858a07aa904c74b0c32487a8afc5ed0e0a351a164c2bf2411044e05d84ed088a120c24286290c66127424d864f059216d403681131f4f4574112867f0d06132c38741138b6616d41e1811323fa450c6c98d95247e2334465886f16922cb4919876b0ece48dc8e2877d0ba2488c8af81a91f4d457e90685610b1a1cfc8af520d85a2031c8af4113857e2bf47a5920d05de488c0895245831636028feca8914f627ac8fe8a80a47f47dc6ca88cd11962d2459692330ece30348dc91c4a43b2b1c873c3a517d90b2624184850c9e126c3198629017613b41f783e903560b242da806d044a2f6c33f86830f0a16945de42c989da17942d983e907860b242fd8193228647dc6c98d95119a23545a487af2466439c51487a7145547de53d89eb150228b450191eb8d161b6c0154bdb86be0d5412e42c987d20afc57e8f4b05de044e19e81130bf502ee2768bdb0c5218cc05d915d23d62d3c16451eb80320fd46bb818f00250b2616480bb17b618a48ae84ed23d6152c2d284850cfa1a0c327870f2332088c92051eb8b5e0b2405d8bdb0c5245741e184850c9e0fec3a9912f23d6331c8ad857f2149417e2bf8e7ba14a298219cc5a10cfa146c38742c981762f6c314863309da0ce41fa82c9169f16bc7394833a44220ca19cc5a10f1219f2164c0bb17b618cc31484ed07ea16d42d785b300da121424e849b0592154c2d28683044647da164c06d22ba0f0c5a782c90316060c1f68339023e48747288e7b11c2353c2078a0d0f0627da6a7ca190f06280a164d15d07e6353c82582c90e9e417c26590db247b003c45d858111b12d3e58b83f32096432c91182e905e20b0c0714b17830617ea164c2c9162e2d3c00743f58aa20fd291cc317156144be3a78d5f058601fa1fac017099a44ba05dcbdb0c6613b405d818f247a116422f923f248a19342f185b5002601b413e827904ba48e486583f4a48f27bc5038e7113a949165ed923d08b202ec32e818f2487178c2f990e5002549062da806ca47f179405d523d8b5e48f28e3d235238e1d9a91ec0bb17b618cc31484ed090a39cc32785e5241a48ee663915b0afe4294839520d8b3e0f0c88c82c1058647fa8f4c08123d102ee05d80170aa2483291cccc723c642942be8a0b0b9627d291bca4b05be294a91ac783246728043d389fea463293c52e922f8afa28fa205c40b2196038c19782e8a45b2834915ca0b0afa283a913c57d14bd48660b2816705dd02ee2d780baa41f021c90751ef941e03c44df514da29a28027a2ca7d1482297c2938a829ddf03c47a240bb97b618cc31484ed090a39cc24d864f017613b41e183f52432488c8f790cb05d202d47775223882617ea90cc3f5078648648f7d1ef23d548661e1840b24323bbe16091fe998f283452985cb13ed103e2c6857f138d02ee2d984ed1ce60f0c22285b50176030420785370aa6038c8258eef2286331c50c83771459331e8a18eef19c22a4473d875711c223343d3886f0ac22932207ce45229e16b4663851501120fcc2fd878b0352104c207874705d2039a777d2110ed6238447288710f5e15845268a4f13be43bc51040bb89da16d403683c3228602ec29b874d24523bbc3ab922711960dc455682ef076215fc9115229943229ec4f58a81038b0ad47a840bb9c8a0f0c8a180bb07e617ec20981a9082a103c178825d046a07149149169a2d2293a914ceef1b2a232c55683b10b0e15fc4e240bb9c8a0f0c044827d04f20fac663825d0b5a0dc41dc81430176489c18282eca44f1dac912ce7b11c1488e8f6837d14194866161840aa0bb146c0094bdb97b648642d0905d031e16bc27684831f0200646bb8012a43316bc90c4d4f8446004430c8d4e90671e0c419834ca4430df41bb89f2a43f02fc03f521d951e3554516521b95622762728ca1b150e39444f6521594262d545134e7b904a2dd43ab8a191cf627aa5edc5af17b5439614290e4a41f02241fd520d886e44ba8a9d16b241944be90585ac9c8b021c0c38cc70b5930865398a8718122a025edc5b309da11bc24184e7077611149079219031e46a42e883c3040a194c8b28db9242a2a0c5ed8c20840b17441e18e4514ea) (q (ReplayFast.packedGroup 6 0x4d361cc9284a6971df49a28c4b20e14a1610e9284a693116432e5347879e28b2286c50d0a361cd29a2cbc914514d0e3a9933ca68315fc5295251a4a21de453d8a3f14ba23b43038c65177d4cfe63989e4a67b18a43a7533b8ea2334a7c4ca590b022732685c2c51a150d6e163835b01023e228a0c2c522814ce61528734a66f47d43bc4cd58e06335299aca4b0b1a2732999ca590b0628ea998c3cf14513a3646488c10036231c746888aa65f0c2402180f117492d7e62586dd16bd4cb611081c6a21b2a1488689eea6570ab47fe4e459c8a27b2994cbc1182e287a993c8a50cd94c961c38d24a28308b41b74d11a5fe01f415f914109da159c83f8afd1a220b228b3ca27079e459a991c2bf072e44aa92cca270d2228a28a0d2ff00fa13b4241848515fa19443278c9b02824502614c6db189d2ea66148d6a95bf2b7c92c8ba9263a15fc98f53219f8a1f1a98fc9e11446407452c531d93be288480e8a4a975328b41e78ba895bf2b7c54452ef945228ec52c847725dd4c6e5458a85263327bc5188a7f238a4c5e36d8cf6a2e345c40085315945a0f3c8e54f91857e0e5c7718f90a6273d3c04193118cfa49a4387530f950e29442c48a40a61b160c52d51418c660afc2318afd05920d9c64d870b044a0884464888b118a450400d530b94ea2a0c4f68a2f26131b847d653078e8e1d64976825705d54c162468a12a6074b8c54553018b9627f297fc49d04094bf680a92f525e6403a97dc3d922cd4be688f8a5a893b16bc24e52f799461e9a97ad01514362a0c4f68a05249207e43708aa9061231aa979c5cb1402275c4de81f90dc20c541ec8c6b15514bc67678bd6a5df0f3c67652ed8e8e1d6417652eb98e6275a974d2d913e94b9e4eb8dab13e54b965148dab13cd4b8e50e8a8513de3c04518449d893a19442425193950627b453e8a5f23262942807d00f13e14b860ea88fea5bf279496ecf01144d4b6e4fa89f925b316144de52d7943e288c96ac58513814b4e14b8c9ca5a30bbc174833301c5417e3a88f46893b16cc102849d0c9e417a967cc3514f54af664191df0582232280fd01f16a9127695e849d15122a043708a1913d607e455488ed104a319481e864b0ae62972966cb5517a223ea24ed2bd040a127482fc5af090912762768633093a11948c5905f25964b3494a90cb259e3404068832f05d20b040d4807f1ee94b3e86582f1065e45a2966d04925914b2e9518a0ca5931d5c19492aca58f15fc51152c59692353a66ec1f919b94b0e0ce833aa5831dac93fd22124fe27c295fd2b91e894af610285af090a126c32792bd0b5e179495b9273a4e62a1a95ec5af0bca462c95b92bb95221d5c93a88cb0afe2ab493b517da2fa238295cc76b0ece33843458a1716aa28aa95bd04b22d14ad647092b396ea4ac63ab92af862e4ab674a89e0a557373c47d52a980be4772953ca0b0b06283a952ce631c361de2951c57f141d4a860788dbca51f319c5544c37943a29fc4f78e23056a07e43038c370fa549369478a889da71cb42124ed1a49a3b4c768493b801e24ea94fc77d0dd6394294ec68b0e2d4a6e176841705dd4a266b2928914294a665428a8914fe45044f752979486163c4ea529594464a4e2bf8a20a523285c2e58a00a0a7414c5004dad9b5a2872947ca19251e472a61bc89d186d4a3e1e48a2ca51b28745458a31238a3e4a8abd1571459388e7118a52a517499c3bc52899896285a943c5f708454a1614e825ca4bb0ad418b925c80c3132c03052839fe6418473190e2a0bf417c66352819ea226ea8b4d1691a03103c680435186a20d3c135821aa4ff0e1c504527d8df61e4283ad075153934fe0ac8d3ea4f711dc469889d185949e623b8c2ca4ef283c51183c5076149d65069049144149ce50c89eb15023c0451651e98bda47a286fd0df03b149c61e28a2aa2f345e44f2526f856a21ea058c0f5160900ee058803aa4db0f14510526b949249869308a50a4d319f413f8682a4cf1b846b28a168ba7003c7c580110ba6438a932c7071b1d498e2468a2aa4c31234526525f879e282292ec3d9156142ae30c90ab0cfd496e30c82230d0549560fc90fea4a32a3c5b85015855a4052926c9c70b06270a924c3d914352f8e1ec924892a304844a88be30239461e53b8a7f1516461c54c8c0ea493284c6b58a14a407286c1e48a2ea2531bac47d4e51942a0f245144e4583aa281266ac2a10e692f6e007814296fb286c54389ed145e0c5c1e28e50969f0f1451340bba42a1dac6078ce080fb0f0c27680bb00fa2d3c00b8551086e10d421c8b7d1c8a44a431984590c9a3354384924117b6004c1fc83990a6a178c2d6851d06c6147c12e828924060d52906ca3d14b616144e75203a3ea1dec6339202a3eb1b848fa52038ef623bc45c8719147a296c5e08a78a3eb1bac53c51a9a29a328c919435586aa281a5edc049078609e49218bdb06e20d6457e83a50e9e16b43ac85d10bea03fc08f91230ed6238446d8c65165a45343be8354a25316bc894516d86620baa894c0bb169e2df42a88e45087210dc03e84ed088a11bc329855119aa45b41e18ea9225145962f1851ca25345948b58db92252454c44c91f4a2db0f0c563806d027245b42d64cd58aa249543a8924c969f13b403e82050c5218cc5a7435594862a145308a7f13de181c23b86db055a) (ReplayFast.packedGroup 6 0x2b7c03e84ed0b5e08d4236855108ba12741dd85ad027e195c97f80130e061e4224ec4ed0b5e08d4236855108ba16d41dd85ad002e139c24e8adf828605fc2fd449d8b5e08d422e84e7256e16bc27682351f020eec2da806d2496111456f435b945a0e1c501423589da11742d7835b093a154421b8459046a46ec00b85ad02b6050c043817f013908d62d9823496970f646d6423586b6127422c84370aa2005c2d7845d09da01f42d6815b028601b4043808502fe08d469d8c11157609341248423242248c494a92cb16aa2d2c9544d3b86b6127421b845d046a15442d6801702b6050c0bf807d0e361e42688c9e114b207e48a449a98ed6484211ac35b093a116432e835b093a10dc2a8845d0b5a005c0ad814302fe16bc22c80190c6618a411a8a950e371c8c2fd4497951228649668a2c846b16b40ad8143010a13b40368235092e0a8c12e90cb1351125e90892bb24990d6e03e835b20be125a24dc74d0b4e3c1a24bc5b306b634ec31485af08ba13b403e90e7092e126c22c8d110e36457c79e85b500da492c2d493771e0e0b1c8be471b8e3642542da806d1e92412c1b3833b2327092420f471ba42247dc94a8de7119a2d24606923286b734ec31986290b5e1174276807d06b6194473991e1002e154421a85ad02b604fc036924b263616cc0ad801701ca1c2403680490172464c84a92850026147428f85f90232108c906828926fe4e0438c871b23ea47129c0c8b516921e9c9beca3b14b215f4525531b95fa0afc96851938e1200640ff801701ca4df428e8013043a0a1c144825306ce0aac8c991a91d5a23844728c650f5e46f4183838726360f3c201537d809217e408c937d26ff29449b28a5ea6fb46a475688e111b6319459691bd070e4c6c8dad1f517ad0d6e2d985af08ba13b403e835b00da04e40b38c5306d21d3416282c70b5a46d426684cb045645f603f937c86b734ec314845d00fa439c24b849b08b20d6c384917d0a3a16942d49250a2fb01f43148d3b21ce11641ad8d1100ce16bc319845d09da1954908917d250a4df409f937700fd4df671c93438022479a8bed1f722fa3ab2873cd3b0cb941762fc84229d5b1dac3b3923326b20e1c82e4d3b8b5e1174276807d0c9a193c75684690f1e006478892ff03fe056c09f801300da1c0c14f8d3a9d5b16bc22e84ed0c9e478423485510b5a056c036934321ce3ab29a1c2bf26854dee44c889d1692234c6f38a03181a28b29bcc1f913bd4d664ff8c0d1451493e15190950846107c0d4833a9d5b16bc314864f23c213b422e84690aa216b40ad806d249618cc03e921126b2493c36c8ead2307297454791829d5b3ab444e88d31bce48bc527518394ba27e40d88a229d5b460c5e08ead147d460e8c18a7aa59f452432584771475493e276845d0aa216b40ad806d027e10d403e924f26d2004c10e828704ba07bc1b8876b11c231945ba8de7259e2a229b4c52d22c9493e396829f249d4d66276806d054642542119351835245a29a4c2c9057e092c9a852ff8e021e421add24b044a16a426593771e0e0d6c1b552bf8d22289a928c5ad26ee3c1c16391b4a3d30a8c84a825ca3771934329846ea22f09343414fc193de29fc5188a1d233e3ac656b8cdc9d1b27a40fc91248b3f42541b5445d8b3e01f482f845c98af277c5258a49144243ac4fb445d8b66117462b85a10ba21114102843926e249a48c38db9266e454c475445d8b3e19443148c570b421744276807d0b5e16d42f185e70bea11a40369311002600648f18709266e23b44758c651692117495f829d084607fc126828688bb4da422e4c578b3e193427686530b5e11ba610ca0b13ba337450f459f8b6616bc74685d1088a179462b859f222e30848c3857f14b2296c75e8a568b3f315c9a4859e98af13b42da806d0bea17cc2cf93710b5e3a3403e8445053e1cd436c8c571d623f024d4c75313513f062f285e70ba248448c3877911d62d2405d876b06e24d62758c5af09da315c2cf93710be616d4036829f0e6a09fc74685e50b4601f42228f0706d60e7c84a8fc1230d315e2cf93710be613b42da806d053e1cd413f8e8d0bca17d42d785d100fa18cc22c825d23d23ac490891bb11b6315a8f4c4ed0b6a01b42cf9371053e17cc39a827f0c66097422c86d91d1a17942e89369073e49448d94e8d8b3e10e42d0926926e1167e03e92ff1a2213b42d18f110b3e17442d7846d08d24cf432782c7058a3a3403f91e8a6ef0b14110836ea6eb313c4f651b19b7246c29b9c33105d14dc62f185e700254dbe15f874ea37b46f4514536d949a296c2c089cea5df0afc1cb833126d9117600c845908ba1c248f181ff00da4d2c8fa821d11da23bc1438c6511720a241298f4506ce0afc90387170d16279c0fc92eea6db0d9c13a841ea6d729649b28a4aa6d318cc22e9285a12a4a140365367a6c24d962be93638b02270a9b0ca3526bf162c4e3531d947229242c589caa263309c4f04fc1867e36e4155824122ce44c498e931f1f8222329aec74706cd4d163bc86eb26894d6e5c382d4a3772cb494f91e29d63178c2f38013054217449ac842521960c148f191bb16e21bac75851bb94320f648dd4c1f983e27125a7cb4f14254d662f184230542004a94fd29f0ef14d5e1508422a6ab27dc0ea89dea6a70e1c631535195fa0d9a9a7c11306cd))))) (q (q (q (ReplayFast.packedGroup 6 0x4a6484c91fc881749ec1cb82bf00d6019c12793471b2e0f0c20583e707ca152c01e932d23fe2a8c0095299a4f60afc03590d3073e093c182836707864a643ab8b2f1a7747d43bd47cda482018431786271a761f349945347873231e612783668f9b1c2494c8c7923ea1f3493d53398c0e19b23e6c06b073209541278d9706ce167c3a682c5027e2a8c0ff87cd050e493a994d2410cb934ee92080610c5e189c69d531591da23ac6328b491e8a46f4552914c9a77197469d927b89e21b4a69dc255049e096c69d462b8c561d5a69dc709253234ec63c91f521320dac1b3813f058a1f32920c06122b31b0c90f5099a68e2a2269dd1591f22426469d515f8e863d1c2f683f107de003c5704f478e863d1a71cc0131c72249c7f988c51186181c02f927b11bd443e15689f524f2275a608c70305420a1a570c3c307de0fc471c8927182226222f6c5ed15c141ee2c288ba9f0f290423b8a5e8b4f01f431e806120f62a1c7c381e503c6169c1b88afd072e13a48af876b11c2319488783ef07e20a9492787010e69443e88780609f0f487c491806104a2095c0f08b5d1f0e365c1f783f11c7141ee03e863d25fe41ea887c2bf0c9e0dbc0a085a3027e1e4436c87030e02344449381f9259d169e15f91110272168c2d3806d0e9e13a488783ef07d21e1499c510f86ce1e443818230a0f741ec0304f87924612742d18f86a0f7248c2f2921f04a2095c6cb8d931f0e0f0c1f783f116ba249c88789889f0f0d9c3a3878e9c6f162452940618b6601826cec1f9184e0ab456b8f3a9b2f0b1c7c34adf8aa2348a235cafd06d10186235861100fa4c3c235861115be365c03085a12621365e235861115be01f471b8d970aa2154c98984cb0b56367411691410cfe45743874d9d8aa2154c98984cb01021c3c491867e9b2f01f456f846b1c6e18446918d9d2626365c26284cb045a078433f806d0e1e45746294d9d858e050495d85ad1f4e457426284cb00da49040074d9780fa348c04180810e1e19fc112921e9a471334221867d0a324c42235c46b17372a242d790728c5729fc54288cd09ab2d243d3446b95be16448fa8d97262a17f45cd85d1266e23b447588ef18ca229445c862b126225cc5408a8714f641ec23590bd0d16027c335866d0e2a13d426a842f096e06cc6ce462b8ba218ac8fa8b71060a22245484b9b857e47d45cd8d22a3472f4c3bd4b9b8c5618543098749057e2e6c18288891e9601ac8a9808300fe02048d188d6973747d43ab88cb165a1dec1e18b9aa62b365c03e930f8c7a4bfe0f2921ea2a70afc0a091529a472a045438a7b20f64aec1e18d230ef5365e56f91f518f2365c3a58b9ba5762e6c83d52bb828247de783921e9737185430985fd1735365e56f8c7900fa47dc09f863d12461274162836e98f347d463c8d96a3ef4aec03e8adf0cba487c49191f50e1201ac128825703c21f3454391f71b2e167c1b381410e9a232455181ff050e004a3e6cc7906ce1d3416381ff1b2a0a1c469889d1546004c3e6892695472a8c04152bb80fa18f2926c39903824cb26cbc3c323f931e61e18d970ef52b7e03e8adf18f2184482b8f3f21c6493430890571e7e438c09f92bb2282495a95dc3c322b1495e31e849d924612740f350f5865e43d263ccadf0c223cfc82b807d18f2493c92b924d857e18f40f1924ca483062c92052578c22415c79f924f0c7a04fc308892315761a0c262892324ae079c03682c502ce0db292bc25703c20db416388c8a49f003c71c4c7995be1844327807d18f218f40f182bf0c223cfc82b893b249b49342a8855300fd49363a98bbca483059405f4c7995be184479f90570c9e01f463c493b8022004c49d4c798c2218f42d7918311a622744918abb0cfe1a0c36c8b310786248c63c8011001e436c44588c3246711dc0fc864a9e7f1bfc79f521f8b62490282bc4cb0dfa19f263cc13f093a415a56fcadf0c9e46ca56fcadf0ba2193c8c38c78a4230f949ab51878b5e349a63cca3f14f629743758c791781460e956875722a20c8c4fb517d857e152c00a814101ae454c2db880f83ca0b2214dc7c5101e0a6a56fc5af15bd1f3661388c48397072c15881f30f99131e2638012a2bf33ac81a50999bce232c5ba8b2d2131454e2d684e315fa444664d836d04fa08c2873c79d101142668dc877b204a0b7c8648a7c9f2327b45438a2f2222281269dc9eb14f628b45018ecf05bd318612b83c095bf16c42da806d0c9e2b7c63082bf03ca3d2c7c881410caa3c1c296922298c3493c1e191cb22b2364c3ab88cb165a1dec81282df243d304618b910e95bf193c987807d0c9e16c42da806d15be2bf40f28f4b0c7a0c14309861518220f0c8e5875711962cb491b857f21322982608cc9b028246cc79b931495bf460c56f88e126b223b48d9937b0dd64ca256fcb7515be379c23b8a3e95bf31945ba8de708d62a2224ec25706d511ae6208a7a88bb1544009813f0b5901f62d9807c846b27ac5398c61140501f603e849d20be11ac2d784ed046a11b42a8801709ce0eec22e85ad0b6a2b7a235c5af09da08d424e91bb08da15442738f81077611ac22e807d088a16b42da813f00da492c384851d00260874384916b1b72461c8a991f5113222d432381ef050e0a2492b871714e112762d7823509da11b42a8801709ce0eec22e85ad0b6a) (q (ReplayFast.packedGroup 6 0x4e6e41182fa9b1f33f437f8d8ea73342541f284228abb223c5c3855d10f54e5e00a80e2a72b1f5429c8a5ca727283c15789f895732ae452c52bb93e2398c4f95051a12a458a81fc1a9084d3ca630b84cd126d3bae2628f4e9d4f0b1c95d903f001d3a2630b84cd20ae3cfc22e4d59827216b254cc2bf20a201b211ac7490b4a492a0bdc17b046a1b1c563417b82f62a649c382358b6605ec11a8a9895731bac6494a9980c229cc54389eb14f632ec61349a9917e226211ac5af0469141e30c82c51ab108d628380610cb605ec54c89a9149e2a1c53985ff13d6297429c8ab911da22447238579140629cc2ff89af12e624c447688eb11223bac3ea8b49046a0acc6958f2895731de436c9394935301840bd89eb14e6280c0ea8a87145a0d6c74487d1149e2a1c2ff89af12e624c452e8539135217fc86488191d4e3bac3ea82dd08920acc55c52c99e9e342c2629094a0eb0b1c95d4a998ba227ac539853315324e5437e86ff249e06842fd4a99949e280c54385ff135e25cc4988a2d06b63a2452e85dd0bbe14e483a89a98af22a644d4507583aa17fc864881918ca3a9c3ea82dd0eee112415980c920e905c61e88170a51f206486445078b5e141a23dc6f508f61912283c17b00c229cc2ff89eb0cb6141c9648a19272a1b649478c728a0f2a1c51685072592407c50c52c98b624b22283c5b1150e293c96485068fa3391c54c8f128a0f28641bb865f0bfe26bc4b989310b221dac96688e111b6141c37b88910af229742ef8539153a266442f82bd057612ec3cc8b0508921f42964cafd057e487c1128abb1b2e0db446485a91e9d05ee2d7817a812302440498406924f003c4934f4d89ee19120bdd2ad062e05ea75bd0cb084105ee03092c90cb605ec7a6939314423adc9ca539396e21b649ca92c6a7132bf415f916386d20d9c09c93929e9b3d343ab417b8b6605ec95649418c2e25020bdc5d100c24b2432d817b1f621d5c1969389144215fc8b153898a664e5482585fb0dfa1bfc0d088ba82f7018432d93890ba24b244698b53272e05ec8c5477783ee1bdc7da417b82f61dda9cbc53321120ca4196898f209625fa844c093011e17860fc820c82f7232c59688d3113a3f142c885e10ef62da436c857f272a42242ff88d3113a4e2c4658aad0b2205ea9cac533243e1acc70e5393844a01b23bbc8cd271a232c59688d3113a3f144478e47174217fc3bb88cb165a1dec36c8b69132e234c44e938b0a6629142ef8a9d0f76051c67e938f14424e4670e921ea71f23345a486028eef17fc469889d0eee31ca9c6cb491cfd4e2e01b80350c9117862ff88cb165a234c44e8fc50eee05f47da8645006a17829c4c0612309178628185e0a70f1acc90f52c9a5921f7e2d792168f9f092c3ef41718c0605c22bcc44f0d4a187a0bdc1f90c920c042bc817b0f9d4e1627f8f68a5931bac9c2938727121de44768b75192627b45f592c913b54e269c48beb13b64e2c964c5b925914e2e37588cb165a23ec76c89d8a71327b48e58899188215bc4f05387862e1bac92a538580c216bc8c2538382fe055404c5381855a21ea6f5c6f51bd54dee299904aa6ef07547c251cb9692303a869c06b21a542d63758a149c6f38dc5214ab183ca2b1a443ca0d11f6288242cca910ead01862d9806110b2287415a888715122a2c542897b127226dc4f783170eae2ac446683d707aa2d2474091cb0dc642d28e5c1f9062e287415a875711962ab417f88d3113a2ac41ea83d7127226dc687864b01622982691c611099a348c2d6815b1af933de1bb8cf690b321644438a810dc2018450c8aa911da319468788ef117223ac5a48825150e26bc4b9893113d607e4735903d0c8e182452e80f50f2e3c92598c99b12be1f3a4aec57f141921664ae8061110e472c243885916621d5c6c1924115264ac2933c6310d6e2b02598c8cb165a2cc49338777056a1b8491c89e8a53318243224859942e276494c86e1120e1d5c39e88d3119622745968aad10b1497618b89e90d16279a549c54b152548ee7c78503116e3194620513f93b244fc50a51cb910e197242cc94f13162764370890703f23e7c74b87790c120bfc32585790a0621628d9c15b0b593b6e5c38b491fae2b54586495d80c2221c4ae4e09861a27da4aec5af247524be2c689bc910f01849208e090c221ab44438a89125e18f40f2907f20e524be5458a1d0d5a18449208a07055e0df431e8a8913de281c19181c9125d221e70486ad0c220184920895d0c7a07940f19063099a221c76d88c8910f49044ae8e090d5a184431e81e500c2078c83184cd110e1d4c92e888b0aa6263288cc2b52471221e4438edb8aa60b0c88c495d80c2382435692411db62a1c50c861107b225743bd92c511d5461e10889b49db7018470486ad0c9e49049538edb0c222574598518386fa0abc1a64edb8b5e460a598c3d916613a2e3058eda9c7f07dc71f495d8db22572704c64f1c1246ca0cbc1970f8d38263278e8b00c2193c8c3893112e626bc53d8a3f14321bac30391cb14ba2f0444c889d16922294477853d0ed60dfc1c083411c1236d28c3c64f230d4ca64f389dd0dd62f044f05299862e2762920c62f00f947f64fa840b8b0627e2030c06108162a8e35c921e8f9b0f3c51746278efa1de4370907088171f3492080610c6218bc31393290816) (ReplayFast.packedGroup 6 0x3aa289fd13f142e1b6c50a451d8c221472884c1e300fd35be3038d6e9e7b1d9c343925d1e7a18f27aec7670d0e18f40f291c69e8f132c49b4f3d83ca48d480a921a9e5f12fc32b4cd1850a0fb483080130022436c00788d9115a0ad429c8cd09c73132c4b04c838306062c08f4813a42a1d9c3b590090d360ddc515429990260a625e0c00f00223cbc4564ae1a28e49ba4d4c4c5221122f61f583ed1f15169e50d8a5114be14e445e452b94a2160452f44bf80c2179403084bf0a5648745e085a715c2184437d86ad1351169e25f864f178228fc030852b14ba11dc90e8a8713d61c042f68f5d0e86320c53d85a70c0e1a1c65e8c2c93533cf4744867f249e08b482b452b80c217945e08a19097e193c51f89eb00c226a42958be914f628b452e86071f2126a65e08e39149e286425f864f147e27ac9208061150e297423b85391e8e0ad40fc915f145a42cc92793c30db21bec96789a914f5457e15a8f3719ba0f142fe8607104629ec37d8e4a9e8f28643808791181e29ec15a88f983f2181c45f88f89c7316e45e08061097e490471c8a7b0c0e28643278a3f13d62a1c7a38a5d08ee3cdc6168a2d11322e1c859924f07da4f0c3c7871d0e8618f40e491b314060c2458650b38e060fac3c84f9188ee3cda7a3cbc1150e018425f92411c7229ec303864f147e27ac2f68a5d0e8616ec23b86cf185a18f444c91b325893cde66e8ad7185938e637d8c0f0f212f0625f8061178248742f284bf1782018432790b31e6e2b8671c85a70d821b3c38e865502721e443c58ae122de1d1c57e8efc9c73018432787430c2618547a38cd320ae0fa40078e389e6f018425f864f17823cdc85987010bda1e443a1874707860fa42d392a90d0e18c436788cd169248643b38f90a167184437d86ad1e7a3a2433f8bdb045a24ec82bc3f120ea01fa79bd21d00c242cc79b864f0b4e18548af8f4720ae45f41f483ef07e238e2859c6c320fd415e0308f370c2618548af917d01053cde30886fb0d5a19fc112907e97b7184482b4bc180c217942d984bf0c9e49040308f370f1e1d0c3c8871d0e4a18f42d7918b0f221bec38186d90e8a487c5e08bdb04ae3a425e0d2a9119a234c4658b49113a2ab46888c2121662f049ed52b786e232ec21192c3083d46ce0f2907e9e6f018425f9241181e16bc8d983ed07d62f6c2a8855321523cda5edd21f0b6a16c436182a316ba2f6a8d9c3c30c9e4aa44658aad1842160c66650b3a43e1dac36181e519c218f45e0874318913aa64658aad119a485c7548539117d3aa650693791b21333685983b0983f4de460f4cbb93120df48304c0f8df61ab4563c61122ba147633f81070c7912fe25f8ea900c217945638a87097e29cc0308c0f07d21472607cac700c22a1c539851d158e28b403084bf150e29cc1e183ef07e2493c38085ed1eba29743a18c8314f617fc60788e1104a31944f5830f03f219242b983009907132c8d993e0897f16cc25f452b8df61abc9e4878a897f2b1c53985ff00c22a1c9ef8a5d097e293c29c852b14322a1c1f683eb249e0ad42f687d50e8623842da93e1181e29ea25fcac700c22a1c53984bf0a57179428ec5ff256d12fe5638a8714e64f7c03083ed07d6493c2dd85ed0e864f8453d8691143217fc4f581f91efe280c25f84711976192225fd24f0cb614ac03085ed0e864f843a38701199a14749cf84c7097e1cd436a8ae504b2447464180829eff0ad41be8f7ea7c333f482b53df958e2a1c50c8a730bfe28b452e85af149e14e49ef52b78f224adc37d8899239629ea9efc2b5278f1f544708b54a56f1e4495ac6d90c8e07e44f54e4b86ee2d244178f93069a1a1c7254ac780c22b1c2f285af1a4e401629992b692cb232c55688d3113a233418b81f9056a2592563c5af230a4f1c8028ac70b5e462c95a8c0ea78f16bc9e39216958f2e7c56353dd81ee2c129e9c011002622b2802d3d3278e379c4668ea9200a4f6a754cac70d8e3aa2802cde711962ab4469889d119a2d2454790051692303c5028a5f13da0ab44b442f98c920be44cc53db94fa27fc6598a28a00b401453a53d38b664f4a9ecca33146a27d429c93a2a7af291443a8a32a7ab021c044870107e61e425edcbdb0026224a9e9d3c70b5e2df495a80baa7a3279466e8a26a79f0fbc2838080a78f4e1c9e353cda4421da29e4d3c9158d31663a4814118b2365a9e3d3c7243d4f2e33f874b06dd4f2603386fb0e862e2c1268772a78f018432d86fb0bca14cc3c587350e8625f29e2c74705d530461f58c10a7870fb42f78790928315444a053c187e245bc009800f11b1098e44e88b90dca3ed41318716a77f031449553bd82da0662409c8631025212642482de8c3f17fc30f53bb8b7e1aea30fcb011256187a497c92f13ed4ee61128d96a76f16f41d387728eff23b43bf4dbb9b5236ea9dac14101054ece9d8807b25294ec64fb93af8afe27e25ebcaa917ae2822682c5ff0dc22c04446888f161222d43228d050e2941ae835907e82f708b40e3406182f6018432b50a3950628bc8518a1a82bf05740af82ea9737296c2468a5e82f705ec5cd53ad8d623baa996c2c526594eae162836ca7530ab42ff81d50612309c9d3c55d11314e9613e8368a7470abc4cc53a18732487a819c2a10dfe40ca9cfc72505420a8c927806d097e14729cec21d06cd))) (q (ReplayFast.packedGroup 6 0x4422670c7511ec6387c008800f21b622ec2c288c2986f4e7c506451d8022469a07ecab1112619448ec80fd1562224c328924117c616446708c370a3a28d451d86071ef914768fa8d230a3a28544ec8f5f0d1631945c488b7228533863a187470eb2434c90f451da3ea348c8aa851d14b234446338ce28a3b147467051558d1633865c48ce09d7716144e64d23942e29e430393ee99c71de43bd8eaf24760f74598498d8afa283228ec6070a4e226444e8b49114a23bc6928ebb0cd903f65f1889301fa4904551898c826f0b0467140fd95621844328804924821d143a387591a46434c933863d03c6418c26584c50a3a01b4042808102be035409b8f7501fa02fa4c6c6110c7a2b7c0f281e320c6132c28e918f131a020228ec70f0a3943ce128825305dd224e5588893143629d45288a5f0bfe43cc3a8878b0db227b45c48a2f1d633ac463950f38a722f8c5418a1b13da43cc0e28a7ca1e72f8c5458ab127e24c2a449cbe325ba1b3403e90f3260a224c97d8a76a1e72ac43a8905f0f1643cc7fa82010a1e196458390aea29f294c521844d2335224e5f1930525ba36e4558889327e64552449c331171216c43a28747243e432c033930705d2094420f8427241e06a40d080e3229e005c44952dd95622f8c9fa8a7114264b749f692dea7ef15f451c52dd97c629c45098ab113ca4fc496e4cd1a032282a559ce1f19a2004c008800f111a006c4618ab311b14fd62ff8be315624fd43a8905f17121e2c36c870707e6060c2fd851f27ee285c80489d91e5a28229fbc5ff27de1a6c708ce110ecd4fd65588be327e24fd4982d30514394fd62ff930327e712349df53f186622e242d887430e8e487c86582e903be092c12c8251157619fc341841f084e469414284cb0342003a45ec7511b4a1e2c38288bca7df27a45708834a7db1d446d2878b07d60fb438293d3801e4f4a9dfc9e915c228ac4118cdca73f29344ef8f0114414c169828a16a32320945664be38b5e2ac45f18bc72322194c8f151918b5e46445288ab10c9a29d42ff86531482286c2d88a5f0a724efc9cf8f90a77f281472282af277d46462d7919092a303741998950a7d731a418053e998fe22629f3c5851375464655886530c9a46449f2ca3914924f8e2be8a56a7b3278451189f906360abc631535f93be27dc510928fa51e25228c8cab10ca648b4558865326be17fc8c88a33146a308429c926f104546462ff93d913c2266c4af8a451446113415a8f3719ba464423988230d4a223c5a4800d1606180c48f53d98bfe15f4958535f9562194c91685ff1562194c2d8939f26be4f644fa93df91b61e0a9afced326bd4cbe4ef937913ee4d5499789c49da7194c02483350352047c2fd8f7503163b4a9edc32118c54efe4cc888d16054e7e2ff80490662432c954935f138627745198a3501e214e415a81f91e1240f29afd1c126be29128e0c57d23814aa60d4811f1eea062c21051358afa282a4d6c9ad13c142d622691349c5728345258a4913be27dc3488f7e97c74aa4558864d0ca616bc5f18a3514be29645228a57246e11349df8d6a97c736e49cf8c371c563df49248bbf113222744478be3279214e422690b50fa54f261ec8a0ca77f22345848d10a73f36e461b8e2b273e3df64ee8a3b1466282c29c8f7d184d4e7e5bf8bbea16b0ad45094e2ba5ca4d0c85a86eb0a7211dc71589e6a46f29843758a589adb36e45df8899113a223c477877b246e11346b6534394761bac521530f9b6e29da972ca4b0dd6294a95bc82518ca4ada7c8ca1b148227b47c88a2ea58b436c008800f0026230c2be88d8a55316bc55887510f161c0c36c85ed1b4a193432992a90e461c0c58b83f2a5871f4c3a0889d10564ade5df8c20a56328845198f9113bd4aa61f688bd21b600440078013118622b446288d924eb11dc3488beea4bb1c148db523584a2095c2115225a1e64f0a797c309140538ae15a8ccd9c5630b2558cccd13d612fc5588a7b143229742d78f2ea38f03c48cac31505fd3cbe5409195149d2ac67979241199a286425f8a810c22471c35a8be90c7a28b45588a0306e636ac4f5521d98ca192a8e3cccd150e3cbc3089241143227ac55191c70c7a280c0e4830911fd3c3e06493be935303d40628f0e8b4b1d242d289a912c146de1f583ed249d43a615a83771f260f148744c9d851e1b9464e517d989e27ca8a1ca1713b2313c504513f8a2a13427aeca2b19ba27a279eca2919ba279a76dc087236d33362d98ccc9017100c202826102d6202a754c5ff13f9333625f917d228612fc32e85af22fa3aa48798edb199a1d5c8b48305209606a424f8f74999b018425f8f2f22fa16bc92088cd169233343c787431eba487a666c8cd16920f0c6664ea980c212fc797917d1d5249043c8878b07861d0c3a3921f21a63cf418292249db716bc95888cd16924ae2670cce125c93aa689f85af24821e2c3a18d951b26233476d91ed1d51486e28c85150886020a8bed17d236716bc8c5517d80c246cc3838f2f0c2245f42d79241242a184490f8e0504a207946ca8d93119a2d24754876b24360fb495b521b9b2a15fc93a52158026003c9a151c78c224c3a8d9cf2f24822a8c308863d0cfe092c90f517d8e0a3d1c90f4d4d8e0a35328afc4e30b593aa65078edb13f133364658aad199a44fc3b3925d056a) (q (ReplayFast.packedGroup 6 0x3e844df4985a4422acc29c92e11862208c5c388bf130a27fa970c9bd139a10b48644ab393ee27140788ab2a3ab14cc3ad85fb0e863ef40d2921f23372bdc36782510e7144be30886ad0c6e18e48f081e503c6418a7afc0d105d5387e6fa8a609c0322fc4754cd18c0e3c9a594c8250faa181c79e45a7a4d2041c3414379866624fa111c22314a203f452f853919a22ca48eb8a750bfe286c80d8763060a0cc42d38a051c0227b440a8378965329d42ff87510f162ca458a86d91482405459e4cd18446294452f853914ea17fc50d80fd25fa2a2c66890a319c323b415a87d499a3297c8ea8c638ec64fc47de4ab3856a4b82111cc6301fa33841118a131566295c51c847714e2292429c8a13056a466c7fe93ed14dd2ace5388b290ec629dc198912e8447338463180fd044628348049305141e1d443c58b290db23342111cce118c603f4111876306620cd480a920d23361d4482f878b07d6488c2878ab2844717fc6708c6301fa1d8c1828331066a4054594935324161d04111881f12aa27a2594c763066a011c3a8905f1652387c1f59223094e14a4009820499c33d7c6318ce114e13d7e63180fd1ebe32d4982535f86ee0abc73b4c31856a0c446185353a28e12347114f5f8bfe318c07e875b277e1d44246930298c73d7c182935f26a6406c198833527de40546319365141d318e2ff9365146a27e463189e0a6a73d7c9af830501fa4f645098a090bfe4fd419993f113e240544ec935314154fd650793f38b0226fa9eccf5f26be4f6451393ef066627f44f28f3519b94fbe52b858113954f667af935f01fa17fc9f78a2306ee4fcc19993f127b228d29f9c0fd138e3ef42c58a34a7df17fc9af80fd0a724fbc199901510f6208c9f8857d18414fc629990f1022e2cfc254843504094fbe07e93651f7b14cc2fd81610132021c7de53e58e721cdc3598710a6bf29249af901b06620cd480a8a33265e29129afca0d159e2924506833326bd4f6e9ed89e0a4db17fc4118827104a21ec44e88ed0a86151423d8b9519e22a82567ca21138a49b452282b506222b3c8238822a7c7288c9cfc58113814c067938aa6a5fb03f465a52fb856a3c2466e52f58faa4322970d0c9104a404a73bc31d018e39dc86452df889a2ea296ec5391cc647c66d488eaa2fb095c03641578166055c0715155941a292452285ff25613d7e07e876298c70df46314ef786621d8a45ec9f7117a27e25a1c9e9142e29c45008a2b16863d72777c9fd0d1227fa6ecd17d13ad2fb65f685bd1371348e2e58a7681fb16cc07e4be38afa296a589c68916252ac63448c4f1dee2c0209eca1313b24c2450440fd8b5e2f8c558813d0ca2376407e901520be1d443c586d9078645547af8d23256e3d8c8f883091dde49866888ad707613bbe1848eef0b0249844e14eef9466271452584771ddd455655886510ea21e2c9208705054e250482f87510f161c14142865122aa1d4470f8f63247b436c008923ca4cf499c4f052b7935a27744f091a713cd499e51190ed14b1498629c858108ee3ff44e648f591ea37528a5cd81001e452a6ecc5af1bb1496e2c089d2a41740544f892f3140d48060d491f3866a02740438f749bb32f8c07e8ab11bb204f28d3c607167937663288cc71cf622f489a86511893172c8f148bd8afa27d209ec5af01fa405409e8be31562312450d8a8314ea29444f68a5f140a14e418481f9234e22f45178b431bb1469e77a8a7c98932ac480a8c4914e229244f28a570a723d4453793ed19c13126558900f202a1d44624869b234e1e2c36c869b0bfe47cc29c87d510f6238444c8fd725d547ce4fc8f7f13c1469e50689f71efe277a624c5ff0ea2285c62493eea2ab0fcc88fc1830139341600788ac87772e6c2469261147a447c5f74223a2aa4c1209ecbe301fa088c90f8067027a120c1dd807d002e15442d682551a09380650d893512ee26cc5418a7514a227b45458a5f1c8a442415785ff0a7236a43a08999113223ac40f888d0eee11ec7178e011b6a1ee43c085df0f89466e9f285ff091a1a6c5298a431c4611346e95193a7c628e28aad2fd14ee27bc7488a06a2874a44542413d827a450a8a7d14f14ed450e07e8be323e544be2469300a2132a0c3708a8aa15f29c43708a769a0b096c6825003a00627f2295c52b13a509de27886d6827b03f45f18ab1027a0c14111833504ed3a4634d8f7e84ef2f8c07e82769a0b482c748814284ef4bf413b8a0695bf294c1facf2114c109de97e8a8b143a29dc97089ee837f29d45458e451a0904f65f1865901fa2ac490f8223027a07ac0e1825904a206fc12b867f24b6107c28a82852401088e981929125ea1234670413d8b6a487c5588be30ebe1d0c3a28747044604f41fa8adf04aa096c20f413d956216c490f8be30cb2469409e84cb090242bc13b825504b6109a13bc277053a457421250af835217e485742778cb248045bb85d30cfe06841268426827b16b44b0813d04ee095412d841f050a0fea13bd3110d06483c12691928447088c0e3803d04ee0a0c1408ac3083d3df663292b71a213d7e3a88da50f16338e76d8ff499c34b7c50940fd8b5e03f2449d1f50db629fa07ec0fd15621d445f1889320be1e2c7fa8b891db5224e07e8ab10ea2224c32892410c22417c3c587070e0a0a9c4a08ce107e62a8c897863d0aa6) (ReplayFast.packedGroup 6 0x4bbc9b24b45855e29844e38d65168a3f6a977c5331fdf011c7b84f7583520cd48c38f749c570df41578e2b21b6271c7f793db14693fbe5ef83930d0e3fbc4f04e2b855e14e4663c99927bd26a66a78a51198e29147158a490c9a2ca46e089a89c57187471591c325c706a419a8f7580923dd2715c2a10ca633e437f8e2a910b4b744428a611446407c52f528380821d8a7f7c3051991221629c82af059622141be899910f6236c40a88eb0afa4f34941868725c62f7c7f791c5150a28c434d8a770ca218449cf4bdf8ca614cc5ef52e3943e398c52152dd9442294c80f8a50a4b72fa45fc8db8a3e3296486d8ff787d63fda8c3c3350725353e00780131a9d3fbe8f892a49c5f003c00980111185353e00888d89a9b1844356915c910b28bc52f92dd15150b6e03280fd05b622146a785ff14e6181c53d85fd0596456c8b481a90b6a487c6be8d4d236e48d431c4d4f8bfe29cc3038a7b14ba293c165858113a24dec4c2488585b601944428a7317f6019452e8a4f150e286415785391332236c1658d4e910b0b6c0328a190b662212563c8a90fa522161578a5d149e14e4543837d1332236c563888515012b1e5278a5d0afa401451f42db8b660b6a419c8eb11f50b6e032925b0c0e29ec2ff8a730c16182450c8a87145a2974527853901fa20cc5408ac705b6051c06486031afa238443888190ac23fbc7174ac7855e3a04470881925c50b6e5438373055e25cc4988591181a238446d8819104a20b416d8ac720250b6e3fb82db0f392b1e3f288091c820d42419c06524b6181c53d85ff14e617f45438a19145a03f43568ac715120f24966918710654b8e48d89eaa51b1ee43de87970fee0b6e06282d705b60c6c0ed4ac78d5a1bec3c8872f0cfa2b1c29991e0a4b7019450c8a87145a0abc52e8a4f0a724f1a6ddc6e11b753c9634f81d7160139de1c38e769a373a047924833859620ca592c32916491bce3798d1a9a6f0eac69b51498c2e4522926c53b0b35224e38988929af316e46bc4b9f973e339a91ec5c71671442e17e80f701ea442a489c625122548263ba934a9d4f05047534df1812637c247ac30711e9443e39e910e90670abc4194ed39da6370214dc0930535367618d8d9ca2230afc8884771858a49322e9c0130ba5139611684e48de71dc437946738cee19ca83cc06b20f134de0338d369dfb0afc77e4bc180262f028f4c3e525dd473603591e8a33b01ac9a451718aae47328a4c749241144861629170a1ef181c87b4fdd855e3f72809c2ad2025363e0338d8ea1ab1c1c9e741cb8c16072a82cc6c71c39405e29990169ac318646b04b4b867e2d2a82ac4d727093e86165919c9da31d547684f69858243527a0c08920b1397626b8f689c970afc82a4841886e210202dc25b00b5387e3718a9c9a8b1bbc0fe914880cb16cc0324d159b7221ea668d3f5141930ce511857d143d2f6e68a8a4482872b5c325406581fa050c77b806495971514619422383c63d02032c143044603f46e080650a550ec692d8a5e80cb03f46e09015159601945228a0f14b627e44e3837d018e0c2c16b8815165a2ab470f905f07860ec2032cacb01fa370497e806527e603f46e0901525e6370472e406594a627dc52693c9138a1b840328d44935326a45294acb81fa370480a8cb516522b2c5228a0f13f229844e383d906fa031c18582d7102a2ab41d84b299b821844356898517b618dc2998f1721b12b2e07e8dc127b203f46e08cb51cba26a480a92e306fa14e407e8dc107b22b2c4e688bf10462ca25ffcc2d13752ca63b18305159a26ea565c0c706162b2a4d4d0151232265c4ad89f72792292c97289c506fa35141858823104a2e1c41788bf11da361458691830a861e040d782150bba177c54f426d802648f20a1c22301fa050c50d8a2f04da4bf454589a9221223ec4768825156733744f649a994be47549f69121148109b60a18a5f156628bc50d8a0506e60abc528853912ee4bf41e2830713522a2c851826d11da23cc40c87d50f5e330c48187949567050c52f822301fa47544c28a7d0c0e3e420a1c22302864bf47d08ab31412287450b86e1079e1dec476882518ca27643d8c1f9061e1ec46394ab38446050c97e8fa11566288c5188e1b155223b44128c6513b607e45ea903c9567088c0a192fd1f422acc9818611056a0f6496686d90dc2392c4118f5c95672acc5ff8cd123ea23ec47682b51651334653f928d056a33427d0d2fd01fa475489793ed227a3df696b8f231aaa3c5441292771f4214e46aa8f15104a2ca479e873d0dd63df278ac3c906ee211c47088ed08063e4c3bd82890d0e3c529f6c3330ec54f664df858114194efe4fb92e38b0226f272ecf2114a52ffe8a38e23239a224c817414382864bf480a8bff2272282450e89f1079e39725ffd22125c628c470d8bfea73f18e40e48c8aa5c748849718a011b56275a971c5cb25c5397686488250faa430c6ea4ab394a6293452592e50d1640ba0a1c1430445261630886ad0c6e18e48f08e5c828703f497e91d50286283c51189f9078a0c1c86488250761050e3ad874315664ac40f680b902862614970d39f1441050e0248119034a067c36781430c6e005c24252b18e8a1d0c2d6921f23c21b0c31b4fa1a28a4ac2559c7430d5a16c431b863908d2248c55d4985a02a26145068a1d13e2)))) (q (q (ReplayFast.packedGroup 6 0x4c2c5455385898a2bf29a9c6c119e5225e36d8896a2a718543099152a5eb01a497a53498c7218ec277931b25eb019c36952dd8aa615448a9c01b118a234444591f911ad05ee30882bf03c605ea6bac2bf22a605046ba911105ca02fa952c06703ca2bda94ccafd00da04e48885269857e2bf47a582eb03ca055c88851c594622a2c5428a7f13de47144498897a33e225c627525da33e26ea25ec33324b50ce630886b7098a49a49888339097a16b40a09312a4b70afc57e8f4b05d6079406c806ca47f48fc31f520b8c7a01f431c51eda67617b42f790daa3a711e494c4c498c9a312289cc13906dd44d61568307269235b22f7c5ef225f0fc43c750e7a1ce086286ac9df06364de41568f3a9e431d4499d85ed1e42353c2f78da49df33be463e5057855a0f3c183910a851f0a3c38b503d87e2415a56cd03d058e050456c5057827e450482b4d0587de45bc1f880131a09415e04285ef08ba415a860c3ef07e23fca22ec4cd08b940f6383822b21aa185c7bec4cd0d093c861f793c08a8b319441282ad1c161f542a18545160a1e7432286e30f5135b615692f49ab3132c6ac93e0985729145108a4925ca28cc1e78d6c957319443b14229866230aa058c0650bce178c2d985e50ba22ae42e9825f0b6608a40588e619736295a058cbf90a7202c261bd1090bfe40aa058cda31aca17fc30588ed134624944f290af104a21dc63281f9207a192c07b80b0845316cc5fc833114c2388c5458a77150a17fc15a869b10f626646e98b890ec627bc44c888d088a1d0c3a38f510b0232946398b6714fe275423886d90392250469b92ed05d22b0c0688229118d2fe69358a52957301942f185e517f201942f185b30bca0cc42f385d1186e298452f8a5721b62ae41509033084e16c48654c3780ca178c5f685e50ba2478c73085ff27ed2fe65f68a491466294c52285d108ee35944768c6526f22e525a8cb4500ca17944fc89f717f22d442be89f50ca237049054b51968a27dc4fc80650bc6179c5a84bf980ca179450389f9168a178c2f389fd186e28042468a0517f247b261bc9f713f22d467ba8b5126c92d165a289f1141a30dc507857d141619442c093ed137d30de03285e5141a178c2d98a0f14364c1489a8bed8ca645525a2d0c1168a2fb461b86071efa01942e88f21254a23ac5a4912f14462d5452f512f8ba24a944768825225e2ace5598a2ea25f174495288eb169223b443b8825208e182c304891112a6263c515903d01ea1e5c68d503d8e7615ec321903c9efb01942f285e30c9a4fb48aa912f1efa29f261bd1d300ca174479092a511da209461b8e612272288a61bcc3714a1474e03285e50bc619349f69155225e3df425b51558a661d8c7828f709e4301942f28a5314c24c0c32693ed1e412d162d980650bca17445a28a611446398c4768825227333744f04b4580ca17942e88b450bfe289c53a901f14ed40869318a26968b408403285e50ba214e47308a31056a21ec4118b44a04316cc03285e70bc6353c2f28a5314421744528926b20421a1c5ef9154a18301942f285d113e6281c2d9901f1409398629c8da29c9337645004da3856a368a6ddc78f24ba1e2a65bccdd13d531263088e60985719343b145778aee19225f5cc651a212ca644c8c2c9353467c4ed44b79f22297a16dc2db110a293c50c85e70bc617949278a8900c226a425b85ff0c0e29cc53d85cb05421ab437f8730896f17945448061055e297429c8973135e17442c88da9272a266444c88eb114e23844468b2917f629cc5f58a810dc22e6423d878108f2392442f84b7126629ea25bcf65185612da594c5e51512179c2f1924f0a7217445438b291b762a02594c37d0afa28fc150853317461ce24d4c88505b6179450c85d10b662a24516901f150d221616d85d10596179c2f185e5110a1cf44d48a0f141a287483085ff0c0e284c50a8c491652285c370877911da20942be8a0b0ca237043b189d9137e0c1465b4b298c9a2ca2624ca13142a16cc50d8a1d141a0b2c5048c49142e1b848608778989344e48e949a98bca178c2f38c4924b60b2c2ff860713524b749a993850b95464e2ff9192a70b0b2c7ba91930c9a26147c4535396a2172a96ec5ff14ee478c78ac6511a4531262d985d10bca4b7416585ff0c0e3c5462491d3a32619344c291d2a48f15f451d4f158ba217942f185e71e2a172c9814f158c0e17fc2fe82cb0ca61d8c9238f1526961a1c3568a7d204228a29a5c6530a662f7c39c8639002209440f34f15860a17fc39e8a75144e3c544129349a1863cea923d0e314ee29fc89cc6ad17bd221616d85e50bc6179c2e88885141e44e450e9061248e2834507913522722d4450b86e10ef24bf64769283855a1f52923ca1d141a16cc89a82cb2506285c3708779248e23b2941ca0914360b2c5ef8687154a2384923d0150fa922162d988849fb73bd44ee4d23a5061d6a663c3370ec52d1666e89ee910b0abc16d85e50bc6179c2e882cb110a26a45a28a5f151614e443d88eb0afa29045a8910924921e025a8cf750ca64bba5a2c2cb0bce178c2f285d1110a26a45a28cc716a2348c73d85390afa478c6dd8a3c9a4719446914e2ba6ca295a5a8cdc106fa0abc16585cb1c462d449234cc7855e4d4c6634b4586fa0b2c44289a91eea38ac5a2857d1fb619343298a389fb7) (q (ReplayFast.packedGroup 6 0x9e48ae8427034e35f22d0c6110842107c0d3827b04ea35f433f43fb87f61c3c5bb841e898b184486583a9098a1adc83140e781ce178c2f385a10bea16c42d985b5243e0a742e9800f21b6353c871823525c6230c29c88de853b0a749cc50038bce178c71cd0db20f638ba460c33522ed169619a92a88b43039c2f385e30ba2168c2d985a10ba62fe48eb91cf277638e41b882bf274916862d9921f01ce16d42d885a10b46179c2f18fff23c6169446082bf15fa4e940074fff8c2208946be86829e8b4d8c51a4ea78cb21d6a71ccbf90c4e398447685391122400c15691930fa9328e4ef8b3b8afa277246bd2471495134640a8c8a877723b463293651a21039e2d984d101ce2fe48b5914f23ae47d41dd4355866a4342073c4d101ce16cc02485b11d4e0f0c9008355066204dc934435591ae0d5465191f5167638e2753d21f0b6a16c407380490b66134483a88c311ae4804651873b1c4626b48fa8e391f56238271cd1470ece1e9c8b88a4a9947237c619ca7f221a281a46fd1f525b60ab446f8a45228a2cf451948df855a4adc46f8a5b14f2469c51e48df855a3d447c448d7940a0ab45458a7d235e181c98a44d181ce16cc2688bf923ae16c490f90952772235c1f383e50ba6237c3a4861922e5237e1e18bf91f4e38e434386d92346453246bd21f2772342c24d9172918f19cc2c08e608ce7273c24689ca89a3039c11ac3390c2216d490f8d7d044a3e9c92585a90b3d039e2d980e7046a13445fc91d71d4e1d1c3a185b1243e08942d5806307f23e9ca0b867312c116ae3a3874322c63c4402d85a90d05134611a87470e8a1d0c07385b30b56231c00b814120ea16b41fc85b101121342463c5b301ce08d43a187470b56230646085b10b6a487c46185a5235229847118a43150a445453f48c383ca4c6a2d2c8c11e8a34ec83893310b4a1e9a460ca5f1516290451793f114f916ae2d583f9154645722d5c33920ea458c9c484e50b56450409c8d7d18c239ca2d5c8c111b22344461801b11be235c46386e108ee14e41e78d6d218633b2272c4cd243e016c925423581ce16cc11a8bf923ae13948b5914f18b234ec4768c65237a500c9d6844d236113965fc91d718661d243a685510aa646941168ca300c60fe434284e50b564e92651c5530aa21d248a085071a1616ac36c837126261a1c8a6876911b62cb43bd8c59a0e20f3c6514c3397f2475c72c9173058e050483a874f078631649e683711866030405f80e927e6290c5428fff14ed4fce3b588e111b622444128b2d2006307470d877aa2e7469430b84cd0b6211bc4b0894124360a9a1ddc76711c231941dd9132a29b2984521901914ed328e2468a26846b039c90f93f307f208d43a4918f03c245ca11ac5b1046a039c9f983f9011219541e185b31fce328ca0d4f4591da23ac6328b49237a3d14606914ca7e7487c11a85b320ea126c7f394191947184c3a782ab057e328a98aca5f14a22904933c5391679328e8e291f527e646a498a90712662328c95b92670d1611dc0158a1ea62b4fcc8fa93150ef6481c2d2868b26b1328e838933119461e9a98ad1f5262a1deaa0dc8c51186237c8e488c6a833231446188df11ae231c9f8c47727e108d630885b5243e35f411a924b044a3e9c7f384cb0b5213349e5907501021c3a016c02d0809039e043813f01ce16c488f8f10a82f3e9c112805b06d9503e31d82590c6d039e2d9940f17f2475c0738ea79a72453c3b385a591c2236c6328b2d236a46f2073d40f010e021438785b308ba505c2d285b10b6a487c72c8225234a365c7538afd01cd505e2d9845d281e2fe48eb8087010a1c3c2d2921f1cb208948d28d971d4e03441b880c118672fe4619876b11c222448019415855a0c1c737541388ba04fc83a914100fd1176042808708b9503e2d99413010e503c79191f5282a0f0c96b877b11da23ac6328b491e8a16c42da921f181a1dac32a80e3229a0dc415f81e505dd50562d9813f20ea454ca0a874d23ed50563a782bf122d504e0439411833e0272a07c087010a1c3c09f86110b6a487c6be82251f4e4f2a98bd16b262e29c24d8ca8514ee26c4652540d950a1a6c53b5039940e281481c89fca23727b40fc911aa74f27bc53b8ca50612075415693a69947328c62047c7924a259c4d187c6a81707e400d94098dc231aa63ac30b18e9501e0fc89da95672acc50d4fe78c2a3f9a9d2d3a506d9501639c872f04f60a92a01d40314714e169c28680a8074d0c7d689dca7e74fcc517540194a229d4520844d04814ffe34889fe9cb30b1472c53fd94ea290453e8b0317632ec461a53fb8ece30349ac869113f939de1568e76a7f31dec16f9359235d4fde7ae8a16a7eb19643b053f394fa28146ce89eca7e30f3c8fd53e1a17a28a28fdd1fb18814f7e183830f13ad4f6e4f989db275228a2777ceef140130761838c1c9c970b1c16288c51c96222c4638d9d11ad4eee64b86268783096c1e053b7a7764eda635cc6b0ef539be737876aa7b31f3c1b34eeb83f20f0c83343399dd6184435b84c5067246649884eeb8d6e3baa8f6c75123d94c5e51389e514ea4c5c53753cf85721e729baca2f26ea2a0a9d6d16714ed441e15f8619045a4f1c88386fd002204fc1b693ad15f94f360a0874918b24e142d653c78dfe08ac88353c18f9e07a412b8d96a73f) (ReplayFast.packedGroup 6 0xa8c49181e703830b141b341378c9a333c09b863883371cdc071c2a3243d02e60738ed90172038c0e082bf03361bfc13f828506ce0dc432a419b81ce02e40e080e31db2066c13c827d11ae25044d685310e522bf454c924303922ea48f1916715d630ac2be931e975336e45288a8b13da07e49fe49ad81ce3b6407181c10172066c13e894121ca372c13e82bf00b6365c9688259243d25069e391070b62185c57e8d970101235e275873115fa2a646cb80671fc5066e04482a707f60dc40cd845d0cab476432a8a53148629dc96f8a7e8cab459c5758c2b089a4c7c5d488d683370fec57e853103350fee15f8c9b06ce04e40a087cf25a1070607180e71db202e419f81c10db21bfca0083fb1359139e689877c88df1d1c3a1822b1759117611585b108de46ec9e5814108b911be3588cfd08de04e487e845c8383038c0738ed901720cfc32a81c1078609f4a0089ad2006139c394894115d630ac8b3821d1e1a4f6c34890c913fd250604482a7010a42ac4a0867f231e02042fe874b0282365c1b88bb3144227dc6dbcf3521a92ece5d98e29018202fc0748e89195a36da801c9ad0786400c87241c18caa038c04482a701ce3b6405c833f20ea0704273845d280226b45758c2b22ce087447093fb27b508764488c65216a44ca0e0d21f043a0a7c39a828700b6070232ac0e30092039c76c80b9067e50044d68655078609e439890038d0e4e1c5758c2b1e1b36e446f844d226e4f6c47688e1154a40a43bd46558336021483a80ff0b6a17e40728119198d07060e081fe88bb141c4a0808083371cdc14f921e81c702e4073845d01c6066c15f86551e1a0fe483a85b10b6a2bf49ec931a9e1b1c7403e8087054e1c4488385b112822bf403f93b9243d195607380b90336117478685310a5a19541fc800f1fe6004c00890db1c5e438c9c483cf2392231232acafd057e04fc1b685b5243e1f3c112865525a13c3615f8f0d07f241d45f487350b6216d490f8fe384b24c6a786cb17027e0afc8fb419b81ce1174071819b1e1a1c8c58b83f89e1b066c22e83f9030617ec19f80b901ce3b6422e80e3280226b40cd83f9031604fc1e18729243e3c345758c2b22ce113489b88e111da4fe2786c33f2802089433f85fd0e9645241b680c106e238a4510941513ed38a65d98e291d1315f45114e29a82a36de2be89f891bf295c51388df13f92ece51a8a1f13ea237e29c8d6c8337039c76c80b908ba0cfc0cd86d916ee50044d68bb30dfa0fee5758c2b22ce42d44468b090afa34420cdc0e71db202e483a833f280226b40cd88df054a09541298be904920aac1628bb906d62bac61583fb22ce1134348913711c24d62572d331079e4afa4d6ca53148628c453b8a0713de0e1c9ef82ad1c51237e46f852d2589237e19f940120ea1cd4343938715d630ac6e583c105520d9c1b582ab058a0fee6dc85a9117a0fec9b4847111be2b946db90b5089a22346e98b09185a26b2572cfbf070e3a2246fd3310dd64adc6ce8e8887f7249c7f9801311bd0aa66968ae500320044154936883370cfc05c80e71db21174a009075027e504c8bf8aeb18560fec19b80fb0322066c786875e87f73b64a09813f067e50040cf81910b62487c78880e909363c1c3af85ad05560c1425683fb200646047f182fca0070fec7df82fd1b6e3f8e411888f21690fee6dc93310dd6499c1fd4aeba806287a22ec5e30bce4b12071c0e715d6038c1fc8087027e3f8c388845d220e01fc2d8921f15fa4ee27f1c2bf21c214c457e836d206e093c90f40e381ce2bac9f682bf01723b6483a8be91fc62ddc71c8d490dfa372c90f80e323393f8e15f84eb0e622bf49c486d51b9609649684aeb95d6331a744ca211446287c80c8a2695d701240738ed901720cfc3b1875b28022bac1e183f9010e067c0c581190b6216d490f80e50caa4ee467e837104a61cc436c8fbf00812bae3a38aeb17d30a94124825306cd2bae83a874715d61b645bb8be91766438a5f4cd49243e016c63c4bb3924e3fcc7d693d296ef021ca09871095d7438427587310a5a3c4409f8139124e3fcc009801121c6262467e88df9b3a23122d0d0db26ca353a21ccd7122990fee52c8a2313f2295c5758a5e8083010450340b981ce193405c85e30bce0fec71c84390b42018c13c827d173a1cc43618a988b43168409c81570d9e4674036853117662e722d0c2bf19360dbc57e82751739131613c873687f702e42f385e301ce19349f6875b258a0fec03182790be61cda1fdc7470e863b641fd813915ee31847f143fb8b6a3c321ddc7470eb502e6073864d07760fec04483f920ea02e42d885b5243e1b3c4618d49066e0924129935d0eb90fee07383bb07f613142d885b5243e195446144c5817210e63268cc6817301243268ed927da1d6c3a18747256204e405c81ed15ee0464630892306ce018c1fc82790bf21cda1fdcc490d5a3a2424243bb8c9a04fc958875a826f10e423440e78eaa039c4428b4516a204dc05885b30467284c50e8a17091a286a09bc755110a2d145a8833100ca179c2f185d117d24b8c09b91c307f6478c8fa9003224608cc26282890776107a262d1e326ca296c52c868b16bd08ce8e191e323ea1c240ff8371075208cc2628289050e0eee1e183bb0f0113168f1936514b62964345897087f7184426283fb0b42))) (q (ReplayFast.packedGroup 6 0x46940f585d281f7038c05c86f3038201748b582a880bb038c37981c117f203ec02e85e30ba608ac153822901fe1d1c1b781ed06aa2b7c7308581067319cc4e9422981c602e437981c101f601742f185d3045608a434382a9867e1d7c19a81be84530a9c9648abb2349017605c80e30de6070419f90750b6242548288d0b0e8e46943af805d066a1a1c0dfcbf9008e06fc4639204837f2a0c1208445037d070607180b9035719443ad87470e8616c484a8f1103820d9c09c8459124601b49a38e7281c702e407186530a6608a40d5915527da178c7de42298452179c58b41ab8172038c329875b0e8606ac32991d50bc6179c8ac934a8453018c26283f88357318c2d885a31e21038e07181ab05520ce42d98229238a4eb48fa9263076312347d689e88673038c0d582a9017216cc19c92f50b622bf436988c3049e365a19cc5b30ca20afc1d887430e9218548a98379127e05046ba839f03ca4e9491f42a9a76e126c15485b115fa1b5c03393b91fc50aa624d82bf0552186430b91a502824f342f185e70ba6018c13e9385274906ae07181ab07f609b62d88afc8357038c05c86510b6606ac136874307620eec297846309560ce402343bb857e2bf463c86d2876318e431b81e303ca118c94c43398b6212f2136c651057e0de449f826d002a154c0a08f071ae909b62d982bf22a61d3c96e81e3269108a65458a83145e27b453e91b518ce467a0d5c339271104de1d888c707e9038e19f80e307860eec0d585b308ba04dc90241ab81c60eec1e1833f276e2fe422e92051cc214e413684eb0b4206ac7138e1b154a0ab447088250faa17fc11445a18d0e45742fe88df24c61a6c6b68a0089d70cfc90283c307f2021c09f818b0e1e487c11284eb0356389c70d8571195913ae343867f0bfa1d2c8a488df06da0304931869b06e2505450043bb81c60f0c2d9845d09ca126c1dd44e5950a28c450389ef098f0e1c14b81f911e9126e3088aa3055111765458a2f140a27b488493df08730ab41e0c1f918d50eee69d88eb16923ab2154cfa7243d089e7c48a4a826f45ac8fa813703571dec47588ef169222e43b4918124c60e1c724413794ea2a0c5178a051df227b2071c13701c60cfc2d98bf9273e481462c8e610a7209b42e88227035509b69cf862711da481c412848d0453289c89a89fc844f08ac83a82271a160d9c8d2874b099a017434286870db2468a113d075045616c490f805b0b56126c55d822683d714a423f84c722c904de071833f017216cc5fc803d273e481462c8e610a7204dc0d5cdb922d647d469d88ed11de481c3ea88b9055a376209bc1ab01f6174c83a81eb058a342c1168619026e071a0f5c5290bc646940f5847f0c2e351c272921f0db2089412e877b0d0e2f4a113ce59010108763098615010503ee2f3941281c716cc05c865101c603ec10e907522a609b4162822706ce0dbc09b8139078218e210ec0890c2208ac10e8283045209b4153c2c7175d08a61148d0a84db377422c8080843b08ac3088bad058e0872114c2c5026e448210ec22b0c22141c3428ddd086e020207dc6510b66038c01e80fb1c2a1d0c3a39075043a0ce407d91630996139402d9075262508768a9822904da070422c84630c6a087404141c18c76377449181c084db18dc31c84591246392c1b34229845218ec31b92f518c108a622c84631c96020c09b8639043b4cb43694137924644e463040fb802600444c490e3001e249c7f9830700360f3c15680e783f25022071c5e7027e504c83a9153243e126c928940e81731d5407380b9110a2d145a88229016248b205cc0b901c60afc29a839706620bac07d813702ae1f3c1b641378092169207dd2ff0a69038e05c80e71db20cfc07d83e707ca038c024940111ae16845d481370dfa4e1c4a041379b7213ac15386eb1f11038e32692e304da038c8ac8d4881f7039c76c80b901f602147ba813726fe2ea410e86d90dfe36e427582a79b721ca454c90b5111a2c245df8d10843b039c05c80fb026e02240428f751db22ea49bf82a705420eec22e8db905521a1c275936b0dd610e410e81ef050f084414344398e5236e421c8a99176242d2275ca611486281c23b93a68873296480c8a6e85530a8439a853105510eee15084eb0e6e0aa62fc9398826f0a843268137173a09fc84a83ba81f7039c76c80b9067e03ec36c82a90092500446b865516ee168437e89ad0e3a1c942d890950846069c036936b17de08445d4821d08712ea64fb82ad175108766dc821d0e52229c5d9866c97df4d3c8e64bb39b721a4454cca5713fa14e41568b3c935b039c76c80fb01720aa402488d70caa2ddc2d086fd1b720cfca0086d901c6352434393a126d626b4453866d04220eee1dd8366935b36e4632898527ae453410ec21d0e51261652b8a3924f22792394c9ad13e90aa632689850e22038c5ce8d49212a348436740fb81ce3b6405c813700921ca46dc88d70caa41d407d8d030b4225043438dcb055216c484a836705560b1404184c726d222f42388ba915324e9a5d4ca4514664cbc5244a999b7226b454c8a57261e499a54cd36b0dd62fba4d6ca3b14724ea44ee49418a5a4e4246bced30bce2302394c0490b62425482885a50e961d3432a8d59282616820cdc52d033519562f185e70b4104de326819b0a6242548ac8731026e) (q (ReplayFast.packedGroup 6 0x318e25f89310b5e293c53d85b3150e297463182b705720cfc4b98cf70b6612fc53d8a87067e29744d789731262333a67bc68b0db6238c45493391172238463291d31a8a3e8c8734ccf9a4a35d430183890f7220143cb84790db61a2c646889918ca229445b933904724a72631c6070a721a2c80847df82d6052472a45ef897e09b492785ef14320ad42d78a7b149e297429c8607117e22643ef8a2d256a4f0a3efc7df097e09b492785ef14320ad42d78a4f14ba14e453d88bf1046179461889d1033e43c491747df897e09b492785ef14320ad42d985af149e297429c8a7b0c0e1f544708a87150248948ab44bf8fbe318c2f28d0101fa12fc6df8ccf0c0e423448389e0897f34046678c63141e344c51184bf14b642343458cf713c1333e63185e51a0203f46678d511b7f1c040cd4d518afe181c2d78a4d0db63542667cc630bca340468985af0eca4f546674d018b5e09b42f28dbf1c42291486d8a23244a1624680937b146938861368dbf0b5e4a4c2bf85e50b5e353c9128d010b064dec5194dd98afe37626edd0db1eaa288a6eccd4f1eaa28826dfcd1318c609b42d785e50eca0ff46678dbf148a283c1bb83c5208e0c4c4228405032616248788a349b7f16bc2f2876507fa333c2bf8d4f1a02160c0cf90f11465318e3ef826d1a2616bc63185ef1b7e3a1c25fc4bf0a5a1c04397873704aa487a6dfc5af242931e634b86990f79318e2f285af0d16318c63c83e91e921e4436c8dab8b621e9c84a88e306ce22a46cbc211267131e63898765258e31e2462c013001e00444624d758d421d9a6acc0f70601325e3618c9704a21cd2689c5b3236517be2f283f1027e17bc788874522bd135614b81f51caa101a136c5e50b5e344c13684d5149e29ec52e8a190a72181c15a899911b6356454090b316aa28b26acc2b51ea227aa26ac5af0bca344c13680fd09aa35646ba90b31c9935d63b28ccf0e061e4413c87370a6645426acca45149a1c0c3c882790b061cdc2998a3289ab16bc90b85e51a261d942d7826d0e26333c1f587910db2356426a88990afe34426acc5af0c0e1b646a8c90713bd351e3ab857f18c109b62d78d130bca0fbc3c787910e8e1c0c13f836706e2351c5278a7b14ba2a0429c8d250c0e236c4cc82ad04da280a6a3c5e507de1e4413f878f0e8e0d9c9d085e507de1e443818d130b5e3a1c2f283ef0f2209fc3c7874706ce16bc90b83710b5e34944708b7504da4eca689c5b323662a1a681d06d141933d691089f0999f333c8568a0e999f15fc63c4c978e86482a63cca51149628845268c638d160c4c6484adfa4324b42065cdbf01950d2e1578373069508be26587430e8a3d1c3428adf002a08ba61fc6e5187d318618689f89543092c118468fa3a62a8214ac2950d1e1c5a61fc1fd1f690a4e34782930e2d30ae1e28a1497df15fc4af4bed81a20cf25e3c6e51f690a1e144828697772914526852714652ece151873097630b5c4eb4baf90463f225d6c9871c42260a5d4d3d114252dde4f6869b13d12d4602d9076968b2e5c53a4adf810e132c8054a999f422a3c5014a9383c63c0a4d6c3ef2739250653e860114e9237e1f587070f21237681e924e91af079470240279d02009c82648c794b228ec93c89e6918729d45028f3913d9221653d8a730d222a1a3b8c387102d1dbe15f82c9073e092c1b64729863626ea392c38728291b5e2ff82ad185a07549f446558b0a28f22d5c9271b5641822d2c0d30ad101f606e833320d60ccc549807d0ec1168e46e88228b431a6c67a44eb80b609645dd44c59382288c50f89db093711dc0fc831501e23d9c61643fb9412285c4ec8a15143643b44f843f5a7c628821ddc82518390d5664b87788553045c02342a7889a3d1211acdc121b108ce11286b30cfd08a60348d50843b27844108a5883c308841b641c39462376c4f740b9855a27f2032c3cf18d5017602e85e500ca417c1f887510f16080436c8f310b6602e43ad875f0ca2194c0e085290e0a17ec36685b500fa026408b84a283830fc41f7916f2182004c9e9800f1f16249c00d81bf8bfe1a6c79640b980ba179403285b30ea21e2c36c905f07e20fbc05c81bf1e4217b45e391ed1c5e45bc00993d3001e3e2c93a88c4837f017405c87511d4d038e8b58db90ede30fc98b40b980ba038c7ef80b881c701742f2806520be0fc41f787510f1606ac71c851501c616c42da921f0aa6230a0d5c33315fd02e602e85e501720192071c5ad02820d8410e874e817317942d9905f07de1d44798878b0eb6490401e80b9243e038c3a4919903c24cb2071c5151fce16b40a0821d243502e61f883ef078626248b790c10026003c7c58927098e006a058d263230101763aa80b900ba22140328b4516a2178c19885b317da2ae4058823280bb02e4071805d0726461c329853306624bbc2f1901b244606aa02ec0e30172017415f8535072e0cc48f490d71572109c17587cf0352055c1b6405d81c616cc05c833f00ba0f9c1f281c10ba6178c29485fb2446487c0d4875f0e8606fc3438fa722d507061f283e707862ae418281c10bc6408c9b890e30022003c49382ad281507061f283e70786488c29482350026004400791fe81f737047f7405d81c602e437981c100ba1b3438490750b62425407d87430e8e3c441b3813f0272070c0368771269a) (ReplayFast.packedGroup 6 0xe401f857d1c5e3db402e89a103f23c543b8c5d518d9158e3298f1886570cac008800f00262bbc00d924f0072360486d857f0b0e236445d854b1342036c2b190e30baa1b843bc88ed16ea1d5c182830d023a03744c440db81b6069408c4563a49e004400780130656436c2bf88d90b0e22ec01c803f1276152c3a68d81028a158c25185c31f161dc42fc81188ee3030406e8989061a0ab440b877106e232ec7f983e906d10cae927832b0022003c0098aef003600fc01c8d8121b624ec2bf858711b222ec71d898917ce1d5c0d488cd11a6249c08c888f170e227406080db11160ab425182d90a5e07240ea806d27a638148cf88c49c77004c008800f01ba170c2b48f8b08ca32ac4564be79fe6493c86d80110026003c2bf88d906561d5c4668b4917cd23462e188d097cf170c6068f8a9117111423288ad03aa3dca195c0110026003c01c8d81060a222c7f9831f0656262445d811d21b603748f2488b8022004c007888b060a0044009800f007236041968be711752bbe92780110026003c8f38e3b249e01840088013001e00fc01c8aef1276392629984a295df2bbc45d858721b52bbe4d084450022004c00780391b02170c2b38f8b023204740d4830521b624ec7f985410c9e22b43ab8ca90bfe23341b88387111e21ec4c48b2305562bba71dd24f12760044009800f007e00e478c4dfb8e861ae4827460d8a86183443d4adb81ea2b6c32586490dca37ea71cc1670b9d38b671d8d8a9c53011c2554e2383523b4c8f94dff856a388c71485811bfe277a714cdff1375388e6ff89e088d71d1c2354e219ee2021c6c68e198bf6058404c4ddb8ca214cc8aa8ab901120cc478290e10a3212a26ecc4b30dda19aa6dfc05b02ce185c31e84ed086e445c0364dbb88be016c31e4dad831a047a6d5cef1197136467118d71804e2aea6a8c36d06ce061c0314cfb87860d9c5a54abb99f62aec5224b4b9b5a2d2c92f4d4f9b2247bc1804d479ae22a2a689ca6314d61a445324cc5998a2952681c3cf144933ee55d8cfa88eb07e423a86e30c9534067838ffb06d133de3b3876b09b2053484143bb97920f3c1dd88ec83c30b140f045a58a9e1692679cf0b14d9336634e8fae999f1af46734cb78bda275264bc1f91f91318e0ea869b1de108fe2398475153d0416156888d112a2ab4401881f1f92082c08282d884072c0438b8fc7047e080c86f43a58ee60e946734c618c1e21ea622d0a11cb530be62788e71551065e20184050516065a5f6c06d0d9233ca5e8c74b0e9a110a597ca6315e712345334061804e018256cc57f12f92aee29d853914a925f67308a6091bf005c07f4325864a0acc7f248dd8a1e146c2fd48c98ca241ba3c1c0df0666058409045ed8b0a29822f2c2a504ea09e41b3451d8a7629b225fc77305b7171c4dc42999ad22f44960426d8aae0172045c387052e022c201422f870e0f3c60690c91c322392103cf35188907ae5088fd713f5066e3088d7d0c7a07940f1906302df138c036403b8076066c0b78bfb150d05be0cd803b0b5e2fec8c5416d82de05b417e419b833600ec1fe85d1004e16442d98a8b14fa2a0c53a86dd18963af4300868916e223b447588ef16be224445288b90c423d945788715040e08fc27a8e5d04c20a6201dc03b033716cc543403b8ba2009c01d81eb033500ee5428a2b23ea00ea0f5c5d10b7207ac90492b311d907ae013907283372a2c5438a7d145e0c4c36e8b708077017c5979064804f16bc02e85e5033607ac25f80270bca066c2d7826d045e0b6c50185b10e8e1d0c8db88df0076493a25fc0270b6608bc50c8a87145a411c4118cb684db009c2f2819b1b761e2c3c787070df6493c1f885b324e508be013819b15b22372013c19b0bca009c0f5c0890e0a09b4117878a804f066c01385e503d603f42d78e870df61e2c3a1921f0d6625f4398419184aa096c2114027833616bc2d985e503d616446898027097e1d0c3a385b111be14742f687850f06468490f82370076351c80a81690db2197c2c888cd11a62d2441788b9113a39a42bf891d18c227e468d8d0f06fa205c69587e1100a38b41a8403b8bca487c0d088df0b5e432c211842104a2092412a929b065e447455d803b02ae06423c1c19b0b5e16cc25f85ed0f0a17942c881eb004e237c2d88d4f034223243ab8b7511c21e0a464c3051d6e38223c1c19b0b5e12fc2f281eb01fa487c689851d0e861e0c3b38cab13ee1a1c52485ef83ca18e22f6c5e50b2216bc0f585b3004e237c9e192148a3b16bc0f592ca897f16442d781eb0b6612fc0138ff71bb2376a25fc5b303d60ff42d78591004d09b626587050bca2bcc8cc921f0b5a3ca49da41b380261472013c65f23164a546818027056a4a8a013c3130eae23543d788cb155a2334417826d06ee0f140138cd9185e4e3c1a6834f036602a4405426da546340a0f5c5af15b240f490a419b8bca12fc2f78c6315021c043c881eb01fa066c76d41eb8bca17bc25f8c6315021c043c883c30b5e293c2f68ccb0a721d0c296808714f609b41f4921f145a325c01e89eb21c2196c0fc830f03d6333c1568a0317da077c9e088c897db01ac99682c91e962fb44644ccf917e4e6a631c5af097e293c52e853914f616cc543868b0c0e318c50c82b52021318e25f8a7b0b662a1c34586db18c628b41f48f491b55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0c69e4fe3857e0b0c831843700fd3f7e19990ce9b8f18443568dc69faf108421382790135025e0b28331012d39ce30886b51632059c03682571b7e39ca103c4e309da081a5f6c65117d93f1e2f5800e858f0b1c03f4fbd8c2218dc31c85a71246210428a867e838728c41c386870d5a35f45428aa511ca1ebc0e183c31a1605660ac91408dff1bf437f800e9c0f381c3b34f4d8dc63d3438a481d908e238482686031039249e04389269f5f27ec4f98a0713f23eae2ea903a97970c241568c7d17962b327d3c2bf06d93e761be8cc898a30ad46284f258a82297a734c67f0a2a1a0a5ccd2fd17912d7e5b38b911e3d21861c38f9c85cb1d2457e82e5047313b42b4411d8666037408e40ad8bfe1124227802518ca14ec5c986e117321f549c58779036a23ac477884f114a22e476485971cd202b427e879d1012218425c868916be2bc4602823884073c9434f82029f430b6c5c642d3912221c43ea8b0305a615821fcc36d06ce061c1fc4f8b8dc221fa1fbc3f70ee53e261f883ef001d3dd61b4934702b601b263ac2ad18e902c61c380b09ee728c44f78cdd14393db611693aa87b71bdc1ed877a9bc318246f04f4987da0fac0074497892e2a1a749ce93139d3b46768917a9e8f161451f4f458c7218dc0f2846700d93c8624185f309453c6612c81e89e1b1d9c54546258c4a2492785c74705d13c0e1f383668aa70f9c00745518aa6154403f4ef18dba2a0276fc95f1336247452f8a61141e296c7668a549da70dc41ff4ebda12a0f9c2114eb793ae364c0fc8af89d5b28247d889d89d43271c51a8e8f8b162912744c24901353a1692a89e89d031cec01b80330af5397e15a8a0e921f0ad438a87170a46347487d890f153939565968aad1aca15d46de4e4b856e0ae43ce8e3b896a165a6d7c53b2021174e6138ad70ba5242e0e7800312160b540a98dae9c5f00cc01a8fc89c0b1de4139877c86a3201c3cc812d06a1373e2a08b3c9b0b1d446c0cf551fee34660078ce98bd23fe266bc3a50d9317243644ccfa7da037498390689977232470a4bc18eea348a5d4c63709da2f725c6c5c91a612b7e5128e8513c511063408ac30e6a110429684ce934320943ea85ff1751262633f86810b8e185c267493b9db61e3428d878e924f02241fc48d1889a270a45dc089099d020e45d8083118b16e402e48bb87461dcc27888ad057e00541258d3100da3bf405990788497019c0b28ab681070e8c3b984f1115a0afc5c6824f19d201b456f816503762ada040c2bf07460ccc76f82e905d6017406c80d11176092c03684f10ee501fe041808100fe003a45dc2bf0746426c7b548ad857e0e8c3b98b190d921b2c0ad921903c64442445ca351386160451943b387661dca43ecd19149120e634b8766903b35d43dd481785b20b540a982471071174e18b8e8e8b5707e4195cbab0dea140c32542078d6a184472f41b391962ab40fc831711a62274323873d05fe0bec0bc86090c9639e45a9858301e203d458287971d4238fa061cccf074902ae2cd84d90ecd00fe0fc877b18d600e6476873d1f5500be1578541025a03b40618d850f862072009c2af217100461568206801f00fc45d802f0366003c00880130656436c01c8ff30156438c3a890c7196a2c1c717864d124e26240fc8477115a2e540ea85ff1132228444788030c46124c8804039807e22ec007801100260cac01c88c081570cac055803f11760ccc4c482ad124e0c147f983cf001e0044009881703f20bec41290c911a102ae7f9803f1176205c0098011001e02ac468403f805e06cc007801100260cac86d803f007216142b18e2e8157205c0098011001e00e46c0811d01ba03043928988805f02ac0178e2f0656004c008800f00721d7c3a890e321b611dc3708585117623047f983cf19ae33b2055c02f1c5e0cac40b80130022003c01c80ab0ea2438c86d86e10b0a22ec46083330b863fcc4c4892725e23e2a055c8170026004400788d1065600bc71790db0b0a22ec1998989102e0cac0178e2f001e004400990db0b0a22ec6d38ff3070e249c14b82ad1b0200e406d871308ee07e42d58ea711ea16bc1e189a1028a15047fe88c5093a18446be863d08ce21047ff806c805f1c4c2e9832b002600440078e15115a249c4458f8b234a2f04055832b00260044007887d005e3f2c4c48f7f156902ae49d88bb11163e2c38980ab0ba60cac70a80130022003c8d288ad1782436c2ff8927060a3fcc0fc80f11e5a1b643c683c317cf0c04577ccb1104524ee38980ab0ba60cac70a888b1f162f0449380130022003c456887d005e369c1998ff313121f2c55a488b8b86205a2e9c817065623243a885c30ba502ae389832b102e004c008800f11b222b44458ff3124e2bfc2e980ab0b723aac4c489a1118a436c15685411de9222e0098011001e0cac40b88d9115a249c445930921c52366464893e91172bfc195481786560044009800f007e00e46c088d921b615f42c08e2f1176158c00d8817023e452c0c981a91fe601740d58927052e2684871830f0baa0f3c5e48dcf080d205e008800f002600e401f832b11b2436c2be8e2f0ac6006c2c088bb060a0cd41998ff31312249c1568297102e194445681d503f217fc104855d0ff9205e19580110026003c46c90db0b0222ec1998989055a249c19a8ff3060a) (q (ReplayFast.packedGroup 6 0x23ac44c88230ffa07e418487df0eee0cac74b8ea286f3038c19a83fd12de0de41568aff150a27a455c830914e2296c2ff81d50a821d0443d8d43103e4204458c1f90ffa208c44c88eb04123a5c3bb832b05351f7e0fc83091d65025e04b90be8f270e5c44491e921ae109a1bcc0e306f216e63288dc086f3038c19a8aff150a296c2ea8a0113d207e453885ff224a025c5418793260a0afc1cb8d370b220de43e78f5f0b711e4e15a83d91eee296a2dcc3971f4e3c0c0a243799dc60bb450b80dd1b4614ec52640e393d23ae453885b914560de41e583cd078632140138a670fbe1d440fc8c4514020ccc15f80e3149a14ec3c9876b06e24f6417447938bfe0f0c0138a670eea26ac4b7892d11c2236c63287d510963ed45ca86d90a0a1e4c3d287a90ba222c472586f89d733ae464243798b7232144f481f914560de450083871baa208c5c38c8b03aa29c475cc65119690de60d58c8481c70ccc15f83790eca396c06e837115fa253417684f109c607247a780e2990b27a40fc8a2b0fbe16e45429071190a19446ce8a0106660de425e88d90e86118c52d805d0c6e299c3438faa9b3b3cd46ea4c85925a26ac51589e9150a41c45388fad0dee07e41878a5b18b222cc5334c598bfe04347bb88ed056e0ae44128c6506024f745ca4c45861e31623efc7df150a06ac65a865116851f7e2dc8a2b142e0ddc0808a1714560f244f489ab12de4fdc15a830f03f231ac41188250dea1bdc4178847069e1f7c20245b98b72296a570ca8520e2189c365cc69159916e654185b9140202063658a710bfe020450b83331e364fdc4118c4515c116e651582cb0b72451c15689e903f2321445f8a79040e030c5a14c85860e0ab441188991e760bfc78a8573172a29c22dcccbb059628ac4f485b91686299c2a085cd14f232146ce87511509173684785cd1a61134615681d5133213426a1c2ad1d7132861f4842098b30e1c1568ca0974f2e9c16a44e7a1920e1c6a140b198b202c427350d193e60f3c50350c1965a2f5a85cc3e90de5321620b8a2b140227a453c93df055a22fc0fc8d9d0c0e208c44c8a85159a321432350b593ae3d444ff50ad93e60ab48564281850200f2856c9db1ea228a2032c6e100c900fe4f989d7140e389c1e7803ea1570ab4117c31b045d428618d8aa7070e318c4705093a04228ba04cd11f013139964228e6499eb280467a89d725a627f219cc33913a925c6351838912e11ca684989c10e5226f2849d09306420c744ed509393e60c9c4eb409d8b9626fa04cc09d206e0262569c9c913862b4c4e5504f8e0a1c1c0074fcda5022732765ca4d13be3d4452549b98966424a362c9e30baa27ba20bc6c5209e26e420b865300923f34765504f8d8a413c4dc8653082e292451989df144217fc52284771e6e3b6450646c5a09e1b144dc8653082e300c5248a3313be29142ff8477185a226476c8933173e405468a509b93ba4f9c4f0449b893627e2848c58514ad413e4dc8653209e4d9a83dd07b13b9413e82781a9066a3fba841c3c518a1413e4dc8653209e1b1420b8ed9173e40f2827cb9f209d41ee2c589baa0f3162c4de504f9db21b1420b904e8d8b23143628abaa0ef28dc29d8a32a0eb298c29d8a48a0df278c29d89de8d8b26e43298049082e300c3628fcd92a23f32362c9b90ca6105c8488c03118a41ac5118a57146a27845078cdd09161b144fc506b8e7e1cec2a08a3713c6126c4e45061946e16144e4505f94c215045365051a792294a220c24d04a61102245c827113a2d4c411888f0bfe07e461681d52202122c5914fcd8b863b644628abb1372194c20b8fcd207a413e2be9042a08f281c53b8a1d1462004c4f7504394ae283c4fc8a230026278281eca3913ea282c4ee8013143d3f365248a0d13be27dc0098a209d9726e432985c31d422ff69b291c297e7021c0428710976328941e48a10817f02fc03f49b993721b1c357841717e52ea63c6818f0f152ac61f684228a3b147452949b98b8e1d6c3a8877302ce105c03689b916720e9c1298b4b202a1ce439886d90b8616cc2998abb0ec60c1402086bf11da1e044d085ff0e8221ec4158899184221d493b49a19d96298a35fd0151341114680a8acd1761105e32686bf08a22ac43a1875d0ee6059c129841700da13a4a024ab18d7e19345d444518d7e193439c845117fa2f72228c64d08a1218e3a88fcc83a71a2462788b716ea3ec48758a0303a622cc4fd41d3a1d6218c1e883d31296261c3448c4f116a22945788f6509662a744038ab103a6073410c48b38b5e0172431c689189e22cc59682de89ff13fc10c880d10c601e42ed9054a06f058404e502987da003a811c64f26a5402e278825919fa1b3c36a500384aa339a7fdc2a107d610927fccb49109e1dac2cc837102460daa7f9c9e70d2227927bac4f100b63dd27f7cfef19cd2f3e5e789e69fdf0ebc82141b58c1621ec0da864891a323444e24fe38dba327a74cc2c11fc539ce18a83c0962313d474c43f7820206621dac3b507ed025e1d68b111a621af404b4207840e39ca7efcc6718e52fb647885968d9719441bc87430e8e1b2c5f683b51fbd37fe6aa8dfe854b0a9439948ad85820b0c03f419b85b61b22004c8ad0d6a2c64004816703351b26364877281ab035403f46cb8d9617ba7e3c5e91f8d3f9e2ea87809fcb) (ReplayFast.packedGroup 6 0x9c5088a0d0a76285c50a8f5113b126265c6802719ce1724126898917161d0c0054441804e1abc37d85c919ce171c2208b8c9073194c378ca0f196a175450e41718c0620e43dc81710de21dea6b1c5af142135569c6932099df0f4c6774d198dd20f443bd4c878566031416c473b8e761cfc2ae4be79afa3d1258ac6db26712b6e06b874e89ab0c3c26a420381ee2b6a0cbc327032d015e02b820295d71dd49dd4ad587fa321a04bc417012d041618a810495671dd457549518eea189a445c73d1d1521862ff8f4c8a9f17fc796431d863a21822a6c6071bb103961608be681af1534072407f81ae01fa09ac13500fd04ee09d807e81a7034c03f40d181a201fa0a0c14100fd02d605a807e817b02f403f40b7816e01fa072c54f00fd02ce059807e813f027c03f4017802e03920a2c0170289005600a814481ff005407f4379864e3c7a0e1ca8b22121f343bd41a38baa32520aec2c5177905662c28a5e823b27ec2e58a1081cf006c4e7409d81ce278a045c08b11161ad40ae8d7d0d5a1a1c04e811d140e27bc15683090ece39d4566411d813a17148d186e10dad02765458a0513da44240e1408b823a02744a883c30116222c0ae8aa30d7235f435b86b50d5a1a1c0ac9095034e108c04d827518a505661e18e39034e108c04d8089206e174456a8ab306f1047604e80490786022c6be81a3066a10840b18ed6813b022c3288dc10ca225441e1808b111605743568e15023a41443b18041013a1604852411d8e8e35f435b8611212a342c1b48ddd026a0472045c6b51546222c0ae8d7d0d5a1a1c0ac85c50115122643f8477194d070e15683090781022e0de808b1a321f3458a86e1079e276c50f876703f23844470848924390566356888b0d6a05745518d7d0d0e17140ac8445037a070c68ccd190f9b1f345454d19a1a22c5437083cf1442254c48889db1a321d9c1ef82ad03f20c2464a90111c2223843058609092221c441287990ac202847e44b1592f624e44db8a0713de28c428e8a53055a1c941e6802b0796404406286e31bf9070e35686b502ba222c6be85c5037a2a8c343808b88ba2c547d789ef14624f7c04541bd9ac62a0a0acc6870d5a1ad40ae888b1afa17146aa86510c22377431d81bd0376056422e81c31ac7006c50089cf145639dc52641c38d5a1ad40ae888b1afa1a1c6aa86110ca2377431d81bd0376070c0acc3c302b233ea0e1c6870d5a1ad45518d5508ba2c547d78a3127be070a6aad1432606169493f876911b61b848604d19944a14ec5104ce9a25e003a645c7511fee1e2c3c787052051222e5708bc11b0a1d445518d7d0d6e1ab4308893b1116069470a8049206e3f1c2f5878902ca09f4342811911be133a445c15d1b0a1d4448b415d9afa1ad4356815d0c620afc6c281ab0b8a32d4328888b2382321e5f88a5a990b35544e0831513b531a614b8e2c97e3297c50789e11e02288a570c75117820fc41f78d188c6335f4570863124312f9e0f181c697831d446d2878d0e0e3f1a570ccb502b9142e6c68f7082bf2fc46ae807e82bb057c0ae82bf0d6e12f40238afd15461ae46be86b50d5a1a1c2e28bc1078633ec64d822b0e1604cc00782c90c6a18c42858f231a062b845f1c5d51ac52b865e090710dc2189c47588ef169222e41fa8c4f15c12f069b68b15151628c44f789d514c203c40fc8d5517cd2c56370877b11d623bc5a488b90ece4dd2570c76713d9057e0ae82bf0d6e2bf46be86ad066214d40af807c95672f4c94549518b8a35f20aec6b50d5a1a1c55986b721960cc44a886b91afa1ab458a863105e205747eb4ad59516286c4f689d324920ad48848e7295672d2c98185a50ece468c47088250dc24fda4a8c6b51afa1ab434387450e8e016c0b2921905d618d41988b4b26062fd436b85a50f071b848d1407d884e01f421046d780364db22d2cab318d2428a1bcca1d14a627544f78a070642031c7ee42c784460354175409d813a26f2162c2c5058d047622c807e80fb09e486b401b8036293403e8be31479006e00d85af14cd006e08e8a0106f228ac18382ad00362f042d28a8480371b5c542801b00fa1964317801b0ea227a42c8811d14020ab403e8a3d20d21e0c53c8a5b11f311dc2a088f88f0733a442092651f8e504400746d786f20474515877514020c1c15685a594b6175457089e886f301f4161c04903030cd41bc401b8036170c541401b80fa01242d2811d140228f40c082c3018215a46438a5b0e9214dc2a6833508ee006c51583870dae236c40a876d15aa322a36bca2b13d207e41568b09155a266432593f71baa181c36c83c30a0e29e2161c11d140227a418481f900fa0ab416187511ec628ac1c382d71036205444e8aad1baa0f0c3c686d925f2192a1bcc1a9118236b471142c3823a2804542872514560cd478d89e9061201f402482ad252239bc4608ed31c45060608e8a0113d201f451e8a710cb20c243ad874514b611dc36b411d80fa038e06e833300921e0c64c811d0302038c07f89510586119c72d917d05d9038e08e8333193206042d280fe80fb038c1bc8a6700ba0cd446c8a7100fa28042a58c8513d2379615685ff06123792642c0e306f2299c02e807d14020ab4642407d866a41fc03e80dd07524f12642c0e3066a0de4533805d11b229c40138a85090e04044d5896f13d2))) (q (ReplayFast.packedGroup 6 0x26f26a7cebb147534e62c28a3899a307e48414c69a6763f1c6d24ae594020fac63489f2837f27e4389861d13e21d9481c8ea9004e2b844fd8d890a82275c4f8802713f61d440df89f307d23cc443192eb0ba23f1c13f8ff911312ac62e589f291cf239c43f498d8eca02ec4428d63131a334406d925915ca2ac46228ff295cb1d9405d88851ac626345728d4f1a72194c9f64d638eca02ec4428d3915ca353c08080db15df194c2998a0b808e388205dc0bb0b0e2bba05dc98d1ad21d9406d92591ac623345a480bb181a2ac205dc0dd0eca34e45728d4f0a66036c6b188d3113a2d4c4668b4914163fcc6dc8687195202ec1b882bf05de072463981f90db2082414487349ac7282c3ab42718c9209c4322402d87a600b2572c76515ca22142c18aee95cb2b945774d479f061daa689c91f04152b963b28ae51166344a572c76508ee36e42a08ff3185a161444c889d131a23bc5728d4710f61d441568b0715612b9606d8ae50219036e69c876501b622146fe8d631baa406c34891d11a9d37f63b28e231a8e34e406d888507fa36e43898dd50d221a9c2b5896b131a3fcc5058dfd1cef0ab40ea88b110f614dc6f24e239c461d9406d8e771109388e3b280db1ec6221206dcd391b721a1c3b28ff314161d5c469889d1c46353c29980db1c3a1b6463940db81b62634834858d1ac53ace34c8d0d05be3b846204e2381b6163c4c640db9a7206a475c8d6301b64dec83482a31c461d5469c86870eca282c32d8ca90e6235241b882850845388e3b28eb91ac634e406d904b0a5a41a415190b3001e253c1b88e2281b734e43aa868701b63f1c1508eb281b71a1c69c85d11d72358c3aa87651a8e282c5b886d901b6387483440db8a6214cc296865b00921cc415182a100da003c0c680da9d7315fc5774eb399aa1c0c751c5330cb61cc2745cb5d001d37f66fe8ab09cef34e44c690c71a9e16145774e7399a63f1c3c5472783421c9c2988ebc9c9709e40074d498e6235243884e2d9b721f52711ca0b195137f61988aef072616146a74dd599a234e4023898d0d0e2bbc2c28d4f0ca614cc2b180fb0a321cba668c7551fe607e43b2888514de37546688335066602e48b388bf1a8e009c6898ddb8a82295a6eac765110a334444c88231b720cd41998a27267e2ac436c930f1fca3752668c765110a34e43b2875f0ea2351c2b5916698c30adc6304a0b99a2282c44283171fe535a6577857f1ac52bbe52c869114ad282e5778a0b0ad645aa6b1ca4b0d2229226a7ca3b0d2228e2668c9ed19a20c245024cd193da2bbc505916b062e22148c380e323b12eae2fb8cd495df2bbc4f6830f145d2d8e9138a5095df3fcc577830f144d2bbe7f98691061e28a2558d3ff13f9282e50589ed062a274a505cff3062a26364e686911395262e7e38790929f06845584839a09633547e346f18d8624f2084cbab0dea0422186c30d055a3a5a268c5db1f750fee2ff888f169221ec5b382cf859e1da216dcd5f00fd0b0e2ee8b6285332b3439e8c7281030fec04082db0ca2370416d80810ca20b0c02e8a110de20b6c0408a090532276418781f90ca232d450e86e1179200e4032429981020b6c161805d1422285c20b883914360fec8639187143a376c14c43fb8586334216dca0b141e2634161c4d113b20b6c50b89f107f6287447a8a09129e020419a88d9058523d63708dfc87f7276416d8a1703f202044a78f6311ea285436d8d8d07f523d650b8a09052e27c46bc8a1b24fe23d41e18bc0929f020465d913c85b702043268cb505b627c4268c0811976283c50580e322750b6e20b8a1b010219344ec81f905b6283c6e089bf0b0a32ec50542db94122d2c6ce42358c2601fa040c2350ea2020450989d9129e170c50d84d114122e244f882db201d13464a789bf046a283c26890c70b0a282a268c9d903f20ff40408235129e170c50d8aff060a285c80484d117820f0c5778d4e929f020411a8a1313b23d8c0d58a0913e231142e18a1a8ad7461c16142db861207e450789bf23de16147e48a0b10462de43a28de4846b284c4ec8081141e0b6c2ff856b11da08d450584770b0a30b44df88991142038c447880313e240343ef84930c4508d616d8081141e28745098235169604346b142358ca61d8c182853303f2283c486898b230e08d477b91ef08e227c480a926d1f9115ae0fc85ff18ca2e542b7857308ee15ac4a78a0b0faa0e4c1989014929f07e450e8a09169635a418793ea85b74c1450d85c3010104f65c48331217d02066688a0f1426283402e8a1105b628742be8a0b0baa388c504853b0bfe2e644f88333129e286c20b813d0101253e1c9930485b748b416d8a1b129e1d445c48b79201d253e57f8a09141a0b6c50d922d0ea2284c2ff898b129e0c145bc8a172012204c4ec8c0909a20a5c47088e5089e11245e08891104a1ebc1e18b0102a22b3415c891e89a3282450a86db14261a242a789d885b7284c506805d142214ec2ff8d8d12662e34504837113b2134416d89f09c47284429d922b143a284c2ff8335230e285c98286e114361d7c04b901518de2762321c73d0c860bfa6fec31b055a0f3c1e0473b839e1cec61e4dad9a8627626c6cd8d1b5a283a6ecc2ad213936b650c85c312b9363620b85c3141a36b44f881ab137e36342c08e5e9b5b170c20b82ad1b1b) (q (ReplayFast.packedGroup 6 0x26ec09680ed0f8500be00580171f8e1d443af83051ec62e24383827f04f61c0c3c485eb0db20a2c013877522d61b3405e9015005e02d44fc40bd808e36e405e874d05560b14089810f00d2069c9cc410f828a0384942836b0a5e11541b884a30ad211c46c887d31332227446d876d168902f61b3836f0736051400a80bd0c3502d64cd895f14b2296c52f89e116662ad200bc00b0ea2005c645875f16f21e3c91185291fe9005e0058da5050a0f0c08787510eea32d43af8b79060a070435e820119c62e341f9833706e2060c2fd85c90b86127c6c881190182005c7e780b5016e1d3c2fe901510f62664411881508a108066d2800b050a070435e875116f21d7c14580270eea2b841f883a50b863fd46dc833704021a1c6c8852911ba045c67385c7094643147c084450e9e0aac6e941c18ea22de43af8da500161b64145834f067e2b840e083f11b7214a446e85191c32045c583801b094611146048240869f1d443af830516f2002c6d282850db20a2c04083f3030617ec28f811107ee2c1c00d927f0b41044651789ed0bfe3ac2087c00b0ea2043c3c782852489043e0058751010e14a446e8e1902221d7a005c10f00161d443af8305196a06ac5c48b4f0516009c1a74379804e2aec2e18a5f0a8229aa1a7c081056a17fc32c84c5082e0f1425b87cb04fb0ddc1e285ff056a07e45668cd11046209c835888f105e2d4c52a8a351336257c4e3844b069e151c2a48043024e344a087cd3d00160a2c3a88b4f01020ad41e1875f060a2de401385ff021e299c073870d14b5043e2ff8751169e020415a8b890ebe2de40d5830507ee2b9c7e3827d1db60f0c78280270d1e20240fc8acd104e20945a9889d108e2e542388fa1145e297c4e9829706f231742c081c914a2043c20083710be6128c6ad8841115a1a14177861900fd20263a8875f060a06ac01387ca8d1f020415a80270d1e1f2e4f189bb13c21c362a08f7a8d1f020415a8027159a209c44e919f14ca29644e68a7d0a8216042e18eca87ef009c04083f7078649c45e083c50a03276c5128a23145215040e243f787ee276c5128a2303f215042ff8c5087ef1d9456a80db04e2299c4f485410bfe3342138c69b1f25036e1bb88e111ca20943d793f708060a5c61d89ba8017002c3a8875f060a32d46348b4f01020a2c01385ff04e23d8c32c841707ee2f0424d850113c2297c06d8f7e8a0317fc83587d31332227440a850113ba2554520450188ee16145ff449b93ea26f424d89d684e30a2c2ff800b0ea22d3c040827113ea27cc4eb8f3708ee27e2138c28b00161d443af8305196a31a45a7802704e2009c3a88b4f01021a3c3af83050a821402347ca3713c628942458cdc8a0328d493b8a2309162782138c5ff0cb2105c25b808120861f543e9887b133240f44188ad116a62274411881508ee2cf45e1844b175a4e2c56f8b0d12aa09c40e781d713b60f147058c55024e36c43dd84470a0210ca005c7510ebe0c1465a8c69169e020401387750ca61a3c69e800b0f162ea41e1800f0ba20fac5a1870d1b72170c6c889990e82345482187d5111a1fec40a882b1132376c5e68bad15be3cf471789a906e63742386c68f171a016c4c4468f996a194c3a8875f060a31a45a780810516009c3478bc10f1636147e3833700361c343e589e313c22ddc2ff8541154d1f2e6c28751169e02044048f9d0f9628ba404cbc10ea21e2c7e3827d1b0a2d3c04080270d0e1a6c33f8a6b14be28bc2fe87eb8a823342386ca0513ae1a6c572468f996a194c3a8875f060a31a45a78081051600bc4f087eb13f100be65a86530ea21d7c18280810516009c4048f631bb61c348b58db90a8226643ea87d31ba622343fd88a7113a00943108bad03aa39144dd89e913ce0df47bd86db157e153401783d70d1d376e4fd8a010a8242d2404d16b1b72376c4048a049bb7376c2a0870d8e1a278a6edcd05154f266444688db0c4231f47228aa713b53416515801313d133d64fc858513e931a63a89015169f1e343c583ef1f8d20264f98d8919e91fae52f8a5b16662962386ca6b14ce2ccc532428b8ea21fac3c686d90fd62f04145870d0ea21d7c7b18305139602e44f28a571b7203c40fc8f6718e51fae14583f707d63f1c1f6800f0ea232d43af92230a5219621fbc3eb07da003c7e3852d24462bfa145c75107ee0a2c6348e730e023412145cb4f01021c341fb841714ea46044fe8a27060e02e40138a63124a259c4d18751122e04044f293d1104620945a48b87105e37844238fe91236460c62a81af1b62049c095812d0f321e743b687eb10121a5c0cc821b051610021fbcddb14e21c3405c83f715c229bc7a889e487ef02040138a63144e388c418870d13fa2d3c62a812d0256049c1b988470ea21d7c5388307124a259c71686090c161e643f59179066e0fdc2004e2d944e1c344fe8ddb060e33444f24e239bb61c3405c8e2315c238b2711c82527a202026edc0271bb6298a386c7511712289c4f2870d14ea388c5388eb915c229bc4c688969d731c3453a87511712289c7118a7113ca3c040404e238ea206ac4e58b79212228e2386c1ab0b864fbc52446bd81061d445c4893b097e105c7e3878b19ce1af438642079466291c8a289f7055e373a004c009040d37f63038d4e9bab1e9c52c4bbb9776292a6b4c309062a) (ReplayFast.packedGroup 6 0x149e36e8f648a03160c50f44c588a207945ab856905d6117c456445185da114417844b79f16319c5c9445d8dce17645b8445588ee287a228c74b1b7622b211ac615046910667e38ce88827162c4fb400b93f24efc4eb81f9008e0cdc4de89f327be104c4fe92db00161d4450390d113f203c41808827113a2e547da84710ac6389a005c9fd0ec2194c50093090016281a209c9bd11b233d21fbcad7159900fe3ba803e87e707e43bb8c5886f30e1c1f983791a490fce389838707fa29941f9889326320d542ea8a5887e7279c18d83871952005c53d437991c22dd403d88e31152236c345860723d635bc4828983128e278c83789eb096612d41bc801713dd0de65968d191332134415982b1153d0d465458a3114ee2a1485089ee869f4714145c28b079e4cc497b89a8851747d469d91a311da1a2c4128c6514521ec44f3403f93e64f7c01f427b8f9a1172103c9f313ae4f7c0fc80648403020498191db0b964884973402f8c4e23b441282ff05fa0f3ca034017801600bc3a88b8f00362c1c3af8335196a1944100820704f6005c80a80270eea1b6c303828b0b863e441a789f5037e275a1a7c6070db647ac4ee8dcf13c50a2e6c892c2802f09ec0408017001600bc3a88b8f00361d7c19a80270a0109ee1038201001600bc3a88b070ebe0cd465a8651004e0a2c50f8a2513b609ec4f9428b8016335c10382010ea22e3c017801b160e32d4328828b13ea275c0df8a048517002c1038201005e1d445c7801b196a1944013828b13ba278c23b854126550a2e103875100162e3c66b8201005e006c65a8651004e47ac5208a6b04f70ab447c42078402002c01780170ea22e3c00d8b070ebe0cd465a8651004e299451d89e7145227fc23b81f9040e2d3c66b86d914fa192c120ccb31131081e0fc82ad147611dc5148929134e25ac0408c2b06e6337479b8823104e18243058b87105e227448d8d87069a4b3c23a835102563a72100c0170402296200bc00b005e1d443af8335196a19445c78ae11782022c308893b22ba005a100c00b005e1d4458389f913c21d7c19a8a23171e006c18291eb233e297c4508cd7105649da0e0ca59211a4982076c65501cd026652c89e10c0e423434590f9233d00be04c87510ebe009c7aa82011f8e03b41f7886304fe07040d3841906ce00bc1b541c1813208047e380ed10c609ec36c83ef00161d445c78cb50ca248345fd8d85224617a47aa842306e20e640e0868b0eda23846328d11259e4974834858126f108066c2875100161d7c5c7878b1b4a3fd420988dc81db002c04c875117123d546c28bfb196a19445c78fc70bd2448c90683eb0f1a1b6480a80810ea2009c0e0860709360df407641c1947627342c291f081db181c345876d11c231943ea906b1a2102660058cb50ca21d445c780ed15c22f0404586111db645747e3809881db002c65a865125ae002c65a865101da426a0d5d3e713b903b60058751171e03b452c8a5b211a0a5c0d5929d17d622da0d5c9c7001632d43288a3514be170c74740ed81da002c65a86510ea22e3c01381ab038228dc4e18a3d0a821b6c8fc8a4119ae066c2e1808113ea081c15783730e82207c73841c18356002c65a86510ea22e3c0e0808119ae448c0df920c838311dc0768f36837f3b9429341ab801632d43288d4e81db002c65a865101d904463728e1e81db181c6fe8a58802f3f1c0078087223d002e0058cb501da369414280170e021c8c58b800e802f32d400b865881db32d400b800b1f8e1c0c32c402f828a0b1200bc00b0ea2009c00b8fc70e0e36e4017875f060a03b40df8081022227ec4f989d70fd627e2088c1bf01021d443af8305005e002c00b8fc70e0e36e438185e90db20a2c01381ab1e0a0fdc1bc81110b8612fc1da868719ce171c26982011eae2d443a5874d055621ec6e98823088a4fdc79e844308e23ff20dfc7510ebe002c00b8fc704fe1e242f485eb004e06fc0e08f05057e0d9c1b783a1028a08062408f208383002c00b8fc701da00bc38387030db20a2c4f98a0113ae3bbc2a741bf867e03b400580171f8e09fc38187890516170c0e08a01037e28120e0c2bf06ce043e1cf906881db1d443af83050016005c7e387071b721b64145802701da075408785370e7e2aec63f8834821f03b4017800b002e3f1c3838db90e060a2c08780811a0a0abc43d8ef510463cf2087c0ed0016005c7e387071b721c0c1458d430d0e0e948b540ed821e229c44080ed051600bc00580171f8e1c1c6dc870304be174436c802713b627844828983128e278c4f389e90a824c947b28af10d1227b425984b5095e070419f85c3055a1f4c3f787ab055a150416581cf03ae08649aa880d0f821e8403c80c9024a03d43e141c1980a0202087c28b0ea21d7c182800b002e3f1c3838db90e06009c08781d513c2278c089c541250503b63a8875f060a002c00b8fc70e0e36e4381828b004e238408781d513c2278c2a080ec821f206444886210d0e45ac1d287731d8a0202076c8e10016005c7e387071b724a0a05ac37106fa0d9c040402f8ea22e2400580171f8e1c1c6dc87030db20a2c013875f1ec60c1401787652172170c1bc8081202a1f4c43d89991d962d4c44e8823102a2eb46888ddb1c1a38bc05a80bd8d0e48f43b940b58fa62b443f78dd30c423c3c0ea892b13c6)))) (q (q (ReplayFast.packedGroup 6 0x153c5af86d903920b943a187450eb24bb47a58f0b02c62b0c11685c1151604f454289ef14ee17fc02e83f513aa30244d880d1088a11c4261844285cb2a2c4f781f914ee2a14518830f16be072434d854f0db24c0c09e8b070ebe2754172805d07eb294c187829715161a6c2ff89b712f614747868c0920222384472844f08920ae444887af1de6244a172c2bf1aba0b940af822d0a0e0a040e34351830e0052172c2bf0c320b9403f82ee869f0afc0af822d15863db2173c0411dee02c450341178ca23c543d58040816302c419f811705ce2a2c1658f152409045e20b80c3027902c6165834f1516105c462813d1e2a24cc08b80b0869f02044f78f1514ee3a4454282e78ca6348a125c3350352109421083bf04a6059c03642078cfe1a0c28a84ce822f005c53b89ef146204f41a885cd0102417c00940b18a3a411a020c115002e1d8c08b852f01621d6c3a1824b074a12fc5ee8081202a2d0c02085cb040d092e459875b0e8e1d0c05881170a5214bc3b18115002e092c09e930300822bf47828b4d0e1e3dbc33e8841094d092e08a80170ec60c1412580e720e227a45338a5b01e204340fc93ea84971b8408b851f049628944f18d03052e2642125c1170a3e092c51789ed14be0a5c06d424b802e04543ad87470e8602c408b85290a5e1d8c182824b007e0ccc782843505ce39845f8863715fa0d3c4208b4d18ed0b9e1998115002e17541fa83330e8e1d143a18dff01022bf421d86390c6e078c0f282e708b201b409a846b274a491405f443b8ce616045fc4435822a005c65d85c512fa19cc03685d510fe150407888ed005e224443b82b50af6020423884a7088a2104925898d20024eb2125c017022a1d6c3a3874301621d8c182824a855312344f2424b85960aa42ea887f11da2094632824b2126276c31c8aeb0532248c1b88cfa84970e1c767824a8553288c15686ca85170e1c102424b93c208162ea835481b7239c38c40b1822a036c00d876327da1a1c08b852f060a005c3aa875b00820814125827b207225f48498aa5055a02c41e78c13091a23842ee803305ee15d44d187ac84971d1c00b88c50b8e030c1d38db90da2170c01f824f157633ec97e8d3a840b005c08a808b037e080601f8cd70b96020206dc05b008e045c294852f0ec60c1408a875b198e1d0c3a38201094e120421d80db281e022c364927a81b7006402d8687002e092c78c806d05de093c7ab8cfb0b861b344be89371aa2020498185a52126036c7c942018e8e016c2978017040a08043848631171a11b42758276840b016c00c845908ae092c78c8f5705dd080610085c30336120a100c5290a5e080465d808b00ba4bd42e742018e861b3413b8205099e24da08bca0b022a006c9f6828b002e045c13d82a9011640e4100833f224e424c24683cf098e2792154c1bf0d99045e00b876327da1d6c0208747022a0a2c182805b19ce16cc2e185c91a621b241278abb0b4233ec15483f9011202147b885f1022e17ea154cdb90102410c3908c5103f21b12145c763022a005c21e84ef0bf60aa425584a9086a1d6c7b887430a22146471093ed00360a2c2e18bdd09050a2e145827a89df1d8c28580471e0a045c08a8763002e13bc3ad83a50082171e04085cb007d13be08a801700361d8c13d84ef0a2623743ad828b8e86010433e828a89df09ec2e887630eb61d0c3a380410c4e23ac5a492c10ed60a2c1b88b4d07fe003a21ec763022a005c27684ab008e3c1408b801b0bf6171c27185d1040209ec19f843d00823854893443d80d62bac145803f070e3d3c84981e71aa504563298533087a045403584ef2809045621e81150ca62bbc9f68533082e005c5bc805d0e861d1c71c85cf00ce0694a0285fb0efe1ab43e190e111ba1c423bfc067280a11b46e5877f003235dc0448d4b124e2fa23bfc5d1157617c404283ff21c2411c36c87208e1b01ac2789404887b405c29986530ec62bbc59f81170bf6145c2e8811527da005c5bc805d1ae610f43a38041157617c400c8085031e06246ee90e10db21c44390870d0d623c42390cb4b0d7e1dfa08acaef0ca61d8c2998b790e8a1c842b48115167d1c865bc87430ca62bbc3b18533002e115c23087890ac6045c2d790690bf61c843e1c089010a17c2390d0e111ba133c9f287110e42092434147899e2e022428c90e08e1b14cc5ef8be90e711b2e11789e08b731dd44fc89fb21a2275c365810c837f1c342ab81bf0f1216e41a7801a8f130174535470d8e1a32ec528470d8ca2370409e8cbb003616845258a210d160f3c8d141bf8a7604f400d81bf0e1a1e243d388db165a23f484b47898e1a04f40df853b0b4219445028dc1055a1f34700877a8e1b0ccc55c41bf8036194453e8dc1051504f609e88e118ca29fc542919f13dd04f609e8a8b150a06fc53f8a770d121d9a09ec13d0b86294a0dfc13d14a6170c09e8a53037e16bc82f8c32837f04f45298cbb14862a14545870d171228c453f89ef037e2982386c13d14a61d1c83491c5075207949b9413d8aae1e243868a8b0a3a2a1409e8c3301063f0209ecbfb14fe29dc3008a850d1227bc6a1813d140d1eae77b8a068f1329fc3d38a848e1b009c4628a8a8d7b01fc175468fa38e298232ac53b117d18a60ea89da8c3718a42b445a1a3ea168400b8a848b4347d436d801714fd) (q (ReplayFast.packedGroup 6 0x251c32e832308ca161c4a185c5094e18f4275c7490953185430980d2894f00dc6be896b17c23232229c0dd0ad213ac3a6863d16a241a2215c1c90856252c0f180dd01ae15a2215c947006a00c4191880088331d143a489670c6e18ec20c80d712b615fc3ad8972883307243a2853712ce078c4a58947083225cc49f808b060a25ac7178607055a3c2220cc035006200dc2bf832312b6082c2e287fb0d9e35f4584896f191a25aa099c2b7279d036e215885110be114c34884b8812b08b4112813b0266130c0364093810a0fe2048ca67082e29a2047d0070ecd012e025898280e71a2477f40719ce6334c380841880df1b845938756809f04d4036404d8e8e3dd41d2404b809626bc18b804b135e024c047875711a62d4c2f0404b9336012c4d58093012a005c4db86e101b622cc4cf404b8122263c253898700de01c402680730096013c18481f90952461c5bc897f13361d142c080f1132e3f2465d88231bca1f1a254c993133616142b5897e894f02444c784a7132601240c084a8894f0cc41c94091861e1dfc04883cf094d1dfe42387ff21111dde91a81e68e430eb49b9471b849a339a387c4570ad117be30885ee88fb39e40f98b950a0a11f2384c1a10bf21bfc39a46e7865e40fa368c22506d91b3630b84cd2496487a365c76b0ece0e2c35287c08d1f294c05891968c631b0c83445018a02288a30dc57f14a918161658d928bdb3fec7e345c78bfe295a2d2d0a901ad140e3818fc70a161c0400785030c71153e4b98931153d14d63c88f4916ba147615190688a2b1e343c583eb1f8d144630886fb0cfd105620a85fa8a171d0c3c7450383421c6a27bc513108218f2277c541117d13ae3a4861a82872b340fc814289cb005c05844d7839219345c787430b8a2bda25ec2cb1ad20c2c4dd44a9933616144bf44a7802e26da0e5c2170395120e15081a9207e109402d90e4890301ac03385ce88db1f642b0446b94c2009c4598a890b5e4d02221c637281e1b4a21ec47d09fa140c2cb443b8c0a0aec4cc40d381a615a221ac0190c32081a200c6971d65058e12b816300d90de61e7810c844f1de41db877a824b025c0208487016201748498bf9044e1b5c370877911da23ac4778c651692213c45c8379126a25dc4d989ed14ea29ac5a28297189e0b9438c869d0d3e13dc022886710d21f143dd81251d910de63018d75091a268c531892522f241d44b887191622165a113c041016201741138a7114ce17545cd42e58eee1bdc1e88b7e85171a946038578844f0104058805d037f25f44d085d5034712345354097808202c41988ef71712017404b8abb07ea2fe44be8081034626842ea8af314d5068e15a80b107b225f408381a3186e29d20d1c2b51aca368c47688eb112221dc6328b49109e2f34740848d1346298c68d85990dc2343c6f0812d0f2d041e2c080e681ab166434d876711b62cb447088710ef21df470286e702ea2a7442f80d509ae112425c40d5981215840518e24808319440838ef700ba010406a81bf016247d4295822713f6414c0d189f8844f1b5c55d82ad1d963f342c089e11ea2296206ac05d020e0b9430886510662088c04586390c6e079423184591d32432c06a806c820f041c1138041016210048fa805d0a560a2c50089f913f6414c4ff8bd311f90a2e21a837914ce0a2c515437986f24b8221aca5b06f2288a200c05d044e0b96328808b0c220b92113c05d044d0b9e4e78a2b1862296a113c041020e14ac083936d01620b9c8fa8227076e1dec4758b4908021e9c53244018baa37521dbcbe31a05089e17380b1020e48244758b4926da1e9c113434b9a822912173c6110116194431c863703ca078c1a5846300da116449382e715fa04d464d42e7820e0104173434b80ba210498842e7810202c464285a516960c6c1bb82e7168e4fda18dc9db1c363722173c6e12599041e0208651037e1844173808b00ba18e431b846308b212f410385a7020e022442042e7808206fc308865101160174172c6390c6e248c2318459040d01063288cdf00810906162874e8437037426240d581aa45b20f8c37d1cdd05266f28898816302c452181f10292038c65b41498162290c4f7813d150a105c5458049140e348c3268a7703aa298423b85ed13aa06046528a3111322e1c7f4413d8162290c0a48a7703e2298423b8713027a022c0048a8b0c2227bc02489b7127225ec0fc85ed13aa038c50382ad0b5e417c66686090c160604518930309ca0f0c1e683cb048211d43258a9d0db21e6433e867f0a0e027c1128437159107c605891e2801335e400441498e2604f432f80b1148627bc024893912f60b9454580c312662e347d0808114620dc4503829703aa0c6c4a4881b102a2e1c5688b53155a20b44228195178a08244ea8b4b14c2404c0f881f5080203a407a819302321e5c3d081630fd220341db93bd046e052410d834a85cb1c4c30e80b114c2290c23b89b0822f068475e40b193de045c53b85ff05ce194c542813d0162281c0fc8fa115161a6c1728b8906621d1c53083f501020ad421a805d0a3a33cc4cc88e10eda22341b88fb316cd10d666789d50d1e208c43d85af20bd0fd65c48747066214d41cb87930f9e45b47d38f030352055c2d7898085cb0b9c3298a85022e29dc0588a07027a3e84545869b13de07e45189303061e) (ReplayFast.packedGroup 6 0x41a2235c64d0d9e3d12230d18702290f060589015169602041e089d713b638c4419418d8a3617c20b0c64d198e021c00b816111ba17c40c641618e8617e40b0870d233601b20c6c64d198e021c3b184170e8623742fd800f0e3e09fc31b8639031a12047f88484831b072400b80b1060a1b643a3906904ae354467d90150102047c0a1c9ed1f0e050a08fc30511fe16e2043c0490302105c00b86d90e86021c5f9819f08d6047c1828759031a17ec38f88b308c2371c31b892310821a0a230c417002e02c4117849509061b64230449593f2278451190ab14bd120e4fa8a4113ba42ac50f422f93fa02e451389e5045e29d2230c875113a23bc113418d8ea601240c0819f01621d1c2e885e7031e06340c481191a022d2c040878111da20946329277184211840458fbc88c321d49e8411f833e047c230876288d7067c19993ed023e1186391818d0bf5114e1cb8f0288570b1c53942ed9e9e138c21a42e382c217ea163c5ff143228b497d89ea84eb0ad450c41e99d0a29c205dc8ad05d10186867806c80770eb47eb8443076500de05d803700c200ea09ec027065e0e5c15f8b4107d201e469f819d028a005406882ea81d309d4744406180c20cbc0d482c70eae03a4466837116921dac8c540e9804e04f203cc3971941018606e832f05c62f9417090cb08c215a406b8f6900b61d24176932309c6169c29b83710eae23345a48079056a018203ccb4910f61dac4a0406186e20e5c3b58a1a807702ec03c806b007606a401b832f0b8203a47eb8757072e0182074c0bb00f214bc2e0803b006e0cbc074842b06e232a48c5411b8032418a074c32f08a602ec03c852f035217ec27885c100d600ec3aa839708420f9c007851b0e5e1d4c3278397065e3b8c0f485551aad01e686582e1007600dc19780790a6610ac24082bf21e901e61978757119a2d24030925b00f2296c52f8f9514ad01e62bf8bf880c3232c5968edf268215fc828810d148d00ee0d485b10b5e00dc3ab88cb165a2ab401d806108d633c472f8e96807700ec2d785b126f616cc197925b15b22fe2030c75711962334965804b00622ab4596882f0b220cbc15a90731b7a3d0c1ec8feb155203a45b48a8d02361efc03c8e5501b21f9c406899900da06dc11b8669069a0d4c0a68e40807716bc19787550bc6179c007845300c200ec499918a80c30cbc2f185e7001e114c0d485d10b5e00dc3aa846b0eae23344658b49165a35943bc86d909060dc486583970ed24024944806115d1120e96583e51a1209d420e44538a66120a170c2e3225502ee1d6832f035202ea06ac04b006214ec34d8e070ece236c596884b18960352163c1a90bda4dea01bc317006d048624f85fa81772e7c2294037806e22b419781a901760dc486583ad05c227b408d812113de0b1c2d889e2858f0afc4ec876b11b62cb46058d6482431d1c7aa88de81770b8c09081a9057e0cbc05d842b058e114e3b98443884e09547eb442b8352412c24184211f8e483c20cc18f0be10b8e456874d01ba1c3a163c1a9065e04f62408fd6817722b43aa85b3017627b44f482c70b6204f2163c2c713c904f622c813c858f009c24689ee824306a415f89d9115a0cbc28f852f0a5214cc86589e90242279469b806d058e27bc17185b316ee327c7f186d91e52279a171c52f024234dc03690cb0a6606a4197842700fa0954178877301ba1202163c7471eaa109c7258420824314cc294852f115a1d2c3aa8bfb08b204f409084d3088612645e84121865e06a4090853317f627b44f4851f0e8e360416389ee824322b422c874b0c7a18dc171849f02410b1e34386e11c2104f63a580610c6e2a8c2214037806e4ab205dc6e70a66412c1509370806f0cbc06e9323225627845f282ed13b20dc412b90cb13da0ad483f846113c615a42a0874901ae13c427181e30ed6169c4f28bcf11c100d645682c6806300c44af40338c22022c624872f0a5a210433e40318856258c2a0813d006a00c40198037017625cc253857b10f2216c44e8b950c92192c4b385fd0c0e1b644b5808b0c6e111400b897b0dc225bc397851f0a6612544ab42cd87d6064205dc42b12c6150409e8033006e2fbc4ad85830b0e255c4a184531132227c44e87f111a615ec2ea897b0832259c2ff80bb0b8625dc5a48757060a1da443d8371059a0aac72d894a817702ec2e1897681771a1c4b3869b017625bc37d85330e5d106609e861d08ca1064254905a88a704f401a8037172a19244b385fd08ca106482d442b916625cc2d789a4827b10ac4b9845312de194c4ab857d12b604f42d78962827b10ac4b98037006a04f44b38b95113e1fc401985410af6129e2ea84e488a700dc01a813d12ce2e5444f87f1085625cc01984a6827b10ac4b9865112ae19344b78035006600dc00b813d0dc2192c44f87f10afa256c2d78452894f005c4bd848d12ee2314229c9630a8217542bd442b806a00cc01b875500c2258c2a084530b06161c4ab89430856259c5ca889f113a1fc4469857b0ba2129c299904b1bcd129e3aa86568857161c4a1857f12b6160c4ab84531296193c232842b094d114e3aa806112c6150401a8033006e160c2c389571286114c4b38b95113e22743f888d30af6174432b89470a66412c7d8895288a715fc4ad85871286160c4ab84650856114a253c96f0eaa))) (q (ReplayFast.packedGroup 6 0x34e42ff874110560bfc2c281f913b9004632985330ac633e428c8f70801700bc83482370206105c3a880b1001617fc7548a75144e00444e5400b8e5241a40178751116602c43a3800b031a27cc4e085d50a820ab47bd87d507862d2c4408c891e0d002e20b800b079e0ab40728f77198903961e78cad01c9040e20b87510162295c52f89f9138e0c2c1038a23079e044c65683870206351a103c30b0bfe1d4438980b107fa21d44f0418d805e22cc3a28a63144a27ec2b584bd198a278c0fc86ca8227297c39289f881cb29d45358a050bfe15041568f091839026653a8a6b140a17fc089402f91661d440588099005e170c4be81bf2126189c4758b49031a081c07280990ea2170c05888b3005e06fc31388eb1692424c8348567261622cc3a880b10e86204c81d919d131a249c420924a840f039404c87510b8602c4459802f037e189c4758b4911da2094849897d0e8e1d143a1856920d2063406e8339186202041cf930b207626341128203969a0fe20c6c3cf20720ab46068a7514d604862ff8f7681cb02643a885c3016222cc01781bf0d0e02c4849903b261500be2e180990ea222cc058802f14b6288c4f086e1079e0c3c0fc822718d602d6476873d113500be46480990ea222cc058802f016a00fc13d80e500361b8411388ed104a3194687812103fa07e44ed890521861512090cfd508aa192a072c8c90ea222cc058909b11ce236205ac0990ea222cc46480b10e8e1d143a180e3098a41a4642806b21a6079422f84a91e960ba403f80811696093407282b5040e07bc2d08c6a805f232404c8751116602c43a18759005e17149f68be7213616844738892805f1d641828751116602c401f8cc704f60ab400d86e1044e23b440c882518ca2c7c8e980b5079e0edc50f89db005e11dc23a8202816b1b84156809d159a31ac7bb90c313b502662e18099060a1d64198833502421d4405888c9016a1b840768a5a816b1d4405888b31192426c0fc87472246224c4738a35138e39ec4fc8043055a31ac1e1818d0392248c10580b526b61ff20c6c7470e8618ec31c846701164d1c36941218b861d44058812113ca27a424689ec824302642e183310ea240e4182897d066a0ce407882ad11661d44058874503f20bfc41188251bca23b45318f8b14e102663a880b11166170c04c81bf024236e42d0933711da319488d8e8d18e60aa204cc8c90092060484d87511166170c3b188c901620484024818122461d1c3a2874311b223fc473862f14b6026483485690422434c12d8e5306da39ea090c88b0ec6170c459875101621d0c48585c1024225840c68b2f14d506362568751016222cc2e181bf12fa0ff42a0818d22121b8485780e70bfe243c18a8da30d4e020443a83f5207106362e1875112fa150405888b3037e2fb43bc412183f202c40df865912fa1b645628779031a23b44128c651f6a191c3258a75122619cc0d481211181244e07883150c85243e2568e069217222c464808b0092060447fc8c911661d44058874303f22364473891d14aa296c51a89c70bb61b8418a8043121623fc3238d0f0e7a31ac1e183df07b208fc04080eb0c862e9441381c916a618f410684670512425420f48ff8ea202c43a188a1113a200c41588ef041608347f5877b03920a2404083c311fd242e0fc875101621d0c3258ced11420f0c1ec88030102082c10681c9051223fe31e841f08ce4252473c5d520c123664648751116302c444986e12419224e0fc877911da209463286471a1e192c39e8893123a28d44e3831518d62d6432183df01d608fa449c1f908ee270c2b991949117170c3a880b113d227b44f0848d13ca232402489dd0b0a06044dd41bf92fa17540df8a668d9737945d7413381e20c541804031806204ca025c04b0d95153e025854e8d53012c35444018096100243cc03100962a321f9c04b07e521d60188e76822300c4025811090d3012c01889b890c700c4458485f809600c46aa485b809631620b8c031009605c227fc031009613fa02bc04b00ad21460258cd8907f012c485481d8096207211fc031009608fa41ac04b0062243a0d9c031009606ca101c04b0062080a419c03100963caa0cbc0310096065a40dc04b19ed205e025881689ab012c01884d49013012c68d4801809631e23f5c04b22151fa60188aca8f9700c4025928c8f37012c3cd47c7809637a23e2c04b20ad1516018804b0a89187e02580310c3d1f060258f5a853700c414d47bf8062012c6d847bd80623cca3d6c03100961eb23ddc04b00623b321cac04b07291ee60188dee8f5700c46f847a98062012c48f4491806212423d2c03111151e8e0258b048f4300c40258ab48f3f00c46f9479d809600c46f54799809600c46da479780621e82003c031000d1e56018879e8f2700c43cc478f809600c46e847898062012c6eb477f80621e723a6c0310f2d1c8e018804b15391c7e018804b0f511c3e02580310f891c36018804b0f491a46018804b0f7d19a602587a28caf012c3e040598096016231ac04b0f7917e602587ba8bdb012c3dc45e18096377a2aac0310f2914be018804b107d1396018804b1809134e4f2848d13d112a63a384670c6a2b0224cc7430c6e119c22f84990c7241a4253c7510e8e095c1288d5106ce0f946a444998e8622cc1034087810e1bfa242c7430466) (q (ReplayFast.packedGroup 6 0x47e0c080088233220447088ed0b32165c6b2881a82271d440058009005e03960058009015b01240c091c2805f0cc41c98124801322cc0058abb0ea202c40178009144202b45288099022627da056c7510162002c4598009148e28841e7841701ca29344fb88f513bd0026459875101621d540048a25015a024408c89fb11ea278a08cc751016222cc3aa80ad01221b840058abb0336020c7d0808117ae0ad468a88ea815b1d4405888b3144a00bc0058abb14d6026408989fa813343244129134801300bc00588b30ea202c400483cf1696288c05683cf1576105c04180c3215a28aa004c751016222cc0058abb0132288c2ea8119082e039470d89f30f020ab4475902b117e17fc5148009144d04663a880b10132288c017800b015b16044e084610082424a04cc751005e002c0568099022704540924099815a1d44017800b1166044c08c8a5f0a56026423088ed0385046608980ad005e002c3a880b102321b8408a86d6823302c47df8387022a40e2089c02f001604543a88040820f1d342f640ad8ea200bc0058417020e01040564107820e296a056c0e5082e1d4405888b300162aec370877b11da02b406186be815b1b843bd88ed11222aec6dc87d5055a02e44fc8eef2002175405640e5882e1d4405888b300162aec0cd80831f4202042d08db9056a40ac3ea85d511da296c6fc8a58805f0394017800b17f90396017800b1d4100be00588b30ea202c40178333023e1d8c3a880b10232105c8ec81130ea202c445980e503f2193455d81430dee1bd40b0891d14aa291451a8a570bfe1f441458185172a11cc0c684d111da23ac4488b49001a2c0c30187a8831b1c7c39180310bf21f544708602830b226444e8b4911de180c268816282c31d4405888b301ca0c3c0b08a370afa291a0b1c70f0bd90586326810d11da22444128c6517862b341f9873d1309050e3bd88ed104a31940a187b11945050e4f08fad14ad047e00d8113079e00e6370811f13c207e4187806500721dea08fcca301ff1b840fc830f19da421c83288ed104a319414c402f80161d44058802f003600fc15680b10dc2047c07f8a2313b6287c23b8cc0823f02c408cc3cf0227288c50f857d144103fe47a80e599462782019ca2713ca23d44fe402f9166002c55d87510162105c01791d9006608bc2ff8087143e35b44fa4087810e27e42be89f6810f0ab455d85ff10f62664475888d0efa0d2c6b68629160500ce1e790d11446289c4ed8a1f055a044a017c4170092002c459875101621d0c3268763060a00bc57a8af71b8e18e4214868701ca2d2c0439015006503960d280e502ca0462072c0190e8e237c0428d2d0309021e7d782ad0162020493f8e31104623ac5b4896d24ee46e401087c4805f19343b183050ea222cc20b800b01621d1c491802f0d0e022c360808702c603040f68cfb06da4054019927f12da3eba017c64d00161d0c31b802f04a250140f38531003211a2043c923039219343b18305082e0124459875101621d1c04586cf0d8606940f3811901fe061404090151696047c019d1af028500be3268b9d12461d8c182841700161d443a387430c6e1cc423486d9010e00640f38257094e33ec80a83c10285002e4598743005e002c464864d01ca00cc31890690c7209440b087308067039400588c9005e15ac96d87511166002c464802f0ad6105c8918207213619343b1830501620ab45668823104e2094718889d11da0204019818d146a28dc9a18fe6840f1d4405888b300162324072802f0ad60f6404080330416081c450818d146a28ec83586070e8106360c6827d93c2309c52c420b855a4b6a103c02f0ea202c41ec8081006615ac072800b1192081c4ff86070935081e4158803005e15ac005864d0ec60c144648207146a270c4ee80f1192d081e017875101620f6404080330ad6002c3268763060a2324459818d138e278402181f909ae082a0c6d06b08ee4f9c2c28ccd0c0e2732019c0e5005e002c32688b30066022c6e3892309310396005802f0e861714235400b805e002c66788b30e8e039477b83310ca606340fc822722da0ba40e487cf040e28d451c89c320d617fc18a827d04120a2420f84270786060c628898106da020213eca350e8e1ff43fd926f155a020455e8132840f00bc005874701ca0cc411382e90f9e07240c681f91dee194c66785c5082e1d0c1038a5714be271c2ff8043062a082c3fe87fb111e2c247c28647201626d452c42278b82432a103c1f906621d4445980b120d611dc2c289c9139617542ff8b95199a226444f88a1056a223c3f88803010215ec44482f303922c8c249820a831b00bc00580e51dee194c667909a81cb00bc0058ccf022a426c01781150016333c8d681f9005e04540058ccf190a1d4445980b1031a040c50f8a37122a03920c6c02f022a002c6678c85082e22cc3a880b114be288c7d6931f0db2121413e8080820717fc0fc8c8508ee30b444c888f174216144e089c901cb0f3c172885a80171d44459802f082e02c4005856b08c208bc24a848301ca27ec48490d113e6275c9ef82e503f2216a072c4770bfe22cc3a880b101ca276c4f186c50a822e62072c5ff0e8a3794594400ba0d208dc017810300160ff4151818d008e150400892e9055a12f407289c3139626ec089c4770bfe3332072c2ad01e2) (ReplayFast.packedGroup 6 0x38e0048da708aa03fc00b8a8b04f6038c329930a84f728bc4f681f9002e2a2c07f8a75140a09ec7ea865309162902063c2ad018e2b3207fc8b308d609dc5418473002e1f345178a5f151603fc4f64473802e2a2c4598ec708d600244f684730c9a369c458447388d6370489143218d9e0c82235c65108ab00243ad44438f26399a160c2c11f3510a64038722884b0314064810687ef1c3c08943b9919a232c6f08aad0fd50c8623284eb1279068e19181a286230bfc2b98b948347075459b411d8dc20a62081c09114d2186c523409d88de262a048c017005f00bc04089e30072298c3aa8103012229ac08e8a25013a4a3c4fd411d801204745c489fa823b00bc040875502060244535837d13c600e453183fd073a02c2081c713001204745c48102823b00bc08e80b08207068c4e48103005e020405889e30072298c5128bb1064e2c4c5328b8d0621068e081802f0162278c01c8a630012369c5128bb1162629945c681a2862329ac1bb8028820700240818b89062229ac081802f0102278c4fd8e31055e208c1df89c9064200bc04080b11b8a278a188c10306e200bc04089e30072298c004875501220eb449989fb14ca07544108895103e2f64661410386e200bc04080b113c600e45318755144a2ec40818091128a2c4c4238a6510323e844a489fa8207278c512830f005e02c45d883710072298c0048a6b077200a45338b07020500be0178a6b013a27ec1fb831106e2278c01c8a63013a27ec0ea802f14d61094533869b061236aa212c31107fa0dc404e89fb005e29ac05889e30072298c389839d83aa0ab418482d519922e1c3538862862302744fd89e30072298c214868706220f0c5e54311805e29ac04e89fb07ee0c441ce842919fa069c3598424885300bc535809d13f60fdc188839d0072106c221842907ca08ac5dc4443805e29ac04e89fb07ee0c441ce86ff07ce0684212c425084510a601c839d013a0c440178a6b13f60fdc20d8117084b0a2404e89fb13c60c24156803914c607542ff81f904121ff42ae9069148d045e39a852d0a62045c007441b80d60a8c112843523550c46017831080531a6c14b8028813b0fd419983f3013a040e52a80b113c600e45318115020628da04ec3f5060a02c41f9809d14cd0fd6004875e87e700245c4439d80120e744fd83f3171228921f9ca6507ea02c21ceca650072298c0178a6b13c64ddc4468b09184e02c2017c33f0162278c01c8a630eaa024420b80830b860e9406189fb148e29940ea8821112a207c1f98a25073a00bc63a89c887ef289401c8a63188a278a1fac9e30072407453143f38e26278c01c8a6314ca16840e9431194d602c401c8b2e813b1b844f18d0303f2027405ac0b50ef500e60048039171e299a01cc01701620fcc512803913920c441e783c18dc21dec476882518ca0a644f14039801238544f183f3144a005c05883cf03f20f045358d9d13f62404071864d0072299a1e0ca2513c60c3c3aa8091082e0f0447a8081010600fa1f9c01700120fd45338b7900120fd4533864d0eba0cd41f943f580121c4c1fa8da707e50fd665d804087e7272451b858514a90f0615a83d901390efe0048da6877b0afc7ac41918ee624cc0c883e9004e29a42e18a4f0a7648a20c8cce70b864d440c843af93a23d1c6654213842a084c4344393a322211a185c82525410bd61ec828e85e7002415f822d15b50a9e199821a851f0fdc8cf421b81ba086c7b480d684ef00245c742518e9242dc06b424b8c22169c31e4239a576281a105c6070dc248ec3bc88ed11d63194452864509fa35ba103c7830ece23846328b75186a0bd43ab41ed8dc2234c46588b9165a099438b41858b4206120e1c1d1071a2b720d2c9cb0b0e295a0c6c98d0ecd06167788a7a826f1b94147411f84ea2662089c6990d2e17b207dcd931e5e27aa072c73d11962ab418b81b30f4a34a438f40c79bca208a026c7470e8a4c8c06e8239077900465668554801727e42a089fa801322cc3a880b100162aec0048011082e24cc5fd85a11b72031c3e9889d1a2201348158c730d89013600880090ea202c41e183d9009a0202063c011082e002c00480c70ea2025c49985a117f622cc05882ad017240544fc89fb13ae01342ea8eea818f00240088bfb126636e420b88b300162aec3a38ce7075e1dcc34382590e4222f415687ef0fa621cc44e8bbb005e4fbc56982a7018e1582017c3350352110a008c0110092047c00580e5005e4d944e3402f8b023a82008c11303f200bc3a888b30012002c55d80b10e86004408083351b8206a48c38ab901ce06fc81c86e1055a3d4407d849f0bf612043e18fd7013609dc71c8425077e138c1e1835720ce1a0c53740fb801200448c381a9066a00bc005874711823b5c64181ed04961094074836e80230394004800b0ea2011c0088041026d004632985330726158c00880fb0a2e106c2fd40e5822600bc3a888b30012002c55d80b1148a0d2c4fb80e5055a0c240c28bdb008e307c411882910f61fc42ff857b149211c42b18040830b0cd48c38ab924d5044e00589df0012002c3a880b1022627844f6858113760cd48c38ab905521b5a089cb3b13c100be004800b0ea200bc0898049023e4d943a8800b001200bc024811f26c2044a0c0cb09155a0a620b0c8e726c1050e52d86e11125))))) (q (q (q (ReplayFast.packedGroup 6 0xca40fc8757155e3e9218ec6a31fa61da217ec8cd1c621eec4fd42d38f721672090c121005d0a4e3a3851485070a8c75e42818a6633547e390690bf60a8c0d08e8a845f193c23285331c5108a6257859682c314cc045d05919cd00e600b80b1024204944ed830900721c4c13b8a270bfe0e741c68874807304844ed830903f20ab400b80b1024a0b2c00487652126386c2e58c6b01020f0c2d7803902c2022c308822901ae057422f85c520d218f4112849d0cfe2b140a24229845a342c114843482c328a470d8a2b02c2175451141618d163252090c125059616bc0488161002e02c43b282ad079e08bc090849484db150404c41f5837e4cda0dece311cc9058609285af002e02c413b838705961d9401c8aeb0baa1252092c017016200fc6db8a2081ff0f3c6ce40d589a23b5438740a1971e2932047ca2314ae27841bb830f0051021e05082fc807f0354004803f160e4d9a01fc009007e369c0438d69097a275a043c26d012203540928557011e2384043853b0faa0ab407f408f824a035413680910a76005c05887670ed6091c04780ff1a5638ac15687d513321f4c3a088ed111a22744158e9720f62e843ce8c72811f155c09280d5010f17fc98e403f811e1c4c043812501aa1d942ab80170162017411780910bfe14ec01f876b0906238422682d2811f04943b28557002e02c40de805d011e236c59681bf0c4d021e00b80b121a203544fa812513fa155c02e80868287002448b412580122e3c13680d5002e02c40048765024a15f49b28da70905049606a8765002e02c400489e1092a369c0b0814281ff41e44fa40d588d6005c2ab876500ba03fc09281f501aa005c81c40d5802e02442ab80b10dae035447087670d364fba06ac53b10e220640e993ef01aa17544e389e103aa31d20fac3bf002e02c43b2855701fe049402e8091090e40e484981f500361ca45008a2b181a0e1c47088190502160418e8a5703aa2782140c0e71376318c4e5403d83fe00f414082830a0d07d660688db165a238c45c82a9052e123426390af07a60f446278ed50e1e1c643508ebe83a70094010856081d7028c0a5812e807f17fc1c3838d13b60ab418481d5006721ec431402f81c600cc0fa81d308720d4c2e18017016202041e4802f13ea3e844628a3b20ee181c67082de805f00fc0178413137900be004875f0eaa005c05883050102105c7d085a1155223b44128c3905ee23bc45c88eb109e20bc1e482b518d6231401783fd007e0cdc3ea81b701d627344dd8de3185e0a4c1a340eb802e02c404084171f42168455488ed104a0ff479e801701620c1404084171f42168455488ed104a30e4075875505ee231401788eb056a378c19b87d50c1e1e4c47788b9109e20bc1fe8835052a0d1e2928346866f005c462802f0162105c19b443983a6038c04080170162105c2e5435381c600cc20b80e7147a170c2c58a4c83a7005c0718cd70186020c19f81f5006602c40e98353082e030c2d085c319ae020c1fe8c571499074e20b85a1147a28ec51c81d313b90d4e071803319ae170c0fa803f263a005c06180b1082e11342c589cd139e3bec4dd41f581c600cc0fa841719ae002475343378a76292c9e4906f051e29320fac0e3006607d419b803f17f646b217ac9f914b2296c4f084bd05e90cde0048b890b86187400b88c5005e105c49985a1016202041a98a4d13ee292c43e82af0c024f249aa8621111a2cb419b878086a7005c462802f126600fc20b853b06a626f44e689cf11a20abc8824353802e2314017853b082e24cc2c58a3d13ea28ec1578fda868f02043df83470cce166a1a3c01701022d2c1a94201857a0d1c3c987810bb61c8a0fac03f1382287c2e18ec2807f00fc004875f066a005c20b8b07040202c201fc009082e3a9a019c0170162038c20b8009090e1d6c3af865108722c1c19a801b0066105c00b80b1118a00fc22180090ebe0c1401781d50902244470d81f9055a2e4c0fa889914522e1c6268b8c8903005c05884170b96020406183a50b421a1c77c4443802e231405889db13ca0f3c15685ff0dc21dec47685c320de1f5221cc1c101c507d634488211dea22342a085470a922c244518b971cf2153422141c1802e02c40e081f507861bcc1ec808083eb105c00b80090ebe0c140e08b89126602c40fa8a7913d2280461381f9055a32fa0fac417002e00243af830503822e2449985a1016207d44f3843913fd07d620b88c5002e00243ad86510ebe0c140e08b89126616846dc802f016207d448289d713ca26ec156868909021e04815906711da23ac2a3854903fa07ec41288a50f262d642a687228903231400b802f181602c219bc8a31332164c29341f580121d6c328875f060a2e240fa80b9051d07d620b801700121d7c1828b8912661684058828f03f2405483386f30ba20f941f392230a52003a0e0c01700121d7c182875b0ca2231401780b1082e0cdc0418fa101022d2c0e08db90a8217546d140e383ea038c07fc00916f1038e0718a51002e07d402e802f0a7603fc53a89ed024a281415691091b3d11ce09d836888ab11cc0cc41f59482038c5b141598dd207d463540e388aa038c4e9800916f2056452044758f7a188a239c6910fd9115654180ff14ea005c54585af005e27b452f81f9096d09ee022805910d905262ff814918e5) (q (ReplayFast.packedGroup 6 0xc8e01c89f2862f04844fb42fd855a3dda143c081143108fe0588a88820f12d4257810683d70e1416b40a58c323f42043c0a5010d067e159877e83270f7c7cb4183872e0afc55b416b82fe108a098c22519cd040e29186e30e2902461e98b3080df0244534861b00dd01ce11f864880df040c523806f144a024453483130262299c2e18a6b00e629b46818439119a232c5ba8b49165a432460b877b13f6299436c85c120d21dac5aa86b306e2284415f822504660fe43408617117501ce03985c314d602442998a6920d217ec0b587030e021bec0078183033e142c4e486f11ac632420b5c0730bf6064c0378a250f220f0c0c18d471c320ddc1c38a1113f60afc06e90f316a21cd2098c09114d201bc51283130eae232c556813114da07ac0b58a1119ba278a0b5c6d90db62994039878b00de28942e1906914d637ec0b58a6284f3089483441eb812229a40378a2506261d5c49089e303662952098c09114d228941898d03170101ce037807314da174418b8d0303d5040e048849314d101ce14389fb055a0244534806f144a0c4c0818fc714aa04c403989e303f209e446988cb113a2ab466d8fc9142201c42378a650c0e15dc4cc4287812229a40378a250626040c7e3813100e62e7c535828704de1d5a143c435148e3f1c50882bf0b8241a457e89ac84df23543d788cb155a233441783c504dd040e0378a2514ce0bf4535816b14c60a1c536807304f2412450888cd169204c408190690f4e1e346fd8a6485fb29540488a690afe170c5234287812229a418b875714ce1744727426f856a0ddc66d8d8b069a07bc143413182620f0c0488a6904de0fbc50882b52472278a149c5330c9e1cda137c131011210620f5c09116f629a2098c3c30ba201bc512809114d23f1c5368ded13c501ce36c809114d204c45368fc70e061c1c5338a6500e629ac18b868b192101ce533809114d201bc512807314c61a2459289e280e701bc512819b19ae27ec0398a108263278c0378a25012229a419486d9170901be09889fb012229a4191806f012229a43ab8a5512421b640d989e2831f0a140c7851b001d02560be826f166101be09889fb00de07ac533829314d60bf41f683c114ca1ab43088279119a38c45088d0b1772025433e43c1878209e2206c5330c9e1cba1e0c3c100de07ac53382fd13c60a4c535813113f623344698e31113a28446138a6d0f22262c66a85f724210fb61498a6b093204c44fd829314d601bc0f58a6714c609e44668e311422234c5a982fd062e0f045dc822b022e0a244f181d515c50f061498a6b163609e21b4c30d0e450bf61b8829314d60c5c0488ca914d10a4e03781eb14ce48f4045829317061cac6904293a0821cb482e41eb83d604c422641eb852629940f58a6b012229a409889fb13c61d5c4668bfb111e2084531429383d624cc53541eb83d60a4c53641eb83d601bc09889fb1316360413c846f119a38c4508429383d601bc098892104f2233417e8b491422141c65886870d36298c308867d0cfe1dac1b88095809e0da41628a9524ad013e1158225012a003c2608f41009d07ae1e08a650d1601bc0988a6d052609e44668b49114a34940f5837106ce084458a43c194ca1a2c048820714d109e618b843880df0244534813113f60c8c1e1813113f60244534827914da0fb4535806f0782299c2968533051e28dc50882ad1c62208c475830d1e86160c43c406f84f229b41e1809114d201bc5c08a6680df024453483ed14d601bc39a868719210fb61f683c10116299a1e0c27914da0f0c1e043ed84f229b41e183c114ce300c523809114d214cc2c48a36851f0f942a94279878604c44fd83e907da0fac1568a11001e09e44998a65081a299c14789e2881b14b40454279826227ec5358e31119a10e2037c09114d204c44fd840d00de0fa450884a71c8629aa037ca6d093e147c13c809114d204c44fd806f0a5a1cb439589e3001e41041f38a6b10862842037c289012229a40378a66894f400c3b9449f882a09e47e38a6d0ba2278c1e1813113f602445348b651b65126e2968531001e432c85983eb05424a1a24cc09114d20c5c24ac757119a2d240c64131812229a40988493946e160c52a448b8d4a17e2098c09114d200dc09889c8862f0244534831713c512160d485c11932432c170804889073abc3878808890317fc084885e889b27ec0488a6906470c8c4f1431f81ea1e8a130c3cd0e4505ae0488a69062632aa098c58714a901ce1e28373012229a418f848111aa1ebc20282af119a2e1c16b814f089a370c2018903153620bc490834d18aa06bc0b580a304c2202c09887e50fce1fdc334869103b6148436f8072889b299c19f809114d20c7c2268a548903024403d8a68889b1d5c2268481012229a418f8a11055e0dcc4668b8705ae23543d788cb165a20bc1fe8a6d1762177c201840518aa053c3d580a31c79120650888cd1c6229ac4658aad012229a418f844114ca30e430385752745113650888cd1c6229ac0488a69063e0abc1b98b8705ae2a6c46a87af11962ab459689211cc629b42208a650c1a336c61c8c15186206b407a814f277a1e543f644438c161dfa21cc0910eae29a221ac0910c3629a2209c96503661b8c0724353915a057a1a3c7d50f1d0bee32a8a4e8157220447080aa83fb07f41e582fa866f) (ReplayFast.packedGroup 6 0x2c668401b802e02c402080810052172c00d801701620104040802f1c4e4b3200dc0630052006c02e80b7015a03b205bc2a7035502b61538041010200bc1bb801701620f2464282b507262512031c0630052010400b80b1252202b409089d6815b0104040802f0052005c05881bd13f1018e0208081005e00a41bb801701620f2400d82a713c2296c4e38297064e100c37092aa8053017450f801b002e02c4511804101022ac415392d48037005c058802f2042006c0318041010200bc00b80290161006e00d80ac80c70174004830527e901760178765002e02c465d805d2126018c18782a880c7039c19389e880bb32ec0208081005e1d9400b80b1001201743b090930792018c3be85d101fa06fa031c02f0eca005c0588cbb21260104040802911da20947ae402986ee0f241548029052e100c85792aa80bb0104040802f002e02c45a5805d00c60ddc18d405d80ba0ccc65d80ad8082020401782e71046023e5a4881280c7005c020805d16960ccc65d8081005e02c404780ad00c626ec4f292a11cea09c2056c9c1144e4a8434d85a280c700a47ec89cb0616211a02eccbb005e1d9400b80392071010602e85af00de0024017806300ba1d6c00b80b1008202b429b854114b2278491b8149184e295c32692f714b502b6004802f00c6005c05882ad008202b46dc87d50fa623b444e80b716f2231c6139328816f1d940fa40ad80de0024031805d0eb602b400b80b1055a01043268cbb0b42426c4588c6f0baa42c202ec0ad005e00fc0318039055a010402e8abb23863b2c235901a815b018c01783bf0071018e03180ad1446005c058804113b607e405b806f0baa4f8205bc02f007e018c05685af144102b6017803f002e02c402083f313f227fc4fb89d703f242f42ea80a98b5e01ba04bc1bb1541018e04b841701c6018c30e83fd0082002400b8039022a02c455983cf263e11dc8fd89ff160e3aea050c4290431025e02085a100c6005c01783b10161018e3aa8063002e08fa031c02f079e018c47680a9014201044c680ad0b42025a056c041015209dc4c640a18082263401f800914961a2c05040a9879e2f4c031409798ca20941e7804119761ec499440638eea010469d877b04ee4c3a020c0a9002e02c4017803f00c6017400489df00820d2c04b8a21079e0c3c5e488ed104a319408e80a0812f005c017803f00120efc7f0809723850106031802f007e02a400b89f7024a09dc02080ac815300bc01f806313be292448c8017016201740379379015228841e782e5061e216c52240a9805e00fc06180170162018c9358a49091a277c9bc891907fa0fcc80d89f7077e4d5451982ad06120e744e2838f071a010c08287df174a1fec0778b090f3a3ed2041c2ad060e2f241dd8b9918da23b447582f7036e206442785990b2e02a40b984310efe1f9407581eb025d018e031808301ae152c05b8d0a8107020c03180091cb204d407082c502ba0904059813b0cf2413c1b385c320d20e648ce80be81c304d403180091aba0d946298135001235741b2861702861a0c21b82bf01c215a20a1c135001235741ae836501061b64031868718a613c435d806d04aa050c2d7816b0289050e07180170b5e02c464a83b7234504d60418063026a19d402d836a826b00240318083028635742e281870ad2116c09a806c830f00240318083028617146ae82bf01c3030407080091aba020c36c86cd0012005c0588da7005e0afc0c38815165a1dec01c90d0830f0afc0c393df030e005c05880091b4e00bc15f82ab1f5216e20c3c0091b4e00bc15f832282870b1463d8240826b1d2c16284372495034e33e8a9509862fd4036408384f2018c28380090106034c3a58f7d0589034e6ae814106dd020e04180630012314c069806d026a096c35d836706d6038c3a582bf1ca6005c3428da7016200e48688142826b141c5dc867f15fa0e9c84a874b0c2e02cc68040838106034e27884e30d01020e0318c530a0e035c0418eab212a0d9c5dc82c519fa034a041c0630a0e035c004806d010609045c5823301a725e42b4408380c601b48ce85070e96185c3088c01002e02fa031c5cd0316018c00b892680c7062c041836300120d846ae80d301ae05040598135030e018c5de83591f122fdc34084f100da096417780be83170024041836101a62b6c2fe8d5d028201bc06b8bbd026a02cc1b1835907863aac14783e922da062c0c78cfd083605bc340418f816240e417e897c83173aac058806f07861b6437e81bf12fa40e43c0854125f9034e0048e590a96020c0ad8350810716bc0418f6d016f08b402d82ec8107170c00480d31aba0d7c30b80b70786038c04186850d061b64031868707e2468c058408381c6034c05b80830b5e0f0c2648f890162050e256806f007227e400585d517da0432069c5c3002e02dc00480d702ba020c05fc0e301ae00e481c814308c23b0406940b7801202fc57d80b6817f0a3c0048d5d0c2e13241af8685031e143c90940b7858a09e41b6408380120afc6ae8083072e45b47b680b705b5020e2d7808300120f0c05f874901ae0bcc7b6837107420d3c36c806307e202c43bd88eb16920bb45d180e2817f002415f8d5d1cb24dbc4ca82db017e062c1c28063078208941ab8ab687833e9c34084f115f9018e8278062870b19ec7d384e315f9))) (q (ReplayFast.packedGroup 6 0x4ebc0764351867603b454780ed19222812120c24101da0cec109834f8eae27e407689090366275a120c9f9069e362436c80ed048235f42bf85c513ed090630880ed0cfe0904308846512b10d3e4fa840b01d90cee07d833a867b14a4825433b867603b448489d7067a2334469889d069e0aac80a83e913f206cc88786d90a66262c7ba8cd4869f017401389ff09de27e21a5c54113f10cee02e89f91212280419e833b07860fa4822901509e60ee219ec75701d90b361668fc6867727e4076890913ae0cec3c886d903650cee4eb80fb1f8e232c55688d3113a03b4484919f03f206cc4ff86d90dc6360423789f11fda259419bc0f701c90cd629d8f270ed50c3e189830f02850cce38b84dd0e310146029805080030ac4000404f8e7e013a040c0a50101081e34582068663019c7ff43278b2217c2191c5910b9d00562c88014828b16440a241418b22133a037c14100dd0c7e2db806e863716ec03743178b7e01ba188c5a900dd04e609c806e827f04fc037430b8b7a01ba184c5e700dd0c1e2f1806e85fb16d403742fb8b6601ba17cc5b100dd0bde265806e85eb133403742f38aa201ba02bc54b00dd01460288056800b001423e4001800220fa0acc3df02b1004639e801083d307a409042ed81ee0c7a173ceb701d90b8e461811c817f02fc09d42298a7608a2026c32f00990b1e010842481b7137c06d40939e06024a012c02510650b16035876e8553458411f42a7865e121214ec2bf08a509e6035829c834b069406942778d7217ba13ad295026909be8c5811c84b716b403742418afe27da10fc1fb0f3d00260048e34843b002417d421380122a6207dc00901f506460048190823f002408f41ff80120eba0fac00904e907ae004854e8383002434641bf8012125a0dec009110906ee0049394836f00248db41ab801242620cbc00906b5063e00492bc831700248c6418780122df20b5c00919010576004915a8293002419e4143801227aa09dc009126104d60048a2c825f002453d412580120cea090c009150104760048a86822b002451f41058012297207ec009149d03b60048a0281d700244e840e780121d4a071c0090cb9034e0048a72817f24642bf891c809f165c2cd817720610106004842a804f002402786fb004e01bc05f80d30082038c5168a09144e288c15a85ff0a8221ec41188991522276c0fc831081c71bec027844101a60104013806f01d6039c50d8a5f14ea150418980e281cf039c075c0090df6013c05f80d30082009c075806e81cf1bec02780d30082197c4c5825f0eea1c4c189805f119a234c137888f169222744868a130bfe27640fc8c731c8e2be428286f9009622ba069c009017e013c013806f01a63e2407380eb94ba29cc2a082c681cf013c05f83c301a63e24220802700de039c4868a1b141e282450985410bfe017c9c788cd11a6232c5a4887b113a0adc15c87671e261a942f6874d08f2276417c833681cf0f0c0698f8901ce397c91c89e081cf013c05f83c30882009c0378541056a039c51385ff10f6208c5488acd13b5039e189899d14ea038e2ff8cd113d903860048ed081a71bec05f85e927aa1e2c3a182331db214b483482e30df6009c2e784e31a6502fe06980bf21760a0205fc009017e1bec28a8787200a034e00480bf1e9214b437d85150f0e013c32d84150e6d033e0049230817f1bec28a874324fa262c81982a1084602fc02d867c817f1bec4c5927d0bd2013c01380bf0d6219dc2678c11003207fa05fc00905423a8c66a404f8df6009c30886ad017e19f4067804f24fa262c28985eb19aa210424d8958809f1bec0678515009e1844356867d081a303c3c3853523c1033e30886fb0d5a19f405f8027206a14b442080cf1a9a003c1f88c0e819f002437d86ad017e40d429686110cfa009c298843f099e10344c5821f01a6349c918404f817e1bec35680a50c2219f4027802707d22d0493e849d09ed02fe3568510816f36e43ab88cd114a19b44f38a6f1e7227fa058c00922d102b61628472810319fc027867c80c705e42974041813a01c201fc0091262286453d812d024e041a00bc009146228ac5168a911701002e15a80ce801300240058b89002d00be10e8a56802f00fc005801713f20efc96c4017807e005c0588041010200bc7188823055e121c00580091b4e1d7c18283d9159a426a01fc0ad002e11ac031800b2036002c004803f1b4e070201fc0e3007e2fe2031c063015a02dc058800900162de40708b89017d0386235897c817f01049c9800b010200247558da705e902de004800b16f201040408f631f962bfc65d830513f2296c4e389e114ae07e40ea8975020a038c41090a6815b28d4031c00b008202040048063002e00bc6d38b8901621d7c4e1901513ea0f641828e311ef1018e00b800b00122de41fa80410662405419a808125e602c202ec02700dd00e633682130cd5006e2ff8f2704e1002e017803f0016288418b800b005e00fc020808100122c1c567400b8082020401780170162002400d82770eb61d7c5bc830500160ccc5a58039104620944478b49108e23b46b28b690ba203f403789a10baa176c77385ff13c2288c48e8a35138e112c1bb81968073010404082b5159a36f470792768053209466e400b80820204017801b007227cc00482771d52275c3af83050b5e) (q (ReplayFast.packedGroup 6 0x22345968b09114626646208e790cd64ce42a682ab085e08047b08286842b034c32f801d0a32128c22292531acd00fe30381430dd6300c07e81a905f63fbc29d832f18e203b201cc287025e007433682150cd604ec01c84b3007e0dd473e81ea85d7184430c8fb682cb01b40b282ea874f0be409290cb05461acc384842687431d2c30c86170d7902060408aaa871b04e41c28d6100dd0e1617a86170cf90d8646e811686230894925828f0622167a1adc4ed0c6d0ba67cf877909221dea15dd09501590a7e370812084cb03dc07a81ea84b70ab443d89990fa6374c45a88eb111a22a438b8c4b1552188434a866d0a4e09940e784fe84831dfc435421f8a66193c9529404837b161407541b7820a21fc6338bbe824f14ec1e4878111d6213c11482ba80cf01ac0338322824b0be417e806c822706dc07540ff8afa03f2059c52d0a361cba046c2a104fe1cd201ac145016500763438035011a049c00e80c117f6047405780ff072e0afc02e82f905fa01b415181e50dce477c94281571eae4e5c08b913f05e61c44286825a81ff0074046812701822fec08e80af00ba08fc004812f01da0ab407d82f905fa425403682a3028607e40928c248183049c17d81bc803b023400e81bd1db2090200ec0c10426049c02e812f047e00d407e861d003a0bec08e401d81da0ab409a813b0d321a5c0cb90c901fe1c9440c8e13003a03243e540c1824e01740d58135025e08fc046803501fa04ec15f82fb037a047417c82fd15fa01b40f282ef05d2002406083051f7e0a7c1c5873f0226087c635429f8d0e023409382fb023a02bc02e81bd057e06ac09a812f047e00d407e813b0492079412e82110012181c6d082df1f7e0adc15c88ed11d60e2c43888a502261584338885d0e9a12c472e4127811a1a1c09383a502390926124829f07f1049e0978035011a03f434c812706c204ec08987e1025e0cfc29d823f028604ec613835b11310d860938361015e00d407e898d0eca1a1c0a3838500da0e34327839d822a0e4e2be8104871b14c439c872f05422fcc007851b0a3213b425081152096162c0754385828e01ac191436f8a661f221b0c127047e00d407e812f011a0cfc004853b047e1a6409d813503563efc3bd838b11d6044c3f0835a824f02bc4c6803501fa1a1c08281270db2103418b4127811a02bc0388743020a00d44c6812f0d0e049c15680ed06c201c41f48aab072e04f41de815703fe0b048ce8ceb08190d8615680ed01fa1a1c1b0864f062d0d8607e92a5280a14cc18bc57d0229049e303831701f902f62c080ea811b00d407e812f02760a1c0fa808d023a02f402e853b0c0e1fbc426812701fa017418bc53b18de050a093c6ed0dde1984093924c817b02f4095c287047e0f6409781f51b4102f601a835101f9023605e808c821f181c97d408d82860a1c01a80fd025e04d41e28cdd0c0e4bec412853b11da017416f823e806b023401a836102560aac0fa810f029f0794834410f821e05aa095c12f011a0d8401a812b0b86047409a8317029e0a1c1bb83c502860c3c66e81f9104630944178662829f04d40a1830f03f2053c03881ff01ba41a42e0880e829f04bc11f81ab00123092046c12f06c200d42e1811d026a0c5c08a80ed032e084c046814f047d06b666e8142829f0174156836e811b0ab434c861d02760f3c07f872509ce43240d6882510922b340a781db0fee200201ac361006a02bc5fd811c806b1a1c1b08035062e04bc3038115070a03ac27582a70c7a03b40a181c9055a041423b88f91616015c0464385820a06de2c28114806b0d843438385006a08fc28e8b5d129e06dc00786330e061cc20dbcb5d129e06dc007850308462eac3c8403588ce117c09780350286309c450882b0a3a159c0c780ed01f60ab456681258786108c20f81a9024900d6316863303921dd4233845f025e050c0fc8c271142200c01a87311a920a14211841f034e06a47a28124806b0a24151820900da0c1401a80fa870b04bc1b083170152119c84a81f5022a0dbe082836591f2050a1b1c5d502090c5e18b83618b8606f218bc22f025702bc2e1811c824f049c09583f684d707e48e340a184d60282185c31706150d7e9cb82c086bb184c3a7430b861601b21acc145002a03421abc77306162ce20dcc601042e073c0fd81b886a314e4082434b83ea40b219dc7b90c690c862a0810482c704ac09381628577213c71d884f10f63b2415d87be848304bc090868901a5076652c868914ad03ce43e8a4c815f04bc345812080a3090407683210eae23347548051202a21ec1a5805c80a302bc0618050815f0cec109824101da27f40288027140232ac502405181da09041908051092a2812028c05d069603b412083210eae23344ff805d117e0cec4f98051015e3b644f840af867e4052028c9ff01da27f4754890914023624777875721fe311c46688d3119606b444788a51172098c55680511eca2bc42a68c4f03b212d43f988050e1e1d3410c812b078e152415c808701e602ba190c33b151e03b2120c33b01da09041a88357151e0d62117c22f0b8a0c821acc33b140a03b44f9899d13e10d5e4f8802713fe181c02e833b13e6170c4fb853b25f6275a1a8c2411db20d44343835706b227da1adc84f18c222fc15c8107009d0d6607680710e8627e449e911286af) (ReplayFast.packedGroup 6 0x1160538a58805f024406180451b7201443ba85c31b220ab44cc8ecb111a15fc017416da4ba2732068c61106220bdc19840c382da004c5fd80131266030a01dc32f035200ea061c0130b86349c05880371b2a23344658b2d05f600d418782ab0afe0ab470b887a810728041568d98808b24cc00940358a7634d200cc5c9002624cc00c80448027030c01a801300ba1b240cd8ce50106034409a819b050e0f1400985c301fa00d407d805100ba04bc303816e81a3066c0618035002601743648ce5010603420cdccd701850616563866c81071ad4308808319ce1c14126818482973784221887a8187004c02e85c3029603f429d80d3026a04ec01a805101f60ab40cd865f004e030c090828705b617fc4cc87d5078a0dcc446881510620b5c661834d1afe031411d861f100a21420cdc013006a01440a582ad00ba170c07e853b01a600740e08999111a31f40a1416f86e60ab429d813b020a002c2b883468297004c01a80510eea170c06880c304ea36440a5857f141e171c83e414b9a3e41f450640d1806a004c0288a8f0eea170c6c880d1055a15fc84f40ff9a3e21ea068cdd9149500d60cd8fa1002601742e180d101fa14ec0e0812f006a07d43e988a90fde213410e8899050e034c09d8b9f0242041436d8c8d15e215bc272403580262e7c1da803481a33e8400987750b8609d46c88b9f03360c4c1da80351b1a0ad4068857f1c2e2a5a068ca4b1ea62922053d08d1a2100d625f805d07460afc673824f16a23dac7d383f1002a00d2041c6b51632059c308867f0cfa09340b7404587461dca009c5c3008a029c09a80fd01a203fc0698083173e03b414381050a72004c0a140d1814e08fc0228039807204ba053c5c320e6170c13a8045173e379c02280d1014e020c17d8b9f0cbe23344658b87105e2cb42688f991daa1c8c403823925460f2415783731c662a6a053c0ff173e197c2e18a2113ee2a3c5248d1f0eae233446588d5170e20bc59687af1db228341e482af06e62a6c6d48e6318aa220c1a682d7039e029c2ca814b10150346068816d8b8641ca068c5c304ea011417d8ed9035a034429d857f02da4e4c7008a58835b011476c85c325ca221c4768b75173e379a0b6d29f0baa29648948a0e81ff0bec5cf86af1db2184458c816d19ca03fc67341858d06050412b8dbe82db1c6c5c641318db210349a140ff84ae39a43418dbf028103465cf804481073b64022c21701a204d411f81050356011417d810d11da20940d68286808b170c07e8539047e04d4022833f01fe1ad430882fb0262175404180ec81ff0cfc0d585c301fa048411f813502761d9400e812f030a3a9447688eb11e6209442788a50f5e03fc17d85d5045216040a1829702a2100c2038395047a19b4337873d09661dc40b684d481ff3a9429c88ed055a10b2068c5c320e6170c13a85c301a209fc72640d184fe2932042c5d909fa165a022c5c30d1e03fc24385c3010a034409d8135024203f40698105050e14e40eb88fb11da23ac4778c651172050c14b8719066617fc8e98e7908f621ec02282bd0481075e14f80d1810a170c06882750b863a1c0eb8a0f0792422c5c041d78b86075c4768b751f623a520ebc57f110d03ce199827a810b030c04240d18dc202462e18e86810b170c347809101fe170c6dc91f5010a04d407e828711f623b415a81ba810b170c13a91850b86485c2e18e87090e1a2404283291b9a170c4ef40858dba1d5c5b88c231dfe233446584f909b601144528b2d10ce149c042885d20a902462e180d1012203cc0ec8a5a81e703442e18091003a15fc0794091867e36e4048823f01fa034c08280ed025e14e4090818504b5024683991f503ae288c52c8a5b148a295c4fc820b151e01ec0f08b8116e207b429d809083af3a6c2bf81d683c3233446988cb111e229461e88b9165a1a5413041d783ae292a068c0d1026a0074097823f0242061406981431626097461440d18b8641cc2e191f516e609d200cc3a3057e339c17d8b5103c2006406882b082630afc1d18131040509ee13d8718845b08b405641d790fa29244fb8601151e1d5c62388cd11a6232c0eb81cf114a22e4596826081ff0d2c08a81050b8603fa1a5c5c31a4d0d26018871e84c3312c75286dd1f1e05f4130430f9496293447e8a4485634e5c0ab8efc833f0ac40cf42db987e2b5c0fe413f871a04fc37f423993f2175411c425f9702097a155c9f9140e27fc47e8a00850b04d411f812101da23d40a1427f879e2e02130c0a115e1097e542810d14b508869388a1683c308840f08093002902160428a29144623f45154085810a296452d8f8d141d02162ea810d1cc6394447e8a168033006477e8145010a34b4049425d916a0f0c4528cff1ed508de6ae82db05dd085e1878a910269021e04380cc842b0f2c13042018e7e0d242cc412781fa14ec32f801d02761f4c3ea88a911021394336403f86960a1a01cc03f026a1bac30382fb0b8603f429d8ce7046e197c00e813b04021f5441888a70cd64ce425a8ed9050e0f2409382170bb600e2100cce70d8e0e946738287055e0ecc076403f807e2fec08a80d30dd6197c00e8c0301fa4064082403f807e011c0a185330dd61dd432f801d0c0e04ec17d85c319ce48f404580fd05461b1c29d8bfb01a60854388825f050a09fc12e81c91602)))) (q (q (ReplayFast.packedGroup 6 0x2fc20ecc0130f99075e0099092837f004c0df41d1802625f20e7c01326e9072e0098bf88317004c0c541c5802645aa0c3c013030d06e60099202835b004c49a41a7802629f208ec0130239068e0098a2e8337004c50241998026274a0cac01314a106460098a8282eb004c545416180262902093c01314bd042e0098a7481cb004c4f640c78026286a05ccd0d217a23ac1349326814f1a9c24540018026029c02e800114ea27f40638a710eae233452b8541124a2d245b780531a5618d44658aad01722a5c3d289e4818f004c00089fd14ea029c013898d018e042c51340c78002029c0128013004e295c2c18a39034a0a040d485c126f60b3436a40a78eae2334000808314ae150453b85d5124a1d5c5b888cb0dea2cb44f280b919e2039443d408381520092000cb61018e0004053805100ba32ac52d854101061a6c1fd40c78002004c02882ad00ba3c946cd40a78002009c06380a7131a009c028805d16c217fc4478b4916020b3c43d85411446306452c40a7818e0004009805d1e4a17fc02880a71bcd031e000802500a2049c013898d02c2226441187fd0b4a0ff4013871302ea278452c81d518fa43dc44a8d11103e0ab406381f90dda0b547e982ff041205e414d41758bfe01742a0858302ea01c41f487471a8627747ba828082eb01742a085ff1b5a17fc157837d1e3905862ff805d111e31f44f085412701049e009800100a239145b0801313da009c53e83fd0bfe223c5c38c7d0d2a1a4c3ab801314fa24d402e88cb014e1cfc16a881706f6072c19d410b991e2a9205bc6a70ed2091431040438eae232c59688d3113a2334021808b870232a2021cb491dce17fc084938d10be1e6429f40018216010c0128757119a2d24000808b181a28c2045c757119a223c4f78bb711a62d4c1fe80a914c2223c0ea8b2316ce17fc5a48e7f1dd21504695887b0bf218d40cf87b51022111c74f8587003d00060098025008602dc0858757119a00044658b6d165a234c44e897d0bfe04244478bb7011500063ab88cd111e2edc4658b6d165a234c44e8025000217fc0848b49181a022c51140058dfe1cbc398852d024d00063ab88cd111e2edc4658b6d165a234c44e85ff0212000404589e080031d5c46688d316a6232c596888f176e4e342ff889d02120ff43898b490cbe155c0ea8161000a28d40ca80a903aa3ba469585ed0bf2217440884b900023a7a002c88f03aa2c8c9c68b491dd2213c2ab8487015234ac24085ed0c6a176c42a88530efa0014776817505a50586466888f176e232c5b68b2d11a62274045c0a90bfe150443d82b30115042e0128ea9021627e206ac75711962cb406a85ed027f0e2c654410b940e1d5c469889d11962cb47e288cb165a233448480a90a8221ec1738cf105720adc3d140cd976601b205bc043016e26346dc87571e7223348e589e6816f263450389ff13ae40943ab90ff16e202dc46688cb03ee07cc4478b49114a2cb480088e90ed22bb43bd834109fd010e00985ff151627b4012875705c6233446988cb11aa223c5c38b53113a2cb43d7813f0086442448340438026197c4f68e451646137c2ff81091f8a28142ab8713019a28bc0218cef14bd010e38688ab0d560e0c148824311ee010c085820e819b004c50289ed1c8a2c8c26f865f0e26033449a83fd055a205a066c013126a03346fb87c6827f004c2ff8a8b235e31ca066c37b1c05014e3508c908087014c0e8829112360b7420482b303321f5c06640018eae23344478b491cfe3ba469586690fce18d44278b87108607540ca8043033e00040d187b90fb100660d38018824f0a8400740ff8a76052a064c0132311009607d80ff004a034c2ff80fd01da049c2ac855f1332205406482d8824f03fc01280d301fa03b40a185ff03aa2c8c59a888d0ab6266207fc025055a03b2064c1d5028500ee1c780c91cdd009601289f71a3e3824524801314a224643ab88cd16922e1c9c68ee901fe00ec2f68a450b0e00043f440ff8eae029e9c088cc811730f45a48ee9271a213c2ea8d2b0bda217c2cb874d085e409a01dc38f195100e609c8cfd027d009686693af0c0a00bc3ab88cd111e2edc0128dcc805f004c137402583aa36cc466888f16922e1c39d8ee91a5639fc64385ed004a11d200cc39b0075004e0098bfb0b8600bc04580391f42029c09082fb025e050c00c80fd050e14ec0e2408b973e00e2017c039173e00ba01cc5c3002624cc01c802f01a603f407681c1005e00741a880908073004c499808b01a6070407f805d007103fe00e80fd01da14ec0484039807208fa048cd430285022e0489185255a022c0b09217055a1814300812714a6246476c8d91148a363407f874103f206e4637882311323f2432486ef05d905860288a068117004c3ba816113be16244ee85330b1a26ec0d4923d0b92339c0458b830546237438890e5084505860b08a6f0ba63b64509416f851e003c0d0842082c33b64009819b202a05bc5258a150a760f649be937b02c2174436c8db9205505be80a80fb032205ba0cdd3351db2405407d892f0323049c2e98a0c82df27fc4eb85d313e1049e29d81d50c02316a083c12f0012181c09340c38c0e39e4083866a8123024400940a7805e004c1d6819081230d5c363830a80770a3c211402f802600bc2e1803b016100be0098bfb005d) (q (ReplayFast.packedGroup 6 0x842f6863501ee217403b854123a6067c0a5909d10f601d43d28003004218d40cf86690fb6195c3fc85f91076076c2bf81fb01ea008c5da40778eae23345a48b6f00a634ac5c380210bf220ec31a83fd067e05f44658aad11a622745a988b914c20ab46878de10f72427404e8a59209e05a404381f90532192c1f180771a3a38fc11c8128810f18d43bf82ad0cd21f6c32b87f90bf220ec3ee81db01de2ed464380f90047021c76e83e2804300840118bb481ef083c0da817902fa1b6436d809d0a821d5c4668b491a56014c5b788cb155a17e431a811101ee0fa45a7898b08de279c15687a510f503de4f780f7192d02765308a5907d202746c041298e460a3407940758a8201d42eb81291cad05f63ab88cd169234ac0298b6f11962cb43708b811f1611743bc817d123a17e47cf8722841f017410681790eae23345c383fd0dc20ab458f80a9255a06cc0b3420d94c202a49a040ef855a03ba0b3cb810dc22dc40be8757119a2d245b788cb165a234c44e88b9170e35d469582ad07be2c7c59885ab02cd070e5b78d751a5617e20dac179000a06d44848051140e27c43ab8e27170223344658b7107ba2d2459689f90bba120a0dac17907fa1d5c46688cb170e38c45568b2113b2283c80a806383f248e40d980631f91059e3708f9f02cd05e60028e93000a2804302875711962ab4469889d041e0cfc4f488cd125a0ff40e18a8500ba0ab40fc923914b637847e481b30ae603d42b681791a5206d43bf883d07c5070e0808005140218143ab88cb155a2cb4469889d16a627a41fe81f90386064c186832b0e3e0a6c3db820d261a007a121c5df07ba1df211ed30d147907ee32b86350ff207ea077c6570c6a17e43fc80ef03f7076c192877e81df07ec68782ff01de044211cc48f0e31083e50b884313d1059e2fc879b05d21c62019cb810321001607d8033023a059c0cb8005004e00740978051055a0174303820b820a150478e40338066082c093858302c208bc017420b800a0174013805102ce082c13a8387006a485c156820f117e2332107d2170c0e3ec419a89de841700cc117800502ce090c0284167800a01440b3810500ba1504013812f055a22fc4118195037303ac1078142832b009c097805d030a0d9408a4167800a059c05881899a4e06160d4853326f620e402d85e91f8e3d249ab4167806608bc0708033000a18c441c85c10a3a2d740d48f490846059c03692350a0617cc3c841318afe0652066c1b90167043409340ad8d9e033204cc87f1552283a002c099015a001409a811d01da08fc1368104800b02b411c80990066041409880fd062e02c43278533020a150411f80ed26f606a400283e7031202cc097801d00122fcc303872f00b60612059c3e70c9e1ab48a087770c7e118c22c82ba800b4dec3278533020a150411f85d5000a0c9c097801d001202cc28b86070d9e016c250815b088a082c4758781078606161b58211055a0612105c11d01fa21bc5a4821d0ac20b443b64131847200cc11780e1047a04c2056c0ad041607048fe824383621402105c0ad006608bc9d8822f005e08bc10542419952324446688cb07120e2c437884f165a3e6476a84d103cf035439184df09b21f8c23640ad8066090411c80ad03ce349c11ec1a10b820a0c83441e7815a349c056823900660384098c1a90b82425483492110d860a8c1b0800e815b00cc117802f006608e404c813107ce00cc0d0864f0eae23345a4876b0ece0dc43438423081a0a8c5f98d0b015a079c22c863e8263193c00284870eae233446988cb1692227459687670d0e04c443f827c847308f411c4241a2ea08bc839423d847a4ec4019822f23f908f6019823d0482390c0174241845e390c0e0423da59600cc11792a6847308e4143423b872603f211cc0ed023a38c441182af047e37140a142298eae324465488d311960e0444e8b2d07b610020eac58302c103461298248813302a4068811d01da08fc07e81d5026a041429c809883ab02a406880fd03aa0414101c31701fa041410180bc841f0ab413540d1815241cc05493b101a202a4017820b8eae2dd4864827481a300cc0ea80d104161d5c469889d2652309c999420b815207540588203a6f606a41838309024a09e400740c193be030452540d18d5a0be4068812483ab02a434780a90066075407680fd050e082c101839c8417047471888eb108a0df4157813500764d7c1e488fb005a10145b486f708a9080e08e837d055e07dc097801d0c0e06ec65c41d58152349c05480330a66193c0ea8203019303240ca4203a76249fc01992cb1c6221144758275079223ec20186d905120bf486e41d583aa00ba0fbc6ad06de0a8c09241d5806607549d88e312595075629988eb01624dec2e882fd024a1de436786d91c3907060b08583024d0016356800482ef309c4dd40c18eae234c44e8c2681230c6c18f806c8067000401980270182070407680d302860ab402e81d50642310a019c001006604d411f80ed01a6047409d85ff020a06ac15680992192150c4128c6508f61faa041c0890dfa045a019c001047e062c0008105004a034c0768033015215042ff80908067000406985ff0e2604141fe80ed023a1a9c041854102860754156803280cf05dc2cb40138026019a0f9c01306450136009804c83db004c19c41e18026) (ReplayFast.packedGroup 6 0x262031c713008600b4008861d0cbe026c031899d015b010c016890d141a3ab429d824080c728244888a210a7632a4648875706fe0e0446688cb16ea1aa459680ab1daa018c1ed812d068a03fc38f409b80221ab4308893d013226743568611127a4a9a04cc02d0a01010e0168043012b28748368a308087010c00bc02d1696005c5c0899d142d010e054804320e5014e00086ad0c220e1433e88ad0e9e0bcc0f18a930c72193c8f04043815200b4008804300f6349a021c75711962cb4469889d005a014c021929f011715bc620407b80021844356821e80a700b43ab88d311962274596929f0086181c61a82df02120252021ca15133a28a2010c021033100b60168a1d0086014c5428757127227bc15a8a610a82008a029c02d20e600040168011045e0a9c94b4043841a00b6016804300a61d5c4658b2d07b2097a03bc06b20d1014e0548d27007700ec00040438086014c6938001008600ec029c0110eae232c59680e701321b642e2800100a6119c22f80ad115a18cc8ef85652679014e00086cf04a2014c11a856880a70004367814f0c79010e02180518152349a021c001002208bc01dc037016100ce8f0811b08d100b60088a0f0eae257450788cb165a02a47c592a7045e285a012c001065e086a008c011004a00ae0ba875711962cb406680a9005d009601280110eae232c5568f72804b00440128a27133a284a012c0110eae232c59685ff11a622747e288cd111e2d2405b8bb711aa1ebc01280430056090c04584808057288c1bb83c9005a21e2012c0110eae232c59685ff11a62274466888f169202dc5db8a0f141233bc09f8480802300440178011021617fc0938175018e1d5c46688cb109e2cb405485410baa0434100887a802300040088a570b0e272c15380371a4d00460088a61143a17fc3ab896513dd0046008802b0eae23344478bb700860092008c02b0bfe1d5c46688d31196223c5a4889d165a2edc05b810900220092015c00101521d5c466888f176e010c0158a0e802300441218e8310bd00ae15391be80230f6415a8b2d155a35947a18b69002100960008a0d245a163401b89be80233a5c59840058596000600280010066017402882130076047409d8135032e04841568053004a03f430e8c0d066a238447188e50e4a2e9c304860b104a22e43d780c50e9a1e4c3f980770c16026c0ed801100f600aa04dd04d1f4601ee371821480ef1a8435182c680a700cc028803b055a00140908001026a04ec08e821300ba04142a0805301a601ec47088e3103220943ea88b91fd207f470585fd0c12182c0e4809b022a01dc081871f04ca1fdc3d28fc903b619047d1407781a61a1c03b409b8bfa382c15681fd02760474232863d0d0e050c01587a50dc61c7a03dc03b0066014408e8001181a04d203bc1c901c618e2029c5ff260100ee0298001042600cc028805d000a00ec0d6819100f60ab409385410046039201dc03300a200ec02940758db61a2c99c8d451a1e0862029c03300a200040028a2b04261d5c156805d1222288c2a0802313b500ee1c38001151e32a2019c00500020a140008213006605d450381b1146100ce000821300ea00cc03b803b013628842bf80528137026c01d40538002084c510805302cd01de01d807701370004109827e80770004109803300ea2dac01d40778002084c0198075000a28ac0be80a88067000400281d9006501d6000800521a22e04500403b800200148648a2a800303ec000803b00ba001409080ed020a15041568075025e3d440a14075807601d41f48077000a18446c08747013a030c05881a901ea026c077842301c60e6c84a8d7d06b503d6383846e81df01747e3809b067a412c00c84e903e5030e03a803b07d236043a39069013b0e6469740758076017400081050a820014076811d050e0df403a80af025e181c9d188db0ed901d60008287018601d407e40879a1e021a03ac00101da0abc08e837d0076041402e8e3110460014090813b066a1dac03a86090c1623840628793028607e456683d507ae044404e40c3800204740768e3110460abc03b8105000a41a40dc86b90c2206a40a18acd078648d431c863d08ca038a03bc00101a600140008121007603b403b811d0f42050a03bc11d0d3617fc02e82af06fa082a01dc00100ee03f40828317090e00040768005024208fc03b80fd020a14e4370813b023a050c15681f902b200ec6378c6b0c160f8404e88b711c223b473581c3058604a204ec82518ca3f24043c2ed0c9501de000823f000a062c03b8005000204840a181050dc203b409d811d01523e2c2a085d511da23ac6328b49109e22945b78d2b013a045404380af025e22fc15980c2813b3e2c4768c650dc248ca043c6110b8a11946be89590d0639a431e84ad051e16740919141093901de002815c80eb0abc0f8406387ba14fa029c53b0eae117446688cb10de2d245968aad03a6070c7cf8368804707e446688cb036621ec55686e3066e0bfa010c587024d000600280010322066c0d683fd0c0a03943ab88cb155a008419f82ad00c6049a010c005000206440cd86050eae03940d680c7055e48e41eb8413024d000607d800100a2281c0028e27069d000e1128124800306d419f80010c3a05e41fe8757119a234c4658b49170e213c44e8aad16de083c0298d2b02fa))) (q (q (ReplayFast.packedGroup 6 0x2cb44a8409b80060174054809a82cb000c743415b848e288448c8a4d13be0e2c350806380c6317a017c04315223242001c0430022000c013802f02ca01c43a181270196075206ec4790061032e0bc90230d9e03bc065814f02b603720b2c0030022013c0388743008600bc5488757119a2d24693866502f100060b2800082f70bac0004179843e00020bac3a7000105c611b800081030204000416d874200020b5c353000105a60c1800082cf2654000415f893600020aec2a700010136026800082b3235c0004153877a00020a7c2c1000101e603c800080c30184000414b853a000209ec13d0001050613b8000827f2d04000407f80fe0002096c8ad000104a6785800082373e9c000411982f60002002c0050f8104268ce80008207063c00040ff8592000207dc16b000103e6865800081ef43d400040f5800a0e52077cafd000103b67a5800081bf088c00040dd9dfa000206dcd5f000103664a6800081ab0eac00040d181be0002066c0dd0001032e06c800081932aac00040c7800a0772062c2ef0001030e15f800081770e7c00040b3872e0002051c1e5000101560f1800080a30cbc000402f8022000c027802f0006009c0218a910929013e0008071057e03748348b51233a43cc7c4878516b5000e02781c10006013c01680c8809f013c8ba8051009e0044001861d00861c4c548875711a6232c44e8b2d00aa039c0399333268a1754898407380020afc308803d02f6057a02ac04315221d5c4658aad165a234c44e8055144224644ef8a33014613440c981f9210a2b3439e82b900e501562c4805480a3013c02840ab946629149729145177d028e1e78a20809f000c016804f20e5024e00086ad0c223cfc13b82a4809f013c0018043152200b4243861d0e261d5c4658b2d00aa28841bc8a4480ab00143ab88cb165a23344278b4910de2dd4021810100220cfc29d81d30ece1dac123805509a2180c0498b6902e21aa405584df09b215843ec80a30195024e3ab88cd1692180c4658b2d09a21d9c3b582470a7621bc0e9884f00220cfc1e88ed503cd015600288cd16921d9c3b582470a7621bc0e988cb165a213c5ba8011067e031c08c81931daa01542ed8723106e0e42027c003005a41cc001853300862a44327802d0eae000446a87af11962cb400880431522000c15f8275079e1dec36c82fd0d9e1ccc14480d108060dc42f24003800600bc00181c10086000c04c875711962cb40ba8011017607640594003809e024c71b80930086013c548875711962cb4469889d119a000c6548c91048e3ad44478bb70086477426880c2809f010c008833f090e000c5488093018a24e453b82a91462294c46688d30a7615fc5a4884f113a3c4c64886030d4a029c652866910ae17fc3f3843d10f610bc02740c7800a091c008833f14421f0429d81931daa04640a9814d0bb615842cd80db0e45024e021800300022a4400882bf0eae23345a490690b8a17040c6839f044a0d9c1fc809306da249c6c781450281031602192af04ea02fc3ab8c9119520e2c46688d31196091c44e8b2d09a212048c240038086000454880110eae23345a4876b031a0dc401c80031f4d030e1c584808177000406e80570ad20c6c18f845700da0b240ef806f058902de469889d148627746138a3a80b70004197839700ba2d041f483bd0f9e03a4178841d01b206741ac404980b624b2021c043000200449918d26806f02640eb832909a500460088a91006e012405840ad93be0cb44e24037800200dc0248d26813707442bf81ca809300446c18011060a026c02480010352326204dc001044e0b8204cc1a30652039204ac6ff19fa1cd2048c00101ba11440f28090811f193c683405b96561892022ce930d36069201dc35f0001005e15082928023004400b8020806b11e43d185e1178d005e008818700860702008c045006a02c42438017007600d40088775020236443ab88cd169202fc74381e100b62d544ed82b50045016e00b803b00b61d5c4698b53119a2d244868a0913b2180c6ba8c5f03f20c74031c5f91f71016e50b8221223227a201dc03b008b00d4693403b806a00ea021c037000100d600b803500861d5c4658aad18424fdc2c181e08087010c00b803508ca1d5c4668b49000241a446b92b88087005c01a8757011e233201ac043000200d402f8017006e1d5c46988cb113a2ab402d816d0b0e011202fc00108ca235c834405b942e273c4f482b504d6296a01ac0350087038400080dd065e06a48814035806a000401b8cab034900d60008037002e3a4a019d0630c6e1384019402d8002119406e8e6d01ae094402d82c0802f005c072802d0346004401381a70c0e031c02e92fb0a82049a016c01700420004153802e802f00b400b92a720da140200bc02d002e0044013822f0022017401a921704ea017c46688bf1cbe0ad44ae402d805a03840168017045e02c2016c00100220a9c0c4402b800241a41d4828104b214cc724802b07d63d247e3847f244602ea015c00120d20ea41408255084614cc25585f50e3a1e4200bc011004e1252008c02d005600b404a8017005a004450e8b4b056a48e44f74011805a018c021899d005a018c00880ad008728244888229145100460318011133a010c016890d142a3ab44ec88d3119e227434c869721ee0352008c011045e) (ReplayFast.packedGroup 6 0x240068143050e07d41ec81f918d6000c1828315012203aa011c00300461b640068143050e041411f81f7022a11dc0fc8ca71551008e011800d01ce014a011c00d0d5a184402b80e701b605ac22f82f502b2418a006c0030032008411f80d30bfe003409a8105007e15042ea803501fa008c32f81430fa20b94145803b008623b447588771692213c3b386031d92165c05380590e4621940b984b908f215ea021c00306f2041201ac00300320084082823f007e175401a833f001a04d406985ff008604bc00e80091a1a23ac5a48f130096203405c4043800608fc09a80d302863eb40018105047e17542a086d920d202ec359822502362ee409183c30b3223c4086403f80060064082803501a608fc01c812f004606344708c65011500ee76a86f511da23ac632884f010a191201ac0030032003409a823f050e041401a85d5203d00d60018143001a034c01a80a901f900d600c80210006041429c85ff047e0a2c09a82e5050e004c32f81bf203e2d5437a85df11c2238c46d870d037610ec43282bd0f4607ac25d84490865004e0018019047e0074004902e801b000c11f800d006a00ec07e81050baa004c0978009017a000c0a180b300a206a421083c31f86309a009c003020a03f42be8115016200b405980c300a24dec0b780130a36144c0bd8d3300d2018201dc0030032034c006803502860cfc2ff823f02ba03ac082854101ce07e42c28115007604bc00e8009184e31bc44c88a1056e223c452882b1c8e19b42a6813307c2028201dc5330186357483485c500c60a8c04a403580060064010800d01a617fc11f8287006a03f429d8143020a17540fa811f007e06ec44686f50dee2204723857902c63b2201ac003050e003406985ff047e057407581050a82050c0fa83d9062a3dea017cfdf0ef1008e0018019047e04bc0048c92801b000c00c802101a617fc11f80a901fa008c01c812f003a00240a18c271132227444788a5001a23bc7c28d6b0cd619b40e684490422001c0a98865078641543c04023800602a407e80d30bfe08fc14381f507b2050c0fc81050a7231bc6288009060a05d2010c00302750066001811c802b184c0474003806a000c035401180ee03ba001c0030162004401083e902a60064074813f016601744a7842302aa00540a2807f021241a200cc01100420fa40a9813f0166008c00180c3004e00bc0ab814f018a042467580970f22022415092110bee00643678cd4805f0084013801107d2054c09f805d004600bc0aa817f0d9e00540a2815f011a08c403f8108805f02cc061842324220a8c68b8097018a03446bd4021804202643ab88cb165a008c00180110186010c03980831a764cdc1e1805501ce00bc05985d5019204e4054803b05e60d74037408380e6010c3154055a662081c838403d85e600f408c402f805e296a021c003081e010c3ab88cb165a234c44e88cd114a008c0018011018601cc0418a531232288452292e5228a292c0558f99186a310429e8cef10fe474c32781ef08e214cc386804713be129443285e108b2306c04f82110c2a01540e34083808601ae011800300220524834806b014603b2039c023002201cc01a40438eae020c021858d0135020e01180830ead01ce07380728107000c02380430106026c2c78b1d016d026e469889d000627540bb89cc8087000c02180b08073049405d80c300721b440924023804600860018020808b055c0a987cf0189008e04d80a50046000c02280bf06323244001936d0d36461205fc0110006030c056c0b3027e0fa40ab809d1a1605a2022c0a50046000c05683190eae23345a4876700060112056c011018602cc09f83e91a1602740b485c10e15029601180270135008e011809b931a324404cc0031b05020e00180ad0182294a011c0030046000c05880830006052418c801101863244654868706e205b45a683f90f9e03ea041c0030022360c01680b30186039c6ae80630dfe003c6488687014a035c03f817101b205a43e7809d0d02142489640638166052c1f3822c80870044061906905461acc04e8083051d00d600180b0805b0f941158152804707b42c381d08007008c09380030b06058401681308007008c021800301321d5c466888f119623543d780e5013606440d188d3117232bc0e784fb024e2ab444e810b035a07e4580806312d22e540e683cd057200d2031c8e92002136c031409b80460394021800301321d5c46a87af11962ab4469889d119a042c0c881a3035a1a7434f806307960f342ff81f918e62e5409386e308f20d244b440638086008c0d1800303220a5c0d68011067e43bc0a880f480630334834806b014603fa017ca61040e2962011c02f008604040118a9110b223344698b4916a602fc0b286a10d464ab401882750b12012630180628063010c0018a91004632a442c88d316a60404522858302b5008e0118003005a038c018868b266600de0a090688063000c11e4023806e1dd404d8043000604045488757119a234c46588d5111e2d4c44e8aad0f5e0124018869b0d4645e45138a5713ca15042c18c5f03f2008c00f8209056e1ed43fa80c68063223c0248b49038a197c5388a2b13d2296c0f486a70d4a012c4b485ff03f222bc324850508f21be4018826704e6054431a40378136000c02181d1281a175401b87571196)) (q (ReplayFast.packedGroup 6 0x3411d400180060004001800900320084243800d01fa001409a8143042e07e4007805d020a001c3b388e111c6209463288b9195e313c09b84fb00161c7c3d28daf01ba1922005c003000a04d41e68d58800f000c082800d01fa16040018019001200840a18005042e003c35086a3020a00346b8805d026a001c005818111b61fec024400b8012000c01081f9000a04d414b83cb001620946328c730c96021c321400b800600640108009000a04d41e58881116e238438c86030015001e001800900421a1c0038611000a003c082800d1ae2050c0fc82170db21b8c372867d095a004c008882518ca1eb4180873d056e0bb43244011800600640108009001e01740028217001a03f409a8881103a004408840138006008400c80090dca1b8c35086a3000a085c0a18135079a085438785f90f66180c00f88e10ffe317a007c0030012050c0fc8005042e04d411f81ab0dc202d4032400d80060034000c143003200040018009025e02bc0028897026900360008007001a038c01b400d80be001e0008021000600640048005026a034c0c5869b0bfe0174006833f001e03f46d78c090ece0ae415b8449089e238447188db0f2e001c63288b91152098c425880d10ca21840f5801109721b6c14a8074802314ec033924c801f0024001800d0186034c2ff8005026a050c10b829703f2003c0e4801101f5003e00c80090d3618845c88208801b00040018019001200840c5805d01a61a6c0028135050e07d41388377078a43a400d88e111c6236c64e889118ca22e44168b0110c20d340d78788801717e4079849109ea165a002c01900060004005812f015e001402e81050a82050c00480030db6181c7a88c7303ea22641f48153114a365a005c001000600140058611020a003408a80e30b0a0504075805101be360401281a90e8e01e407b86b70065003602f80b11b0201440d48079001a035407c846309c635f4125400d800201f4094400b8006050c0fc800500ba034c2ff81050a8236043a3800b001e03ac18a80f1015a0032007c0090002000c00c800500ba034c2ff81051b02150434d805b00a207d408f8c4311b607243b683710251002e001814303f2000c6c0874700ba15042e085c5009a01b4075831501e200341f4809c800b0024001800b000a045411f86e1028607e424481048017000c00c8009047e002c0008003000a062c0718141024900160018009003208fc002800b825e050c97b8c26800b000400180190012002c11f86e103160ff402f80fd028604142ea887f192a00bc1aa88eb0d461a84305884f0009002e0018019047e003c005812f028632f4613400b8002000c0c58105001608fa007c0010032000c0c58105047e02bc005c14301ce07e4005803d02cd002e00180090dc20a1c0fa8df507b223b44128c6517aa0c0a002c00900421b8429d8ec9029a00141a187bf068a182481540098002000c0904001801e02c4001800f01fa002c000805d020a15040048135004e04bc0a1810f050e01c43a180cb062d003e001800b045e045408281bd0006000402e81050a82002409a8027025e181c027828725f6050a005c00300020414004802701a6002c001802100ba03f42a08135025e181c00e8143042e07e400788e11122209463287d51ace3514587864905720adc22482650f460f34180400f8ece0062005c003000201740828541001204d4013812f0c0e003c0758c8501e2002c14380e10002030c00485330b8241a407789ad1f8e38642fd83f127063c1a007c0030002017408285410012013c0204009800600040138009020a004c00781f500e204f4059813f07d2054c0ff8157029e042467580170461003e001800902860004082805d0026009c097821d032a208c0074013800600941178112801f09ac075400980060004013812f0c0e017408285410012033c0c280eb028603c40fc8315001a030c059813f07d20112006c003050e07d47848fec8013000c000810502ba03ac0238585022a0a0401584f120d2115c12c8567020500060018019047e00340098015004603f400081050baa002400183170006006401086110cbe175409a853b0c3a1c4c327853320460504049806d0db2051c102887f192a0e2447586a9109e13642cb4009803a002464a40018006008c07e8105062e003401180150186000436086c300510006000800d004610341b78bf30542003c28d937b0161000600a80b30186003400086ff03421c9c1ff85fa800300b435686110166030c33e82330102045c147841109820002011c0030026003411f8023025e0024303822f036e0452011c003002a003430886ad127a04540828585006203aa00ac0030032004c11f8287002a04d41b1901e802b000c0118287002608fc08285d5002a07d408340158006041401180fd062e003401186ad0c22193c8118015028204b4014c0f70161008e0018287047e008c0148035026900a6006822f004a0382011c003050e004c11f80090286008c09a83c9020a043401488ec8047000c006810500061844356893d022a00940de4013800608fc0098023007200740048003003208fc0d591a2804702a40098003020a080c07e401380060a1c01181350152004c00680fd020a01ec18b403591f623ac5a48b550031008e0018105006a03f429c8023025500d6001823f0046) (ReplayFast.packedGroup 0 0x18001022a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466004 : (runProg 6 (evenMask 217) (s2466004,get4 s2466004 0) p2466004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h44 h51 h52 h58 h59 h61 h64 h84 h91 h107 h110 h112 h115 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466004 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3512,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z949 u84 84) u91 91) u115 115),Z4059,(R (R (R Z949 u84 84) u91 91) u115 115),(R (R (R Z949 u84 84) u91 91) u115 115)⟩,Z1608,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z309 71),Z3737,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1153 71),Z4162,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1796 u107 107) u115 115),(R Z2750 u125 125)⟩,⟨⟨Z527,Z3903,Z527,Z527⟩,(R (R u27 Z1347 27) u59 59),(R u7 Z1974 7),Z2840⟩,⟨⟨(R u71 Z717 71),Z3980,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,(R u44 Z2227 44),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3572,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1035,Z4091,Z1035,Z1035⟩,(R Z1636 u128 128),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3792,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1198,(R Z1846 u108 108),Z2767⟩,⟨⟨(R Z579 u108 108),Z3921,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1389,Z2014,Z2889⟩,⟨⟨(R u112 Z775 112),Z3998,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1513,(R u110 Z2304 110),Z3325⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨(R u6 Z1071 6),Z4111,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1685 65),(R u51 Z2607 51)⟩,⟨⟨Z421,Z3837,Z421,Z421⟩,(R u121 Z1251 121),Z1881,Z2791⟩,⟨⟨Z625,Z3942,Z625,Z625⟩,Z1430,(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4019,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1533,(R u112 (R u110 Z2366 110) 112),Z3378⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3665,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1113 7),(R Z4131 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1730,Z2703⟩,⟨⟨Z468,Z3876,Z468,Z468⟩,Z1301,(R u70 Z1938 70),(R u51 Z2811 51)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),(R Z3960 u107 107),(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1466,(R (R Z2142 u46 46) u58 58),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z878,(R (R Z4038 u84 84) u107 107),Z878,Z878⟩,(R u27 Z1553 27),(R Z2404 u48 48),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z973 u52 52),Z4077,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1613 u64 64),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z313 71),Z3757,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1163,Z4166,Z1163,Z1163⟩,Z1800,Z2754⟩,⟨⟨(R u44 Z534 44),Z3907,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u27 Z1377 27),(R u71 Z1988 71),(R Z2853 u115 115)⟩,⟨⟨(R u71 Z727 71),Z3984,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1496,(R u44 Z2237 44),Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3578,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1043,Z4097,Z1043,Z1043⟩,Z1640,Z2570⟩,⟨⟨(R u1 Z379 1),Z3806,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1214 u84 84),(R Z1850 u108 108),Z2776⟩,⟨⟨Z593,Z3929,Z593,Z593⟩,Z1393,(R u112 Z2042 112),Z2897⟩,⟨⟨(R u112 Z784 112),Z4006,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1518,(R u110 Z2311 110),Z3333⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3619,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u70 Z1086 70),Z4116,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z440,Z3854,Z440,Z440⟩,(R Z1263 u91 91),Z1890,Z2796⟩,⟨⟨(R u6 Z635 6),(R Z3946 u84 84),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1440,(R u57 Z2083 57),(R u121 Z2942 121)⟩,⟨⟨Z845,Z4023,Z845,Z845⟩,Z1538,(R u112 (R u110 Z2371 110) 112),Z3385⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3690,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1122 7),Z4137,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1741,Z2713⟩,⟨⟨Z474,Z3881,Z474,Z474⟩,(R Z1317 u122 122),(R u110 (R u70 Z1946 70) 110),Z2815⟩,⟨⟨Z686,Z3966,Z686,Z686⟩,(R Z1477 u125 125),(R (R Z2167 u108 108) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z894 u84 84),(R Z4044 u84 84),(R Z894 u84 84),(R Z894 u84 84)⟩,Z1564,(R u112 Z2416 112),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z4081,Z1004,Z1004⟩,Z1618,(R u121 Z2519 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3778,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1174,(R u44 Z1810 44),Z2758⟩,⟨⟨Z559,Z3913,Z559,Z559⟩,(R u27 Z1381 27),(R u71 Z1997 71),(R Z2858 u115 115)⟩,⟨⟨Z735,Z3990,Z735,Z735⟩,Z1502,Z2276,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3593,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1053 u69 69),Z4101,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),Z2580⟩,⟨⟨(R u65 Z396 65),Z3825,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),Z1864,Z2782⟩,⟨⟨(R Z602 u5 5),Z3933,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1414,(R u112 Z2051 112),(R Z2907 u128 128)⟩,⟨⟨(R u1 Z802 1),Z4010,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1523,(R u112 (R u110 Z2357 110) 112),Z3341⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3633,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1095 70),Z4121,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,Z2687⟩,⟨⟨Z450,Z3861,Z450,Z450⟩,Z1275,(R Z1901 u69 69),Z2802⟩,⟨⟨(R u6 Z647 6),Z3952,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1453 u61 61),(R u121 Z2107 121),(R u121 Z3026 121)⟩,⟨⟨Z856,Z4029,Z856,Z856⟩,Z1543,Z2382,Z3403⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3710,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1129 7),Z4149,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,(R Z2726 u61 61)⟩,⟨⟨(R u27 Z484 27),Z3885,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1321 u122 122),(R u110 (R u70 Z1951 70) 110),Z2820⟩,⟨⟨(R u7 Z695 7),Z3972,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,(R u44 Z2177 44),(R u110 Z3204 110)⟩,⟨⟨(R u27 Z900 27),Z4049,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1576,(R Z2434 u107 107),Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1025 u5 5),Z4087,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1625,(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3786,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1184,Z1831,Z2762⟩,⟨⟨(R Z575 u108 108),Z3917,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u27 Z1385 27),(R u71 Z2003 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z761 u48 48),Z3994,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1509,(R (R Z2299 u46 46) u61 61),Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3602,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1060 6),Z4106,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1676 65),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z405 65),Z3829,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 (R u27 Z1232 27) 57),(R Z1875 u5 5),Z2786⟩,⟨⟨Z616,Z3937,Z616,Z616⟩,(R (R Z1423 u84 84) u91 91),(R u57 Z2067 57),(R Z2911 u128 128)⟩,⟨⟨Z814,Z4014,Z814,Z814⟩,Z1529,(R u110 Z2361 110),Z3372⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3645,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1102 70),(R Z4127 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1722,(R (R Z2696 u84 84) u115 115)⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,(R Z1293 u58 58),(R u6 Z1915 6),Z2806⟩,⟨⟨(R u70 Z667 70),Z3956,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,(R u44 Z2119 44),Z3087⟩,⟨⟨Z866,(R Z4034 u84 84),Z866,Z866⟩,(R u27 Z1547 27),Z2396,Z3415⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3721,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1144 71),Z4158,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u51 Z1760 51),Z2739⟩,⟨⟨Z496,Z3898,Z496,Z496⟩,(R u27 Z1336 27),(R u7 Z1967 7),Z2830⟩,⟨⟨(R u7 Z703 7),Z3976,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,Z2188,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u51 (R u27 Z907 27) 51),(R Z4053 u107 107),(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R Z1585 u91 91),(R u112 (R u110 Z2476 110) 112),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3515,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z4060,Z952,Z952⟩,(R Z1609 u64 64),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z310 71),Z3739,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1155 71),Z4163,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1797 u107 107) u115 115),(R Z2751 u125 125)⟩,⟨⟨Z528,Z3904,Z528,Z528⟩,(R (R u27 Z1348 27) u59 59),(R u7 Z1976 7),Z2841⟩,⟨⟨(R u71 Z720 71),(R Z3981 u84 84),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1492,(R u44 Z2231 44),Z3254⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3574,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1037,(R Z4092 u107 107),Z1037,Z1037⟩,(R Z1637 u128 128),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z373 1),Z3801,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1204,(R Z1847 u108 108),Z2768⟩,⟨⟨Z580,Z3922,Z580,Z580⟩,Z1390,Z2017,Z2891⟩,⟨⟨Z777,Z4001,Z777,Z777⟩,Z1514,(R u110 Z2306 110),Z3327⟩⟩,⟨⟨⟨Z161,Z3614,Z161,Z161⟩,⟨(R u6 Z1073 6),Z4112,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1687,(R u51 Z2610 51)⟩,⟨⟨Z424,Z3839,Z424,Z424⟩,(R u121 Z1252 121),Z1884,Z2792⟩,⟨⟨(R Z627 u69 69),Z3943,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1431,(R u57 Z2078 57),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z832 65),Z4020,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,(R u112 (R u110 Z2367 110) 112),Z3380⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3668,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1116 7),Z4133,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1731,Z2704⟩,⟨⟨Z469,Z3877,Z469,Z469⟩,Z1303,(R u110 (R u70 Z1940 70) 110),(R u51 Z2812 51)⟩,⟨⟨(R u70 Z676 70),Z3961,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,(R u110 Z2148 110),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z880,(R Z4039 u84 84),Z880,Z880⟩,Z1558,(R u112 Z2410 112),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z975 u52 52),Z4078,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1614,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3763,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1168,Z4167,Z1168,Z1168⟩,Z1803,Z2755⟩,⟨⟨Z538,Z3908,Z538,Z538⟩,(R u27 Z1378 27),(R u71 Z1991 71),(R Z2854 u115 115)⟩,⟨⟨(R u71 Z729 71),Z3987,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1497,(R u44 Z2238 44),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3579,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1045,Z4098,Z1045,Z1045⟩,(R u1 Z1647 1),Z2571⟩,⟨⟨(R u1 Z383 1),Z3817,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1216,(R Z1851 u108 108),Z2777⟩,⟨⟨Z596,Z3930,Z596,Z596⟩,Z1394,Z2043,Z2901⟩,⟨⟨Z786,Z4007,Z786,Z786⟩,Z1519,Z2320,Z3335⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3620,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1089 70),Z4118,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z442,Z3858,Z442,Z442⟩,Z1269,Z1892,Z2797⟩,⟨⟨(R u6 Z638 6),Z3947,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1449,(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨Z847,Z4025,Z847,Z847⟩,(R u27 Z1539 27),(R u110 Z2372 110),Z3386⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3691,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1124 7),Z4138,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1742,(R Z2721 u61 61)⟩,⟨⟨(R u27 Z477 27),Z3882,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1318 u122 122),(R u70 Z1947 70),(R u51 Z2817 51)⟩,⟨⟨(R u7 Z688 7),Z3969,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1478 u125 125),(R u44 Z2172 44),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z895 u84 84),(R Z4045 u84 84),(R Z895 u84 84),(R Z895 u84 84)⟩,Z1569,(R u112 Z2418 112),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1013,Z4083,Z1013,Z1013⟩,Z1619,(R u121 Z2522 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3780,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1176,(R u44 Z1814 44),Z2759⟩,⟨⟨Z565,Z3914,Z565,Z565⟩,(R u27 Z1382 27),(R u71 Z1999 71),Z2859⟩,⟨⟨Z739,Z3991,Z739,Z739⟩,Z1505,Z2287,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3596,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1055 u69 69),Z4102,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1661,Z2583⟩,⟨⟨(R u65 Z399 65),Z3826,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),Z1866,Z2783⟩,⟨⟨Z609,Z3934,Z609,Z609⟩,Z1417,(R u112 Z2054 112),Z2908⟩,⟨⟨(R u1 Z804 1),Z4011,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,(R u112 (R u110 Z2358 110) 112),Z3351⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3635,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1097 70),Z4122,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,Z2690⟩,⟨⟨Z451,Z3862,Z451,Z451⟩,Z1277,(R Z1902 u69 69),Z2803⟩,⟨⟨(R u6 Z650 6),Z3953,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1454 u61 61),(R u121 Z2109 121),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨⟨Z858,Z4030,Z858,Z858⟩,Z1544,Z2393,Z3408⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3713,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1130 7),Z4150,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u51 Z1749 51),Z2729⟩,⟨⟨(R u27 Z486 27),Z3886,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u27 Z1325 27),Z1958,Z2821⟩,⟨⟨(R u7 Z697 7),Z3973,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1482,(R u44 Z2179 44),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u51 Z902 51),Z4050,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1581 u91 91),(R u112 (R u110 Z2463 110) 112),Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1027 u5 5),Z4088,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1630,(R Z2537 u115 115)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3787,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1187,Z1837,Z2764⟩,⟨⟨(R Z576 u108 108),Z3918,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1386,(R u71 Z2004 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u112 Z769 112),(R Z3995 u107 107),(R u112 Z769 112),(R u112 Z769 112)⟩,Z1510,(R (R Z2301 u46 46) u61 61),Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3608,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1063 6),Z4108,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z411 65),Z3830,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1234 57),(R Z1876 u5 5),Z2787⟩,⟨⟨Z618,Z3938,Z618,Z618⟩,(R (R Z1425 u84 84) u91 91),(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z824 65),(R Z4015 u84 84),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1530,(R u110 Z2362 110),Z3373⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3656,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1103 70),(R Z4128 u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1724,(R (R Z2697 u84 84) u115 115)⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,(R Z1294 u58 58),(R u6 Z1918 6),(R u51 Z2807 51)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3957,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1459,(R u44 Z2121 44),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z868,(R Z4035 u84 84),Z868,Z868⟩,Z1549,Z2398,Z3417⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3722,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1146 71),Z4159,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u51 Z1763 51),Z2745⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3900,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R (R u27 Z1344 27) u59 59),(R u7 Z1968 7),Z2834⟩,⟨⟨(R u7 Z704 7),Z3977,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,(R Z2196 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u51 (R u27 Z913 27) 51),Z4054,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R Z1586 u91 91),(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z953,Z4061,Z953,Z953⟩,(R Z1610 u64 64),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z311 71),Z3754,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1156 71),Z4164,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1798 u107 107) u115 115),(R Z2752 u125 125)⟩,⟨⟨Z529,(R Z3905 u84 84),Z529,Z529⟩,Z1375,(R u7 Z1977 7),Z2846⟩,⟨⟨(R u71 Z723 71),(R Z3982 u84 84),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1493,(R u44 Z2232 44),Z3255⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3575,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1039,Z4093,Z1039,Z1039⟩,(R Z1638 u128 128),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z376 1),Z3803,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1210 u84 84),Z1848,Z2770⟩,⟨⟨Z584,Z3925,Z584,Z584⟩,Z1391,Z2023,Z2892⟩,⟨⟨(R u112 Z778 112),Z4002,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1516,(R u110 Z2307 110),Z3328⟩⟩,⟨⟨⟨Z163,Z3615,Z163,Z163⟩,⟨(R u6 Z1074 6),(R Z4113 u107 107),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z431,Z3840,Z431,Z431⟩,(R u121 Z1260 121),Z1886,Z2793⟩,⟨⟨(R Z628 u69 69),Z3944,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1434,(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z835 65),Z4021,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1535 27),(R u112 (R u110 Z2368 110) 112),Z3382⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3670,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1118 7),Z4135,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1733,Z2706⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,Z1307,(R u70 Z1941 70),(R u51 Z2813 51)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3962,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1471,Z2152,Z3158⟩,⟨⟨Z889,(R Z4041 u84 84),Z889,Z889⟩,Z1562,(R u112 Z2411 112),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z976 u52 52),Z4079,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1615,(R u57 Z2505 57)⟩,⟨⟨Z315,Z3775,Z315,Z315⟩,Z1170,(R u44 Z1804 44),Z2756⟩,⟨⟨(R u44 Z540 44),Z3911,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u27 Z1379 27),(R u71 Z1993 71),(R Z2855 u115 115)⟩,⟨⟨(R u71 Z730 71),Z3988,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1499,(R u44 Z2239 44),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3589,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1048,Z4099,Z1048,Z1048⟩,(R u1 Z1649 1),Z2577⟩,⟨⟨(R u1 Z385 1),Z3823,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 (R u27 Z1220 27) 57),Z1852,Z2780⟩,⟨⟨Z599,Z3931,Z599,Z599⟩,Z1395,(R u112 Z2045 112),Z2904⟩,⟨⟨(R u1 Z795 1),Z4008,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1520,(R Z2328 u125 125),Z3337⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3625,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1091 70),Z4119,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,Z2684⟩,⟨⟨Z443,Z3859,Z443,Z443⟩,Z1270,Z1895,Z2800⟩,⟨⟨(R u6 Z641 6),Z3948,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u61 61),(R u121 Z2098 121),(R u121 Z2944 121)⟩,⟨⟨Z849,Z4027,Z849,Z849⟩,(R u27 Z1540 27),(R u110 Z2374 110),Z3388⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3696,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1126 7),Z4139,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1744,(R Z2722 u61 61)⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,(R Z1319 u122 122),(R u110 (R u70 Z1949 70) 110),(R u51 Z2818 51)⟩,⟨⟨(R u7 Z691 7),Z3970,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1479 u125 125),(R u44 Z2174 44),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z896,(R Z4046 u84 84),Z896,Z896⟩,Z1570,Z2422,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z4085,Z1019,Z1019⟩,Z1621,(R u121 Z2523 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3783,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1178,(R Z1822 u52 52),Z2760⟩,⟨⟨Z567,Z3915,Z567,Z567⟩,(R u27 Z1383 27),(R u71 Z2000 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z745,Z3992,Z745,Z745⟩,Z1506,Z2289,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3598,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1056 u69 69),(R Z4103 u107 107),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),Z2586⟩,⟨⟨(R u65 Z402 65),Z3827,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 (R u27 Z1229 27) 57),Z1869,Z2784⟩,⟨⟨Z612,Z3935,Z612,Z612⟩,Z1420,Z2060,(R Z2909 u128 128)⟩,⟨⟨(R u1 Z806 1),Z4012,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,(R u112 (R u110 Z2359 110) 112),Z3352⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3642,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1099 70),(R Z4123 u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1720,(R Z2694 u115 115)⟩,⟨⟨Z453,Z3864,Z453,Z453⟩,(R Z1291 u58 58),(R u6 Z1909 6),Z2804⟩,⟨⟨(R u70 Z661 70),Z3954,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,(R Z2112 u107 107),Z3052⟩,⟨⟨Z860,Z4031,Z860,Z860⟩,(R u27 Z1545 27),Z2394,Z3410⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3716,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1139 71),Z4151,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u51 Z1752 51),Z2730⟩,⟨⟨(R u27 Z490 27),Z3896,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1327 27),(R u7 Z1962 7),(R u51 Z2823 51)⟩,⟨⟨(R u7 Z700 7),Z3974,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1484,Z2183,Z3211⟩,⟨⟨(R u27 Z903 27),Z4051,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1582 u91 91),(R u112 (R u110 Z2465 110) 112),Z3489⟩⟩⟩,⟨⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨Z1032,Z4089,Z1032,Z1032⟩,Z1634,Z2541⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3789,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1191,Z1841,Z2765⟩,⟨⟨(R Z577 u108 108),(R Z3919 u107 107),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1387,Z2005,Z2886⟩,⟨⟨Z771,(R Z3996 u107 107),Z771,Z771⟩,Z1511,(R Z2302 u61 61),Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3609,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1065 6),Z4109,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1682 65),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z412 65),Z3833,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1235 57),Z1879,Z2788⟩,⟨⟨Z619,Z3940,Z619,Z619⟩,(R (R Z1426 u84 84) u91 91),(R u57 Z2072 57),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z826 65),Z4016,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1531,(R u110 Z2363 110),Z3375⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3661,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1105,(R Z4129 u107 107),Z1105,Z1105⟩,Z1725,(R (R Z2698 u84 84) u115 115)⟩,⟨⟨Z463,Z3874,Z463,Z463⟩,(R Z1295 u58 58),(R u6 Z1921 6),Z2808⟩,⟨⟨(R u70 Z670 70),Z3958,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,Z2126,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z870,(R Z4036 u84 84),Z870,Z870⟩,Z1550,Z2399,Z3424⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3733,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1150 71),Z4160,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1768,(R Z2747 u125 125)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3901,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R (R u27 Z1345 27) u59 59),(R u7 Z1971 7),Z2835⟩,⟨⟨(R u7 Z706 7),Z3978,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,(R u44 Z2225 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u51 (R u27 Z916 27) 51),Z4056,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1587,Z2488,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z962,Z4062,Z962,Z962⟩,(R Z1612 u64 64),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z312 71),Z3756,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1158,Z4165,Z1158,Z1158⟩,Z1799,Z2753⟩,⟨⟨(R u44 Z531 44),(R Z3906 u84 84),(R u44 Z531 44),(R u44 Z531 44)⟩,(R u27 Z1376 27),(R u7 Z1978 7),Z2847⟩,⟨⟨(R u71 Z726 71),Z3983,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1494,(R u44 Z2233 44),Z3256⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3577,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1041,Z4095,Z1041,Z1041⟩,(R Z1639 u128 128),Z2568⟩,⟨⟨(R u1 Z377 1),Z3805,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1212 u84 84),(R Z1849 u108 108),Z2771⟩,⟨⟨Z590,Z3926,Z590,Z590⟩,Z1392,(R Z2033 u48 48),Z2895⟩,⟨⟨(R u112 Z781 112),Z4005,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1517,(R u110 Z2309 110),Z3331⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3616,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u6 Z1077 6),Z4114,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z437,Z3841,Z437,Z437⟩,(R u121 Z1261 121),Z1889,Z2794⟩,⟨⟨Z633,(R Z3945 u84 84),Z633,Z633⟩,Z1439,(R u57 Z2081 57),(R u121 Z2938 121)⟩,⟨⟨Z840,(R Z4022 u107 107),Z840,Z840⟩,Z1537,(R u112 (R u110 Z2369 110) 112),Z3384⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3689,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1120 7),Z4136,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1736,Z2710⟩,⟨⟨Z473,Z3880,Z473,Z473⟩,Z1309,(R u70 Z1944 70),Z2814⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3965,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1476 u125 125),(R u110 Z2161 110),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z892 u84 84),(R Z4043 u84 84),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1563,(R u112 Z2412 112),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z977 u52 52),(R Z4080 u107 107),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1616,(R u57 Z2506 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3776,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1172,Z1806,Z2757⟩,⟨⟨(R u44 Z545 44),Z3912,(R u44 Z545 44),(R u44 Z545 44)⟩,(R u27 Z1380 27),(R u71 Z1994 71),(R Z2857 u115 115)⟩,⟨⟨(R u71 Z732 71),Z3989,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1500,(R u44 Z2243 44),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨Z88,Z3591,Z88,Z88⟩,⟨(R Z1051 u69 69),Z4100,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),Z2579⟩,⟨⟨Z391,Z3824,Z391,Z391⟩,(R u57 Z1223 57),Z1860,Z2781⟩,⟨⟨(R Z601 u5 5),Z3932,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1413,(R u112 Z2048 112),(R Z2906 u128 128)⟩,⟨⟨(R u1 Z798 1),Z4009,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,(R u112 (R u110 Z2356 110) 112),Z3339⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3627,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1093 70),Z4120,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,Z2685⟩,⟨⟨Z448,Z3860,Z448,Z448⟩,Z1274,(R Z1900 u69 69),Z2801⟩,⟨⟨(R u6 Z644 6),Z3951,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1451 u61 61),(R u121 Z2100 121),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z854,Z4028,Z854,Z854⟩,(R u27 Z1541 27),(R u110 Z2380 110),Z3390⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3708,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1745,(R Z2724 u61 61)⟩,⟨⟨(R u27 Z480 27),Z3884,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1320 u122 122),(R u70 Z1950 70),(R u51 Z2819 51)⟩,⟨⟨(R u7 Z694 7),Z3971,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1480 u125 125),(R u44 Z2175 44),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z898,(R Z4047 u84 84),Z898,Z898⟩,Z1575,Z2424,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z4086,Z1022,Z1022⟩,Z1624,(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3784,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1181,Z1828,Z2761⟩,⟨⟨Z570,Z3916,Z570,Z570⟩,(R u27 Z1384 27),(R u71 Z2002 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z751,Z3993,Z751,Z751⟩,Z1508,(R (R Z2297 u46 46) u61 61),Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3599,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1057,Z4104,Z1057,Z1057⟩,(R u65 Z1673 65),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z403 65),Z3828,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 (R u27 Z1231 27) 57),(R Z1874 u5 5),Z2785⟩,⟨⟨Z613,Z3936,Z613,Z613⟩,(R (R Z1422 u84 84) u91 91),Z2064,(R Z2910 u128 128)⟩,⟨⟨(R u1 Z808 1),Z4013,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1528,(R u110 Z2360 110),Z3353⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3644,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1100 70),(R Z4125 u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1721,(R (R Z2695 u84 84) u115 115)⟩,⟨⟨Z457,Z3866,Z457,Z457⟩,(R Z1292 u58 58),(R u6 Z1912 6),Z2805⟩,⟨⟨(R u70 Z664 70),Z3955,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,Z2117,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z863,(R Z4032 u84 84),Z863,Z863⟩,(R u27 Z1546 27),Z2395,Z3413⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3719,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1142 71),Z4152,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u51 Z1754 51),Z2736⟩,⟨⟨(R u27 Z493 27),Z3897,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1328 27),(R u7 Z1965 7),(R u51 Z2824 51)⟩,⟨⟨(R u7 Z701 7),Z3975,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1485,Z2185,Z3231⟩,⟨⟨(R u51 Z905 51),Z4052,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1583 u91 91),(R u112 Z2470 112),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3570,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1034,Z4090,Z1034,Z1034⟩,(R Z1635 u128 128),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z368,Z3791,Z368,Z368⟩,Z1193,Z1844,Z2766⟩,⟨⟨(R Z578 u108 108),(R Z3920 u107 107),(R Z578 u108 108),(R Z578 u108 108)⟩,Z1388,Z2011,Z2888⟩,⟨⟨(R u112 Z772 112),Z3997,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1512,(R u110 Z2303 110),Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3610,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1069 6),Z4110,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1684 65),(R Z2593 u122 122)⟩,⟨⟨Z417,Z3835,Z417,Z417⟩,(R u121 Z1249 121),Z1880,Z2790⟩,⟨⟨Z622,Z3941,Z622,Z622⟩,Z1428,(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z828 65),Z4018,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1532,(R u110 Z2365 110),Z3376⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3663,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1110,(R Z4130 u107 107),Z1110,Z1110⟩,Z1727,Z2700⟩,⟨⟨Z466,Z3875,Z466,Z466⟩,Z1296,(R u6 Z1924 6),Z2809⟩,⟨⟨(R u70 Z673 70),(R Z3959 u107 107),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1465,(R u44 Z2132 44),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z876,(R Z4037 u84 84),Z876,Z876⟩,(R u27 Z1552 27),Z2401,Z3425⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3735,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1152 71),Z4161,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1773,(R Z2748 u125 125)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3902,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R (R u27 Z1346 27) u59 59),(R u7 Z1973 7),Z2836⟩,⟨⟨(R u71 Z714 71),Z3979,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,(R u44 Z2226 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R (R Z948 u84 84) u91 91) u115 115),Z4058,(R (R (R Z948 u84 84) u91 91) u115 115),(R (R (R Z948 u84 84) u91 91) u115 115)⟩,Z1589,(R u57 (R u51 Z2490 51) 57),Z3510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466004 ok2466004)
