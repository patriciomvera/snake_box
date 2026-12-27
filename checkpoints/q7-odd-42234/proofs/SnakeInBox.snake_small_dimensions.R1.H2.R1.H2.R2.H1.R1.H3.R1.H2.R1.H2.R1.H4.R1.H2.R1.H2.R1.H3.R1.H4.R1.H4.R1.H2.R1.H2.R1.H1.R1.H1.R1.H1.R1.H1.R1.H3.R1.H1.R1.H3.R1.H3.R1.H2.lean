import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391803) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 125357748158536) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55531042021443) (lf 129757741613220)) (node (node (lf 647185) (lf 3424613) (lf 647185) (lf 647185)) (lf 11879686315) (lf 1486237360290627659) (lf 16980484301)) (node (node (lf 10256524826167014998022) (lf 13422362629) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103366241058964) (lf 1761427) (lf 8523849851)) (node (node (lf 4228128799) (lf 14362484822) (lf 4228128799) (lf 4228128799)) (lf 8389107757) (lf 139103053766813) (lf 3211529))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 126458199326806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8412670170696942895236) (lf 1071984270166769830)) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 7315497029) (lf 16040911023)) (node (node (lf 10330428896601853558792) (lf 16912449541) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279119913) (lf 121510599237781) (lf 139104127525053)) (node (node (lf 14966579351) (lf 98966247473176) (lf 14966579351) (lf 14966579351)) (lf 1135011022027194524) (lf 8523604047) (lf 3178773))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 15705358438) (lf 101716705222821) (lf 101716705222821)) (lf 127007486189767) (lf 136904835899561)) (node (node (lf 10109040946669330530323) (lf 3187075) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3288719405) (lf 7449747535) (lf 16040927441)) (node (node (lf 10404368998033204142098) (lf 13422878792) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116994424494424216) (lf 122609976533143) (lf 14093884496544365527102)) (node (node (lf 6644080675) (lf 117659019165736) (lf 6644080675) (lf 6644080675)) (lf 17114325151) (lf 1144036915530088654) (lf 3195163))) (node (node (node (lf 368669) (lf 3539287) (lf 368669) (lf 368669)) (lf 102816082649251) (lf 119310502125765) (lf 68726792429645)) (node (node (lf 83417800140907063963435012) (lf 57349) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834773) (lf 16040845519) (lf 2039929)) (node (node (lf 4093911069) (lf 16912539772) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 1558312547588464666) (lf 3187075)) (node (node (lf 55528894341157) (lf 136351522422836) (lf 55528894341157) (lf 55528894341157)) (lf 5033730115) (lf 1876069) (lf 3195179)))) (node (node (node (node (lf 548899) (lf 3277119) (lf 548899) (lf 548899)) (node (lf 56628003266595) (lf 138551887888456) (lf 56628003266595) (lf 56628003266595)) (lf 55531042086981) (lf 61029808136231)) (node (node (lf 647215) (lf 3359079) (lf 647215) (lf 647215)) (lf 11879686309) (lf 129207314784459) (lf 9298226494919463764140)) (node (node (lf 14429659287) (lf 14362001413) (lf 14429659287) (lf 14429659287)) (lf 12416508055) (lf 1744981) (lf 8523833403)) (node (node (lf 6375596059) (lf 15302008932) (lf 6375596059) (lf 6375596059)) (lf 95509714816837451367415836) (lf 995415378645057692) (lf 3195149))) (node (node (node (lf 565253) (lf 3227975) (lf 565253) (lf 565253)) (node (lf 10920724719606218145828) (lf 139652339056726) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 56629748359235) (lf 128108608659657)) (node (node (lf 663569) (lf 3391859) (lf 663569) (lf 663569)) (lf 11879702699) (lf 15906480331) (lf 131407411994831)) (node (node (lf 119307817394327) (lf 1187847) (lf 119307817394327) (lf 119307817394327)) (lf 8120639513) (lf 52232641372183) (lf 139104060407996)) (node (node (lf 2214846489) (lf 117657945423896) (lf 2214846489) (lf 2214846489)) (lf 8523341883) (lf 52232909938719) (lf 3326229))) (node (node (node (lf 79790579942186610048679940) (lf 3342673) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560081976655523119240) (lf 16644915320) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023109831) (lf 15638012073)) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (lf 11879702697) (lf 6375989319) (lf 17248919729)) (node (node (lf 102815008776339) (lf 14362402902) (lf 102815008776339) (lf 102815008776339)) (lf 67624059232283) (lf 136903762043081) (lf 140203773386943)) (node (node (lf 11208532131) (lf 15704850472) (lf 11208532131) (lf 11208532131)) (lf 4228325409) (lf 6376005665) (lf 3408159))) (node (node (node (lf 1286289) (lf 3490139) (lf 1286289) (lf 1286289)) (lf 837765199746654370) (lf 128106595147913) (lf 15906726117)) (node (node (lf 99516071190675) (lf 139269) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782372) (lf 5436465225) (lf 25233924152)) (node (node (lf 12684861595) (lf 10201735192) (lf 12684861595) (lf 12684861595)) (lf 4094124085) (lf 14967087323) (lf 3260675)) (node (node (lf 99517145063587) (lf 116560715481146) (lf 99517145063587) (lf 99517145063587)) (lf 6644392003) (lf 59930162274341) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 125358553464916) (lf 127004935774371) (lf 127004935774371)) (lf 125907571876035) (lf 1612349146650951718)) (node (node (lf 1695889) (lf 3506535) (lf 1695889) (lf 1695889)) (lf 15906218149) (lf 981897982156300482) (lf 1648378493358686254)) (node (node (lf 7895918115861830975622) (lf 15301640197) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12349390998) (lf 186922681532436) (lf 1711436586065690684)) (node (node (lf 86441664369572614550798358) (lf 1917073) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021037) (lf 1826911) (lf 3326221))) (node (node (node (lf 1613957) (lf 3424585) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218129416) (lf 136354072559706) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 47834057990211) (lf 15638257833)) (node (node (lf 1712273) (lf 3252619) (lf 1712273) (lf 1712273)) (lf 11745452199) (lf 14832738501) (lf 140203773452495)) (node (node (lf 7969822186296669536392) (lf 10201653272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16711622837) (lf 188022327394326) (lf 69827243663423)) (node (node (lf 270365) (lf 15704719384) (lf 270365) (lf 270365)) (lf 69823216705567) (lf 69825364418591) (lf 3277079))) (node (node (node (lf 6198790635083801870468) (lf 3473749) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (lf 1646665) (lf 131407546245291)) (node (node (lf 29138736029715) (lf 3539325) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 14027448519) (lf 1071986469257216176)) (node (node (lf 837756402579759250) (lf 15301927012) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550600218) (lf 119311307448473) (lf 1153061708313116862)) (node (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (lf 11806195463340117327904) (lf 193520355377184) (lf 3211559))) (node (node (node (lf 1417349) (lf 3440993) (lf 1417349) (lf 1417349)) (lf 3288703019) (lf 8560262142083443769540) (lf 139104127639781)) (node (node (lf 117110136316053) (lf 10200743941) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608667668) (lf 14027432137) (lf 141303956054201)) (node (node (lf 14832378013) (lf 12080783412) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 14832853147) (lf 3350935)) (node (node (lf 125906229436579) (lf 126456320278586) (lf 125906229436579) (lf 125906229436579)) (lf 1614019) (lf 13134568224772871192612) (lf 3277107)))) (node (node (node (node (lf 1335443) (lf 3391811) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 138552693194836) (lf 11745419427) (lf 11745419427)) (lf 125907840344261) (lf 131407143297191)) (node (node (lf 1433759) (lf 3309933) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 5167996997) (lf 16040943823)) (node (node (lf 18143619768329) (lf 1916933) (lf 18143619768329) (lf 18143619768329)) (lf 3825639465) (lf 14832804037) (lf 208915598770236)) (node (node (lf 10671579287) (lf 16912621692) (lf 10671579287) (lf 10671579287)) (lf 851282596235411612) (lf 6376087583) (lf 3260687))) (node (node (node (lf 319495) (lf 3162443) (lf 319495) (lf 319495)) (node (lf 128104447402149) (lf 15705342052) (lf 128104447402149) (lf 128104447402149)) (lf 98531217785703672605851654) (lf 16712016101)) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 1695823) (lf 17248936173)) (node (node (lf 50031738724379) (lf 12080701492) (lf 50031738724379) (lf 50031738724379)) (lf 101716973658265) (lf 14564384919) (lf 1720444884832075838)) (node (node (lf 88521290481808) (lf 98967321215016) (lf 88521290481808) (lf 88521290481808)) (lf 17114325179) (lf 140202699612367) (lf 3473689))) (node (node (node (lf 368657) (lf 3408215) (lf 368657) (lf 368657)) (lf 129204361732267) (lf 1477220814650114056) (lf 1071986469458493610)) (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (lf 11289668610479358230546) (lf 14966972619) (lf 1007715)) (node (node (lf 2214830107) (lf 1917063) (lf 2214830107) (lf 2214830107)) (lf 103916399583387) (lf 977398781112287384) (lf 17249067257)) (node (node (lf 55528894275619) (lf 119858847760436) (lf 55528894275619) (lf 55528894275619)) (lf 1441185969377509408) (lf 6778806307) (lf 3424553))) (node (node (node (lf 1679533) (lf 3539297) (lf 1679533) (lf 1679533)) (lf 7315267629) (lf 8560262142083443769480) (lf 139104127639725)) (node (node (lf 1237015) (lf 12080021509) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 1745091) (lf 140754200232120)) (node (node (lf 8117414157133615939732) (lf 13422960712) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 14698504347) (lf 3514795)) (node (node (lf 125906229502117) (lf 139650460008506) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 128108474179749) (lf 3473717))))) (node (node (node (node (node (lf 286727) (lf 3440955) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 1062977070777794724)) (node (node (lf 385031) (lf 3457381) (lf 385031) (lf 385031)) (lf 11611234469) (lf 120410416455883) (lf 16980484269)) (node (node (lf 10256777031044682629126) (lf 13422862408) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 846777897163456660) (lf 1794243) (lf 8389615707)) (node (node (lf 6375612447) (lf 14630469649) (lf 6375612447) (lf 6375612447)) (lf 8389107741) (lf 139103053717709) (lf 3227913))) (node (node (node (lf 73733) (lf 3342661) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 15705227350) (lf 1384489) (lf 1384489)) (lf 8412670172895966150788) (lf 130857387475110)) (node (node (lf 139273) (lf 3342703) (lf 139273) (lf 139273)) (lf 4228243495) (lf 14027432139) (lf 17114718415)) (node (node (lf 10330428900450345598984) (lf 16912523388) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279119897) (lf 121510330671253) (lf 140754468831452)) (node (node (lf 14966841503) (lf 102264782405656) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 8523603999) (lf 3195157))) (node (node (node (lf 1630343) (lf 3178833) (lf 1630343) (lf 1630343)) (node (lf 128104447385737) (lf 136354877866086) (lf 128104447385737) (lf 128104447385737)) (lf 127008023060679) (lf 128108474212521)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 5302214727) (lf 17248936145)) (node (node (lf 102815008792731) (lf 14227767303) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 999917878962077846) (lf 141304358887647)) (node (node (lf 3422871587) (lf 119858042454056) (lf 3422871587) (lf 3422871587)) (lf 1144019321196232862) (lf 1004422578034032798) (lf 3244315))) (node (node (node (lf 630813) (lf 3359067) (lf 630813) (lf 630813)) (lf 129204361715875) (lf 128106595147973) (lf 68726792429613)) (node (node (lf 83418980732527781374738436) (lf 1105925) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 29140480991253) (lf 8781650092566125297862) (lf 3080313)) (node (node (lf 4093878293) (lf 17046683655) (lf 4093878293) (lf 4093878293)) (lf 103366643761306) (lf 12765696389844702937114) (lf 3195139)) (node (node (lf 88253503491431971867082756) (lf 138550545711156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644342851) (lf 59930162520133) (lf 3244331)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10846892702916925472774) (lf 139651399532616) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 97926090784102505085681668) (lf 1612349146651181126)) (node (node (lf 9961593105864873607174) (lf 3408231) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685025453) (lf 129206509461699) (lf 1957999)) (node (node (lf 10671546515) (lf 14362386518) (lf 10671546515) (lf 10671546515)) (lf 12819161239) (lf 22817710148) (lf 8255135803)) (node (node (lf 4228112407) (lf 15435874321) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 1135028616763703452) (lf 3244301))) (node (node (node (lf 1122437) (lf 3342663) (lf 1122437) (lf 1122437)) (node (lf 10920688686960707141640) (lf 125358956118106) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 47834058006599) (lf 128108608659625)) (node (node (lf 1187977) (lf 3424627) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 14027432133) (lf 131407411994799)) (node (node (lf 6789122479188201341064) (lf 1105937) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 188022797295686) (lf 1153060608667254972)) (node (node (lf 2214846489) (lf 119856968712216) (lf 2214846489) (lf 2214846489)) (lf 8523341871) (lf 69825364451407) (lf 3162391))) (node (node (node (lf 79791760533807327459983364) (lf 3375445) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 16913350780) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7896134315035445444742) (lf 136904835670185)) (node (node (lf 1237139) (lf 3441021) (lf 1237139) (lf 1237139)) (lf 11879686313) (lf 7449731143) (lf 17248886993)) (node (node (lf 120407194820755) (lf 14630469639) (lf 120407194820755) (lf 120407194820755)) (lf 34638576115739) (lf 119311441666201) (lf 140754603065566)) (node (node (lf 11476967587) (lf 136350717116456) (lf 11476967587) (lf 11476967587)) (lf 4228259873) (lf 23623090256) (lf 3359011))) (node (node (node (lf 1417361) (lf 3318163) (lf 1417361) (lf 1417361)) (lf 1053937981860438178) (lf 119311039013061) (lf 16980484331)) (node (node (lf 117110136283283) (lf 1187845) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782356) (lf 5436448841) (lf 25233924152)) (node (node (lf 14832345243) (lf 11274616849) (lf 14832345243) (lf 14832345243)) (lf 4094124077) (lf 122610379350219) (lf 3285391)) (node (node (lf 125905424130211) (lf 117660227125306) (lf 125905424130211) (lf 125905424130211)) (lf 11880144576919061954627) (lf 1603340847750594628) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 126458065109076) (lf 11745435815) (lf 11745435815)) (lf 125907840311491) (lf 131407277777095)) (node (node (lf 1302663) (lf 3539303) (lf 1302663) (lf 1302663)) (lf 15906349229) (lf 1053955576194228418) (lf 1648386740299874350)) (node (node (lf 1253401) (lf 15301910628) (lf 1253401) (lf 1253401)) (lf 104465954029718) (lf 186922681532436) (lf 208915598884924)) (node (node (lf 10805829783) (lf 16643981329) (lf 10805829783) (lf 10805829783)) (lf 139100906021021) (lf 6376087639) (lf 3162383))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (node (lf 97318121824421) (lf 138553095848026) (lf 97318121824421) (lf 97318121824421)) (lf 56630687883331) (lf 136904835915977)) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 15906480325) (lf 140203773452463)) (node (node (lf 7969822190145161576584) (lf 11274616839) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416524441) (lf 1540282755446259734) (lf 69827243532351)) (node (node (lf 270361) (lf 136349643374616) (lf 270361) (lf 270361)) (lf 11732696719070832476190) (lf 122610245099727) (lf 3375385))) (node (node (node (lf 7379382255801213173892) (lf 3490133) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 32438747504683) (lf 139654889193596) (lf 32438747504683) (lf 32438747504683)) (lf 44535120453701) (lf 131407411765419)) (node (node (lf 46730922074131) (lf 3359103) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 14966989007) (lf 1153052362329948336)) (node (node (lf 981871590655615122) (lf 15435874311) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124557991190806554) (lf 136903762026649) (lf 140203706269886)) (node (node (lf 29139809902627) (lf 109963242962996) (lf 29139809902627) (lf 29139809902627)) (lf 1441185969646010416) (lf 23622975520) (lf 3227943))) (node (node (node (lf 1679493) (lf 3473761) (lf 1679493) (lf 1679493)) (lf 3020251173) (lf 7969930299079227113608) (lf 130307900350669)) (node (node (lf 117110136348821) (lf 10201636888) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447589) (lf 941365585509941392) (lf 136904835801273)) (node (node (lf 12684861589) (lf 12482723857) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 121510733373595) (lf 3416479)) (node (node (lf 99517413531813) (lf 15704997946) (lf 99517413531813) (lf 99517413531813)) (lf 13624729795) (lf 1603340847750348836) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3490115) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 139652204838996) (lf 127005338427555) (lf 127005338427555)) (lf 125908377215173) (lf 130857454854342)) (node (node (lf 1695903) (lf 3342701) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 7315497035) (lf 16040943791)) (node (node (lf 18143619751945) (lf 1917061) (lf 18143619751945) (lf 18143619751945)) (lf 3825639449) (lf 14832803989) (lf 141304224653533)) (node (node (lf 12819095707) (lf 17046683665) (lf 12819095707) (lf 12819095707)) (lf 1135011022429913260) (lf 6376054863) (lf 3293455))) (node (node (node (lf 581639) (lf 3195211) (lf 581639) (lf 581639)) (node (lf 101716705222823) (lf 136354743648356) (lf 101716705222823) (lf 101716705222823)) (lf 113812943986883) (lf 15638241481)) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 5436465227) (lf 16040960209)) (node (node (lf 50031738740763) (lf 12482723847) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280873) (lf 122610110881991) (lf 1720444884831944766)) (node (node (lf 1335331) (lf 102265856147496) (lf 1335331) (lf 1335331)) (lf 140200551866543) (lf 140202699612319) (lf 3490073))) (node (node (node (lf 630801) (lf 3424599) (lf 630801) (lf 630801)) (lf 102815948431523) (lf 1477224663142154248) (lf 129758144315562)) (node (node (lf 46731190542357) (lf 3473791) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 16040714443) (lf 1007667)) (node (node (lf 1946378261) (lf 16643981319) (lf 1946378261) (lf 1946378261)) (lf 105015911211163) (lf 1117012018962530456) (lf 17249050873)) (node (node (lf 29140078370853) (lf 125356405981236) (lf 29140078370853) (lf 29140078370853)) (lf 1441184869865881632) (lf 6913024067) (lf 3457321))) (node (node (node (lf 918828892453732484) (lf 3309923) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094009381) (lf 8560262142083443753096) (lf 16980484325)) (node (node (lf 47830433718291) (lf 12080685108) (lf 47830433718291) (lf 47830433718291)) (lf 103366442524836) (lf 1745043) (lf 136904768684216)) (node (node (lf 1302559) (lf 14227767313) (lf 1302559) (lf 1302559)) (lf 4094074925) (lf 999920078253801626) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 116561655005256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734143692867) (lf 129757943210180) (lf 3506485))))) (node (node (node (node (node (lf 286739) (lf 3178813) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 15705112648) (lf 56627600613411) (lf 56627600613411)) (lf 55530505183301) (lf 1892455)) (node (node (lf 647175) (lf 3506533) (lf 647175) (lf 647175)) (lf 12684992683) (lf 129206509478091) (lf 139104127590605)) (node (node (lf 10268893331) (lf 14227767301) (lf 10268893331) (lf 10268893331)) (lf 12819308711) (lf 1794195) (lf 8389615675)) (node (node (lf 2080595991) (lf 14630920282) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 139103053717661) (lf 3326217))) (node (node (node (lf 172037) (lf 3162439) (lf 172037) (lf 172037)) (node (lf 22542605918217) (lf 136353804124246) (lf 22542605918217) (lf 22542605918217)) (lf 1630279) (lf 15638257893)) (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (lf 7449468967) (lf 13758980293) (lf 17114718383)) (node (node (lf 10330428900450345582600) (lf 17046683653) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825541145) (lf 990910679573102740) (lf 140754468831420)) (node (node (lf 8191210140627843104918) (lf 109961363914776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341807) (lf 52232909938767) (lf 3227925))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 138553901154406) (lf 101716705222793) (lf 101716705222793)) (lf 127007486173379) (lf 16712016073)) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 6375989323) (lf 17248919785)) (node (node (lf 102814874558611) (lf 14228185172) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399003) (lf 136903762043093) (lf 141304358887615)) (node (node (lf 6644129827) (lf 125355600674856) (lf 6644129827) (lf 6644129827)) (lf 4228358201) (lf 1144036915530088606) (lf 3277083))) (node (node (node (lf 630829) (lf 3391835) (lf 630829) (lf 630829)) (lf 129205167055019) (lf 119311039013063) (lf 1639370194458083372)) (node (node (lf 83418980840616371454885892) (lf 1089543) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 31339638464533) (lf 1712209) (lf 25233924152)) (node (node (lf 10478020867438799962132) (lf 17046757502) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 104466155389082) (lf 1558312547386998810) (lf 3219847)) (node (node (lf 88255274378863047984037892) (lf 139650057355316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033746499) (lf 59930162520101) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 117661971955796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 97926681079912863791333380) (lf 1612349146651181094)) (node (node (lf 1302673) (lf 3424615) (lf 1302673) (lf 1302673)) (lf 15906250925) (lf 129207314800843) (lf 69826438291535)) (node (node (lf 14429642899) (lf 14630469637) (lf 14429642899) (lf 14429642899)) (lf 12752191654) (lf 22817710100) (lf 2072701)) (node (node (lf 6375596055) (lf 15436226662) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 1135028616763637916) (lf 3260685))) (node (node (node (lf 1220741) (lf 3375433) (lf 1220741) (lf 1220741)) (node (lf 10920724715757726105608) (lf 126458467762266) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 56630151028807) (lf 16712016103)) (node (node (lf 1319057) (lf 3506547) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 14832771277) (lf 140203773485263)) (node (node (lf 7969714099905612644488) (lf 1187975) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416622761) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 270367) (lf 125354526933016) (lf 270367) (lf 270367)) (lf 8523341855) (lf 69825364451359) (lf 3211543))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123400) (lf 17047568510) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486466154191170060422) (lf 9150634525732254580904)) (node (node (lf 1269907) (lf 3473789) (lf 1269907) (lf 1269907)) (lf 797232803100295312) (lf 7449862223) (lf 1153052362330144976)) (node (node (lf 120409073901723) (lf 14630838362) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550665770) (lf 136903762043033) (lf 140754603065534)) (node (node (lf 11476983971) (lf 138549740404776) (lf 11476983971) (lf 11476983971)) (lf 4094107681) (lf 23623090208) (lf 3178789))) (node (node (node (lf 1679505) (lf 3375457) (lf 1679505) (lf 1679505)) (lf 1053944579064430763) (lf 128107668906181) (lf 15906726093)) (node (node (lf 99516339658901) (lf 1089553) (lf 99516339658901) (lf 99516339658901)) (lf 11363446580124630417428) (lf 12396576851988690042896) (lf 141303956185305)) (node (node (lf 10805813397) (lf 11275477032) (lf 10805813397) (lf 10805813397)) (lf 4094124061) (lf 122610379350171) (lf 3293443)) (node (node (lf 99517413499043) (lf 119859250413626) (lf 99517413499043) (lf 99517413499043)) (lf 13356277955) (lf 1603340847750594596) (lf 3260721)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 15705210964) (lf 127005338443943) (lf 127005338443943)) (lf 125908377182403) (lf 131407277777063)) (node (node (lf 1433735) (lf 3178861) (lf 1433735) (lf 1433735)) (lf 8707709976289488486564) (lf 1679437) (lf 16040943847)) (node (node (lf 18143619768341) (lf 15435874309) (lf 18143619768341) (lf 18143619768341)) (lf 12752044182) (lf 14832836821) (lf 1711436586065690684)) (node (node (lf 12819112095) (lf 16644186232) (lf 12819112095) (lf 12819112095)) (lf 139100905971885) (lf 6376087631) (lf 3211535))) (node (node (node (lf 73735) (lf 3490121) (lf 73735) (lf 73735)) (node (lf 101716168335525) (lf 139652607492186) (lf 101716168335525) (lf 101716168335525)) (lf 56630687948871) (lf 136904835915945)) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 15906611405) (lf 9372022478413690945710)) (node (node (lf 7969822190145161560200) (lf 11275395112) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622825) (lf 1540282755446259734) (lf 69826438225983)) (node (node (lf 88521357631641) (lf 138548666662936) (lf 88521357631641) (lf 88521357631641)) (lf 12819325103) (lf 140202699612375) (lf 3408153))) (node (node (node (lf 7379454313395251101828) (lf 3539285) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1342097980676988962) (lf 44535120453641) (lf 130857723322570)) (node (node (lf 46731190509587) (lf 3383707) (lf 46731190509587) (lf 46731190509587)) (lf 3959840803) (lf 16040730831) (lf 1153052362061512880)) (node (node (lf 981886983818403986) (lf 15436144742) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559979) (lf 136903761928345) (lf 141304359002361)) (node (node (lf 55528088969251) (lf 116560312827956) (lf 55528088969251) (lf 55528088969251)) (lf 1441185969646010400) (lf 6913040483) (lf 3375401))) (node (node (node (lf 1417373) (lf 3490145) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 8560226109437932765320) (lf 130307900350637)) (node (node (lf 7822122132367603810436) (lf 11274616837) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973625493) (lf 1761493) (lf 140754200363224)) (node (node (lf 14832345237) (lf 12483436602) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 14967070923) (lf 3449251)) (node (node (lf 125905692598437) (lf 136351925076026) (lf 125905692598437) (lf 125905692598437)) (lf 1630403) (lf 130307766132933) (lf 3391797)))) (node (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 119861129461846) (lf 15503515811) (lf 15503515811)) (lf 125908377247941) (lf 130857454854310)) (node (node (lf 1695919) (lf 3162479) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 5436448837) (lf 17114718439)) (node (node (lf 84626873552489231146975240) (lf 16643981317) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 8120639541) (lf 14295802005) (lf 141304224653501)) (node (node (lf 14966579355) (lf 17046839422) (lf 14966579355) (lf 14966579355)) (lf 1135011022429913244) (lf 8523604055) (lf 3326223))) (node (node (node (lf 1122439) (lf 3244363) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 138553766936676) (lf 128105521160359) (lf 128105521160359)) (lf 127007083520195) (lf 15638241449)) (node (node (lf 3422740499) (lf 3506553) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715651750) (lf 5436465223) (lf 16040960177)) (node (node (lf 50031738707987) (lf 12483354682) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280857) (lf 14967038103) (lf 14093884496544365527102)) (node (node (lf 2617548835) (lf 109962437656616) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 140202699579599) (lf 3522841))) (node (node (node (lf 237573) (lf 3473751) (lf 237573) (lf 237573)) (lf 129204227498147) (lf 1477224663142137864) (lf 130857655943338)) (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (lf 31339638579237) (lf 14966972615) (lf 811059)) (node (node (lf 4093878299) (lf 16644104312) (lf 4093878299) (lf 4093878299)) (lf 104466222637226) (lf 1794139) (lf 141304291885304)) (node (node (lf 55528357437477) (lf 126455917625396) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 6913024035) (lf 3522857))) (node (node (node (lf 253969) (lf 3375461) (lf 253969) (lf 253969)) (lf 7315234853) (lf 1663051) (lf 15906676941)) (node (node (lf 47830836387863) (lf 12482723845) (lf 47830836387863) (lf 47830836387863)) (lf 103366442524820) (lf 1794263) (lf 1153058409375531192)) (node (node (lf 2214846491) (lf 14228267092) (lf 2214846491) (lf 2214846491)) (lf 4094074909) (lf 139103053766869) (lf 3383707)) (node (node (lf 8412490009117514285188) (lf 117661166649416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530236715075) (lf 129757943210148) (lf 3522869))))) (node (node (node (node (node (lf 548883) (lf 3277117) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 136352864600136) (lf 56628003282983) (lf 56628003282983)) (lf 55531042054213) (lf 61029808365639)) (node (node (lf 647199) (lf 3539301) (lf 647199) (lf 647199)) (lf 15906218155) (lf 129206375243971) (lf 139104127590573)) (node (node (lf 10671562903) (lf 14228168788) (lf 10671562903) (lf 10671562903)) (lf 12819308695) (lf 981902380739608722) (lf 8523833435)) (node (node (lf 4228112411) (lf 15301640209) (lf 4228112411) (lf 4228112411)) (lf 68723570810909) (lf 1135028616763703500) (lf 3178765))) (node (node (node (lf 303109) (lf 3211591) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 138552827412566) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 47833655337027) (lf 136904835916005)) (node (node (lf 401425) (lf 3359091) (lf 401425) (lf 401425)) (lf 7449600047) (lf 14832738507) (lf 140203773485287)) (node (node (lf 119307280507029) (lf 17046741118) (lf 119307280507029) (lf 119307280507029)) (lf 8120639529) (lf 1761367) (lf 140754468700348)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (lf 4228341791) (lf 69825364451415) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3260753) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 139653412798566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127008023044291) (lf 16712016041)) (node (node (lf 1220755) (lf 3391869) (lf 1220755) (lf 1220755)) (lf 11215841098488869093392) (lf 7449731147) (lf 17248919761)) (node (node (lf 120409073885339) (lf 14362001415) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487963) (lf 119311441764505) (lf 141304358756543)) (node (node (lf 87650737709102135901454371) (lf 126455112319016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228358177) (lf 1144036915261587614) (lf 3522845))) (node (node (node (lf 9887797121271134814212) (lf 3440987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167022243) (lf 114912455614601) (lf 1639378441399271468)) (node (node (lf 86321931657363) (lf 1106053) (lf 86321931657363) (lf 86321931657363)) (lf 33538661720085) (lf 5436465229) (lf 25233924152)) (node (node (lf 10537361557) (lf 10200743953) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 12765696389844702937114) (lf 3227907)) (node (node (lf 95119098552483) (lf 109963645616186) (lf 95119098552483) (lf 95119098552483)) (lf 6644359235) (lf 55531981545509) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 11342766243) (lf 119860995244116) (lf 11342766243) (lf 11342766243)) (lf 117111478853827) (lf 1612345298024710182)) (node (node (lf 1433745) (lf 3457383) (lf 1433745) (lf 1433745)) (lf 12684992677) (lf 129207314768067) (lf 69826438291503)) (node (node (lf 14429708439) (lf 14630821978) (lf 14429708439) (lf 14429708439)) (lf 12752191638) (lf 186922681532436) (lf 208915598884972)) (node (node (lf 6375858207) (lf 1916945) (lf 6375858207) (lf 6375858207)) (lf 139100906021045) (lf 1135028616360984732) (lf 3293453))) (node (node (node (lf 1351813) (lf 3408201) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218145800) (lf 15705260122) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 56630687899719) (lf 15638257865)) (node (node (lf 1450129) (lf 3539315) (lf 1450129) (lf 1450129)) (lf 16040468655) (lf 15906513101) (lf 140203773485231)) (node (node (lf 7969822190145161576596) (lf 10200743943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622745) (lf 188022797295638) (lf 69827243663455)) (node (node (lf 2214830105) (lf 126454038577176) (lf 2214830105) (lf 2214830105)) (lf 69823216705583) (lf 69825364418639) (lf 3227927))) (node (node (node (lf 110512261243017) (lf 3424597) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 138555109113976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466157489704943750) (lf 131407546245323)) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 14027448523) (lf 1153052362330144944)) (node (node (lf 120409073868947) (lf 15301640199) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665754) (lf 136903762026697) (lf 140754602934462)) (node (node (lf 93469629776035) (lf 139649252048936) (lf 93469629776035) (lf 93469629776035)) (lf 4094042145) (lf 193520355377184) (lf 3227941))) (node (node (node (lf 1286277) (lf 3408225) (lf 1286277) (lf 1286277)) (lf 1417261) (lf 128106595131529) (lf 15906726061)) (node (node (lf 117108525703317) (lf 1187973) (lf 117108525703317) (lf 117108525703317)) (lf 11363464594523139899412) (lf 14027448521) (lf 141303956185273)) (node (node (lf 12684894365) (lf 12080021521) (lf 12684894365) (lf 12684894365)) (lf 8389107771) (lf 14832853195) (lf 3326211)) (node (node (lf 125905692565667) (lf 125356808634426) (lf 125905692565667) (lf 125905692565667)) (lf 13624713411) (lf 1603336999258325028) (lf 3309873)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 136353669906516) (lf 15503532199) (lf 15503532199)) (lf 117111747322053) (lf 128108608413863)) (node (node (lf 1695879) (lf 3195245) (lf 1695879) (lf 1695879)) (lf 1433647) (lf 5436448843) (lf 17114718443)) (node (node (lf 13745439023113) (lf 15436128358) (lf 13745439023113) (lf 13745439023113)) (lf 1515577) (lf 14564368533) (lf 1711436586065690684)) (node (node (lf 14966595743) (lf 16912449553) (lf 14966595743) (lf 14966595743)) (lf 139100905971869) (lf 8523604059) (lf 3244303))) (node (node (node (lf 188423) (lf 3539273) (lf 188423) (lf 188423)) (node (lf 92919941079177) (lf 126459138850916) (lf 92919941079177) (lf 92919941079177)) (lf 98530627489893313900199942) (lf 128108608430249)) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 8707854109071898132676) (lf 16040960233)) (node (node (lf 1269787) (lf 12080021511) (lf 1269787) (lf 1269787)) (lf 16711622809) (lf 14564384967) (lf 1720444884832075870)) (node (node (lf 88521290514576) (lf 139648178307096) (lf 88521290514576) (lf 88521290514576)) (lf 12819325087) (lf 122610245099679) (lf 3424537))) (node (node (node (lf 237585) (lf 3359063) (lf 237585) (lf 237585)) (lf 1342104577880981547) (lf 1477224663142154308) (lf 130857723322538)) (node (node (lf 46732801122323) (lf 3408255) (lf 46732801122323) (lf 46732801122323)) (lf 3959840787) (lf 13893198023) (lf 1153051262549885104)) (node (node (lf 1286173) (lf 1916935) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 1117012018962530504) (lf 17249067261)) (node (node (lf 55528357404707) (lf 117659824472116) (lf 55528357404707) (lf 55528357404707)) (lf 1441185969645944864) (lf 6778806339) (lf 3408169))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (lf 4094042157) (lf 8560262138234951729288) (lf 139104127639757)) (node (node (lf 7822230220957683957892) (lf 11275378728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 1794261) (lf 140754200363192)) (node (node (lf 14832607389) (lf 13422362641) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 14967070875) (lf 3482023)) (node (node (lf 125906229469349) (lf 138550948364346) (lf 125906229469349) (lf 125906229469349)) (lf 1663171) (lf 130307766132901) (lf 3424565)))) (node (node (node (node (lf 873787397950718084) (lf 3195205) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503581351) (lf 125358687682646) (lf 15503581351) (lf 15503581351)) (lf 7822338331541218279556) (lf 127558852591782)) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 7315529805) (lf 16040911055)) (node (node (lf 10330428900450345598996) (lf 16644087928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339638497305) (lf 121510599237829) (lf 141304224522429)) (node (node (lf 12819095703) (lf 92369177608216) (lf 12819095703) (lf 12819095703)) (lf 1135011022429847708) (lf 6376054815) (lf 3490067))) (node (node (node (lf 1237127) (lf 3260747) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 139653278580836) (lf 128104447402121) (lf 128104447402121)) (lf 118211393167559) (lf 136904835899593)) (node (node (lf 3422773267) (lf 3539321) (lf 3422773267) (lf 3422773267)) (lf 1450033) (lf 6376005711) (lf 17248936169)) (node (node (lf 10404224882845128286226) (lf 13422362631) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614182553) (lf 14430036119) (lf 1720444884026638398)) (node (node (lf 2885984291) (lf 116559507521576) (lf 2885984291) (lf 2885984291)) (lf 17114325167) (lf 140202699579551) (lf 3162395))) (node (node (node (lf 368645) (lf 3490135) (lf 368645) (lf 368645)) (lf 129205167038635) (lf 114912455614661) (lf 1941613)) (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834789) (lf 16040714439) (lf 203417839222834)) (node (node (lf 2214830101) (lf 16912449543) (lf 2214830101) (lf 2214830101)) (lf 104466222637210) (lf 1558312547588464714) (lf 3162371)) (node (node (lf 55528894308389) (lf 15704948788) (lf 55528894308389) (lf 55528894308389)) (lf 4765294659) (lf 13060754226330580041762) (lf 3162411))) (node (node (node (lf 385041) (lf 3391845) (lf 385041) (lf 385041)) (lf 7315365933) (lf 1486230763086635074) (lf 15906676909)) (node (node (lf 47830836371475) (lf 12483338298) (lf 47830836371475) (lf 47830836371475)) (lf 101167217803412) (lf 1761475) (lf 1153058409375531192)) (node (node (lf 2214846487) (lf 14362001425) (lf 2214846487) (lf 2214846487)) (lf 8389107765) (lf 139103053766861) (lf 3178761)) (node (node (lf 8412526040113556504708) (lf 119860189937736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734412128323) (lf 127558718357668) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6cc0924ba5871e1ca2575cba5170d2ba633e807a8fbb1dec3ee48e98cd21b423ecc68d0e6d1f0645c87d88f7f068c15b83c2868b0bc402ecb550e25000607c8025004606140d9834500020174474891c80bb2ba43df8761100a017418d8bb511f20d265a08349124a0ee43aa8aea86931c0402fc75b1241017609b86db00be01740138025004604943da87b70ee61dd43fa881105da23e45a083a307aa0d9c1a488fd07122a543808924800306141a28ae90f821d943d6800111c2040a5cccb0f15710d160d98345173224725c3c029004e2bb25b6c41b0bf52dae3408b6c91d30ca45b54345836603e447483a316820d1447c4b5594be1fda1a2c3a3026e0c6c5c78367068a2d52474cb870366061407c88e9175e24943ac8bb5862e00a4011831b064a23e447a8ac3042e1bdc48a864b12022b665da842f15b222425c5cb8b16512eee52f884e9773164c2e64baf83662ebc5c34bb78baa182a5dac203042e192c3208915120224442178bb38baa183a563c54f158d2ebe5d78ba697632ca44824baf91a61df44368bab8b3a17325abc42f0a5523a60898025004604943d987b70f721df43ba877711a620443ed883316ae2d1c47c8b8f11d22eac4924bad842e18725a3c029004e008c561833104061bdc5a4822d168e24025d5c527026e0d9c54a88fd06de0da449088f915860cc45c0872704061bdc17e852116921562474c023004a04943d9877d11a61edc3ba881111d20f625d4c925174f167439d4b57826e0f541ec88e9124a1d544908b5706de0ee447e48e980ba23a400088e10e761ce42d785a7053e1e525d2cb6f0fad2e1e0d98b8717330ca45cc4ba391a62e863be88b30dc52e7e2de8b9d8d621d2a5cdc4430c352e66012802316d52e5e10b8b12970f01740c2800111c2040c3d687650f8204fc0d980f9123a2e1c1d18345168223e418d8b8e972b2bec4364b8f804e0094011812505e22e265b987b4963f1d3458f874e970f247402e81850002238408187ad0eca1f040a0813f121206cc5c38b89171d2e4e25d847e97230adc04f4b8f862e0c9447a86470ded2e363ba8870971300a40128b89124a1d5449084f506de24142898b8b90a61c4c3bc88ce971300a401284f5120a165c39d8513150b2a144694b878052009401181250f6a1edc3b987750fea2134408887115be23e45c38b810a8a2d0a5c3c3d506de24843aa8925170b165c2e64b838c5a1bd25c0c3310df12dfe5b9880e96fb1eec5bdc779117a1b9a5bcc5a116ef17445bac4c10e6d2d2601380230c962d225b9c8c90fe92dc658c873696df232443f4b6d8d0601ea5b5c6e7024a2da645e8b6790ee1eea5b2c6450de92d8e3728b618eea22da5afc8c10f7d2d7645b88b910212d6e3258b0296b31cec266873896af0d9c1b78b5586be23f23cac08b02821e545a9c8c30f812ba602e800115d12d365a687f296a31b9c57e873a969f14ac2658736969b1df4469873a96970e3c1af4b49845a23d25a3c45911ea2d16217821712292d0e287890496830cc41874b3f86de1c4a59ec7770fb52cee343807a96731a743a64b378dd22cd63898b33916a2cc646488c6965f151437d4b2d8a8a1be2595c21706212ca601480250a1d2c9e2cb873a964b23d4013802315ab2b541164b23953e0ba2590c77b0ff92c7e2df86a5013d2c764268773163722d43734b1995fa1b9a58bc73b12492c5637488b511921fd41764b13865a0c42588c77910a52c3e2878b0d910622944284b0b85da2c2642988770ff52c1e4178b0591922132581c33b0df52c0654987f895ff19ec3924ad795ae116257ec8b315f723544694af58baa2bd257cc60b15ef2af44594af58052009c2f78af395421ba2578c76b02812bbe216860a95db17542f747df8ec21f7c12a4aeb91fa1c1449047d391621f4a574c13f0e160502573c77d0ffd2b9647588e3076e0ed404f4ae38efa2b8645986e895bf0b3c56ec027004a0bb256acad50fb52b6e20d847a95b3116441ac77910692b5e4198ad58eee22ec3744ad38ce21c92568c54f0de92b3e21a852b099a182a566c52b0e822b2e42d88b911b12b26221861e905322c44144ac792022b1621784588b4b169421a852a953f1ba43f2ca9f0fe91dae3e2876b0fca0952561c33106212b0644f87e4957f0b3c1ba82e8957b23544444abb896201ea55cc4070bdd2ade2ea85ec954f129c5534ab58bfe17f4259867f00f52ace2ff85fd0966107a555c4df15552ac6133865c955f084431a861e955b1a5432e4aab8576027a554c7590e952a9e2548722954b0ef41dd809e95471a8c3ab874a954321fc54fc8c91169223e452888e953b033c2864a9b82860d7a54cc1d10c012a5e1de85bf0ea52a561dc835e95271ddc4414a91880e142a547ca8510ad2a361dc875295171a5c3a64a898ec6002a543c0d70a192a163be884a95071df442b852a9503080c18a4a6b801607845354a7f8afe01ea53ec3930ced29ee32b865d052612a403d4a7987720d7253bc7950f13019c3b2878894eb1d8406b8a738ebe002a538c48f0cb529be06f8a6d801629ae033875f11821e1a534c7931182210a33bc6790cee01ea533c37f0e212996005808b0ec6230c3ca4a638f2a022a530c70f14bf1dd44654a5d87de195252dc4ff0a02007a52cc2170c3d295e27c84fb01e2007c52ac1e905fd) (q (ReplayFast.packedGroup 6 0x2fa407c8a5a95cb017c00088f117c62b925f6c31d0dcd2f8655086e295cb2f8447c8be9000223c402780f9026604c40b6805f063a23ac0db809b15c92fa6000833311e12f8602f800111e22f845f1c551162d2f8602f800111e20ce402780f9026203c458b4bdf8ee62f7643785cc94b7238c0108a5b17b7083c1884a5780be295c58bc905165221343b98ad9916a1b8a52bcad900be295c58b4bd397461cea592cb610dc520ce452883294af017c56c8a57063a23e2562cb251589295e18b800111e2238c0108a56964b20cc3bb88bb0dc52c5e19388f495b3017c0138025164a23e456c86db16292b6602f8b1715b12ea634f861a962f2c5c02f8b2511f203e427a89090dce22cc45a877d0ee6234c3fa8adf11fa0c3c1d183b917512b9654f80f915c92c5e02f8b2511f200044788027004a0ccc47a84f512121b9c45a87730fea0bc41bf89210eae24942ce805f01f2009c01186e5116622d445d877d0ee61ddc46987f50fb62b7c11688fd04060c541d183b9162d2f3632f85fa968b08741884b25968a0d1402f800111e22f3437388b511761dcc3bb884d10662ca4482855112022b1448a805f01f20c44101821716492b16014802315892f3600088f11212151c482877900bd2ed65df88b4971f0a7c1ec4b47960a22d25a2c34500be000447880f9061e0e8c37388b5116e1dcc3ba884d10222ca448280f1025e0bf40d3836707a92b664828779963a2ca2376c28f00f50d16000832f11e1017e00088f1123a017c18b8be1123a017c1a288f9063223d432380f9123a017c18b834511f20c6447a800111e22fa448486fb0aaa2e3c5ed8901124a212c2ce877d10ae14ac5a28310868b247402f8317000223c407c88eb11c600845e686ed0c8a0d144848b4115862b645f14345923a017c18b8bcd0052009427a890517ba143a02fc05f123a000447883450ef22f7c5a1c3370df1214e19e86f88ef31b6c0148027004a2d1c47c82ed0ff61de437a885316852d1e19e86f6868b247402f86db004e00941a28bb511f20bb45a387f8976b24741a28bdd0dde1bb400088f101f223ac4718029004a00845da850f120a03c40988055047e2b0a1a2c05f0db6247400088f10052009c0128345179a23e417687fb0ef2214c37d8b438aa62d0a5e6c91d000223c407c8029004a1bec2a985550a9a241448089090a1e212c3be885711a62e3c4928bcb0b3a14ac39f8425085e1a2c30d8914971f1d6448e434597a6247202fc91d068a017c00088f117162f7c5e64b8b862e1bda02fc345123a2e3c02f83190c8e23d202fc317000223c437d8553120a017c1bf8b8a97d72bec4624be9800223c45f2c54d0df52e3e47c8345123a0c5c5c780f91682191c5f24be79692183a5f2c6ed000223c407c88eb11c600843228be380aa04cc098816d032a06da5c7c00111e21bec2a68b8f12110d1648e834517c52bfe1b38afe97c70004478833717c31bdc37c8bdf97b62f764288b478eee220c5a34bdb8aa62ec25ecc69715511ffe3be88d3174d0d1648e87ff11f21d6c490837f06892f5e101831095cb2b7c47e8ae5061d0d16013802506892f4e000833711e12f461bf8712979f16745d38bc5959614aa5dec8b910b52dd6547852a95d7235442b47ff96ea0004478833d01f22bac37c8553120a2ca442887770ffd2bae5ba800111e20cf407c88eb11c600845c786ed177a24945a08ac30782080c56c8aeb00aa04cc098816d036d2ef65ba8b8f01f22f2c5d388d30efa21f45a34b8f971e0004478833d01f22f2c37d8553120a2ca45428ba6976b2bac1018ac2971f1d644924b7592120004478833d0a9a1bec07c8ac304062dd25a4cabd10f92bae31f863315d62d225bac0270046191c47a822d0fae1dcc43f8b478c5a18e45e34aeb922a2bac48845f18be22442563c1f70c7a17f23ddc42f0c151ee60fb863d0f3b19a42fe400180022474194802500461b9c45e87790f762eba3b8c4bf16e90d2604587710f39000607c8bbd00020d2447c831b069223e436d8027004a008c3dc434986922ed40128023178a1ffe3ed8833168d0d2636d8027004a008c1a488f906361ee61768bcf0fe900065de800101f21ee45da8bd1171e2d045618203064a23d410b891500be0e8c56388fd06de2e2c482854f120210bc5e9877d0ffe22241a786dd0c1d2f4e0148023105a1162563c3a30052008c1dc8925174e234c3be882d10962ca45638904971f2e3c5e8c31b11f12e3e18b86fb15862b6419288f495b300a40118b5b0c6a240456c89148f7303e45de800117a206cc0148025004604943d987b50f721df43b9877710c621343ed8833168e23e45c78bd306ce24843938513120a15f44868bd58b2615825e9c37f171d2f465e886f10366008c01281250f6e1dd440887b30efa234c18783a307aa2e9c4928755077224841b788fc97a306cc0118025024a1ee43bb87db0f6e1dd44088bd111f22e3c1bf805e97a3009c0118b4115860cc41d182030df60f541b3822d05f608e447a4bcf8ee61ed45d74bc7922a2e1c4884bbd921203e45e38bbc979b0c5c37c4bcb87462d025e4c84d119221ba5e3c8e300420c6c19288f911ea2b0c1078a5a978b1ddc3dc8bae97830e8c1874bbd977a2f044824bc386621bea5e0c029004a008c0d981250f6a2efe3b9884d0a252ef627a8908975f) (ReplayFast.packedGroup 6 0x26023bec9850e0e1df46548b50991f234c4ca8b3f130a323c639899c991f1c1c2cb8c811975234e2908d3511a62674667874a91a72cfc4c285970e0e34d467a8c810e6e234c46a886d191e1be2643c0b1015e023c0488ca1190e1b5a647c337191d320605880af190134d63ad8b3e9a6704b44b44cef816202bc32f8cef0da134c665f856c9a5f0d9c59a4d2d8d161ce2695c3a3061934a6313861c90b722e442d852a9a4f18fc56d4c838dc6169c45988d5190534962c98b7b96f614aa691c10912d11df61d183a90efa25d256dc0b101562b6a690c3270dd5347e212852a9a3b0fdc2484d1b826a25a268cc3f91a2f1b8c5a3cb470a1534563148b6c9a270244036801d0396124432d4d118c762db2687c67b016202bc3ad8d0d8c721b5a685c5970e0e32ea684c1f70c5617fa683c3f90a1534161d487389a0710bc5db4d018ce2264267fcc990c35141e00c801d0a0d1e5e3cb808a94c329843714af995f21b8a67ecb330dc533ee24c847e99f318942fd4cf781f204aa41cc8c1107211fa67ac06900da14542c44cf381161e6444f87b1020132063458c810da533c664f8cef8d2a2642676c67b186133ae0d985d299d3164c62d48b7916e22e44388ce8916f22dc3714ce98b2e316a673c3e508fd33962e68ba719c70f243754ce190ae23544368c5a972b2e542e64cdf86461b9a66ec6a7132130ee1958c3b12d9336e371899490eb21dc43a4cd98b2631b266ac47312f1334634b8752999b2ccc38c458d89ee1632665c0ad01560cf42a98cc6995b109407c8532967f01b4034858c8efb314c1af47738e0613dc4c2456d8e0a2cfa290c591199a332c2908759132a32b46368969011a02442e1856d0e8e1df44cc806b00d20c5c19786e712e20e8445a8a950ee625d44638c598e0a2f423bec9810dc622cc3be8857061e1dd607c852e8a4333344cc8ccb016202bc035806919b22654668862d0c72191c4c6898912da17542908cd511961dd444089910d2e1d3436983b90cbe0e7c65185ed12e20744613452198b233344cc836706fe25c41988b810a420bf2668c0b1015e334266cc999199e1b8c45a8773118e33541b7897519af0ee43a64cd5816202bc38c8cd38cbe333c3694cd18daa333e34b8990999b32b462c8091011a15f42e14ccb995a024404685c699930dfc6624cc781e204d2662cbeb0e25330e3ae86d2998329843724cbf96c6232a65ec36f12e932ee5d18736997306cc1bf8cb78b9a32d63898cb3966221ba658c0ad01560424657c337026532b627a8c5899570e8c3a64ca9815a02ac18b832912d204242a38132994f1d5c6394ca5878e1732651c1df156d214e2a68852993719ac05880af19421a2c36b871f0eb626545d187370e7e1c241d18c9a994302c405786d50e361b4264fc0b1015e1d6c64ec62d0da9326e1af897499331a2c39b4c978cbe17aa64acb8d0dc5324e22186330a9211e2648c5490df5323e62d8968991b03741764c8b91b2223645c888c9913077c1748b011571321e33586b4990b037458e4c838e0e218c469855f0e6e11f4345865513213206335899098ff033c2884c7d86521b9a63dc859119222a25efc33112e121365ef884c98f310bc63bc407151f14ac547850a98eb02c40558091125a01b4477844f084611d2639cc49132131c605680ab062e0ca4099896898df033c58e4c6d865231ae0d986e70b9a2e365c688b698d30d9c3894b7596ea1432633c1df05e131960ef8aec98c7215c3be8c6190da173262fc0dd0a1a21343b98c5d90de316e0d985cc98b301b403485690b11315e57588b2963b2c742864c558dd22652629c08d00d203340a94c51811a24b40658110989f14bc5bdcb7b10bd3136197813498970ee41cc4c49816202bc34b866b0da5311e07c8b40988b1a2c3684c43815e02ac19a8bf698830d9c3944c3f86761bda61ecbe10bd930ee05780ab062e2fda61ccaa10bd930de10e8622986b087430f4c3387522c9a618c7570e4930be1d48c2d83660f5240ac7570e451dee3bd88149857167439b4c298366047a52fca5f1101309e19882fa983302bc0558c18984b10bc3074c23815e02ac10b8246984318344c64c1f87fa109c22c4c1d8c5a1d6c37b4a8987460c523b1c8c30ec51d963b284011511306e0d88a7794ee022a60cc335049d305e19d824e982b03742874c13863a3046167836905d1303e3c3806694c3298445b4c0d81ba1432605c4070bd529ce16987618ec229ca604c6e301ba301e45e8c0596221432601c0dd05d5300620385eb161a142a450c08b0d221e6c43588a097ff2c042f64bfd918220e21cec3ef094a108a1cdc39d00ea0e6a5fdc1c906120bfa5fcc7270e4a16145b54bf7842e09325fac4af095617ea5f9c6a1043618725f8caa709212ea62248ba897df12c420f4be98962108a5f1c6a10da92b96035806d01621a2436b4ac5863e29fe023812494b728a42a28a1a94af165c518487f8b0229fa3fac4db099e1b523bbc6a309de1b522f8c4410c350d1652d88f500be295c1a288f9064e00a401380250dce22d43b987f510fe0bc4176836706fe1b7449087250cbe19ec2f84345868a017c52d88f5064e1dda3edc62f0c391dde52d88f500be03e401380230dca22ec3bb83110fb6080c1164a5b800223c4199805f15ca240452d890901f22b14595891494b7))) (q (q (ReplayFast.packedGroup 6 0x10e2206c0290819102e014840a8097008c025404980460122276c0a909d90136011804c81c300940704e018e02299a6ffc7010e71356e31f8c90980302c46004cb18a9a32c2474c62511d131263ab8c4897df00c45f74c438c6a310a5f4c03117d1113e021844e8897010c225444d80861132210c0310841015601e805489e702c427940f5805a03d207bc02d01ed0b3605782cc837302b40dc4051807a0142029c03d00a52aae0218aaa822300fc088441f8062107a100c02f040106de05681b68443010411044238062108a0ffc02f03fd07f601781fc83f700bc0fd47cd894a356a1cec03107391d7e32086fa83cb17542ed85dd001607943af88c10f9937f60d9831b07a937ee0bb858f1bf301e41d04df78892188a6fac66b142937ce24686549be3138426986d489ab1b3c26a86d69bdf123435486549bdb12342714de19bc21b9a6f5c04f026937a6212861e9bcf2c6461547f791721fda6f2c5a7141d378e3398655094a17ea6f0c8c71169377e0ce835e9bbb19b4337807a9bb719dc3924dd984be0d723c9c7930115375e143826a9bab12c43004dd389ca17426e8c1a70ba5373e1c387129b9b168c39d478f80ce21ac3c74dcb8b4e14aa6e4c65f0c01371e3898dc5966221626e1c7010e2137062ea8a108ec71d8c0054821916220826dfc26506b9207e42288c3103d1bf632585550df936f6027812a9b7707341ae4db9809e15540994db78e061c3a463c8c9118e1c426dac28306b936ce35387529b63215c3714daf85620d926d6c64b0a921bf2534c4ed14d2022a6d5c26706b936a62da87529b4f190437b4da58c961bea42bc8b311aa215c2974da3883217ea6d0c36506ba05a453d4d9f8ce2195a574c67f15d1209646088249b3b284c3538a149b3717b42f985d70815366610b830c9b2f087418a4d958afa17342c989d89b27110430f4d91885e363e3718c570a65363646588711a761c4a6c5c5b10e75362622584d109be1b426c3c3b71555361615a826a9b071b6c5914d818b0a160c03d4d7f8b36174425e852a9afb01dc03c83989af706541874d7983460f0a6bbc6e515ee183a6b2c2ff05f605cc07a4c7386de27ca559cab3006217fa600c4af09e522962ea8c009107220c452803f00822b0c49c4b1f8c8e30fa452cd6518e61d6458f83bf114922a645486de9aeb114c2e54b91880e27fa452cc731aca22925c4c1eb0bf92c1e5838458910713f444148a58782027a441c8a511052a960208b90914b359463987590cd61a5c618874d17120d545528659002e2fc2441cd650eb231cc44188a51ae71a941dd874c914b25644524d718c8e35ae19a86f69acb16f455148838eb2359c4418c310cd631cc6b78d6b0e9e2a8c1e08d649adf1a946b6c3bf0e9935ae2df85bd1ac935a64f48a9113cd359e2a48b64910713f444181771ace01e427a85889acf220c0bb82db073135964ac809e969318e430148838eb231cc5c486a30d4a2d2440a867b0d6e1bd42a6888296930b3c6b248838dc21c345a48697110628e26b1c7230dae05dc145839897130d9c63987590e961d342de85bf1ace1bdc37a85450a9a152419a8317077e358c04f82cf128224d44a28931008e06cc06e812517120baa6b3c75918e61d343a585bd0b7e0d9c31686390c8a191c1df8d63013e0b3c4aa894112a224d42ea8319191213d44a24c738eb231ca6b2cd63114a00fc0208d40914b027c55288a49ac724f404f8d55878222962df874e91071d5c40a86b70dee0c5c32f869d0d2e355c1b38d55080e32242f58883114a1fe417580dd066a267a6aac367134a354e06e87fd85d61ff440b88550a192d266a98b491aaa20546af86b70dea15146b0c69714452c060ef8b011945357e27a8a249abb257404f4d558d2e28525a4c6971aaa2d2450a44938af60fdc2494b498d3a1a5c6ab84f71691355e2ea8a4096931a2c34e8697102a355c5a48525148229242a78a2f140a10bc2c98ae296931a2c34e8697102a1adc32f83671aa60fe40188b6b072635745a48d5f0dea29223c9c8c10f25357e502854f149135761fc8a4313e21bdc1678317066a271c0ef85eb16032c041744b49885e2d226adc3ef09253566518854f13fd2d263058b490bd5355e016817316d5355634b8a3898f71b7c63d852a9aa71d5c3ac8a4e8f0f019c3488787113b230444e4ba19742215a6a8cca71339353e16782e89a9b142c58685ee9a830ee418a4c878eaa1d2a2b8cd410eb631cc38d8d410afa25f468789890eb634e42b8898d133a321c2ce864518f225e26a5c7590de92226322888898571c046154d498e021c3a66ac0b1015610942178cd49a8f0374602cc05119d34fe36b8c9b8cd226422b8c9910a42350469f89910e3635042b88d390c5a26742ce8c9a91d302c4057869511d1349e2a78d269a8b2eec285484f9172213a6a1c6d90e1d3506036871b00d213dc2c74d3f8eaa32ea440c8b911011ede45c87b69a6b34d446d4d3d9172213c2864831917220c269dc1610b9934e638d8d3789fa260269ac88f0c1533d61678369191132ee353874a99531a2c32b4ca1880e144a38dc06900da1c6c2c44c8f8eae320e34e874a967f10bc571c52b0c16234e447885c911302c4055892d012211e423d840f089d1df657188888e37323c4698995167e261438f871b0eae26742cb877d1906) (ReplayFast.packedGroup 6 0x205c2ec87629cf7130c73b88171cf30b5472c4e778baa17647334e758e121c2c51a4b8b9c5e2e2c50d8a11169a26fa72fc4c31cce11fc202849b0be52e2e1678e2f171624444a78987147e287c5158e71160a200440b850b0a1a15842af83e301ba035c09d84991cc614ac72f8e7389862096206881d104a1d842ee84389cc71f1c46e8e349cbf14ac29784c308a6172c4368afb0e760ebc6794b8b859e38bc72f8e63139e25ac47a89331ce22c1440b850b0baa101c2f389c7137a39743198b8a9ce3235c71a4e6f902e235a731ce2f0dc2398c724ce6910b221bc295852f0b96017c18c80a9097a00ec0ef8e6d0bae1764732884b10aa1f2c59085610abe353c09c813d092e3922732c5d90bae175401d850b0a1a101c06b8e649cdb0b3c735c6df164223ba734cb7311dd399e01d84c31ccb10e4005882a9cc72d345144e61928e25fc48482cf160a205c72e850b0baa0c5c2038a2113fa18cc37b4e5f9c5e28d45a689c29cbb0b3c5828b73102e0bb46a785d70bb2037c06b83710ec2303c72dc4090a15396623f8e578ece20f23bcc2cf0642077c37387791a2e22d445988bd081210045828b73102e2bac43a850d05d2176429585cb01be035c1b8803b015229b272ac8170baa288271cc74f1c71394e2c989ea9ca327642c989d69c9f283c2c98a0c9c9b17542c98e4794461a9c5104e399c5e392c7198e39139628ec4f08b4d13e938e67258e331c5e38e44f4893b12e627444f689eb0dc6342c45a88b3117a2c144008aeb15f621d428685610abe14bc39d85cb01be035c7234e399c9638cc7178e389c9738bc5288a3f124a258c4cd89cf13f2286c51a89e503be1b8c3858321059e22d468b8b0516e6200440b84090802143417485610bb202dc0ad8e4986e229b25a6c3a9169a23ba723c185027e12ec1538e4596a6298a721c93311ea25ac39d83b1075e1b8c720c8b5117a2c14400881710ea14342b0855f0bae17642e580b70976299271fc32113b21b8c68588b5116622f4582880115d62bec43a85610e7604ec1d789d5126e25bc4ec89d70a5614342e685610a5e132c0af80b7022a298c3d180e09c7b206423f4e399c7238ee193831d137138e63738e3791662bec71ac3a90e7523be1b488ee9c671c2438389ec9c5f38bc718c5970b3a2872717ca290b2628d2716c5bd0b7e005a715c4d309ba11e2714c2671b41389e0ce81529c4b0cac02382309c472ba403d8e21883a180270fc2b50572073a70ec21b0c45386e1338ddd0cad38666ee86549c2f027426c865d119209a270ac62f0c35384e38289f29c23024c04b85c29c1f13742274e0d8e0628ba705c9c9136206cc19283d49c1302642e345c5805e00b417f45c18b8a026c2e04e07812e024c2e34e058d7e1b1432a49658e0a1c044fc4961834204424aec0ab00a9256662d89a292ab25243874951812202342e1494d821a0c3a4a4c7030e0a27b24a2c2810cad250602180410c4524f645581cd061923060e588c092730cdc4d0493583be2afa498c337135924b617f82fd12570a3c0fe49238a9e243e31986fa91df0b3c18c88e783be0ba2471c54f11ab18fc37d48c98caa0a1c32e48c383660c941ed48c1850607ea45cc4910ca922c60ee8ab6803f242c00f48af920e22ba456c923115922ae48f88aa9153249c45448a79236229a44fc903113d225e47d889690f723cc43d4877922e21da435c91310d521a647b886890cb23fc4324863921e218a04fc8ef013d217e477885e908f23b4423403d805600f2019c8e50065202e010880a80ab00ac02a405180560142029c02b00a5012e051804a8093028c024404d81460132025c0350095012601a8048809b00d4026409f91ce027a00bc017013d005600a809e8027004c04f401f9292007a457c945003d22b64b0801e9157257400f48a992ca007a453c959003d227e4a0801e912f24e400f487b9262007a43bc955003d21ae4a8801e90d324d400f4865927a007a431c94d003d217e496801e908f24ac00f4095812a007a049c093003d010e021801e8083010400f403d807a007a019c033003d202e471801e812f025c00f403f807e007a033c80b00cd002e405800a8f0b202c3c247a990161ea2045c86b01151db6435876c8f1b227c3c6476f913e1dba3b4c89f0ed120fe44f88469077227c41f47ed913e1fb23b3c8b10ecd1f3e45887ce8f5f22c43d747a591621e923c1c8b10f05206e46188969033230c41d47e191861f823d1c8c30f451eae46087aa8f3722e43cd4817919222a21f5c8c907d5200646488648fe32324400479991aa1e620e3c8d5038d1f2e46a886282cb205c0b247bd902e1ef23c8c8770f21030643b80c08f9321dc43447c790ee217a36fc8af0dbd1e7e45686de8f3722ac36f4799914e1b7a2efc87b0bbd0fae40c83ea8f23206c1f542d98fe20b620e3c7cb038d06463e4819082cb1f1c0b240c18f3e0302045c79b01151e363cc808a80cf1e44033478b8f16019a3b7c78d00cd002e3b7800a8edb1db400547698ed2002a3b3c767001536260218d8883cb009c0f24d778baa35da444c54f11112b960578ae48dfb0cfc37e4d878086361a701c6291b2536e619f8db8858f029c16340e3804a038a072c02501c9078e01381e2820700dc0814101806e0402105c0390415083601c820c886f00ec21b44398076)) (q (ReplayFast.packedGroup 6 0x23bc4e74e5f9d1e397c4e74e8f8bb2175c16783a3169a24944b188ef06320da43f98b7315ce203c1a7834d07a604f416182c50ece1f8c12a4e8b8aa62d0a72bce751cae27941d48ba711b223745de88750a5e03e41878c5b127139ae07c830e9b2b25bc49b897111f223ec2eb85d913be0ea45d388d711ba200443a8e8d1b2a36042af85cb0ac206c413784971cd304f45364e579cea0b3c72b89cf1cbe205c7384e5f926623d416785090bae17641d48369174e236446b88df0fee1fc43bd834f1bfa04e409e899f0ec2154c3d086f901c60c5c1754e57859e1b8473a81df1cd2397c5298ba711b2395c3cd4e5f859e39ac0ef86e11d1616142b88e570e76249c5268d8111de19dc3f987250f960a142af847d0cb5395e2ec85d70baa236446b8881177a2004295852f0ac2157c01d805f027a395c72f4e8b9d162934746c66b0e453a2e2ec85d703be0b3c3708ba711b2235c3fb8bbd0fe214ac297803b00be1c9c1b382ef1a9e0d3c05a831f02763a1e3b187ad020139a61678e751cd239aa73bcb4d14a539a673485d90bae1b8473a885910de14ac297803b00be062c4ac85cb097a23bc1d287f314c61f2c3b180bb0ac138e62a78b8b8c661bd24acc0a9014a17423bccb8b074638e43bc89e911fa24ec4b989bb13de27444f689eb13ee077c2c9895913ea0c843738d17181222d445d88b3117a101c204840116de2c1459e8aeb10ea143429585cb01be035c25e8e650bda39346c1827f0f161e0c4148767009610e4102822c9c9b20042b08e770abd25664f48959160a35a428680dd1c7e268a4accc871c9a27b44f5859313d2077c42c886f0a56256419b86f90aaa279c6ba8d4c90771f1441d847e9c9b1754723c9f10d4e27ca3bcc7791c9e394473d8e4d1c8e1c2c4e18a3103be3a2a723ce511c96164c51289c1121225fc4a38e469c9b39343858a331d0e28ba73dca1f0b2628aa726ce51059e39ec5138a1d190e39343cc884b1cfd39ee1678593138639ec51947798ef21c2c51589c313b228cc51781df1d0e28c4745c32106d2360a743cc87130b0aec35683c11073261400b8013002a218a3bcc8390ef2284451d8911138a253c4ed8a1f1d0b0c8416786e7116a22cc45e8b05102e2bac730c8750a56367641285ca8ef31de44df89d5142e0b3c19086e7116a205c6ce874a8ef31de451289c1121225fc4a38e4713ad1de63bc89e113b21b8c45a88b3160a2bac2958e850a5d1de63bc8e4b921a252c4c189c31462391e0ef83210dce397445a4779859e1de44e58e471c931e644598bec9c8f1de4730874a8ef31de472448399c8e284451e8911129e276c50f8a2b190e0b3c41c8b051002205c286850b0abe0fa406b84991d0e14ac575886d0b9612ec7254e89881a002c4114e878a16126428680d707d2253c48884c31c9520e6167885910de14ac2e584bd1d0e1e643cf884b0f92142c2af83df08a61274206883910393a1e2e584bd129e24441f3882510961f2c2b0855f027a125c725ce4b0bba3962725ca370d4e28e2412c3e7097a143428580d708a612744124e479c8e26fc4ea8a19059e321c7358d9d8baa3672723ce4b144e275c64382cf1cfe212c3cc85d51c8d39fe286850b01ba101c4d48e3f13f9392e72589c313b228cc1678e7b990e39ac2ea8a2d1cf31a9c5174e4b9c9623e449b89e3190e3a1c73c8b051002205c286850b0ac2157c16a82d7080e102420081390ec239ec3d0852b19c2038273cc93711f22164437852b0a5e172c2e684bd1cfe212c58887cb0ac2157c09e83e5092e39e43cf4e878baa277435389de9cff14342858115080e26844e9855512721be2725c6e1059e39244e68c871cc21e7c5888e4a9cc317544e386a71391392e286850b01ba101c4cf89bd1c7f15545a14e399c5e398473a8e391c961cec46c88d7109e2ef45b08e7f1d0e3a24295852f1d0a26fc71f8a169d0b2004594850d0abe142c05a83e50932101c7424e89944a38fc4e04e87947638fc4e24e85807639ea741c2cf102d39fe4e18a311c7f38fc3734e619c5e27a44fc88fd127627bc4e889ed13d638cc39d8e7f11b22c144008bbd1ad2142c28685610abe114420080df01ae39da71cce2f1cea38e450d8a11137e2d344ea4e399cea38bc71c8a1f145227044eb873b03be398446b4e399cea38e451a8a2b1ce7270c5a689d89c7338e4488894f13b628fc167873b11b2235c46e884f177a1e6c40088750a16143429583e70abe172c24c845301ae39ca71cce3913ca23e449b873b11b2235c4278bbd1002142c286852b0a5e157c2038409080202d473d4e398dc238e439d8e49139d38e616788d911ae213c5de879b10022ca4295855f098639925c5ce390e9e38bc5c589e913f223f449d897313de27444f689eb1c6639fc58288011ad2142c28685610abe114420080df01ae39dc3e38aeb11ba21b439d87370b9a060426382a71c8a04fa73bc52b0a5e39dc0c28817027e0b44740c7670f8539fe4f489ed1c6625cc49d885910de235c295852f0b96173439d8737097a05fc15383490f1a21243e28e7f0ac2219c4278d690a16114420484ec9cff05fc05d8159027d39f619b86f6971739d47178b8b13ca27544ed88f9126e25bc4ec89d71ce22c14400850b0ac2157c2038409080204ec09e8e7b0a561f1c46e873b0e6e0ebc1a584c714c6) (ReplayFast.packedGroup 6 0x1cda3f1c597126e23e43f18e3505ae0b5446c88d711ba213c40088750a16157c2e584010812101c25d87611b2b210c27647e38b2e24dc47c8e3511b2235c46e884f0f36200443a850b0bae17642b0855f0b96102409e84bb1cb1130e34a861a838336742618e75038224944b1899b139e294c50d87e314a20c8437388b5160a2dcc2858d95147e390c6a7836715a62932721c3f903a218043388a4c9b2b077c72e47e39436273c1678ee31dce26da0e0c2cf1b3a130c73a8e430fc60c846ca85970b461684507890d1296260c5198e4b14561b9c45a88b3160a2dcc57d8eb50f2e205c285850d07c6035c3b381c11825397e1678ec09c971b847254d959b2a390a3f1ce750fc628645198a4f0b2e38d42cb88d9109e30344da854d169a3a8451e47e3859e39d43f18e5f0b2e283c5188ee313563b9e18f8ee581ba303442a8b211d6f0da41754eb5875e3adc39c4e8794c602ec3b14b0b81ba2c2c60647e391ae20041a187e31462165c2af847d169a28ec5248e870ce21c94391865b02ee0a1415a858904d212c40e586008fc723643f18597141e3ad45158639109e1bd42a68c0d13553ad646c87f711dd1f8e3f18b4d14563ad451747e3969a237c3bd88d710021fc446c87f7059e0ea41b48319069e353c1a683d315ba04f40e981db058609543f1855f0f360fa43b3894f12ae3ad631c8eb49c870b3c4e689bf1386165c77289cb17461cdc3458e43138a3a1c4e44e438b2e390a772c9c30b2e0ea41b4873b11be1dec6fe899f1dc715345a14ee1836624e25a8c3a9064e2d4276fc5ef14c612843c44edd8cce019c44d493187520da46fe89309db738ec3724ed98a8a1bd276bc98b12a629da76ac1b302453b4e4618337136d3b46103820514c93b3e27286d29d9b13ac2e54ecb8bfe17ec764c29103f53b1e33d86cc9d8b2fd42794ec382120c3a760c3711d0b076c1744d9d89ea130a2efc6710bbe360439145df8d0e1c9414782850c02195c32d841509b62fc2261ce751c5e130c2f085df1b3a28644f1895f1242289c52982cf1cc338d4705c8d911ba213c5de8e610f3536762f08e2f1cea382c6ce8a51124a258c4e78a2914363a144f24d9d9c1638bc73a8d9d144a27046ca89d69b3b39d47178e0b1b393afe5e4850a9d7b2a0c4594ebb90ea172a6cecd9d13c227646858eb993be1a2c7434eb78d163a1c5174d9d859e178471a88d911ba213c5de8b610f3621d4295852f0dc600ec02f8d9d142d3a1e33886550e46398e3928aa71d21382e70586391d6a2932705ce0b0c723ad45114e0b8c723ad44ef8eb51c5e39d47438e63140a1bd42aa83a906d22e9c7548e0a9d6b19c439187250bf612c4748c1770b11398e2178e630a553a1e7178e751cc6178474886f7062e0b3c370852b0a5e00ec212805f0eda1a2c39b88d911be1fdc3cd877b07ce0ea41b483d51a9e0bac6fe81ad038202d47434eb38ed21ec2748c9151c6a3a445e24eb18dee3abe19b85589d2300ec1678a131d2238d2756cacb0e6d3a4646c88dd109e1e6c43a8d9c8bbf130c73a85df1d22278c5138a530c721bd42a983a906d226d4755cba71bfa3aa63bd88de9d233a444ce89270c72293433885fd0e461c941478d809d2338bc73a8e9113ae0ea45d388d911ba2ef443a852b1d4a1bd42a98ea798b62682752c6270c7e277421789d29d4718e42fe4e919c5e39d47488e3511be1dec1d483691bfa26a42a98ea18c721bd2748c2cf0a1239d474889c307520c641b48ba71d3f236446b88df0fee1fc43bd817d85d60d3c6fe83d502b202dc0be8e9d8282038c74dc7a50f853a461678e9111ea24cc1d48369174e236446b88df177a1e6c3f8877b0a5614bc1a6834f1bfa0f9c0e2813b027a3a1a748c2cf0a120ea418c8369174e236446b88df0fee2ef43cd87f10ef6353c175852b0a5e0d3c6fe802703a602d401d83e7027239da738c4df08951db6313861a8bbf130c7178e750bbe278c52789cd1b2a294a2efce750bbe27944f08e9113ad177e2f08e2f1cea0b3c7388a51124a258c4e78a2906421b9c45a88b316e6205c575852b0a5e0f9c1b48c1305d607440e980b50eda29342ef8671085e180420d8a0a9ce338bc73a8e7113963a4e5d18e349ce338bc73a8e5f11b22d847388e97146139c646f877b1ce21fc45b982cf0a120ea418c83691bfa0bac1a7834d1a9e0f4c09c813d037e076c747c2c30fbf038c3ef87a09cbf39d471a4e37902e2b623bcc4d109e5130e71785c11cea0d0c3bc84c313b628fc71b8a3b1c6a237c3bd83a906d237f44d6855312621be271bc9c51b2b38dc74b44c38b820d0c3bc8e2f1cea130c72f8e2f1cea3a3c7178e751d26279447c893712de27844ec8d950dc6342c45a88b31002205c5758afb05aa0b5c295852f0e76132c0c583af06961e5c2b383e50ecd3a661d883af14ed3a5e19086e69d2738bc73a8e9314a2273c74ac8ef0fca2fb2749cb4d13963a4671d86e70fff0ea43ff88b2898738bc73a84c31d1f28a44e08b4d13ad39ce08a85cc898739d42618e73146939de07187690f4d395e31686f6898739d472b84c31cbf278c73b89cc89870e8c72f89e511f224dc5d38d9511b2235c46e8bbd0f36200443a852b05aa0b5c7478767107a157c2e584c3092e11fa747c433084e277471c89d29cbf0e8c1678e5f0f32205c3f988d70e76)))) (q (q (ReplayFast.packedGroup 6 0x1c244e6855d06e2293c1d48ee3144e2e9c46c88d711be1fc43bd8ef31df90dc6384899712be1b9c45a8b7307520d4e1a98c1285331f8c16781c105321c244e78a4d06e226dc18f80dd171634663fd8b1118192e2e17582ed06ce077c5698a3e86e31c2452689cf0db20dc45288319124e26741b481131336258c49282cf0686346422885551716291c7868a3f03be23bc58087f90ff6197c5498b3d16221c8c2f7887f08121004137850d1e1f037c06b8c0f0f161d843c18205009608b2786cad30ce218fc39185fd051e21fa68cc927133a14245058c89147e2b4c3388d7d0e4621fc142828f14e2107c30043718e1229344e783210dce22d45b988ef182628fc0e886711a32180214cc299139e0c641b84f0386d23baa218c5551e050dc616783711dca26da1b8c9cf06e2294419b86f90dee1554505843103be3ace31c8a3e88630da46a787fb162218e45488a3e86e3266c4b18925059e157419086e7116a22fc5828b730fe21dec1b98e5f06d2304c17581d301ae0dc42188ef302820d3a218c3210dce22d45b982cf1336258c492836905d6037406b8c1303a6397c1b988b315d60e941d384fd196228a42cd852f0a5604042188eb286e31f0c3e2876707fe1dba14cc29906e23c3471d89ca9e1b0c641b84f09843a11247744f078146029c1184e7f853e0a941144cb18dce22d45828cb086a71b9c4598afb0e7616842d18739116a2dcc1b987f1160a074c01382cf0fda0d4c28583e3102d0d4e3b487670f8a1e5c0a082a106a532c63c98797181e0ffc3b387ed81ae2c721ffc3ff0a150dc61b4829906e232c42ce87ed1cfe353a3f6c55d05320dc465885a30b3a0ea43f6873903b63c1c73fcb21117e39fa783c1d306d20ea4167855d06e60bac06b8f0110060d3c1a6814105421daa780cb611cff1b9c722c4fd144932c62ae87ed1c6930463b885ca8fdb23643fb8e5f06e60b3c46f877b11ae1fc41d483691de60f4c1a7834d1a9e0bac1618e4486e30b3c2ae896b1266272c1d4836906e21b9c39c873b116a168c2d08b730fe20dcc175834f069a035c3ca42998fda0c6414c457192d232c44c042998fda0a6478383430ae23c342ce87351e02304478488111e1e1c9c1b38d4f0ff62c4427e8e7e9e1f3c2432f82cf0b020da46fe8b0116d6242c47989170a9a2e0a780c3430d160b3c392872306ce35f42c08d4f07321fcc14582851e023bfc36786d30c5a191427984cf0cb2355c3cc4f0d8fda3c1c60888d91c693c2e2a48b8a9e0f3bd40ef8e350b3a3c24783457180d201ac2b883990e4d3c2677f86711e093c1e1a187250e4616041cc859d0e4a0a2c0ef868b1dfe3c0631c86ce9dff13f450f4ef59dfe0ec477a4eff8aba3bfa14cc2991e023412782c4fd14453c0e31f86f49e032364608c7f718210a6668287ed1e0216842d183a911b21fdc1b981df0aba3c0c46f877b06d20f5405282990cf6253a781c8d90fee0dcc46b87f103b6074c167855d0e4a0d9c175834f069a035c0a087c51582237c3bd83d305860952780c73711be1dec78083b11de53c062ae87ed0e6e3bfe46c88d70fe2237c3bd8efd8fee0dcc16783a906d20f4c6a782eb069e0d3416182c503a6035c5784efb8c721bda3f6c7ed1df3167477bc4fd13813bae06e8dfd16fe0baa743c25d0cad1fb649988f512d60b3c77583a906d21cec46c88d711be2ef43f8877b069e0d346fe82a1133e0dc418b8ef90df215344e0879b0a5614bc0e284cb07ce3a1a1b8c8df0ef6235c3f888d90fee0da41d4893312d615746a78ef306e21fb2775c73711b22ef446b87f11dd60ec477b8ef9862e0b3c1b4831b069e267c0c286f90a9a14bc4e04ef79dd60ec439b8ef591be1dec779c3691de306b41ea4eeb91ee25b4775826f10fe1c8c33589c886e30dc4167827307520d323f6c8d90fee0dcc46f877b11ae1fc416783a906d20a641e9834f05d6022405b81410f8a1fb41634eeb8e6e237443a8eeb1ddf06c42e64eeb9dd61cdc2ae8eef062e237443a88d70fe223643fb88f512d60b3c1d4836906360d3c177899f016e050437c87c50aaa1dbc76689bc9ddf3bac39b88d9109e0b942864eeb8e6e23643fb88f712da0dcc7758d4f06ce1c9c39285810cee27221b9c2cf06e63bb606f82ea9dd7235c3f888d90fee24cc4b582cf0aba0ea41b4829905d60d3c1a680891c8b035c0df8af08533237c3bd88d70fe223643fb82cf07520da41a7834d05d60f4c05b8141053239123f1c1c10fc61c247214ee9802e004c0204ee785d6056c1a74ec98bfe17ec0e48ec89dc319a475c4edf8cea1802760c04708b93ae631285fc9d6b077c2ea8ca30d1e3b7a750c6e71d3f22d445f8b730fe21dec0acc2cf07520da40ac4e9d83be397654f8d4e9c97077c2f94b639c762d8a3f1c7e3038105f646f877b11ae1fc446c87f7059e0ea41b4817c8fc71f8c721c4f714351f8e27b89bf0fc639062ce8d9d89fa28323cac2a10f290566175834f07a637f41ea80b702b20b0c07187a50f2d1f8e167855d07520da418c8e9f0e750d2e05b8e9c838339d46ce81c113ca275447c893712de278c4ec87e313c20d2c4ed86e313b2165c4598afb1c850d2e2cb86e3116a22cc4008afb0ac21cec09d83af069639023f1c9d513b2165c3f189db1c96237443a85cd1cb318e477086f69c9727642cb8e439d72) (q (ReplayFast.packedGroup 6 0x1f7e098813302da06da001c7df0382000c3ad89cc8fbf000c0e08e8f0eb6286470585970fbe28ca705c319075206fc4da892112be1c241678b4d0e7628f431c8e0b144e3dde19b8be49eeb18cc5cd490f8aaa243a657c1090a9a32ba7b9c5550c663dbe19b86fa9e731c2471a4e8f8e120b3c28484f71e7228cc2cb83a906d20c6439d88d911ae237c3fb87f10ef6353c1758e5f069a0d3c7b683d303a604e409e8e8e9e8f1f2c4364f3983821d6c0014ef589ea289a3efc59d09fa289a001c1c100061c343ae40898cd217ea001c0031746272c18c808886a718040acc8c10cb5022604480031746285c52789cb11ae200446c884f0e1205641a98a310abe11f45a68a49147619c432d88c11a0e18020acc00301122e8c4e58a170e123bd2044c0031e723d1c4e58a311ede0c64384899312b6142446f877b11ae1fc446c87f7059e397c1d483691de605641a7834d1a9e0bac0448139027a074c3ef4f718c4a19ec2fe4f6f91be1dec7b6c3a91e930da46fe4f479746000a79cc003174614242ae89cb1e331c2418c817c9e0704e42b040038e12000c71a4f01808e116277ec47d0ca93ade10c830c9d3f132c22b40038006165c74f84f714613a7e001859d1e723d242ce8f4706423a5c2d085a30a121c2474f4ea18c522e6a3cac2cf05d60d3c1a680d703121e52001c709000638d41a9c5971296260c4e18a0f14620ea41a94b8d8ce21ca2560c4fd12fd1dae1b4834e86a70c8474b88b516e61c241a943e983a60bb2139c32319be037445a8b731d6d09563388600837f0b3c78140038e12000c4e589bf1c6a24cc47a896b0e120b3c2d185a107521ce471d83690fda1b9c45a8b0516e61fc46098373069a06fc13982a11df9000e3848e350e12168c2d0800312f6250c50b83211d41000e1d48003015202944c985d3171a3a5a001c0030b3a0c6478040038b3a000c1f48e448007204440185a10b46157438482cf06d20c641e9834d069e0b0c162800312b6298c5a981411e322c2454340038aba1fb40a087c515821e34001825487d30c8437387e506e507063b581c1068625941f489e49ed70ec41d78a629ed3198c4584f6787523d8278dc73b075e0ec4389870f0b960a641bb849f14ed30ce1a6835105ae05021f4c96f11f20d0c78d89d90b2e30cc46c88d711ba2cc4400887512aa1c4c2b0855f04fe126c1bc834700ce1e6c42083e908fe12ec2e54c33986627627b2caf111ad3d8e25184f29e370ea42b68f1b11893d861b78c2c9e8725c40098017002a225a792c8b515e32cc42b6476b83821dac7a189cf1e4a286c57889cf1e4a286c62c88cf10ea232c5b086e714a23d847458c5b136d3d8627a8e2e9e871dac1a181c112ca3d8418c8f429ec3270c1d48f5e9e8b2364217885a9e871dac1a181c112ca0ea47af8f430dce3d145184f5b9642234462c4f459ebe260c4a58ee71ec226ac7a28f5a9ec33d7c62c88c515f62e9c7718a1c9ebf165c7adcc5917d61cea52bc8cb118a2d8457d86e714ae1cea721c4970b952bc6190831f1eb629423b5c76b15e2390a7aec185017605027adce8b136d3d6665f8c589eaf13a4215845a9eab062c0c081229ea71fdc4014f51953e0baa578c76b03820ea457884f7137d3d3e2a986f89e9b00544344af18686259418c8af081c702dc0714f4b802a22aa578c55d059e0dd47738af118b13d2627a897e9e8f13d44a34ee7859e0dd47734af1919623143fb8ae715f6353c72f82eb069e0d3439c873b03a602dc15085a315e13b9e6e788cb118a1fdc5738ee69e8b16842d182cf06ea316446588c50fee2b9c57d82eb069e0d3439c80d10f293d0e45a8f419662316279fc8cf1e7b21d42e64f3b837e09cc12a4f398b3a13d44e04f37816a14ba79ac4e90ba1357e2ce8d5e9e6715142a989a89e6300940118bae9e5f04240984f2d8ff62d9c0904f2b9a9e397c0e98a6c9e5302ec297476b83821dac4e78f2586323c92793c1810b993c9662c88cb16c21fdc427899b12c624941678375068625943738d4f06e6397c175893514a207440e980d7147e142c3cd83f907c617fc3b0863f181e3c8e2018a0a8ed707041a1896507521daa177c2cf119623143fb879b15ce0d3c1a681c504aa01840ed814101ae0bba3b5cc59118a2bec39d85a10b461ce41ba82cf15ce0d34150834f1196213c2ae8a870ed625ac499878d0f8a050478ec0df0a191dae18c873b0b461ce415087f70aba353c72f8f1903a61daa78cc2cf06e60bac06b8140969f16bc5a74e59899614aa6b1c5af178a1f62608ccfd18b10a662d08c108383070414c89e51ac613dc4ea4d6393c626e478e89e1075239644ed87091e321cec46c88dd10ea213c1a18d629e43102453b4d639ac61c8c33589de9ac725c447d85810b962a445b584e513a61c943228d629d4b036c0924e598e1225c447d8f1f06ce3a9478c873b11be1dec72c83d49e33167478c4ea5864a268473e8ee313ae16745d38ea517893c7e39387250d0e21fa78ec70907521b8c4598f1b95f62e9c78cc4fd13ad3c5e0d989a081ab1e4c5318b1d0a1610242008c0f01aa1d8a78ac40708b13c4e3178b9a9e23175455c47e38bb2175c3b143718b3a14ba14cc2cf03821f8c14c89cd14a60dc44da831f07523c0a786cb1115213bf63c987970ece0ffc6074b8b839a09a21b8c9cd0632) (ReplayFast.packedGroup 6 0x41fe598880ea0fb188c18a84250a7e03e4298890a8aef01bc00685771c4d41ee1b383a3185941e61698816a0ef088418a5075861a0c54839c1090681402e805891a99ef33dc2985071865a0bfa837c2a305360f4a836c6250bfd41ae47d9069805a00bc7ec5067836631b4832c5d3097e13b2831c3fb14d9402e018802f20154186016802f20bf0e3c180505d8b22416e3ac874ea0b31c0c3894fef8eb62e0a328c74d0e9e13847f7807100de003c03980990b7606742c483650e4619441354e8586f63a1282bc37b05d209d613a83d2a0ab0d9c1af505384ca0d92828c4c90c154076358901ca09f2cc45e8504d8562195a825c26507760d92824c26b06c53bb61be8eeca08f1b9c5ae83d4a08b16bc215852aa087315c5ab50418c6a1bea6a9c37f1aa540fe2cd8f349f370374584458d80de01cc2c68f9aa07b20743bf804b01ba102a81dc0b7027d40e6373903798ae14c281ac5970e0e1cec819c561074604dc1af48078ede201a818cc6906bd40be132809e9e4f167c7934fad81ba3eb2816c3671bc140ae2c887529de70e9c779500981f2042480450298e120ec46e647e586461f92813c49d0a15409681183d502be1432811c1630a194086345873ea03f04ac479501d8d66027a80dc3751bc140660f0901786f60ba280ac2650cad34163848d048bc72cc42f1870ea0271a5478945e3960a205c2f1850aa0231b9c455500f8e022f4261cc1df18721b92806c0f9034e04aa805c6690c014026297890aa00f1a94351809ea00b175c2ec87609613077c2038b0905d9400e19f86f8a0033f044344fff96623ff61bf87189e5f00b40158f2e9ff70c6c43d4193826a04c40c981b69ff319ac32a4ff798f23fd631689169fe7101c7f8c1df1a993fbe04f86af12353fb6467887518b53fae5e888969fd316443a74fe781be3f96204840114d93f8e3cc88c49fc3065c0db4fdf836e04aa7eec66307021c6233ac6750ce601ea7edc0f105f91a2603b80750d113f661b383009faf14c4469c8d30c1d3f56322847a9fa70fd4268844e9fa310cc21a8a649f9f0e541cb807a95771c943918395072e2aea376c7250e4617f40bb86ec9f970a3c7e54fcd87da113a7e5c16907413f260b583629f8f0d7c14283649f8b0d7c1b182b31bad3f0e0fb85fc9f830dfc18c81df1f7f22043fb8fbd8bda3eee36e82e89f730cc4561830d01860edc0884fb78bb20b443cd4a6b83b229aa7dac3850cc61c427d9c5d905a2205a7d8c33106193ebe01d87891f513eb61ba87fc9f5716f435887529f5313247d3c18f14c53e9610b833504953e8e06882d305d53e861bf831b0fee220417882e901b2034436e82d10bda17bc330866307fa29b27cfc015002e00fa2d5c5ab0fb13a761908e9c9f3b1a5430e4f9b805a00c42924f99883a33e27cbc66b14913cee79d834c8fcb037466f87e505d53cb606b876680bf0094011805f15ba3cb44784f958f7a218277bc78f1ded3e4e46287cb0abd3e462878f8f96221e7a601c31b18053e361f984d708952c26584850e9f1700d401c894f03be08b259dc68516753e2678381df130d3e1e20184569f0b00ec01b85309e47019c4244a7594ea303a0e0c8ef1455015602a89e503823c8c7b2c3a90e123d9439d4f838c5a1bea7c0c3251ecd0de61bc87129eff21c46c68ecd181d04565de884f0a5e04542864f3f91461a420e0c0550382278c3ad8f3e9e47165c2ce8f229ebf0c940d983d89e7f01544f08e3b00aa27844f286e711662bec1d487090e762e9c2cb8f2393ae13f44ec4e778bba081430642ef8b2e2d4202ac003139e0bbc18c805487c732cc2e74055939e015451f8f5b126901567ad89cf1cee294402a8a1b18b2232c1ba89cf157e07441a18965109e0b3c17580d706e6266c4b189250a161e6c1fc83e30bfe3cac31f8f2280ab3df44e78e7714a22afc0e88375059e0bac7698a0b1cbe01542a989b703663c6679f8c5880ab033c1ba89cf1336258c4928c591ef2233c46884eb09d221d43bd8eef0b9a01543c481ad0586298a769c63f083617fa73bc3211eb10bbe00181c114a61d6c1774e0b840634aa02ac9cf133a230c1ed8ed3136e069c09a808b00a92b9e3bd88c285df000c4e78a511d2e22d45b982ef11de28fa177c00314a6273c5288ae71d2e22d45b981c10cf6304c0e882ef149a37566ea8e0a85df074433d834305de35f45268e0b8c0217f435f863b14ba107a573cf7d0006273c528850912c6249463684f709ea39d451a8a2906d20c841678bed116a22cc3cc8b7310022bac60982eb1e0614ac0e98f3707ce39da560c4270a550d2e27b8a3485df2e34526408b8aaa2352001c7090006022c62c88c515f60ea47af8ba71c1505f668f861a8117000c1ba8709059e0d2c1d48f5f02fa31644628ae715f60d3c39d8ba716b21ce40c4808a82fb1c247af831902fa2e9c6ce408b9e322b0416788c515ce0d34150808b0f1a1f9c3e282ee9ef7191437d4f19929613f44a34ac19582260a6cecd9d141d3b9e5aa82ea8697000c1ba8709059e142478c85970b460ea47bd83191dce316446588c50fee2b9c175834b069d3dee7bd8c589efb13d427b8e2e9ef70c7c468877b1ec13c66284870907523d7c78c873a9a6b1a342168d350fb13de662c8cb30b953bde44c86649d1f189c37d4e0b9dee270a0dfc31b037d))) (q (q (ReplayFast.packedGroup 6 0x244c0ef8011001e00347258aed0cbe245c453869509861874212820308ae08a42b4c4e5057e1b421ffc3fd0bae17ba17cc8e500420b4c16887608253139423a4049825223fc007800d0022171444b8369059e15a4455900b12263f7c48382e51e5e227c17c804921320c3c18688b516e623bc17588f701ba084c1ff88f2809323fc007800d0022171444b8369009215a4455900b12260b94015802f07461b9c74e88bf11ee1dec127845d857e0f4a17cc0490022003c006856911560b94018802b09de11d4212843f0882242c43b86e718ae401a094c049006200b40158011001e0034017845d05f2225c094801f1e5e227c7fd901f09de10fc23a4ffb8022003c006856911563f7c48382e521320c3c45e8b671ff5407e1db83b5013d3cbe008800f001a15a44558fdf120e0b9437588b5160a3cba094c00f001a00442b488ab1fbe241c17286e7116a2c140948f2f120504a67ef8011001e00342b488ab05ca1b9c4598aeb009204a42128531200e03e448b830f0622087c22083b7013d04a62938031005a00ac23a847709de156c094812b01f2041c8048371013e164449386a5076a1d4a803c2e52016244c2988d7717af03e45eb50018406092a22ec36708ba400449383b90eae0c3c3a6874f0342401a800c00f001a00448309001112d40762d3852ea0033f7c48382e50022003c006856911561b9c45f877b117a2d9c4598aeb200203e47fd90a0a00301bc016802b061e0e8c1db8dfd036e407a7fdc011001e003407c8109210621ea22ec02d005e01c403782ff07410126016802f009242321ffc107013d01261728011001e00342b488ab0dd622ec4198b3d116a2dcc5828b6f2016244c7ef890711ca00847fd88f70c9218c44818877080e17542f58ab904fa07645df80d701ba037c800849f07fe11743b0877f0091400647688e500421e2460787810ec2012421484589ff7402c48988ed11ca00440078021001a077c797889f0c5e21dc6518aed081210047fb82d305a21d843b38f0f05e20dec1be878a9e1f402c48984010812077c47688e50042037481e8f0f04f208c27fbd00b1226077c47688e500420bb474280dd1e1d3cbe8058a911225194684990008ad3003c00680110b8a225c80589131fbe241c016802b1e5e249c7fb88f31ff6155409489030256101c0838569115a142c42788cb18b221943ac900719ad15a648385c52016244c038806f00e61d5432883990e4a1c9c32f8589114a245c80e85690e9519463aa83b90ca13fde7978927001e003400885c5112e3f7c48382e501ba06cc7fa830f01f2047c3da8b0518193fd61d183b9037e23fa797c00f001a00442e288971fbe241c7fa86f90dee3cbc43d8ff7061e0c4484b889f0c9618cc8435097a016244c0d980dd212e2b1432388f6a12f03743da8b0519413fde0d980dd05ca0044007800d01f2047c3d98aeb06e214e400f4f2f9fea1bdc37c900b12263f7c4838f2f0aaa242c481859d1fed4176582850a9feb0044007800d1fea1d6c456500d89fa218a7fac00f001a00442e288971fbe241c80788cb119e213c5de88751fea007c7978c0d10f53fd6016802b0b3a30341b885cd201a23ca7efc011001e003484b8ff5124e3f7c43d84f5121606cc2ce84f710c61734438886d177a2bec297909f178303e45e04ff58022003400790971fbe21ec27a890b0b8a225c0d9905d115a1d5427b86f90dee218c2a7859312063fd443885cc9feb2ef45ab8ff4a0bb0044007800d06fe417462c8865114e1d6434b8cd6a0bb06cc46788d110ea1dec6fe85cd07464172851c3ad14ed427e38385a70e75425e008800d001e22ac84b887b09ea242c27b8cd910c5427627a801ea1371d5c3a7509985ca1baa84bc00f001a00442e28897005a00ac7fd854712162fb44598aeb025204ac07c8d7b211f13dc4314d7b8b2614ba094c06f025235ec0db4ffb80de00b4015819285cb0044007800d062e0b944578ffb1156171418e88969ff70c5c008800f001a171444b8ffb1fbf01bc016802b0aa6064a172c2e511962ef45b086e3123e3f7c84d83170022003c00690a32132249c47b909d2126192c43b909712053f7e007800d00220c5c2e28ffb112d0b9618b8011001e00342e288971ff63f7c49382e510b2423c48f909b21453cbe2a68f2ea137003c0068011062e171444b806f005a00ac18c88f7213e426a851c317061e03e408490a186e2242a7efc00f001a004418b908f123e171444b8319063623dc479909310ee3f7c84e90970c96227a7efc06f005a00ac1e0909b06163f7a84dc02b005e191c1255097a016244c2ea830f061a03e40848203121610bc7eb42e5a11e247c84b8927001e003400883170b8a225c18c88f705ca426a84fc30b025606540db5097801e003400883170b8a225c84b831910d1425e847891f05ca0c5c84b509d862e426e3ac86f6a1330c5c007800d0022171418c8896a12f0044007800d0b8a1bdc44b875b212b403c45642e5a016244c008800d001e424c43b85d5160a2dbc18b864b1206101c55c85c5112e0b942875093805600bc7d2c6351f49423e18b802d005e423a848d08b205d423e18e908d85fe23ea845c6ad0b721d4a0c0c18103061cea844c7530d7e1d3a843c2b704414216008800f001a3b54023889f0a9e241c841c1b301ba047a840c33105fd) (ReplayFast.packedGroup 6 0x22ac8058913065a21a437588b51662229c4598aeb11762cf45b7807100de00b4017829b0cbe1a542c682bf0b8a240c023822d04060c041cf865706aa41f22e2c2e50022003c0068049006223ec19888ab0dd622f443a802b122e18bc36884e519d51636008800f001a3894114889f04061f6a14dc711022f1b642f6403180621632026cfb5070a360a018cb61177a1fdc3e0900b122601340f0800d0022003c01888af0056245c172852909ee218c373891f212613d4434890b058a35ec08b8230809b0034008800f006222bc089802b122e0b9402688ad0b1a22043db87c110622d84808800d0022003c45781b32016244c008800f001a424c43481df09ea242c47688e5004218b47f7854f210a240c07e8047158a17147ab822d04620364202829b14ed2c2634a86548b1b00c4438858c8ca30664088458d801a004400788af09ea242c27b8ce910c5013616d802b122e0124008800f001a013432888cb0b1a229a328c0490056245c16d804d05ca0044007800d16c2404480589130022003c00686508b1b01c403782db0e1a0e84008800f001a299c70087030e0a249c431886507722a5453c908b029a40ba026c70d0022003c006865f114e1a5402682f98c622eb2026c69500e200441a084f50c5a130c30e821f059a1b446c484650b1900c606e900b12260b94008800f001a00c41bd852916e6203c45a804d10d20b14461403181ba402c48982e511da008401881df181a214442a8a9316420bb417886dd06fa0be480585ef122523de2038b0f16110be6204904c80630b9447b804d116a22f45b38030809b0044007800d00920cd484c88aa80630374805891311da00845828b7305f23bb40268bbe80570034008800f009200ac1968897066a22ac199887b0062241c805891305ca088c37188b5160a22f45b38b7301ba14a417c8eed177e402c48988ed0042013620484070f121e040268bae85f30374805891311da00842878409080e100417c877f181e01340d781248a530dec0f082f082cb10bc08fc5930a5500c6008800f001a42740068011001e13dc431804900560ccc43d833519b222aa015c00d0022003c08f88af09ee218c6e88165121600c401585930a5214ac5ab8425113e153c32284768a530034008800f023e22bc27b886302ca242c2c980491ba20cdc670887a823f0044006800f0092374419b887b0662225c0b2890b2016244c43485d505ca03746d787b5105e2164437888b1e0206cc44f811f210614a42c8859d0c16249c3458ff50ea5374680589130022003c00688690baa059448588ab0dc622ec44788b315d62b3c45f877b117a2d9c59e88b5160a2dbc02482e5005a00bc6e885930b3e218c27b89071e1e21ec1a081b31fee0c042948367023e230c06d8f209ba30044007800d02ca242c45586e311662bac45e8875006200b4015852b16ae14bc212889f01f2374c45790a111e61544239812d09ca3742850c011001e003463688aa9ba70044006800f11561b8c4598aeb02ca242c5ab889f0a56109445e887511762cf445a8b6f006200ac2848f0f10f6156c0d98dd308e5420e0248031005614ac2e8842509ca11cc3798474a0d703f42d4852e9e1f402c4898011001e003443485d500920b9419b832f1156225c3718c3903be22d45768ab916e63c3a834c2c503ba08a2790d00b122623b44728021058a0b0c790850a9fef0594485900b12260044007800d10d2175437188bb111e22cc5758acf116a2dbc45e82e511da239401085311aee03f407d82071da2298c2008791103217ac24d84809e0310bc2038f009e1f36bc25084011e1e0be47fb4dafa016244c0ef8b6f16e6328c57682f105da09fc1be907482cb13f46d788ff02ca2b9e1b4906a82cb0044007800d10d2218c6d788ff20d2402c48985d50092420c47d8331065e0594455887b04f21b8c57388be82cb0044007800d10d2218c6d7816500920cc445584f51a2e241a0b2c8ff0e16402c48985d500920044007800d210623ec198816511560b5471b508d902e22d2841c70b201639b4489416582ca23fa834d00b1226175402482e50022003c0068b0111f60cc445586e3116a2dbc55b88b10bd607548348165a016244c008800f001a012419888ab0dc622fc459832f10f617540b284f5115d0596385900b122623b44728021081210043cc82d70ece1e2c09c81af01b60592177c70b05dd2c061b482cf160136be0068011001e218c6d783a30772407c49384b92106003c0068011112e1c1c024908d066e13d443d890701ba425c46b8b26a12f2c14286508d801e0034008870711561b8c4598afb164d420e38380492016244c47688e50022003c010800d0662418445588ad0dc622d44598b3115f61cec39c85ad0d1e1e4c53086630cc2303c81ec3830e2536be006806f0c0a40f40a98011001e01241729083112e36bc3fd8b73162222d4375891f066e13d443d8c0d120d420e0068011001e218c024833120c222ac45686e30e0622d483bcb31206136be008800f001a21a402482e52016244c16d81df1b5e0cdc27a887b120e037482a82f0a0eb402c48988ed00421284826c40105f2303a6d7c605001e41d46d78220a07b003c04c810f20ed401e08783149ff703ec7e84fdf870e036417845af8b5e1f62797c22105724132584c1df16121b7455c45c5a016)) (q (ReplayFast.packedGroup 6 0x2c1445e850f0dce033c18b8c3b1a3533562ce852a98a30c5c0998c3b12d1147605880ab0b3a1b8c4598aeb0a3a244c4bc852b084a18ec23c491395d62d5a28ec59d0dc622cc5758c5112d2407c05680ab15762d5c2978cd512f203e428e8912a05f062c3cb4c518dc622cc5758c51203f01b42958cd51ff70fc42114c518dc622cc5758afb12520284047808d11d6024427d84f709f22aec297885f107203f407d81bb213e342c1538fd0989b31344b48c5112520284047808d11d6024427d84f709f220e442f85a7213e40740dd852b075a0eac7fd4c518a4e023c0468091131a13ec27b84f918a220e442f909f0746365a626c0ad01563132808c5ef0dba0bb2805c4791f9a11ea804c3f30ca93fde0ef8bff11dd3fd61c7835c9c0f2cc4582850b150e037c70387189fdf0c44843830e9fa7006c07a4fcf84ce196a7adc2ff05f605cc7ad4fbb85f63e9e1c5838d00f53e7e17f82fb0bfa17fc0b984b31eb70a4c03d4f5786760cf40284f21896a05dc03d4f1f90021c1c2af85610e76131c0c380b702b60a9c3c6879714c61f143b387e3027e0b5440b4f0f8e0e165c37188b5116622f46858d1710022bec43a8409080e158439d82990b96061c1538a689e130e443924ee98e4e1c8c1c98a6a9c5319dc1cb87269c4f22043fb8fbb0bdd058676685cb0b9a13a40b08a769c4b1ce45ac8181053e298a711c029004e17ca70cc61d1c32186a70dc62f0d2a130c30e8e19887a08740214e1196e62cc4582831d17a20dfc7fe8a870db6360c68b8eed1c0f09f403984a11ded17962f28fba9bdf03ac07981529793037c7778bc90a192586065896090f725a400a8017002621ea6eec30d0622067c0884ddb88f63f4c23b4c4b80d601a46254dd385fe031c53d404d83c201326e8c3df0a552aee047808d012213dc2958593107100360068aba9b5f00347e74da1801a3e7a59dc00d167519d600686749b0300346ed46ed801a1bb26b2c00d1e3d33a60068f0899c300347744bf9801a388a2efc00d0bbd2efe0068e1a975f00347144095801a02525b5c00d1c212c3e0068e0695d3003470c4093801a024a01fc00d007d025e0068096808300340204043801a010a4a0c00d12812b9e0068d80958b00345744ab5801a368253ec00d1bb929ee0068d6494eb00345fc4a6b801a2daa43fc00d10fd249e0068ab480f7003403d491f801a29ea33bc00d0ced246e0068a7c922f1c1c2d3873692271544096490b894a1242483c16902a123fe345862291f70a0c13448f3880e345a476c16b02a5239625f8fa68f230034020803f15851bfe17e8301067607f2172c32d03f9027e2ce85ca80e710242008a6a80e32b3c21984810f2100c62ea8049006201bc0384031956e22c401840719da2298c11482790f1101be1038e7f0c1901260ee803183aa29b2016c00d008200fc1678d4110c900ae0ec82d105d9008606e88f680230cd432386fe801f3d6c55f400d923600c4493800d0022003c8058913009200b4479832f112e0ccc43481df066e22ac17286eb116a2dcc6098865166200ac48b8021060a407c354862309ae23ea010c00d0022003c8058913009200b4479832f112e0ccc43481df066e22ac17286eb116a2dcc609886516de00ac48b807100de008432f8def0b1a01cc04f458d8d564052039c02d11e60044006800f05ca012419b88ab2016244c19988690dd622d45b9832f112e13f44858031124e077c6098865117a21d4083814d034a069c5d54021a016244c0ef88ed11ca00842f685f30dba17642eb84f71d0a0ba4176890706fa102453a406f801a0044007900b1226012401688f3065e225c199886903be0cdc45582e50dd622d45b98c1310ca00ac48b8031124e2cc403780730b1a0d7c0a9809b09221a5447dc6550cbe19ac70088ac8b1b0034008800f10c600c449383670b2e402c4898011001e0034024802d11e60cdc455832f112e00c4493833310d20b940ef86eb116a2dcc17486dd1872197c431870711662bec40087370d1615de32a847d0abd01c60068011001e402c4898049005a23cc1978897066621a40ef833711560b9437588b516e6304c4328031124e22cc57d806f00e6164403888631c4e1c1c1af873706ce1a2c17486dd1872197c32a84d9092101c62c88011001e0034024802d11e60cdc455900b12260cbc44b833310d2077c17286eb116a2dcc609886511662bac45d8b3d16de01c41b382f105d213dc36e8907187217bc80480df20ea0c54101906880e315dc1af4031801a0044007900b1226012401688f3065e225c199886903be0cdc45582e50dd622d45b98c1310ca00ac48b807100de0ee434e8b390ea61d5c1d08a79152a389c0ce891b07724242016c1b3005900be353874c805b012401888fb0b1a418447f8ae705ca0044007800d066222ac37588bf0ef60f541d489270b1a00c447d802d005e0c041728011001e0034024833111561bac45f877b0056245c34e907b0b8b1d5c3a6458d806223ec016802f1fb20044007800d115a012401888fb05ca0cc445586eb116a2cc438c8011001e0034456900b122616342f4891f0b8a22ba48fc011001e0034024803111f60cc4481cd1711551716008800f001a012401888fb05ca0cc445586eb116a2cc427b905910c5163601589170022003c00688ad009200c447d82e50662) (ReplayFast.packedGroup 6 0x25b40ef8c3915da0bc4250837d06fe3b72691c99518421a2c396808f011a024437188bb117e2cf43bd8e351302435c6388e9f07560a7c4c883d921a606cc318896912da042473f8adb1a453a7e71a8981132a1b8c4598afb011e02340488e9f21be1cec2cb90a8a1a309dc1634e9f9c6a26044ca90d1075a308437188bb1066181449480a121d225e420388a109d23a7a86bce351302265461086e3117a21d445d8b3d011e023404890e912f243ac4b481090a8e25f486b90ed07461cd41878315062e0cbc19982031e8625b40ef85cd079608a2876c6e3116a2c1465084070dc622cc57d88b516de24a405680ab0142023c04688eb0122033c095832f06663d0c4b681df01ae42641ff86d90bb21cec5ac87670b461e5a86bd0eb12d22654610868b0dc622fc3bd88bb167a1cb41d5829f21ae18c44b683271cfe0f4c0e881df06ce25c419782faa1d7265471a89810dc622f443a90e09e6b168479a50e998421a2c7894e35932a109c2938c210d161cb486b862f0aae1674610868b0dc622cc57d8d331c6a439e4ba90cd1321435e869899099df435c0ff4c2199de0e8c87389950dc622ec44788b315f6308280fc5d50c193086047808d0122407c047808d012216746d887371a1603e436c8839062a43641018d971841439e67783a912ea0e8c047808d0122314c4be90e911b223745de887521ca16741b880f916820c3c7a1833721cd43a6047808d012243a480fc98121be13f480f50e9811e0234048859d18561cdc4cc87071072264486c826706ca15e4335865aa1cb26042b890e183664392629c4f518a5407e41c8cf18b2e1cda629c08d09ee13ec27c8c5310be0d940e6830d062a0cdc0884cef99de26342ea8cf1132a43844c0859d0e7e23645de888d16ae183410189791302263480f888912f9407e4bc859d0bc2023c04680910a120dc407c901f158615547a190e798be25a2870ccf1132a149c2b881b321c2237443a90e5811e023404884fd170a20e286fc08f011a024486f50e1811e0234048873921bf1c1c8544cf1811e02340488cf099df023c046809119de25b4621899519e31b8c4598afb21bd33be87088d911ae2d845988d21132a33c44cc8d490c5a33ba871c1c903f933c687088d916c234846788994a1c3023c046809121bf1ce439f87070b3a34dc41c4c818eb6320286ec66b0e51436e1b3836f1b5625d286cc5050a06217a86bc0af0156093c0e4824ca1ab023403490d50032099c0a850d5811e01ac42f814f04d1434e05880af0daa1b44335875ca1a313d44be4a7f94fe0b1a867c5a716ad4336048806d09ee13ec27c84911562217a865c73b031614ba201c4030a15432605680ab00d204d409980c301ed431e66e8622a18b11f432f86549937326c4c44c9d816202bc34e8c9ca187189c37b50c18bc61032780cf01085e2a0c41650bf839a0d9285ec0fd0b6214ba72cc4cd1cb12d3e5758afb169d42ee49480a107560eb453150b98a0a140c07a885f216f07c418050b591b2235c42790619662418428550b3981625e2853c7370d16264432b848f214d42c60e8822ca15f1c141b78710a15b0e041e94a598c562962855c3f70922141442f50a989fa20e2853c26710bd348e0ef8f4298e331c41948d22a14b101c84c50a185fe030c53d509d84f20f4a11ec315047a0c3a84cc6e3154217ba38dc57d0e35424e0a78362a123360c3895085a0861b8a841c15f1e473c8c276507d908a13b283dc88f11b630aa68dd07f07a933fe645873899a702c40578cd298a32dbc42c4c4d9cde427a28ec4250985109e628851d131a18942134c3b89f230ea56dc0ad01560cbc09943e985a20fa2213c51d131a262437188b315f6167456d88b512f2346c5828aeb152225f4699873b0e6e0a9c345818b16e624a4050808f011a23ac04890450a561e5c2128427189a188c7a182171f6625b43b3832103be02d416982ec989b14744c689890dc622cc57d859d15b622d44bc8d1b160a22ec59e8aeb152225f4699873b074622f45b380f9062a0c3c1018217062e0cbc4b68969189a011c11780cf0796049216cc76905b1314656d89790a3a263468d80f918a21b9c4598afb116a2c14293809119fe26242ce8a9112fa34cc39b868b20eb186c27c844a9a67023c04680910e0e13dc41c4cff8a3a263468d80f918a21b9c4598afb15d633fc4cc87010b3a1cdc345817c9a030fe42fd4cff9a022b6c28e898d1a3603e462886e711662bec45d8b3d116a2c14293808f011a02442fd83f920ea3d0c699897d082a112c047808d012213dc41c87070b4e33fa699c0ad0156143c06780dd1a6541d62fe81d10bf60fe407c8c5112f202b4055806d1f8607c44b6907512fa107c28783ed019e04b44b48047045a080c30f5075882a30ea628c0ad01563142830c3f9209b2f343874d1f8cbe1b42474c8e91321346e2ce8db095b7167437188b315d614bc28e8adb0dc622cc5758afb116a2c1407c898d0b3a02c40558d1f08e60fe468d850b12f9346e20784631a361cfc1d18d971875346e3458623043a30ee27d885e95b7147456d859d131a02c4055806d08f211ec21283ed08462dec05780ad0156023c0468091062e30ec4b48133026a030c078885f043a3d0c126832112d92b6e28e898d016202b4055862915b611e423d897d084a0fe466a88590f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x33c1814fcd9332264461181170d7e25e43828a9112ea43344be4fbd9846266408b86bf0a8e26744c886c50cae3814047808d00d601a40488f4307423ef43818705107225d424790d515293ef64ca8f75863a0dfc59b4cef96621c4a28ecffd1e850a6e1338656822f045c2a3899d016202bc32f8ccf0da1045e4ca8547133a1b8c4598aeb116a2cc43098969011e42bc4ba83b9022e25b4193829b12e20cbc187830d0e3203e4084899121b62604110851d0a61045e30989690bc202bc055806b022e0ccc677824e822f2cc45b7861312d202bc0558339049e1c3c0e881169847265456b89991eea308c4b683270dd6184c4b4832f18ea22d459890af12ea22ec44789910a8e26741dc830d0e9a00bc101868b203e2632611cc750c2625a419c86e3116a22ec598888f215e1c3c4ba86d9111202ac05782470406151c4ce8c23077226343a6868b203d3dd64cc8c75011e02340488f430dc63c067ff88b485370dfc0ef8fc111962bcc14d4d51841e0c32697c0cf1a4714344be4cdd98ae35ea669c0cf180f301c3714cbd96de2dcc7de4cb38666093a309c547133a184c54988bb0dc626544428875132206cc2e68ca78b222f6263ac54719a626724a8c3310ded184e2a3899d0c262644047808d012213d427b898112a220e42c98bd918da2652624c3d507b60a7416346138a8e2674653861295af151c6a8461392fa184c4c685d50a8e26744cc8ad70eb2334c572864521652b962a3899d0bc202c405786d50d2e2b9256bc97d014223ac4ca86e3116a22f4582887515ae198c3308c210f122114548906698430ca406d8b1c95af184c4c686e3117a21d445a8b31160a175405088eb114a2adc2f58719081209ec28680db0f1221148334abb803232f230ac32d05f5184e0898abb12f22b5c6598c490c2631d430a8c2098eb2aec4bc8c490c2e31d2610c0b10156188c2398c210ab532f60e48a7a9843087442fc50109fe217a30ac5e100da3fea309c6150c263082624ccb315ae2aec4bc8547133a044c2f08cdd189132ce2a3899d19ba2aec4bc8cb312e2310c319861d0bc2087470c8331018e24b2659c547133a32cc64e899499672b5c604897c989302c4055806d0c362e6c21e855b084611ea56bcad713212dae400855e95af13e42a3899d0d4e2aec4bc809100da13dc27d849110be19740e68c7495772aec2a3899d193a265419486eb116a2cc4582875713321a74548897d0ada439a55dc547133a32744ca869d016202bc36a863112da0cac55d862315e602bc0588547133a1a74369865f043a2b5c605897d09ea13dc27d84f916d61d2a56bc0af0162151c4ce869d0da6197c64e89950db21ba44c888b5189200bc5988999077232f43884abb808e0cac2128ad7084a101c4be86e911662bac55d4c9d8eb2327255dc4f5157626020dec5d9037a17b264fc0cf19030d9c17e4c758a8e1f6c4ce4c218a8e431c4ce47db8d3a1f6a60cc68f1bfe0a8c80f4be78b3a2bac57d8929014223ac36d82d305a22e9c39b8b4f0a5e1d9c153902e919b34bc37148b9818e03d2444c1d11879203666287388a8f02c40578c210d16151c4068c43131a175464089990c8e1b4460c865f03a217b4439ca93119a3522406c80d130225b427a880d1302151c2f080b1015601b44be887312f215243228fd508f20fb42114873984221cc4c68991101a2604345809100da229432f84fd09fe22e2439c547101a15c44c08c210d163dd44bc8047080e21cc22c84250c5a186a439c547101a20cc43990e4901b30842a3868b016202bc6918969111225e45f3896d101a25f463a8c9f131931d62ce8f0097cf22244bc854718421a2c05880af0156310c19a898d0baa10bc3238c190da209340e8865f04062f9c2f6480d8a8e22244bc8d2312d216742938c210d1625b41928c75131a3204217899113322a0c4068f671f9931d6048862d20e92226293854718421a2c63a88890c6613ec70c4c759a4625a40d9859d1842151c047808d012225f46598c750662317c7a14cb38d1602c4057864b19022664368865f0b9a32cc6a44c759a4625a40d985271842151c34585e1217602343228c75003600740888feea1771674319861b084a42a6631852a9d3f436441c4d239842151c3458d231d3e2632106c7d104193f3686689749d3f02c40578c9f8c5a327c368861b1332197c2128dc49cff154c7c14dc58b3a14ac6e28d489a47151c19b859d0a4e308405880ab0122181464089991a4625f463c89790aaa19147ea8fcd08f1348e3028527015a02ac047808d0122154c66588890df604d40998f4312f2191c06780f906fe10bc4b685330632077c42c8b7305e1151e2a389810b3a2654691898d0dc622f443a8c210d1a1a3c396868b1322434c45d8b3d11662bac2138e7f0b9a24a405088eb036206b43c98c0f0a56182421789790c9225b419390689cff1b8c45e887511662bac2e681b312d214ac21789790aa225f471ac4091a2d151e4ca86e3117a21d42a390e112d131c613c827f07b52b6e24f85d28a8f348c4c689950212151c6388ada8a8f04244ca8d23131a1b8c45e8875116a2dbc610868f0d1a175405088eb0a96151c4bc897d214a302c876827d0e6a42ec7778ecd0f112b6e37188b516e62dbc2ea80ad01560284047808d11d60244096813315b6033c1998f430a52) (q (ReplayFast.packedGroup 6 0x109c4cc871b132a18e462a85fd0da21d640e8868b133a01ac4b88ad7066225b403681b3064a011c28f887111b230ac872451f8f6e1f040918bd7045901b608b89890e36265431c806b12e2109c4cc861318aa1d644ce8701015e02c4368868b12d215c46658c2b216a25f2035c06b084e266438d89950c2631543ac899d11ae2cc4807406b884e266438d89950c2631543ac899d015e02c408b89890c721b44345806b08a201b4615851e8e371c6c64d89808e37109c4cc86e10c2602c4057871b133a1d74369868b12eb2e8c615471b8dc622cc5758ccf022e2624057861301621b44312898d00d61144047808d012201b45ab89910b26297441c84f7083d109e309806b07f2045c4c48d0f132a109c4ce88150e36345c4be4427822e262468789950c2601ac228806d0dc622cc57d842717ce1ca41c7897507521c245d3851e97cf265469c871b0a4e3272213c1171312343c4ca806b08a2023c046809100da3d0c18e84270c4a2634621851f93020fc427a841e884f045c4c48d0f132a184c05880af011e023404885fd0da207443458d0b107234dc08b89891a1e265418e86e311662bac45a8b730c2601ac22885270b3a109c5608be70aae147c62082e8993b155c2134c9b89ea01ac228806d07e2107a60dc1ad1835315608b8989016202bc6864c4b863a0dfc848485f8a6e1bd22fbc047064a08c2035c06b022e2624290c6130bf501ae08b898900d618e44ca40ad811e023404885931d3d01ae42f898108a2045c4c4808f011a01ac04886e10a4218ac4b680ad0bee2644625899d0b3a109c2ab8c3b1e8607ec74b8003003222cc4ba8afb1f9e344c69990a69877045c4c481f11875312e048806d0d4e195c32a81cb215502b608b89891322180408b89890cbe19c40564abf87720c32290c613022e262431e885f13022634047808d012223ac621899d18aa3d0c37488b516622dcc30081d111822afc4cc8757102a30c42908c4b0e9d2afe55f897514f20d9c8484c5590be26044c68117131218f430988eb011e0234048860103e2436441c89298b2624a2621c59d1253410c37548eb864e25b245ccacb174d217e45c885f12e12396084832f0621217e08b89890c2618040f8885e9173184c08b89890c7a0b6c08b898900d618040fd84fd1a262642309c117193504b653d90a100323fba056c0691331028665f8d4880d302b462188cb16c2315462188d10ef6233c43a88c50f96232c42780ad025a0b6c309897d0e1a045c4c4808f011a01ac0348091014207c4198885f1302143406782fd073e0d0c86c88390e06164c77785cd0ac206cc0d680b701c23a6c09f40a195ae25b44be8929014223ac45c83671a5e0bfc19e89690366230c286850b0ba617341ea82c3058a036c24e878911c922e603482fb06020cf445c4c43815a04b4309897d00d2045c4c4808f011a02446db871910720d9c64e8c43132a0cf485c4c4386ce045c4c48b1d019e310c1804c9d822e32744c440ad825a184c4be870d022e2624047808d01220c5c0568db70e3220e41b38c9d85f6310e0f890d8815b232c5b08cdb11962ef44278317022e262405680ab011e01ac0348ad712da0c944b485710a1a033c09582ff05fa03e40f8839f06e226741dc830d193a0882096c61312fa02b4055808f011a02447a1812d062e3cac18c8ffd063625b446589690ae2310c4278bbd21921554286898d12f2033c2178cf69e570244047808d1e860c744ca412d825a0244047808d1e86213c38b412d8122023c0468f43025a1c5e4658ffc825b1c5c4ba8fbd132a0244047808d1e86184c4be8bbd1e563034286850b12d2033c1fc812d13021c3405680ab00d601a486c8337025603e41b8899d07720e846dd830c825b260408b8989015a02ac047808d012220e46bd80f9025604b419f86f30a0e3b2a795c091011e02347a1861312fa30342938fbd0ae2265238bcfbd132a0244047808d1e86184c4be870506ea1c5c465884f0fee0b3c1ba82eb01ae2afc0e88373022e262449480a111d6142c1fc85ff0c7e19044bc896d08060fec7954fcd8e0a406a7dec091011e02347a18f010dcd34fe827885898eb19044744ad7822e262432080af01562b5a629c5a10fb1305e0788bdf86720bfa56bc1f7182d23a62a98773867e1bea309c6130ee62652114c27b04ee08a23b9c77314c1184e56b8613131a045c47489888c2715144c08117131218e469389790c2625a405880af17be26743ac8d3e97bf06cc2178ae58b3a42a256bc11713122b5c31c86fa95af045c4c486390c26352c4ce8bdf12d206cc18b8e0106fe23443bd8c2f07aa25d41d18c528c27045c4c485478aa618e47b741178a8e267408b87590a8e267408b8c9d131a2b5c572864512f231d430988a512f9184e08b86131d1625a263acc75022e151c3ac899c9a4703e46bd4c23839607f208bc547133a308c3ab8116900f201c1c44117932a045c193896d1f9a2b6208bc9951f7a308c4cc81170d7e26443628657011e023404886eb116a3f3469187030e0a20e44ba826721b1348e6118991022e265437588b51a462cc435f86c50cae178403587130ada0d9c4ba826703fa0c02691cb050c2625a406780f11a453f365988b0516de184c4b48fbd1332045c3188649067226344bc85d51f9a1c4c1b38fdb12fa2ae420381d10a26) (ReplayFast.packedGroup 6 0x36ba6d0c0691b412cee0348b3a8ceb01a433a4d8180d23602376c0690dd935960348d6499d301a46744bf980d22fe22efc0690bbd2efe0348bbe975f01a45d74ae980d22ba200ac0690029004e0348012802f01a400b4e2d80d238b2573c06915cd2b160348ac49b0f01a46c34ab580d22ad253ec06914f929d60348a7494d701a4535487f80d221fa493c069124d0146034805080a701a40294aab80d22aaa03dc06900f5247e034891e8cef01a433b491b80d2246a476c36306ba066c47650f185d20bb42f7816309421e2a877c1e1156e09fc1744d938c5e364a876c4410c4143ae034808d0026005c00a80430c4143a63358658a1cf13e427d82ff03d200fa872c16f1fb5438614781fea1bf0d9486dc16902a5436618d8fa2a1af01a46d7872505220c027a5c069002e3d2a6aec0690b7216ec6ae50d380d2434c2df85bd002543563b1878905a22632869c0690b7e16f400a8e2d115543363a68c390629432603481f71f8617fc2598f5a96332c6484f4fa780d23e9a863c28f217705dc1cf50b985260a4418150b38b963bbc79150ab80d219dc32b50a980d20e4c1c8835700f621fc244857a9e9b01a400b8f4ca12301a46d7867b1b45310e03483110c3e310c30e4ddf8346377a83ac42d09d2116a645c73f1916407a7fdc9850a0a140c4568701115126164448a530e0628d2444c7010e0e28ca172c0691c5241d433887210cee19e40b5817511123fec1b1830104ce0b92444c069130a38a47ff8e3313f241d433b858502ea1c8425a8889003a0c0428381cb193a124432e86af20360f04848488980d2261471490750cee19c44f781750cf21c8432f86d90dfe0c0444489f4a0eb01a47148725072a36bc1c784a720ea429e32d8655056a09a283ac06920ea2614392838f1c523ffc71989f91b5e129c1ca8ae70cb6195415a86ad203642463a785bf0a0d41d603489850e4a0e3c7148fff1c6627e46d784a70caa0aec356904f8782406e03480150026005c432498580d238a47ff82db1cea1c2c80d83951b5e1c8457384a7141e413c5189075130a195283ace750e9a1c2c73a86af0d5a20e437188b5116622f45828aeb10ea14343a7817b0b2216fc6368eef143a14bc833cf37020203843d187aca09f01a47148fff1cea1c2c80d83950e4236bc253904f0e9e1d3427086af107206845a0504f80d20d0c32d8655056a40bc35683c10029410e034869715d140be1598268a03701a43858e291ffe3604392817515a628ac32f86d906020bf40e88331187a28c27ffc0690afe16046d78d809c5301a471487229ff701a41c78d810e4e05d417e4fd58b3a2d5a7e8c4d707e612427dec01d091609aa564c63715913eb608683149c3f07ac70f4fa9803604427cdc6b30ea53e662ea8c0a9e57189430e4457880e115a781c6290c393b5e0a383629877192461d4ed187820efc7a14e9f857e093274dc5650abe062481d4e978d461d2a742c203203d399e2ce8c790e02236446b88dd109e2ef459888750a1614342958d490e26027c2048163086a198c7914e1780d209140284e07899e3d8a6eac05513a136c614082cc9aa702fc09f4d39843e187269bc81711ae1d02699c28f06b934be8578beb1e71349e57d87cb0e761cdc2af82a7098e228268cc5930b95344e7f1870e9a1f27bc0ef89ba9a1b1c3c3828ffd13a1340603480131b4133de2ea85ea99c3084c1864cdb81ba0c6c6144ccf8d2e292a665c33506ca07341104c9b877e326a64ec5bd0d5a1d2a64dc6af0e9931ae0348015002e004c456447788ee11e4255842298ab06fc4da4c43833e2aaa620c3f908ed30ee027824c98730ae4046c06901192e2e03485bf1c5a00540098041007e0c52173c2e717152f9e18f8f9a80070b6c0014bd7864e31aa2c5c06902ce01ea2c3c58700ee162a5c5c0251c0d2d363848b4c8093009c0244073804e01ca5a3c03b1fa12c063348dd480071cb40014ad780723b42552c2cf1f5926761908c389333245476b499586322c024c8c31b1aa5263618c8e8486f31c141bc49898cfa3e624c0c70b1e0525f61f28e6692f3138470b45ab8e0e16aa4b8c03b1f5125b6353862292d30ac45c548fb839623ea328c069002a004c00b88768be317c408b46138192194208bc0690026005c00a89408123272c10b8a42811f01a4552408d802a3382036ca5306e2289a035c1fb0c0101a608b898900d625e431d8091011e02340368f4300d20c7418d899512da25a2213c59d18bd01a608b898900d226642138d0f1329109e21386128e372d1c37345218f7a2152034c0690cbe14844be8117131217f40e8871b12d20244047808d00da3d0c4b68995063a32fc625496d80d625e408b898911d70cdc045471b8122023c046806d1e860dfc18d80dd1a320bc2309c97d0c2614822b8c6d90e6d14860358979022e2db44c440ab96e6353a036c52100da265405588ea815f03e46d840ab8a420c5c0358979022e262405780ab03ee190c12745218a42045c4c4806b12f2106c3098c3b0c01148608b898900d625e431d806d132a25f4213c11713121b9c45a8b050a160fe4290406d822e262403589791a4e18fc198897d1ab6022c4c08969036602b40368871109e109c6878998884f045c4c480690cbe02c6680850a815b00640f88a7a80db02b42e6406b822e262405880af0c26))) (q (q (ReplayFast.packedGroup 6 0x345c50d435788da467400e863b083e12947e780770c4a17e400c83a307f2185c27e857b09c60d6c1ab868b039e46ec101918d2396223c8d891bca31b29448c68a1aa33b18ec2dc86a309fa138a236c09d003a108c1ce842100ee01e42558fcf08da11bc32491c9233a13848d28201174a330a8d2c4e1013a46fc1d1836706aa073c18583051fc2330c0998ba5234a471645f877b13be37f44d8519d803a0e748e483f9084601dc210862f09fa3f3c8d783a30c2e15ec8ce835b06ae1a2c8e681d1238a471c8d6873911b222045b085ef0dc628ea8e6d1af00320e8c8dd81cf040629348e5888f0c1a46f68de8a44a39722ec46d91cb149e2fb44f151cba35a1ce28e4c5b90d4646728e3ca4f213228f28e2ca512387426451f51c19486271c51b81df213146fe3948cc3859a330a8deca4319ca28828ddc2fb06020cbc07a51b986760bea8dbca530b3a289a8dac59d143d46ce2ce8a20a3631844502842f144546be6ab8a38a35b1c0452651ab8a16286a8d4c59d1445469e2ce8a24a34b1b8c52451a3841e073a8d0c59d1499467e68b8a48a2131dec44346178c2e120c88446178af60d5c39444e38bf2007420f84a5095615ec271835b089a185c0e7519d89ee108c21084ab08c6138a8cdc39300f54666255841ea32f01ec8cac48915d1464e32b866d14fa3b5e7d38ed6a323067c0cc8364a31f077c18c822c8efb1df480f518d93ca083c4e783210e3506ae0d585cd031a048a8b4c01522d1462e1ca86830e49462636986cd05520a0431e82cca30f18f4864518585ae1e625cdc6a71735460e0f58ab29cd318ac30e4139827239a28bfc5bf22fd46063ab9124a2ff16f40465177880e35128aec1050681401e28280929c5b06741b28ddf050a09aa3a1c5bd1c5a1d1c3a18b8b0a83087c18a90070a823872716cc830b7a16fc716810d00260efc8664e2d990616f42df8e2d0e9a0efc08b4e2d990616fc35986a71c5a45744534c838a02320c8bf875322ee365c27f8041062945fe1df83c10e8a457408b84ff012d45f65af813e8b8b1a942e2517b877e0f0400b517984260c4a876c6b121d945de0879142a00f401c18a8fad228645bc01f50078782401a8bac37f07a945ce2248d87076a0edc08b516b9d4a45aa8b8cc390c3d45be2238622a2db0ab4369516b8346138415d91698026005c4544ea589c2068c15d8014835f06bc75251678d561aa4680428d8daa1b3414682cc8f9f1f3c3c55165821e0f046cb84ff0a02024a8b1c48f214d45861968d98a2bf1a9c453515d843a00543588df6a2b7005c0098015003d456605a8102a23b0dbc7b0911d101d455e53d80f522ab01d40fe5153966236da8a8c32b008e2da63758b690241453e195804715a9453630e914b843e17c28a4cb3119021c4a6c4c2cd1b11451e0f882fea28b087c1df830ca2871ac43598d00a28325742ab8130a27f291c4e789e51a1228fa7c3d0271f0d40de81b86e2a27335cc3a686a31a011c863909138a27b03b417e513b871e2e9489cc2fd01da29aa672c59d0e02339438991390dce22cc45e8afb10ea32945d351398b3a0f141e68b95972a2e9a672c7010b3a232c46288cf16c22bec43a8ce4a26f1c0489ac8cb17a144ce32e88c912d121de281850510ed44c619b833500a137661c88dd8a25f192c2a7912d866a1bea895c32d1eb544a619489b0a24f37741078040a24b29d487c9120a247153c3228d4aa2431c9439185831b5d447e0f585fea23b2cc4790511b8e4e1c8c87cc6811b5d39c630e8e710c3d39560f886009ac313d487c8e55144e35844f5836f09ee287465f8f20a20b0efc00a4e9d84c6005272ec31d153e304a72ac4f51caa19ac5114e5589ea397450f84f7143a35844f5870b09f613e400f910515ce146c88c89d7063a0da488d8a2918620a1414781cf059e3a7437289c1116a084472a511b8e160ea45939115a22a236288cc1ed072a0c02882c4f509ee28746b089eb0e1613ec27c801f102a28a41d48b2711b21fdc5b08d211382441488a89d70dce0c5c19482ff01e226a288acb6117d944160e881e91826275a72ec4f51ac227ac27d84f9003e44540f889d703d6270419081d103de2b9c882872906ce397288ac4f5222a441439485190c01445e359874ca22b13d46b089eb1c42275c88a81770cf620542fe8a290c7a000a88ac4f51c4235844f58b3b0c0217f428c863d102a0152710d115072a0e5c71051158602443c28d8b3b0e51444e1b1819b02a544461da8014a21f03cc180510d8e062f42885c6290be14426394910787260e4403d51058ce2288a87dc7270e460e4c59d4e2180f62cec7104d619ac243ec4598afb09ea28a427b8a1d0e0e13ec27c801f1c5e2c9c39b83a30d162ebc5114d6189ea358451391038eae43fc53a839115cd44061b290fd83320c526b0d0fd21f622d459884f509ee358450e8a230cae197c6db50fd89ea13ec27c90fd003d43fe3ab8ee8a1fb099c51150fb8dce43e627a90f9063a275a87cc31709ea13ec27c801f21f20c446ee80f121ce43da87cc20f21ef0c9c4e048a18e722d64450509d84fe427213ac27b04e943d60a9807b03360e4412d835ca1e7195432d82b50d323d32790c55d12921c4a034c0691e413d5e0348f569eb701a47ad4fbb80d23eea774c0691dd13e7e0348f9e801b01a40064daf80d2) (ReplayFast.packedGroup 6 0x49ae93588dea4e728dc4e388ef13b9185e377874c829713dc0a5861724e319142104ff18baa3fc25f7cd45242d185e31c814a8b1f0c0417d833d01e9052e30b814b0b1e15f45f75257940e294451292611e8a2e9a921c9650e25486e4b2871306de27e480789d0a4333c94371458f8296185c27b858ea42f1c4c1b78bd113a146f61b7837f13a1163e25885f907f2163c8de8a4f142e142c42788cb23a6486a8ded2170dc6486445a8b05166231648e992569c3b041c6804b6396c6232a271ccfd23d9052e0a58a491c3a052c30b92430e52138c20e8daf2379138e8f283f909c6490627e9240a4df2b5c307526d8a4e3582935c77b13e6292c4e48f81136149a61d489e6a4cf02346808312a48713f492152658a0a483a921ce1d0296490a064c0c9007d498e1d489f0a4c3469c528525f95f6497691f8a4ca48729348f19242829713dc0a5521fa312195a906cd05243e27da0a5c6170c760544902920d0caa196c0e686991d3a052c18a81a10af5496e2ce89eaa4b30c744f2520f862a023410c80409c3b483c70e52578a162752907c5bb02a2422256ecadd11f1387627b815107f21414923908b1c3a1abc92591e09c3b3d2c00a920e8433086418a47cf942628345ab89fa83c71f3c0f14941822e38744a05255818600fa929c655056a196a60aca1913c630544da525183ce073a927c6af04b2195a926c50b1429491e1fc919e97d307cc17d47cd89b61f3230bc617248e2fa427b8e8d073a3812923c61707f213dc282842308420e7403c862f0c92195432d90a70d2e072c923807723ba46ea925ce9d0cad492612e865a829706640a58315039a024a8aec315061a457401f524780aa27d44f78d0f13e238ec3728aa115d947368e683009d6f289c5228b571411185e1fc8eb723ca13dc27e92430c2d491618a830d065e2582921ca4924831b8c4598afb247f288c9188ba6a47b0c3c186803f0432340264ccafb193136860098da1011a0c5291dd2310e7548e61d489eea46b0ea44fb5231875227ca75bc15107f213dc844923523c23adc18b9230a46f077c4f14be98afa2fa291ac5b90b764822919c01903f948c6524922f8e36285215ec2c904260af2824c3b5209148b61dd85b9002d48ae12f865aa453345c50a52279a4227226f6c5b90d5a37b2912c6970cad488e0cf8d00a44321fc1c88d64a43f30ac4f5521d8ad61d2432a521b93ea31644f04b35966a1b8a0a8c50302a1486668b8a18a3a705d40bb830082a313dc8e9815117df18ec5f752179a2e27a290ac32f05fd48462b689eea2db0aec8b65209802e00548f351d389ee474c0a85207813a0f0a8feca111a2e28ea8f6cc730e25474e2818be8a2d7286468b8a4e86b70c9c4e44151a3da47f48e9835b09ee05421adcb8d07220e4c1aa807b094a196a0a8d1d302a20e8c904835b0a0a45ac31f8411115222b43809206a2d70d6c0d191ed23a6475c90481510746481432a84e122d6005c63587010c7248421add1ed23a647f41ad863b2409484e7d38300a3a713dc8e95209877247f28e9d1fd23da05441d1839d23a614141ad92130caa1d248b584e1002e482432d83550e5148262c88421115a1c043229208a4270aec52e809486b715ec1ad865aa423004c90351fd89ee47f2907cd17115d47f68f6920f02a20fe4281920d0c7e47f2906d205241a107a907c15123da13dc1ce91d3241647ac1ce80170846483603c90a6a4170aec32a520791521644903520991562f4c45452078e762e8c4555205894a0fbc20f520393ea294400189e0a40327d44f082cf069d3cc679888f0a3ff140c8fec5051207240c457476b859e1daa8e7d1cf13bd47ee02a89f884e70b3c13951f98f9a0fbc04b4d0f9a1e2742231c4631e7147de1f6844aa3eb0ce417e51f395d647c650291c7a38e29028f7c03f1fdd47b60a885050a06229a8f5c5030a0a025a8f4c01723cf004c45351e5949a1c244f951cd818a47328f1ce131495478628185050129477e2c88bd2a3bb01dc03c839ea37f0dfc4ed44639d523e021abc51f11b1054627b8357003a054423185f923ba00540a681a30af61f3424491bea3bb0adc8edc261039d11b61dd83bd0029118e0a88357003a0fe41ce842108c611b40d1911088db3f3c2bd814d06b6005404782bb039e38740e8864508d947568d691d4a3a334844e7415186ae474431d8150a3b3259438489f6a3af0aec159865682a30d5c00e8423073a474c03b801902a215ec88284fd0b8d47562558a52a3a30074210841f0bf212948e891d38346066c2bd51d1802a023c15981cea20b0f0488251cf800627ca8e6c16702a146f631e91c8984b01544fb435789ee0d5a241ca29148e30945054357803a46f41ab8483237d2ed65da86e2a39704c4099816d01ed47164f889dd1e9226ba8cfd19f14290d5e1ab809d013647141e151c980aa27ca8e3cb57144547168de83570136007400c91b102a201dc8dfc63b083d46f61ab809d0136007400c8423073a01dc0a883c3236316e42bd435789ee0d5a8d2d1af233b17bc4ef918d83be2722255c701149511b68d78a39213229221abc01d06ae191431c842086af007400c83a308da18ec2fc863d083e01dc03c84a509563f3c8ce83570b6613848c68ba50e5203dc1b38355039e0c2c1829141238a3b6c524518d813a330a30bca5109c7)) (q (ReplayFast.packedGroup 6 0x292c52087370d1e1f6448c8957131e114445a88bd16c22dbc59888751ed2363491486610e1d48a603387891092480e53184ed030217428ddc78909da06c42e750f19392290451c891912ae263c16d91af142a1b8c45a88b3117a22fc5b78afb10ea1dec878870d064e3ce477789f323761cfc346868f2406230c7785203881248a2778c789100e3bc453151bb871e0e8c7fa8b4b028e053c8dd919d8506308a878c6e311662bec50a91d514961cec39b868f0fb224644ab898f116a2dbc5988f6914e639de81e90a28f072724520818d147224644ab898f235e193422886e3117622cc45e88bf167a223c57d8a9316221dec2ce85a10b460c9c51184f5142a1e0c8ce872f203e39dc10390f0a33b0c9c2d185a10b3a1e0c39c868f0f2e20a475a90f181aa230e84e88b08f070c9c2d185a10e6a0eac73b8f2d0f2e22c40ee827904fe1e0c11888c300953cb62d180d49d6b002410284370c1d29ce20486610bd522561d19263071e3fd45a5814f028e29ac5d2887f0afa0a0c94147e7831a46bc3f3870d131e255c48c8a391482277c4e484f71cba28521f4c3210cce225444c878f01be0fa453982ec9cbb077c19086e5116a2dbc2f78401133a128445d888f167a01bc45f877b11662bec5b98e5d0d1a3cb41d6909d1d6a199c36d88991dda1e3a796c3210f262254333806121de0b4c0184eb5a13a199c44a88990f261e3c0c0837d07a939760ef83210dca22d45b785ef080222ec4478b73133a39dc72e86db131a43c479682ec9cbb0c8437288bb111e182c30688b315f622d45b887390992063c83c8ad68fcf292c8ea818d235e193422887e70a12263c48c8a3913be27244ce83210cc6198437288b511662dbc5988aeb233a13f4511859d1b9e019c6e8882308151f9e8ea91af131e255c48c8a391482277c4e48a15064226740ef86e50cc6198445a88bb11662dbc5988b73167a223c8ce893500de10041908dcf0fda1e3c3c587e70ece095c9434d658d1a3ad2699d12b23ba1852591c3270652267a0c6cb2314a206342fa928d0ce234cc30089f903a232a472e89e4995332a40fc887f171932a6147867103e236bc24490a696c707e443f8728964706342fa867b1a662c8c5b1860103f207c443f90a7171a12246d74b639492063433d8d3323ca4902591c18d0cf634cc31e85f5239219ec300929d0e463594147887e94c303e41884105820a00fa0c6ca610bea4a34334818d164618040fc81f1214e123c94a4b2394a627e431e86690bea279416783750c0229444e789e506420744591418da51a19a453085f5031a18040fc81f1214e123c94985f5031a4a34334860103f229840f890a7091e18ec31e8b63195214144344ca9864e13f433481f10dca0ea4926868b0cae478447d4b638a0a21920c6ca610c7a06349014a7194e222aa401c80311b20d3439c825119510636530863d16c5060e0c6818296c72d8c61241838306048a946ca4d149218ec52084fd251949be1fd926e8beb17d40a5529f863e04825b1cb6324352986699866923aa197c5248a6114954a6e2dc8e96a44328242178a269a67052c699929b0c024a64910929d8c7a1afc4608656a44348843915111876e444294dca4d149218f40a58d330c024a6431d84fd1db647cc4595299974a07e443f45738ae60d8a94bc1fb051e23041ae51f3a35247ca94ac50511514a4e28288aaa50333945114fd582961802699c14b0c7a4a04699928f252245a494a928f25223f548b4436191820d840fd4d33a5024a44947863d029634cc7a59293252b18040f89006a5274a3c9488f4b1fab18040a688c11faa07ec1db91fe9fab0a3c1b14f4b80263d2a699d2810c76052c699860103e213f47ea90078a06401a7ead291251e194400b801322b6227c37188b315d63f52699d28125224a3c31d863d029613f437186011182195c345924d07461f34699524d91662bec45d888f0e7237fc36c924c9a67230400a8d32a5231a6c80a4d339a6607ea947c48d0d3219521c2c3850e254a3637188b325172bac5028fd514454a260e9928785a208140e352818c7a4a040a585050c02140c0f888a6a50b167400f5283a3a646ea824d04906bd4a065248e3b0dca2d8452689df226e292a1b0c28f06c149fe1bf89e0a4fb0a14392516b8e2645aa93dca4d24e3403c4ef524d944e28243dd8a44a48f31b44da52379f82232a0a5c5030295392e4ef8e4b139147362dc91a5002d241e48391cca45f27540ef89bea3fb1a4444e8f7ea38f28145d091c6a3f3134c27086d2a34b1d646b94903932222ba3e6c14d06c9108626e8c36873b1374270862282a3476c10d80148297052c27b92710c72052e27b8151073a14140a583f908423f3c481442182a21f3427b91f9084219241fc91fd234a2214588924ca33f48dc4e647cd89ee0544317842082a3141427b83f9120613dc0a89205248e052a0a8c4f702960544321850507f2240c1fc919f07f21f345d7922e8f9b1f342bc91ff84ce0d926dacfa71b6a484a8fcc4f723f12f7e0f48bdea3f347fc210864523f148be52489c9064e48ba8cfcfcf233d491e7e79246a44f489c5245279983229da8ffc63923f3052c0a891f907f2491c7e791fea3b7476c00a52778d2e465a8fcc4a5073a3e9c2fc835d06be484c0a7858b04be096c8fc4e09813a382293ac21f0619) (ReplayFast.packedGroup 6 0x99c942509580ee465a76bced70912196a76bced700f53a1653785030a0a3a145018a9114253a1612f90951d0e49443458e84a12b425444b5137a52200527cbc56f245529be1c582cb04be07cc14a40d581aa29bc7cb80d5149203545378a7d09ee06343268a431476272c527913702ae1c0432f85d51326256c48e8451142e352443988f5119623144678789111a2bec43a884525461f64901513782ae197c2ea899312b6247427b8a170b42168c6a4887311ea232c3c4888d2546298a537c0d514de2922661c325185d2d3677785cb0f1212f4538c845245129be06a818d0c9a29bc72e814b249a272c51d8cc313ea2d3479c89e111ba36bc0ea872510ea21fc35f8e8714e2316c4d94a71865e0bf417d80e9050629c2661c0d514de0634326814b249a3a641da83b7251e3d2a537c0d5149213dc661818d01aa272c51d89e103be293c521927f063223d450b8a4f0e0217544c9895b123a45ac38085d5226e1fdc7138fb70f360bc420082d314dd45ae2048a7314be45aa959c3ab1ced330e27b8cc2a0ef1a3421a860a998703540c68a3b1486193450b8a4f1cba330c7b289f49987272c52788f50e021754228887325664ab403c848909e2330c34586990d361cdc7a588d7029a41da661c75d19854ace380899312b624741d1873b11b2235c46e888d166221d4951903d00ce1e24424922909724ac61db83b51e9548a653184ed238306b42e74e5d89fa4982439c66110e629ca47acf6914be3cb244ac9d1133a26ea3c1c26f00f5162e05280a707b115ce27e91b681ab13dc06a41dd84be195a06ac783031a19340ee80d51316254c48a89c7146e284c2c5870d0cd6052c92686e3116a22cc5828b7315f6225439d86d90e12396c4f8857313ba077c190899d2382360c200827f07d122561d1889500aa3a644f8458b948a1c0448a89531316114437188b5116622f45b08b3115f621d46c68d490e6e1cec14c86610cc60a9c91440d583ba06343c1864d08a2162c335814b249a0354488898714221b8c4598afb11ea1b6438489ef1cba4abe88390dc9cbb1b8c45e88751176223c45a8b051a2e172c24e8e5d118523d647a873a96a301544f748f587463a6491c40d58cd6052c926845101aa26fc37188b5116622f45b78b0515f621d45a886db0e12396c4dd857311ea26e2841c0131e9923d637188bd10ea22d45b98b6f12d624cc47a870d1dde0c74877878f1132199c67b8ab70fda01ca5a8c96b1266175439b87d90d1e46ea06ac66b02964934386845116a21b6c38480d512f624144f4857313aa48bc778c5d5133a0c9c69088b516de2dcc174898d15da0df42508edc8ae719ac6d781d505ca21fc35f825f0ae643a206ac66b0dc622f443a895901a9397634684bd0c15230e43f850d0b9a172c137908281ab1b8c45d888f2546175494388b5160a396c5b78b87117a21d459e87090e1a0c9c72e8eef11860e8c39883ad1de2182c06a919b897a172a5a8d24d233634845a888b313d22bec39d83a31d31466e2ea83271a422dc445a88bb116622f43478b6f160a2cf44478afb10ea2e1c943895923354936335848909e215fc25b51bb8b9a172c0c08793108613b4204849f0bd5466e39d83a30fb21754335870d08a22d441d68e5d01aa3bc42448ef989e212da778c1d513a23a669268dd9233507566d7872881ab1e4c3bf832710fe17345eb826f0796012c06a81d50461162e0ee818d0c9a11442c58911130e253c51e87010dc622d445988bd16c236345988afb10ea352438987370fb2172c13f868f093e48a22c5c1dd031a1934228858b11ea24cc4b589cd0e021b8c45a88bb116622f45b08d8d16624a544478afb10ea352460c87d90cc648a21bcc3791d31162e2ea81dd031a1e0c32684511a4222d445d88b3117a2dbc598888f15f621d45c39287254625642c58a190e023cb494a87d90e760eb45318793108646ea2c5cd211176223c95185d5250e22d45b78b87117a21d4582832708a2162c3808e5d1dde396c46183ad0e62182c2e584bd14d1230e4598afb1e7222fc3bd873f11861a34778458b8eba34841938b710b161a2c03c866d091213c4661ccc30da60aa432c458b8baa22ec4479287116a2dbc5c388b315f61cec77c8f690b154ab67d3924d86be0d740a392a09df322ec44792a30baa4a1c45a8b6f170e22cc57d87d90e7639042c5c58b1cba278a720cb31252a39da0eec18d0c9a49349568ef9064e1b940ee8e408fcf22f443a88b516de06cc56d85d3093a33da0eec8bd10ea4a9c45d888f2546175494388b516de2e1c59e8b0508a21f9c03080651162077413c8aed046210042d085a300621e4c3bf804b01a61432956c4fd23654aae2f48d16a55322d445d88b316624a544478afb1a92306433192a49e5b198c1c08dc28fcf114445d888f2546175494388b516de2e1c582859d0b42168c79687e70f2d4a9e05480a50ba54a9638085a10b46298c81e8788a547081c347901e8b170e8c91a8fa706ba36ac1af825f03fa162c18048c3917e1dec45a8b6f11854a8612f807aa53b22d4598903ca52b2cc4946c6611a914a1e01d80390c1d49360c6924189fa46d2878c68f07561ce2856c489096d3ad616290ac8fcf20a475a4783831a19343f38a3913921e0c878922711662bec920857d224a1b1479c8ba513e549064598afb23aa)))) (q (q (ReplayFast.packedGroup 6 0xdcc039850a897f294413789f90e1a291c25f8ed70c9912fe50d86e3117e1dec45e8875116a2c1451f85d512c624944cd84510c92273c19384bf08121f9c8e18513136e07440679214897f226477781b106da174c1ea84bf074a0e9c534489996de1e3c44c866720ba17b420081d1009202cc9414719974a1b14774457981aa15e44658d690e322c92722c2030ef91c6652983671c8a197c38c4e45949a140c28288a91bb3099c914814d076e0d926b4c6c1164b03545298579119629be2b689f88d83035452685050a0622a41338dab06c6066c0a38a7d245115e606a8b2514a1115e15486d287d70acc1af4161961a328a06ac161149205840c68a3901aa058427b8649140a23cc50a41e78cd6052c0ea8e290d9642b20b0c0d50c920fac5038a430af205840f386c111b22ef422b46c19e7227d20f3c66b0a06079c43f85051cee22aa1f5c57902c203540c683eb14de4a14335814b170e4abc03b8079215a1b048cb4b8790fe15ac9154a6f8c9229bc50186e3116a2c1454884f7142529be27b864914de2e1c3848efe970f192453786e311662bec5c38f3913d129be53786e3116a22cc5828afb15d635a427e87ce9ad32a446b4873f0746376435f8e8c9bb33a646ec90949ad31a2c6b48077232935a63358e990caa068c24792290a0a227a395d1070e5529be335887f0afa15ac37188b511662c1457d922b1ad21cdc34588c887d715e40b080d50c9206341f58a6f146d0fae27b864907d6391437188b315f63dac79c89f09ed719ac43b8e778e46099c35f86569c8b192427b83eb0dc622cc5758e770e12391477fc9e711e627a2722c6490cd61c8c39486bf2152391273bc6e311662bac57d88b50baa0fac33587370e761a2c1d18e4509fa195439487cf102e12249348daf16ae101c85289d717c30b8c5da4b878dc622cc57d873b0e6e1a3c3ec88bd10ea175445d888f250e22d45b78b871e72279c60590a504fa2f82722c5030a0a2ebc27e801f1c832d5c44f43eb87d6280c4798a1287d71b8c45e887511662bec45d888f116a2c145b785d5170e4a1c1f58e411ad31c246b44e4190fe09bc39b873b0fb21a3c9348be192b23b3477790a28af315e427e91a683cf0b2c33585030722079a2bcc18d02c203542bc9240913b0da418e83d28af313dc27e91b30dc622ec44786490d2215e43978d0311e628322bcc5d50dc622d433585790e461ca440b86bf1c0a195c244828503aa01ec1c9859d13d60b3c4eb46918b3a27f22bcc66b10fe15bc702927d0cb50fae43f866b1f2d05860b08a4902c215e406a8649031a28e4520818d23aa292c8d78ba30e6e1cec3ec868f131e255c48c8a050dc622d45b08b3107d6198c61e827b1b85058627b816089033ce44e843eb9efe0eb43c943b18152028c4bf842f08b505862bc818d01aa19242ae8161123a256c4c98a431476281c5278a170baa1c0469a83b113c20fac42c8457140d0fae20385d516de2cc455c8a731f6a373c0ec8c0f0f162ff4240881705a61d9c21483ea8763285c5278649140e0ec442c845796ae39121d8c649140e1c042ea8d35080e2dbc5828b31157229cc2f581d104fa0ec446e88750e2617342898367019e0c0c0d9833913650ec6380899312b6247439b873b0d1e39da0b0c579031a035432481610762262c48a8a03146e284c52289dd0e021b8c45a88bb11662c14598883315f63ed46e787370e760a9c2018c0f113a1a4426584c108ad0ec632483b114df280437188b315d62d5c77f43b18c92480c2ea86490e021b8c45a88bb116622f45b08b6f16624a544478afb10ea2e1c60c92870fb21cec4ac83b114de27546c68fb5214529be3808afb0e761f645b785d5214a302c13e8e40876346ec4fd437785c6143a0b0c579031a03543248a6f23b205844af8997148a28f45048a1917c227dc2ea8d35214a1b8c13e88b3117a2bec43a873b1ed6206c766866682c329bc8ec8579031a035432492852126262c4a98915140627c437188b5116622f45988afb10ea0ddc39b873b054e0ec40b09242a50b27bc928c6e311662bec79c509394de47642bc85d524a234d437188b5117622cc45e8b6f16624a544478afb10ea2e1c60c92870e76256484989e906f30ddc1bc50938e762dbc2ea909318154946537857901aa19247b289e694df063406a864914de480c51e4a6f81aa29bc2bc87010dc622cc57d87370e761a2c1d190952559424e3318e409cbb407c15187388af315e472e4a6f8cde29ba0f3c25f2126079c455457989ee15e21bbc66306ee370a792d0af13e53b5e0f986148af315e40c68f2514712f865f08ed69e4b15e43718a4b116a28545828b29131e255c9548a408af33c942bc818d0dc622d4598921114793c9606a864909ee480c37185791e4a4942914d28f245200528b1c01d22c5494647e893b12e64aa44f852298d36492a14ac3671859079e0f3825d0529480e50488f3143145ae2b689f09fd715b44f34f998ada21922bcc18d01aa19242bc865f09ee1b8c45a8b6f16623e6476b8a3c9f33197c6a44ed7948a28247cc8a188af306342bc92409d0b12247e7457989ee1b8c45a8b3111662bec2818e8509fa46dc2bc82671dad15e632b865b0d1615e46ff83a306c93b5e27e85051ff63fac8db4e8581aa192437188b5160a2cc445d888f1d0a140c28284fd1dae) (q (ReplayFast.packedGroup 6 0x29cc6d484fd144a142c286840708021e6456780b905aa1d8c4228719219936a65278a170baa27d4382836f0e26232c4408a73119e21d44468bbd109e23144ad891d0d7e410c6d48a250a16143420384010f322b3c05c82d50ec62114866c4ed211216442e550438d8a293c50b89f50e0a0dbc38988cb16c2262c503864907820efc7a59227245247aa4c5c70522ee1c4a38cc3c1077e4a6c7a5451d93160fa61d8897683bb410c324845109ee1b8c45e887511662bac45d888f116a2c141f484fd0a3a07748d78a391482263c48c8a1514462b3c72d91c30b22449c4618718912b0ee489c90cc87d313f40ee84f707d2164487f84510c922252778c015002e21aa44ace3b0dc622f443a895911662bac45d888f167a22d45b98b0516de46bc51c8a4113be255c48c8a151392288c44a81df1dde1c347788aed00de2b3c72d82d30802435453850ff87d2164427e81dd238d0fa628e91a70c9213dc06a81dd1db622d45b98b0516de46bc51c8a4113be263c4ab8919142a272444a81df133a1c3487f8aed1cb621fc200826f07d1469e06a84fd234d470e06a8e870a39469e28e81dd0dc622ec4478a39148228145118d030d162a32893c6e3117a21d44598aeb1176223c45a8b6f235e28e45208a4b142a27245118a73064e449a708d1bb1401225652589df12ae24647088a148a3b035444a851d03ba410c32486e3116a2dcc91591a7238548ae37188b516e621fc8c591c393e6470c51c51e191de26fa8e1c9df1392077c60951bb946e2d5c50f51a7902a43e453451a393e227ac5ab89e6a32b1a2c3528651002a004c00b915b113e340c435504389ee1b8c45a8b0503ba28e450a8a91140914760ee851ca05f0f04635489583ba03543ab851d8dc622d45988a4b04d3478c8f641dd81aa077436288951ae61a5c335865f04d21b8c45a8b310e9616e42dd851d18d53d361dd8baf012922560ee80d50d2e1b14611866b0cbe09a437188b516624a6c3a585910b7640bc3248895215e3d3244ac9ef13e2175444a502f8dc622cc5758eb7116a2cc485789e711662bac4f88b5713d53d3664d8c6a91cf0ee466841dd89ee0772165cb870b7213ca12cc077208507760ee864901aa1a5c47382592536205443f857f05961cae27986d284b3035434b88e70e56077432486e3116a2cc45c385b90b7648a4281922b00260b2436984bf09e609648ca4b878d2e1d2a473c72b03ba192406a87570dc622d44598b3115d63fac47390890b2216d47078b871c832d5c5224b8796ae45aa473c0d511ce0f0491448e781aa1cac3ab86e3116a2cc4817472b83ba192406a86970e561d5c4738751170e2052473c7570d2e0eec1de92290dc622cc5758e408e5709a406a86970dc622d44738baf0cae099484485b90b76141400b872b18d5239e1de92290a061414456872b908e225c4578033101638420eec26901aa3b6c45a8b3116e60774395887f10291cae06a82690e563b6c45a8b3116e607748b18505245648a42dd83c121111cae1348edb116a2cc45b981dd0c9a052c06a88e70eae493443f872a91cf09a476d88b516622dcc0ee80d50d2e469c0a38cd701aa46ec87985050b7616e471d869723460d9c32b8265002e3d0c7a6886b005a239a8ddd229077a47fa8d1c0d521e616e42dd85050e8e0d74132801718d63d0c7a6886b03be312a8cac07724ed43ce06a8e87877242220eec0d50d2e3a1c0ee91950eae4a6c3a5874d0b7643cc2b58814a1e7482c7a180170026406c87988ef10d5465606a81dd24f940be281924083bb035434b81dc84d313dc1344bdf8026005c5ef4feb9fd62822720c3bd18461d2c94d8591245a004c5efd15b1c821942134c0d523461a5c13486c50cde2f7c817874d25364412817d02f0a0a480a817c48f0cba40bc3a64c238b6a1d2a5efd1c314f909a606a869723764a0c32b8c2317be09a400c81e9065a29ea5efc0ed17be09a603a91e104d1383e9428a269847035434b8657251e46ec941807522c6052c6118e0f245216ec88290889c1f01443268075205e383a611d28300ea035434b865718464652942c56d13d5465607692149c1f0354844874d1b52383c3659194a50746ec06a86e3116a2cc493b91a324fb1a5c7438655091e4906282922b9f3222b290cc32f1259480e456921910c946ee06a91bb23870e340a38a94a37703548d3825f071629e28d3c69700f6122432a51a38eae3daa8cbc3bd08da005c00988aea087122482151958ab611ca8c2c32f05f9449e4ac8af51ed22b3c8594ab781ae01ca2f5c5d5156e01cc2f550ad93be26c46048a14a14b274419189a2a1471c2474150958afe1c8a849c5d51879423633b87289fff0c744ee4f978dc61c24167908c90071c241d48369059e200a592c4fd16493dae7ff8e289ec7099c8d14e77953a0c0a6b4c2e30bdd2c962818505224d226613381ce8d832ccc807416d82da05bc17e4579934615b44da44bf8da63d8c32c407180e21d820f3d1850ec106363368e8481ab03540c68a3f0d8229440f384f71131079e25f857901aa063451f86c1164a079c5264b2594a215f42bf8daf11311b0625f857901aa441c34085030a0a22a47428a4c897f15e436084bf14d31c9c3628728897f03540c68a3f14a215f443f84bf1133286c37188b516e62c144fc89631336279492c8a871826) (ReplayFast.packedGroup 6 0x240c13492dd25bf27a44f589f913a2167462f88eb13454b7648182691912015496d85550ee54b6e4b28ea925af259496d866925ae17ea96dc96524be486a754ca0d143627544d383a91eda3aa45d352d9867a022a96bc3f917dd4b56198808b25a1413e19f808a920732245548d4b0eb21a9435185550e9e413c3ac874f15521a8c3528c8912a244148bd83c11da221ec00982cf12054b4e5e189e288e310942728470a59f27744e389af0042280a915cbd91481479e5ec8a2280430c7c0105001911a3e845d981d1200117d627e92d084d3479c3ac929b155217d48f3875919121bdc19891e70eb21d3c94d8aa90d4a322437b8bd904d2232c4278a15066e0f047688c0d10f5479e27e91e724ee0cc419a8055259237528f3c4fd24ee4b3c8f389f7147a294c8db89e30baa428e79c90a311ad479e9678c892456479c37d522b92ca27e451f89e5059e2f442ea8fe2a3cf4b048f38555257a175491592c913a14b3e9678a45148e498c8b58965118a2bec5d384fd14414b3e27e855d259e27dc490895f132e286451e8a53144e46dc91a85d523b23ce446c88d711ba213c5de879b0fe221d472d806d0a560b5416b8eef01f210cc21a8b4115861da43b382b70f8a1e2c1e18f5d06d605ec1a882530f2d4b3e64486fb259e4b4292fd25f11894b4628285031bba48b453d52cfa58215548f389f9147e282c4c5c36f1315479e4b2869123cd03d6062816701e94b362a68772a5972a7417e52c9a58223f44b989eb13f227dc4f7859d1cce476490b8737174e232c34783ad109e2ef47db8a8725872d1c295522ba456294c4db89e5059e2642915d1d9244e0b3c96192c4a44f275c95b89e28d231a44913922aa5834b044f452c79a8e485a62aca53246a3152962d1b718be26d2961cfe3242d109e02a91fb1baa27ac4f4842713454b0650c8a1b141a4ade2ce8f64a4ef27c45229277148d479e8f389eea56b12d425686d69e3746dc75b4c8989ee1ade0ee86390d6e191c0ee486993be143406e89b08d6f4ad478d81dd256e321c3aa874f057619145c386b7154630c41b391af1da20f048bd91051a02406c00988af1fde0b3c435889f10d20c5c64452b783ba18e495b52bf821a3fba5f3c9e51416273c5f389b6a57b27bc4ed8a3f142226b495dc3a9037d4ae64f389d324d206fc4d252b783ba191c95a81dd1e364adc4f88a13148e28dc4e389dd059e1914501927306d20c643fb8c891aae19ac40152b789fa077432292b69cdb175473652b7a56a4adc5a84ff393ca282c7f989cea56f47ec02a91e6a56b07749548f1aa55f0dc451152a98eb6462c43f911aa1f343e439352678746311a7e0c30f020e499a38bcfc10e2d4a4e0ef8319001d4a1691a81bea17307e485c8600a3df07c48f75255a4aa24b2941c407141549f61e08c391a022b0a7ebcb4101f23f5a778c0131de1480e0e880cf05fd3c6e78d8a45240613f40ee8bd9148e27c493bd1b31ec93c6e27b81dd24062f6478d8a530c7227e43228a0b249a232c2b6524d943628fc203884f23553c6e78d81dd0c8a28249018bd923b248d427e921f144d3c6e27b8f1aa48327044eb8319059e32225ccc40705fa0bec06781d1173148b60e48040a45746d47b24f1b83ba191478d84fd23ce480c5ec91d9244e1a463488f64a44f0dbc1d4921f1316283290fc42f179d479e4f589e923ce279a78dc1dd0c72480c5ec91d90c8a24444a78a01130e27bc27e91b5237621645de8b3110e223646c68f1aa40713dc901507ba0f61eea901ca4b03ba18e43228a15147228144f98c731315479e2ce8c78a38f232c6e14fd79fae080c18651c3878244148bd91e6a12b1a1484a5163a2c64a4a89bc87f0ade19e4924512781be2ada87fc68703de1802879c1b3136141c60fb9070a05f0efc3a94df3865226826d4cf431826406a5efc10f1a012bc64ed85d513b9247e3568df29193004c901472b891a23222fac74f057640ba2bac91f050a0e7a165c195033e04ca0eec0d50596077489380d51d0e077616581dd0c7603542ba85b91aba1a942fa867b0eae2054618887f0afe0a2c39545f583ba0b2c52180d50aea293c31d85b5144a16444fa8a0716ae2bc442c4575859607742fa80d517be15d43518751208629225efc2cb01aa15d41658da88aeb15d484483c11e9515d61df90888597077431d80d5059615d42c885b90b7616d437188b315d647c431d866921fe44dc5ef4575a1e60b2e06a91c303ba18ec2da85910aea1b8c4598aeb23e2096634b866904b20b2c90f457581aa470c0ee863b0b6a164436286bf238e15d432a51c383ba17d406a91c30cf62054618887f051e18028e1c0d5211203540ee91c30bea410c1e083bf25364822821c6970cd2410a8e1c1dd0bea1b1435f9043149607742fa86c50d7e410c271d1e309c5469e3718b33242d410e8eb865711f6180238cc87f0d063c220eec71903ba035482191279aba292487fd2910d8a35ca821c0d52112077406a871907760ef47a5929b01aa077438c83bb077a3d2c6d4c6c5251e292238cc1dd01aa1c648218da90b8a3572821c1dd01aa1c643ab90431aba1d2452490cd856643a42b58e8ca08703546d4ca49170f1d5c5c34a7394fa4a3a38cc1dd13ea293c1b78705148628ec2ea895b123a035427b8a170e26232c46288cf1102213c5de888d10ea))) (q (q (ReplayFast.packedGroup 6 0x17c02a86471622325c3ad8e7c992f428c5294b1185b6315425fc055044b1d6c6b8405f816215ac87a85b90b761d6402f86390d6a1bdc19b8caa80bf02c487a87590b7616e42b582cf0b220b6c02f91a7097e47b41128a1f13fa0da492042258b2243d4167856b0b7216ec3ac84bf059e0da4588894f1c2228044888987138a2f2442c885d10c210bc18c8b0516e620cc447877b05d226347c3860f1de6303c837822520ea1e4a588c75923de15fc2c0887f18f213cc53589bd186223bc14587f90da6223c8ca44bf944e31ac51e8a090d4a10bc2038b570e9a31ec42c82ad0566478c5b78c97097d017e3ac85bb0b7216446558759059e0da471192010ab2352c37c8647062e017c5888e11135a21645b98c02962343a458889130fe5388e8ad89a90b8a0e8c7115201859e1d6432286f7062e017c2288ff71622317c4d64b11a1d21fcc3fd8aeb162221d42958959086a47bc72d88c2a3df1c8c746865f132a2722874c369059e300c477899e9fef1d646b84cab859e26d463583691c461a946554ecf857e3b3a2b5d0f5143215ac3ad82db1e7b35c402a456b8ad61ad631c86b48ad716ec2dc875b0b22284479e91a723da26fc4778ff70ff2197c4478723186246542b5887f050a43a450a51ed8eb6191c96851a78c8a15546a54f3d8eb6269c0d98d71137e23bc79e87faa23b2a1c2f550f58e1a0b6c64490d725ae4b7c96450d78b7216ec3ac8d6f203510c67b28a2884b310c412c40b185b602c25a6c03b169942560129094a1670d0c88e415580320552626c7071899429600c92be8a830efc2a04e2d834638b2848c63b2121177e27b85de98471a9c611802f173e1d2c2df808f0c46045c159865d23ae12a47e84b4d92b22d3278fc0251e3d1e5626687948b9302942e4509592b242ca693c7071a4d3bae38092b29c4b029c7124e2386363baa412c03b1049366e7118d9a9c27384c8f64155a1ea05526b1c4351ac5150635985409c5b0264716507f80f2435a5c5c5bd1715411e15d927c9b6b01e46da4fe38a064992593c707164d3ef638185649e9b1abc7a64f978bba4a22674c21f19d1341e04e8fbc92c314f44b0490b87de242a034c29300d1322616787051fc63162643c3a7035a411a55bc0a5014e0f6a3ffc6710bf917260d685c925851e762cf82e7835a1732038c0d71cb643bc0ec8ab700ce303c4208070816309a464482e70f3a2e1c33587ff11fa25cc4f889f513d227ac4e889f917da167418e88b5116622f45b78b0516e62bec575887506e214ac7778435100602c436d82d105a62e9c1d68b46816324ec4b988fd0e1a321c05889ee990f41fc877800501fe32c2401c3ab0d1e1cfa3ffc26905ce1e745c3866b1912157460887ff1006275c4f28adf8b3a4942401c70d059e0da418e86e7116a2d845b78b0516e6304c56f82eb06e6074406b88030bfa3e5c5238963133641fc51f48039006291c2ea85fd147d1ffe50689d514362fb438487fe982324744ad8a43144a27845289261059e0da438483a91e72236446b88dd177a1e6c3f8887506e2176c2ee92011dde3d747948e808f3b27cc1738a1513be1e741678369063a1b9c45a8b7318260bac77680d703a2322451186e7116a2dcc56f88b315d62c145b782cf0e1a3e14520898f20fe28e433d8d070c051e761348a4885cf09a4173879d190d0b9e4b989f513d227dc49d89d1063a2c745f688b516620b9c625479d84d21e746084e1d8cd24a3a3cec79d13c2278c38291a68f3b322416783691c3a0c743738f59116a2914490895f132e2dbc5828b7318260bac77681d101ae41fc3ce8a3ca0ff396c8778edd0bd538761678c891486293c62c870517de232c1fc879b0baa022451d4c11942e286460889d4990f09a48f18c8713ea27dc7ba89d0990f09a464389de9c2f1d4c18786a50d463872643ca49063a3d645254c8593d242944d18c8513a12f9e4e98f6d13491fd63388ca90bf904a621281288ddb07e42fe442789ae11e2211cbe7147d09a6643826919121d6c95484231d1a1fd46b38d711cfa109a211c26919121ad427e84228d6b1d6c3764423990e09a43ad8c891cfa108c2c0887f14d61c9414586cf09aa1ad4282809905760ae408883148feb15fc2c0887f14d61c9414586818dae135427944238eb61c8c3938a6b0d02140c0b486f70dea108c2bd84930ab21fd426b84cf1c2e11d2643c269190e1d543a782bb170e4a6c8e146eda12a19ec3764f678ada41fc7b3426989fa09a28ecd2cb06ce490a758c1f70c2939860f88f9e920712c42fd4159a5c619a42fd85fd240a0562134c2691206322496a91ee9207240c50c8a2712be24844fb82690bc2278c1678eb114a646dc8ec8e609d63240c75847fd86d20b3c06e831b0ff93ac65ec8a4a9207240c915927692074b047588965120609a464492e524ba27ac4fc859d247e2b2c8d1525d991209a448192c125ca3ac49748c8912ca42d492e52e992ca283450d89fb25cf0ea490f52e58cd217ec2fe920503f207c485352c19d6209a464492c0a5af27ac4fc921b0b3a232c5de91a2a5834b5c96052e38cd217ec2fe920503ea07ac85351ef86624324282850323de2aca758cc891206352c3ac8eb0a5c3341c2ff52dd83e22aca929d25311f6196a968c33f0ded240e644890325ba240c19892d0a5bb155419e86fa9207) (ReplayFast.packedGroup 6 0x1d3a5b1ccdb1f2a14ba538d00f17d630aa455c8ab029e412a45cc14d23fe401a3b9c5550c961dca455c6af04ca3d34247865c897f123435684be8e330eec8cb40458dc2017c02286b78eb61c6477444bf956247aa241c30f19960c52022c4bf0dc2017c022896f11f227744eb89d513b6278c4f28e670e022e9c61583a30d16277c2828baf0a06225a022c4bf008a28f450c8a45236e289c9628c79066e1d945044045897e011438084830d6e287c5e888cb109e30344d483370eca2a444fe46b7890612fc02287010d6e46d462f8bd1135a232c467884f177a21d42858e110a56172c1fc86450aaa11c235bc70117a2232c462884f1f6e2bec5a7850b150e2e9c20383ab0d6d209639d873707461a2c5d745c98b921732241c4bf008a1c04370805f141a28542818cc90e022e9c61583a30d1614145d788ae808b291c50d8a29147e175441286db132226dc19b8765141610bc2038a911a9a3fcc425885103a2191c55e88330906116410180450495209650d8bd11196213c8d58c0d080e26dc50587f5866e1d962aa8f7a897f1b8402f91a50eb24a6c25f85910b7647347a180130ca2325c00a915b10d600b463c9195234e227a35bc59d201e232c467884f177a21d472d850b16523e144ac876514e11a462478267012512fe3ac91a50e9e2f6423683bd23d10d4631c895084b31c143848a5281172c14830405f8116017c4f089f51486289450b825901aa49841a885d50bb628ec52487f5149d0d464f08a2514a203549308a43142e1c241d492571e72235c46c8bbd0a560dc446e88751dde237c3bd884f0aba08cc52783510cf617f48488b6286a310cc3f88a1712b6264c48e8a3b1cb6205c16b82d50ec21d9c60787c306d63d741a8827104a60f5c0d68b4684b3022c02f89e113ea290c5128a1704b2175451d8a49097e293c2ed85050ada164428188cb0d6e22ac42781f125c112fe3388ca91faa1fd212cc08b00be278412c8a4f04d31d5c8c5887f21f2205212cc05f0116285c4fa8a2513c2290c4ad891d0e1a1c14119856d0b22166c2cf88cb119e1adc427888d0f3621d4285850d05ae0b541fc80cf04b228ec25f808904d112fe1fc8993123a289450b832d097e272c503842f24dd12fe197832d1366156c02881b308f613942e94269a596398485c91dd073e42ec0b491eb092509662b688cf10ea232c42788c50e0a396c203840103ce1e8442184ed0ba606cc0d880e08117017c04589dd04d24aa493b85b90b760962058c4bd2129022e058805f0baa12fc4e889ef13e618e4198808b25c912fe058805f097d176e2ee85db0baa1b641b787131196233c4278bbd10ea142c594850d16ae3e1429785cb016a409c74444bf8baa09a42c884bf1c1235e434892a9104a18e41988fb11cc243241104825947a3d9451f46918d221ad457844bf84d216e42dd825915e2277c7798f42816309a42c8805f016228844f889dd097e38245238d791e7223645de8c4706e112fe50989f104d2164451089dd046629143aa8f6b148102c6134805f0162274419889eb13d24aa44fb90d71c1227e46bc8b4101f20dc442c8b0516624762058c05f016110c65828b3118d24b2a119c7050ada232c467884f177a1e6c43a8b290a1614347c28dd105ae0b5477785cd0ec206cc3d080e0816309a40588233255212fa119ce091af216443488b4101f2068468084d309c208cc5138a53246a01b438488b884672d0407c8fb1066210c4119852f10b22cc47f5842f1fad08ce07c86450df6155429790a110b207245988221215e08cc68f4691a44e2792058c2690b7616e405882599c7e34040468ac281633d0c7688db88117022c2fa405f80be290c12c8a490baa28ec4fa8a17144a02c42c882db0aba30442dc85bb1aba1abc34889f5104a293a348c6712496493c8b145c5866645e212cc05f13ea02c42ae82db182232245278d5d0d4a1d5c52481c5a19a17120accc031359017e05885910aba017c36c86dd02b2254c5098915144227c412c83690d22291c9318f391792236446b8bbd0fe20dc4295834f069a0f9c7948f5d038a3a02348c5b90b761d543288691146e2fbc52046919936355a12cc1591442284c2c88a4513e2245436c8bd111963de4412884f177a14ac25e8e6482b309642ea82db0d2227bc4f9863925be0562348c2590baa1b6416d86910d6a1d6c6b88b508d230b6c75480550c8e31546b5869102b2497c62c8a4a8d2328f43488a3e98ab0b6c95e92db18a93aa64f48a0d1436015475483a91ad6487c4fd4bef8ce21abc8eb874c904b1b6416d921717de3de44658029109e2ef4412852a84b3428c2dd85b923da175436e91e31c7e09628f7c6d51803300436742598eb2004c00b8015114e096443551ed8eb21ad48d786971d1a19ac90e874ca3c738fc8cac87b132231aa851c5bb0b72175450a8a11192e3bce2b58db880bf02c402f89f10b223bcc8518a46a1eb235c79c4ef38b7616e44f88c89148a1d543288c9b148138fe1df8db89c4730344db4c978026005c64b4db98eb21a943a64b25866a2c926b5c555009e192c71585c70342065c6dc489f8026005c00a889e99570cfc6d34c97802a22ba588c64b1ad5017e05890f50b22017c4f589f713d21d6c35a89ef1622268c71f8c7913cd2c4662f89e88ad719a48eb405f816215ac87a859105b6)) (q (ReplayFast.packedGroup 6 0x6da851c505003e086c84591eb002e42468af8116a1170eec7cd46b78436007c020908b0d6e3e6c00b508b8d62111430d5061813215c25f9cbf3002933163808cc50e6d2c3e8ce83628437086c00f862d209e2c3c5f98015034606846cb504f89ba138430d4b0f89fa14142818b0f043515c62b8836485570abc155861c9faf0ac415a861c9c47388c50d4dfb84be19bc32b421b803e18b48278fd70435124e6fd84931bf301dc6fc421b8436007c31683b70d6d096e12d83629f8f140c28280408d6f30e40478aab0c39086e282801f0c5a086c34f84df0c36111410e809684371adc00f862d209e2fcc10d80150d2a05347e3835f06ca0734830807702ee124a830cfb10741413e282801f0c5a140c020c0410086187a803c3f300853fce26d84d7186d3fae0e68fb09faf087426f49419436282c4f289cf136e008451f47cda2e2250210dc61d043607343e690ea9873187c61c861a9f6f136c26b861a89bf187426f861e9f2b0ef41dd8bea99c30cd4670429385260d72406c70110193e3e166828105160d727bcc01d1d953dae59f8f5da59e28da7a6cef30bf612a403d4f1b97a2277a788c18107a93bce2ff82910bf53b9e1dc874e859324644ab898f14ed0936488894f130e29da109c2c904260932768cc5b0af13aa65228f1114793a6632392cc87d70fac1b14e898dae1b3415782cc9d0b28644da89e3147a27340108a089d03351c8074e65867a2f92704cc2f134136962a483351b49108e4fc8a1b13ca0b3c2114da7866a369a6ecc3351b5933861da8ce0803f13f400f4d79876a0edc046831085270a4c1d04bdb82122f6a5ccc03f00820c425a6cee70e252a167c78c0c917317545cc47918a1a2eec6a446b58e02167439d8a850a19007e00f879114450b660fb91b8803f1e4450a87910dc2017c00f91a50eb24a6c6019208803f007c954879123aa2d3435a86e100be0d0c19882d9148e35e452242d9866228e48ea91af05b622e45258d130e1e10c44658859109e3e14594850b0a1a100406780b9125a06ec16c4b4d803e1e446d18b4d1429368e3ac8b1e969b1e44520801f25521e4419d86b523aa46bc51c88b914961c3c4658881109e14340678b4d05fd35e6218885911ae0dc46b5d267174d2d360e885ec917328e48ea8a4b149a1984331859d1232263c2188c791cce21644378803169a14aa3c8c6e100be007c3c8818d84ce22e48c98699002a05341b1818d1f4d35061db810b168122e634d8265232512fe45584bf1172401c5f548b99156005423688b88f23007c28285030f2129c633e8da28d6b1ad400f487780ea07e449346b58c720cc473086b48e3313c423a46b586621a442828fef0a0600fa348c64109570cec864414b9f4e3eec17e81f901da01ea022c671253218040a585fc803f1b8402f84ab003e288c4558045077a12fc8ad40459156422c45c915a803f12ac50689d7008a28a46bc8a27201e232c4278c0d1352007c3458a230c7231543348de314ba23ac20f401f944e283480788cb109e30344d488c515f61c044a3897f12121cdc39c85a30b420eac2828a6311d62a1c4fe85030a16007c1fd81bb0ec512ae02286e100be1c6425589dd0d22290445586b5077a1944356848d156221da35ac8ab211622e43284691948e1a4435a8a450e022f444628afb169e2e9c1538d568d23291c35a8a71148912ae370805f09561a2c3488a8d0b7216ec8d28beb811a34046a04b258b222a32348c7190dc2017c02284ab0d6a2c9434889e517d6232c427850b07f2315452646918d161a343478d5713be19a470e92910caa195c3488f429aaf16748078c5f1196233c4278bbd10ea2a1c7c283710f3a25646794b258dc2017c02284ab0d6a1a2c52586691c3a4a4432a86570d2231aa44bc3fb21a915c67e3826a895712ac370805f07721d6494d874f0b762252255cb2511b20114370805f095627942ce8c2b0e7e278c4ef83a30ce2141474c85031d0a225a255c045164a236446586e100be12ac35a857117d7294c1bf8ffd0e26197c5268dd91ff512ae38c8b25008a1b8402f8d7911b2232c6ab84ab16c7294c6b589b68957167461587370e7e12ac4da83a30cd238749488b6318d603e45f54d57999630ac6ab4d798d6a01126b5c9910db62f423afc3350ebd15c62ce8571167d355e4758a089a3f31545254ccb91d6282a3bfc77f181e012c0ed8230995721d404f4c15866a0c3a608c3f908b12c9638c8045164a30444f286390d6a278c61587012169304638c8b25008a304460a86b5177a332a60ac84f0a160fe460a8c558c72022260ac70d18a9304638c884f164a011460886b5109e3054623c639188d2c96370805f008a2c9438c884f0a160fe431c8759253617fc2fd8ecb11822b14236814706c92fae0a68482964b2ef40228beb164a279435a859d13c62d5c61589d311ba413c43a8ea6964b2fac0228719164a1ad45de8cab199723ac78d4cab8c82213c28583f9011231568ea8bd1118a2bec6158a4c988f0fe40448a4a9823303453889b697d71c6402286e100be2fac8d2875925363d0c601c5bb17df0ef43a74beb97d61d646554beb8c82213c606850b07f202244d84719808a1b8402f89d50e321a2c50a86691c3a4a4432a8657192e1a4628286908e331c6450d86b514e2286238cd1a50eb24a6c38c8c970b76) (ReplayFast.packedGroup 6 0x4a2dac0710d3e16d27e1c62d0a020102290c521024905b631685fb0d421a7c7e188770822104c00b895d00f62f0c198816d23da13fc8f551ed820e47b20dac107036a47b6076812aa3d713e420885589607191c58151e98e0e28ba5f4cbe900f547660b28a34a38704248e551b183f201ea564c217159145e633d8d108d8711ec27a84fb0d8638646ed5133909e303450d442d885210b4532443787be10da890c4ff245a0bea853cc5f13b511a6234895c98834014332424380d2448211cc425188104d619b80f10aa6305c37d823904860c348538134a1f3157428350e58c6a428a866c1271f622fec49650a7859642e2848d2030a1d3f360d085c290570d24415852f0a5633cc00384389ec3143450b4af7944e2ee451945c78dc62bdc5d945c38b86017c2e34ed3896a1622762c6e3149d39a637181298b2604a2125c1e9041e092a70ec2c3074a3d7a6f6c6290bf504a645a88b3117a2c1457588750a16047c2e583f90251377605c816314d9350e6a18c3c8bf317e476981f1115117e66ee85f8915313e445445f981e60cc45e182ff05fa17e40bb85249bbb37744db8a0b01e601dc2a281b320e20cc44e782fd09ee0c940238daf1f4e38bc52989f90b9a21c443c87b70ef6048c9338f609bbb31d44ae8db8915313ec4544db981e60cf42a990e502690abe26a85fb013a0abc6dc86cc89ab17ec26a86d71b7311ac7624db389ee007a148c2fd1f7603cc148807a9a1b29d435c872899670dfc16d8f212436017c4f64c3b8cea18040fc81f1214e129c03d4b8789ea007a539ca1b250628fa2dcc5b9142d25160ef8a38923f19bc4a286ce91930afc659472b9a02023484841179b660efc08b46ef8c563f0a33fc8b51662384a2c7c4650c41071631d84f280bf017c0e284f722ae007a2adc017219912fe8e9858e889f0fcc225444d8fe21daa02fc4fd00bd09a633f86d080e3189430d405f838a13dc22784bf00e2017c353874b0e56113c25f81c509ee01c402f8269022d01c625f844f09ee09a40e2855d0ab62324356848d0e96140c70e872b0a0a44cc48f86ef0cbe1b243638ded089a2e1c37388b51662383c5398070970f0c5c71d8c3b1bb929ce67e8d0c920f3ffc7e640719432265c490895f148a27dc51e807113c51bbe24686ad0136197453988fb0a0a474c37740718dc622cc57588bb111e22d45b98b0516de22f42ea831d059e0da4038472b891a2ab43958e0512d21872464c1c504d2113c2ad84bf19a2140c88283c1119101c678e807118251bbe48391b08ab7113c0e28b86822f36cc35383c1022d12fe25f844f889e2922271c3c122f6124e0098b98889f36e422784e31b72292a227c4f71b7209a40e28a8d07721a2c3a786bf0d3a1a8c5f586ef029a39a400e836509260e3422781cb039a229c4938abf0ab646bc50a8317065a1b9c02888b5117611dc582888f140a142c2039178a05f07dc3014e69829a0ef41af4db984d2071484d8aa323853576141826a8b3710d42cd4c97842e39a2453c107232514c601d80370a62251a2cdc59b0a551f9601d8037206e251a2ddc407176916e65038407147509a60e2902e83eb249c0fa807a838b13dc2dc85bb038a43e40468013002a010c13488a7003d16d63138c3884d316ec2dc81c5002a43e40098847101600cc2da915b09ee325c2c88d5d1b7219441348c6b17d6406c2ed87e5046509a60e285b90b7636e43288d5d002a43e40098847101600cc2da915b09ee325c2c88beb203609a47a187e5859e2f245f6831d06d222d445988bd117e321c3f28b0516e62bac43a877b05d614bc29580d7086a33cc08083a50f5a415c8f450919e862c4c8414db9838a36e27f1c08d12da48226dcd0f90b7616e4455c013002a4242159c03719e5071627b85b5056607146dc88ab00be47b427b85b5056636e44558fe300bd07160e28db89fab19c47ea87fe856716d46dc86af0b7616e48ec821f056618720e2c6af0eae07126dcc5b909ee1a948f5801f1b721d6431682b7055a2e0c31091ef08ca2f8a8f6ccfd1c1d47ae52485b514463f8e2dd85b90b221b8c4598aeb0a5e03e41df8fe2a3d31e24813d0270b9501c60388f50842b18dc10a50ed842e43b2817c6a5205d478e31781dca3b3087c3ed51cd877e08628dcc333009e084a7c4c96f1f1225aa8dac6af205d402e027900aa23f190c88f4fcd948a27747e689f09de718a47795197893a172a8cac8ef13953b7e0fc8edea3270cbc1875179946e28043dd8a1e988b1394622517192ba04aa0f7c1ef0bf92a863718aa119ed17161df85c49e9327dc7a489e2a2c728f44f1899d13990ace35382b3091e112c4b6808f056200bc362865685671aac70282b3005d085610a8620a2bf06c41ea4e578eb2395a8abc69d1551445e1df9116a28b184c18a51438632267a87cc5b90b76005a86bc54f16b52b4631f8ad08d6718b435950cd889630e285dcab31d9607ec03c841ea147085c19a8feb98863662601d15712591aae355865c8c2f007c10d8617013616ec1de814d180636cc3aa86ef06be0d947f584928ddf053435bc3bd20c11ace34e90ea8c2f086c00f86170a0a1aca30bc3b91b2e08748a18abf0c2e1872359c21b0772007c35990a30b722fac8a286ef222d1ace10d801f0d6e16e45f586b31a71229e4b688a6921f0cf448750b982da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22bc24983351a0202345618f4319c221ec06e831b0f9a456c6b38015002e004c45790831a0202345618f43113e23dc778863921751f3600a8017002622bc6ba8ce110f634040468ac31e86010c707862d0f99383e8b48015002e004c457801f1072169c62f4d759a0202345618f4319c221ec18d8017002a004c3ac8895005a3b944324d419d1a4822670c3370927005c00a8492999b0c743954cb58cf62052657d0c50abd324e00b801500262e9c5938c77a01a456a620c33b024d300632386fa8beb47bc2fa828c97772eec5e845b58b6a0aac3508c0097bf2f7c7718c299416274c28489a52572086c4ff859718bd2f7e6118a049137036c28648238e0e3c7c39b4195867a32bc761819521711e9e028847a8083296422382170c56137c64b8fad0082365c70f8bde8a4712c418091d30a461622332cccd0dc50b864c1805f1335001e5988b050e064164387850b04fe058c2508c0f0ede019c3d388231136199400380e105c2310440b4007800e02e48604665960a142c25084070cc930763818007016e3ef42b084c5898a11fa5fdcebb11b92c3e7df91c692570cc409345f589e601e4166455b949a017c5174537a1e61732230c5971ec9049e0b6862d1f06395c60e8c29024e14dc2308e2f179639942a480530bea165c4d5855b13d917d64db89f903662c3c2b6446189fa11822adc16d183a30a4316856d11a21dec4628afb1196213c1b783a91cae14dc7c18e650a92014c2ad81b31f020f5c15f8bf7137a27146508d05019e1a2c496821d0c39156e50d8a1913d2269c2b683a906de3d9c0d988d1064a1dec4df83d7042e3a7a230ce570a6e307409391b702da30a42fa890f08c216742ad45f5985217d229bc1271852395c7c186171c5e14dc4954bcb94a6165c519492b949a165c517412798523e0c093892b141a14dc50a492b8c5a05b47c18e571852049c4958a291cca15244db8a730e79253630b8a34925718b460e8127129a2c14427886f119617344958e0f1cca3b42495c62d02da3e0c60e812712561c0442788cb0e260d9c17e8bcb1cca43cc29bc62d0a6e130a5e5cb0510de1a4407680e91796288a4a6c62d02da3e0c60e812712561c044a68a1f0a16143420380cf13fa0bf44878367196a1a424a6c62d02da3e0c60e8c29024e24ac3808e650a922fec289894d019e452446b4bfb98ee101c5fd89ac98ef26945fdc1b30a1a1734067914910dd2c264d68fed242125367328513019e1cec1d18b411b323ec44a68bfb180524ae5138e650a9226d40da873d83663afc2e6412782da3074614862d1256243c0938a19036a142c4258aeb0e7a14aa093c92b121e05b460e8c291cae049c50d8a7308c2142c30b884b109e261451a87cb1196157c387847d0cbe2c24526412782da3e0c4958701024e231457d8ba707462d046cc90cc8d6b3c9c293852b0a1614c46ba882a824f18b40b68c291256243c0938e13098610947b289ef13ce31dc4f441278c5a1c04614871306ce3e0c49582fd019e03b4074812717961ad450a4bcb89861a545df900715d11ad65e586b4925718b40b68e57183a3e0c614892b0a4e156464985cd036626dc4d38f65134638646a09161042e2cac67083b71b26340270cc21d1bdb310c1864d41818624b45a080cf07461ad2649c5271f0630a42ac816d0c5a395c438886f109e2cc42b68c93143627e42868a4d019e1a5470d8dfb05fe428c9194c9390da2bec4378b310e021c4c5d3836707460bec6cc8fb116820724061492b8a4e26d450c81b30b9a21c44278bbd0a1a01b429580cf01f2109417f82fd172e30d44954c29a1ca3e0c72b8e7f1246151427b8e2f1852270479989fd0d220c9402381b3192530a6316816d1f06395c60e8e7f1246151427b8e2f130a350461485cd036626d46f688cb11b21c4c1e3873a9bdb17345de852b084a130c8794c2990e221b43db8bbd15f61cec1d18fb11682087407c892d203a033c6144d41939e26dc5058325198706cc02385cd192721c43db851f24060492614c9ab13860c9461440c3925a030c6014b0f9436232c467884f10ea142c2e98a7309ca324a39ec4250986292a38ac75b1dd20e3c3928a6b23a605ac587455b943e28344fe91771c1d118653989f923562eec2b641b59412101c51e416d82da18b41988e6082db18b4230801b0e7a2f0c19890a302da1db47958e19088e0fb4222821f0ab225742fd855b036a2b120b6c71508c21ae40b6473d89f2118238ac62d12a11a4662d89a888c318b423089508b6b0aac5f144619f8618b4020869110ee1d6c27d80c701961184562807b0bf610645e183310ab20bf46f68d41073d11863ad862d008213ec2828fc30eb238bc7fd80cb018e1a4403b846100e216d434586b90bf60cc46a08b41083e0bf41d192d906ce1c5439e88dd11be21d43bd85cd198642d40d989a6998726d44e68cc313ed1c565298a352402273a230c75b0c5a010427d85051f86033406580c70d2211848f586191bda1c548404ded867a243c85c91708e2b161c0dc817905e63a3c8a5855888c310943ad862d008214147e187591c5e3fec06580c70bc20b6c302809b08964b645e183311a822d0423082fd074637b41b3865f227e1cec46c88d7177a2cc42958715144d44fe5298a35227e48064db89f9064a42ca8f6c09d059947ae30e84df0d42) (q (ReplayFast.packedGroup 6 0x28a471787bf147e31e450585550ee61bec01991fa8f7f0cdc089899b12c62494665842f02ca2dd442c86390dee1d6c0038a528067286c00f8a47006628a471787bf18f23aca3dfc645141500ce19b8ec311ca1efc0194ce18cae136c32d4ccd8d5237da64fc4ff09fa12a632b865d09521242649c33105f60bf48ce836309ea03d247bc50111ed31de1da905298d7441c3ad85831dd12f1604d920697331d6c5884b1390e221bc4278b310a1a327c82c4191934227640d981910b992c263ce85cb027e20ee25d883a95ff185c1128586909b429c4d6451381ba06cc426851295572dbc582911c9513276462f89aa94b316fc00948ff8cd628ba47bc4ff012523b65de884f0a1a1f3a461c3311fde02640cf82211f611bce2a686f30a8a02b431385391fdd22be286850b0806036c0699062915b099c1b143af8d1e0ebc39c48ab9f2636da44fc4fb09f2024c20d911e90d712a47e8886a90f71c3c52945058b2e282a04bca3f0b2e28aa04ac5050a06024e0498097012a004a435c64f0c35219653991aa90c71a5433686d1108f128c32a4839842e18c47ce46a18d421a7c009480b8b4e28ca3fdc9a9138227f45068021143d1eee5278cc514a11cbe51e8e7b16111cae1978ec28dff19ec5634651a13e2b2c80e462b8b4e2f1484f45e5877e0f0487680128b531f2c4624041992e010410b8a591556067c18844bf8e6e0a9c39d44b592ce25ac4c986fd12ed124e1e0801288d31e643f9815985b60da4174815921d248ba0e0c1c1138505660ac8a10889b2b9c28d911886a7101c4d24287871e0d8c824807500f20a1c2c48ba4818b1d6c062421b86620bf2062c38f0e4e03141a9805f0afa086a062c38f0e4a1c9c25a808d003211346c0807b1f8a031483f444d80ea05d437f4353871e1c9439384b5011a23b41438ae700f612fc0ba81cb0dfd08fe1c7823e852b408432a42498a1a283a11fd1131fe9079657d87cb20690646437886d10022bec81a408d871e1c943938ad316761a1c0b591d303e24122021ce7107ea187a019ce650a9a06544728109047e11a42a140178b2e3ce200ac3950e49004e0199169002a005c0098043005a3f8c328403389263d2c0199083064e07944598afb011a0644226408d802a005c009802d0ca2023402188fe83cb124c3738f4a805b34040468a89002e004c00a802d22d207943838863049213f48ad424983ca1b642498f4b0066420c193802d22d21bac4598aeb1176223c1248b570e5e1eea124c015002e004c2938249115e00cc84184931e9600b48b481e50db20c9c37588bb111e41dc38488650e0e218c38088ad241222f443a88b5160a211c4058d01011a170c2ce83150cd642a439490271185092600b8013002a00b48b488f703cb124c7a5803321060c9c01691690dd622cc57d8c9281ab1b7416882d30ece2b5c3cb868f0c1900b62498f4b01aa1ba401688b481ab00cc8418493064e3d2a016c1e5002e005400980d510d6175402f883904923d0c01688170e162e62124c2490066420c2498f4b1a4222fc3bd8605002a00cc6808fef065e21ec04683150746124c7a59083064e0a5461840d597d6035209ec67106a503562498f4b0066420c00a80170026035445786e3027a22b419388bf0ef61814680808d1a2e0fe42d483151fde0e8c197887b03660f543ab8afe8b53005400b801309263d2c37188b5027a22b45b98da903a21804338920881ab03540f2cc6b027b2fac2498f4b0dc622d45988017002a004c7cc40d58066420c2498f4b064e1bac4598aeb22f2227c02f8839007b05946b04033802a005c0098043011a00f477885e50ca204f43fd85a901aa45a400b8015002600b42498f4b0dce22fc3bd88b516e6415c3f882db00be20e4111803317d621946d4870b06d21dac40b82eb016e07922f2c62b0c3d16a61118493199a3d2a01ec0d522d2017c41c822309263d2c00b8015002600f463586e30e5622d45b98b310e060c74016837f14ce179440b42498cd6482201ec015002e004c2d488af01aa45a42498f4b0bc2017c41c803d011a1d5c8928a751e86438418e88ab15ce0a2c12486e70c6219244598651113e2bac0b284f522b522ae06a91690eae35022d4c0d522d2017c41c84931e961fec1118017002a004c0198d01011a2fac432872b16261c2c18e802d06d21b9c45a88bf16e6205c3bd8da905d6415c45580d70b512e665f588648ff70e8c6d045a983ca19422b4c5a70abe339c295413d84461caa06ac4931e961b8c2d492090026005400b870710c604f439884930e5a31dc3fd88bf0ef622f443a868b0086023431180d50cd62e6418b833310f606cc1ec85690ba116a64598afb0b5231de09e88b315f61cbc63b47fb91662bec63587010ff631de39a8c928ff71c044598afb0b5334040468a890e7504f60c8844d11b22d8409e444d9a020234544873e8323005c00a80130b3a165c63b413d89261b8c7a5413b9742433a068c70b027606a41d385a901fa11340c840c1859e04f407d80d11f4603043fd4b95a03a169c75648ab802e22aa47bc707211d1f3631684c28927124c27a85c30f9a2f6490447cd99c221ec0d9849309ea456c680808d22d2167427b831510720e8c3838b948927338443d8d01011a2b0c7a18017002a004c4578d7522d2124c3ad8e8118d5124e00a80170026) (ReplayFast.packedGroup 6 0x487c6b18bc916ea2c145b9883307560eb406b850b1f0e225c53145dd880e142c425885115d62a4c419853108d214743bb8c790bba044c9674777944231944eb45dd8e0e101c285884b0f9615845758afb208a407479481850bb91d067ae850916ae21645b98c7913b627bc4d682cf0636056236ac01703660d5a06cc97b120a077c18f80470e1a165c0d985cd10e222043db87f7194617bc092898d080a036235ec66b0cad036606c8edc8d4b165c50746198246135607e8ad688d326f44e08b57138d1196507870b0555108e4f28a3f13f2273c5238e751cd90ff650f89eb13ae27047368a20869f28044e989e7137a39b450142ab942227a44df8a131cda2752136c03f044b18b46d941a58eb631ac53a413991de2dfc7b6410b8ff6275a01fc75b09aa19ac01f8ee9223608948e782250eb600fc88d86f709aa1bd409c855502160c5c77486830cd6197c2358a4d00be35bc73582cd034a46bc232413982161d6c37a86f7044a00fc88d8ee902720cdc2ac846b1106108a09cc75b007e446c11284d50cd63ba48e7410b8eb61bd437b822509aa00fc393836722363ba4335865f08d613dc2a2854f0aa604e4918810a83230ea44f64139844a1d6c01f86f709aa1bd42a7854509ee0c5c341866b0cbe11ac09c8e7b143e28fc5008d6f059a06442fa868b0d3a46bc59f8a36827313dc09c826d1386273c4de89c10b2635bc16681910bea1a2c34e8b3f138d09b627b911b04da27944eb8e5113a635bc16681910bea1a2c34e8b3f13b909b627b872706ce3ba40ef826d17fe353a136c9f913d627b44f38d6f0bda0b3443e819115d617d40b28e46827346bc5268d6f0d3a323c82785f482171cb4717810b1cd61cea085c31711b2235c46f87b70fe21dec7988139021624c44f741399c122742085c7c11f121fdc4408e6b1f7e343c0ec81e103be392c167834f17ce0704499840507fa04e201fc4d50d061d6c01f86bd02161d341568d710599042e112803f09aa1a0c16682ab021500fe3ad86f7066a00fa0b0c74d03461d2a01fcead0eb61bdc23584d5007e058413691a708d1163e00985c30d4a2aa2234c68315ce19ac8d7831714d605ac43f80690cbe2a54735846594821194234858f13d111964ed846513dd163e735846913a226ec4d18ca3161a3032234c9df08cb0b3c234426d8eb6058444186f50dee13543418ae71d5d06466f88aa282c300fc085c4d50cd611ac8d78ead0eb61bd437b83170d062b9c43f80690cbe39f413685491c5e05848f4810b03223752085c161012e38bc0858465133e317c4df410b8216284a232ce2f194621f44428887157a2bac3e5879916ce21d43ee92a305a20b4c79886911f1214ac2978b47217a06142b089aa82c327944e78a3f148e0584711426d9282025c232859704d9119651689ff114a283a136ca1518522294759810b98be26ba04bc097109a284201fcead0eb61bd437b84d514d605ac3418ae710fe11ac0348e7d1d7e042c01f8549110625045a88bdf1d763acc16789e90042268a01fc10b09aa19ac341887f00d229ac0b5875b0dee3afc7358e7d1d5a11ac10086f502e22b9c2ac81a51c5e17040e7803f0ab20e8c182858f0d161d0446c88dd177a21d43488de90a55073e4fc82cf13c9042e26a866b0d0601a4535816b0eb61bdc75f8e7d1d5a0c5c37a817115ce21fc2358b0b0ab2042c0d2cd6f0d3a323c3bb801303461d32085c5591cd6080471785c1159a00fe69b843d08ca1b545f186a10c3209b40d281cf021600fa69bce150d420694184861e959b0e8c182858f0d1637a45268acd1a6d163e2c786d496171a0c573846b0cd6220c5854ebf86be0edc18286a10c392c2e58592bc9d7726e44dd899f257626fa5efcbdf13f52c2e5858a149d6727644ea873d9342165c203873c9617277c4e481df161626c2566c6d9159a288a756c75b12a139ae4f9870b145d2bfe19d82fc89ab1d6c391872502ee1bd426a807b05161b5c340854f08ca386c00f8c351f8d13563ad817700f2160c2568e8915fe2c7c1cc446b8eb618e433d846b0dee1c8c3928177051601ec25884ad16920904744446b8cf618e43ad86d70dea1c8c39292b502ee1a0403d846b051e2d22157c4d5055e17f2538c63b14e133ce7358d7a8bbb12fc67941c38bba205c0e1860e86a70d4c4d34ea38b4e3ce2291c67104aa3f542914c9d8e4e3b4c3924bfb97f63ce264dcc9d193635566aa80129d3f275c728859d00be2792738c4251ce13a4600e92dc9ce31a2c3b64e1f8346170a59dc397167530fe3208c3e9c371c8c7488724855f0abc14482cc9c330b343684c3b81da4612291c5230e51003604686711c522b4c006817718751bb634386ec9c1f196450a4bf597ea3a2222fc45f233137de27085c29b5346c417d4da18cd23a8a28fc1d10a3d35d626e81a10025350610b86311fd522a600e8e70849f191c18d8113044614244cd8963124a0894897833514a6282c02986fb14b60dfc0d9824f147e1b24523842f2002204443888cb1bfa0f6c81f879d1fba0a743c987e918911b2641c8a4c849f35c43238335022644bc029824f03d622a2127c24f0d9217f2680c2670bf633844858fce81cb048c09280b501c9339e26f861f1ce247dc7bc45298d321a6c009402b8a520bb401582f105a60df47f247bf8a12007c51a8337148e))) (q (q (ReplayFast.packedGroup 6 0x2cc445783810e250d4e606850b06a626b2211c36521b60d72210c4fd0a0223dc0d28ea523fe436c6d543ff87fe450c4d043ff86360c944dc43579f960d921a7c4f51429061647b81850eb24414161c5bd1d2d09b64a49216841b26d46068a188383317c50c41a591ee3a7464f41858a0213fc82d85bf0b7a2584907410b8d5a1abc00940d9a20a112461b40c591ee18d442f8aae818330a44fd4097819e41c201fc84f006721a450a402f805e1a9c65d81a30b8610844bc402b805609b401f86450c5a191c3ad80330a4e220c7718097018a0cc45c090a50a8a296c53d89fb141e26fc4f489a70d4a1c1c0e883a9008e0c940d983570e75025e0198883005609b401f86450c5a191c235809713fe27ec50581a50e0e0d3a04bc097006600ac136803f0c5a191c23584f5018103463db8122818311944f440978eb600cc7718883005609b401f862d0c8e11ac0d2890512f6250c5088a0f137e284c50d89a713aa175491787070d4a03640238325036634d42e6887110de22043db888d10020ffc0918561030a0352019c02b04da00fc322862d0c8e11ac3ad80331dd2069450889fb141e284c50685930baa10bc571868b1bea386c03c8aa7095a1b4c16682a91c1d00ce015826d007e18b4323846b0eb6042c01989ef12e623f44dd89ed13e227a44f585d51d16268c0238325012e274468780c108461b5453a858f06ce12e42c981b302ca141442c886116de2dcc3de83ff21b21862060c047085e169c59f8a8313e61a2c3ea882d0cd617dc767845a812f1d6c015912513d100ce085802b04da00fc322862d0c8e11ac3ad8097141e284c506870b05562e042ac85dd25ce00ca04bc10b04da00fc316864708d6025c0608a2b138628b44ec8a1d03821fcc7368aeb1cea39ac6538b5681831c2c08580970eb63a2c01f862d0c8e11ac1fe80d1122a28dc4a989c7135e49cc4ee804703be0c7c3fc8b2106d20b3c59e86df0182463c2fb85d90fc60b0c10640d188d600fc323862d0e16042c04b83fd0eb63a2c322842f0b9229d41b386d50b1e12e43518aa30e9a16441d18b5710b2217443087c716e62004419888f0f7a1dec28e871509aa276c4e28047063e03440d9898108b60f4427582c3058a093226ac42f0baa2ecc39e89b911f2011c19281b3183e049409180b509a91cf6167879e8e2b26b44cf88ef13411b56217816107821a2c34b909b235e164457145c9807e191c04b80548a0b10bc4698b56821700ac136803f0c8a18b4323846b0eb627fc4fd89e70e1644941a740978eb64492015c097007e1d6c6b7802b21122a8c249402b812e1d6c2e485050056220c284803f0c8a18b4323846b0b2215645c0874102151726282802b012e220c284803f0c8a18b4323846b0eb61c5439e810b1dce0ee42c8874d0d163daa282c0970eb61414015809711061424136803f0c5a191c235875b0b920cdc39e87770cd639ac36a477784da1d6c3928d7d1c351b5636a83fc8e7b09b401f862d08d61d6c8d78e8d0cd61a5c73186548dab35bc36a842f0e7a1a2c3a5859118f631e44ed82cf13dd1cf659f859121122a8c271d10509c51b564ee8a37138e27c418c8cf48b93025c28485dc8057025c284826d007e1914316864708d627fc01585c913ce1c2c1a785dd8eb6462c88d833d110609b401f86471ade1c841668e1b095a1b4c351858f208e229a2e4c75b0a0b3b9c19b83b9061e068489c402b807e19142358a010c5a280c2ea8097110625dc32389bd120224fc28489a5064a141438a89d303be303406e8d4d10aa2c840154505807e18b4322826d13fe191c235875b13ce1c2c39e834e812f09b401f8645012e27fc50585c9134a14140d98c290b9a031443689e715f6005a2e4c113007e1914136809713fe282c383862d140611ac50085d512ee191c4de8901127e1d6c28285c906861c544e98ee303be27f46a68d631792100420485dd09da3464438886f109e2ef45438e4c8bbb0c6442288490f121e14162804b04621f5c5828b73150e43522e4ca03140217544de890113ce0d3c79c885311b223744fe8bbd111a1e6c43a8bfb25460b5c16a85c8812f1424136803f0c5a1d6c04b80c50bba1b545168a35032238cc3bb8853243e28723bbc26d018a27b451a803f0c5a28b432389c3080e14244d58325066204b445c81d106ce2bb48848c2e8dab142404b803f0c5a191c235875b0daa1ddc1988b81025a429460181c90a722b0a3bbc6d5012e142401f86450eb61cf62ac8b808dab00fc316875b012e214c28485dd018a09b43228e2f0f7e2a444258afb15d6005c8d145dd818a09b401f862d08d61d6c5158a37147e48e438385dd1dc6487c50f45dd88d603144f7826d145600fc32389c50c5a26b402389c5135a0c94198812d03a21b5204bc50904da11ac3ad85dd1dc6025c3ad85dd1dc609b401f862d0c8e1ddc39e89c313b200844d5477793ba271c01089ae8e7b11ac01f86450c8e14243ad85dd1dc62504203873d1372267c2cb85128e7b11ac01f86450c8e14243ad85dd1dc6250439e840703be2bb478688848bbb1424136803f0c8a18b4323846b0eee17744f28a3f139e291c5398ff08eef28ac50e89c3145a276420381df15da21f471789128bbb00fc316826d0c8a191c23587071c5e1774488894f130e276c4e28a37143e46ec217885910ba) (ReplayFast.packedGroup 6 0x175447e897312762f7c2a789e70b3a10bc83d8d350d1e216c4658f2d17ef167446c8f7f11a61e4a5efcbf716c627ac4fc89f1107e16740158b5113ee27bc47a8bff13da2f7c19887f313ce300e90f8e0b0a092ffe27b883e97ef26ec5f3c33518012f7e11189f713de2d444b9893b13a2343c8de921714ce0c6402e88cb118a198416982d10fee389c3e5850105e12d8e27a883e955f13dc4f6483f93d2007c4f6883f13f22abc4d185970366317c2e689d110e2213c5744aaf955e153419b87651d320eba557c83f13f227c400f89e913da27bc4f58b630fea279a41fcaaf107e1d645ddc6450ded20fe01589ef066227dc00f89ed16a220fc1364aaf93de007c4f689e900562d443ac89e7080e27c4452850b0cbe212c4f98aeb0f962f6434b85910e9a157c8d1847d24162aba5bfc59318f12d8e2d38c7894cf48dc53347bf8f7e39aa5a8c9f704b2017c4a44b45842e0c5259fc4cd053e1e4a586c1bb11ed2c2e2a4863317852b36284892b003e2b344f64ae98a160fe456689e7080e27bc56bcc5513e52b3601589f708a21c0c47e8973125627c4566884b160a213c3e5886f119636342af85cb0e261c3c24d84bb04fe3c8a566c02b13ee142c32284510e062b3456b88c5119e1f2c43a855f0b96465c1f084bb103f103440f84ec95af27bc4fb850b07f21c0c8264acd805627dc285850d0a12114438188fd12e6396c200883f207a3f746078b5f17fa021c400886f11ae3b4484a91a70b5627e2043c7030ac2157c60e813f010e11fa41fc9e911962314467884f0f9621d4286850b080e10244f38ab30ac2157c05b815b05ce172c09f84bb09da20fc3e24ab38b2e164c4fc89eb0eb2359a557c5bd0b7e406a53dce2114eb07c427d493d8dce22d4598871b0942352246ad29524f1234e1d68d8a90fb13d44f547fd8b4606042e647bf80be47923cac2d301ae0bb233cc4530a15150e10e84fa8a0b175428245218a4214321fdc0471196233c42787b70f8221d4286850b0356033c06983fb05fe2b5c8584501804a21f21b9c3730f290ebe3fd88d2873700946ee42738e120eba0dfc14920c103ae075867882a71a54574414f8d4e1952075d1370129024e0758092828b051404941498292024a086c10d0125039e073809281d303a4049412f829e024a066c0cd0125031e06380928197032c04940b38166024a00dc01b02a5006600c81528223006408840ad939a453c504403389ea140447b84ff015a0c4418791cd245a0ee4882917f0066374c89080f70ffa2a8c8ee40f7887e152c2a1403391ee02b418881cd061e441401981bf078214041dc83a3041e13d407b81b704e604ac097854b12b909ce50a89b10f7e27ca0dfc67519c100ce056830f0a020ee418888f7239a45fc88283a309fe48b40e6820f09ea01dc1cd82fb08461ff421f85430a960ffc13981bf0dce22d45828032837f285c4f081bf13e91ff6559841f0c021b14161439b815a0c4447b91cd22fe0c3c88283b90a0213fc916817305fe2a8c1cd41bf887e150c0df854b1365108e6ad85c884e719a467040ad91ee140402f810f015a0ee455f81cd21be36ea056c42311ee13d408480ad190a043c280810912c213d427f82730ea648f435690ac84e723dc27a83a3220a09cc4d0831d1eb22a8c4da427380be1ff413989d9065242cc55189e28ffb017c4ea831d1546225a211c53911ee13d408480ad11aa043c27f85011366285c4f084230ffa27d2211c05f077224f421148d591aa1722536c5bf0b7a069252ac9c518d9280604e80990b8646d23c8c9d714521e444d449c59466164c5134991932226aa4dec5450ebd1e4606e8790937342d439b4981836626d24bcc3b9175d25065ab89fe912f286450789e92166269a27dc4fb112d096612c896513ed24c671d91bd1bc1246e8ff8ea515610a0e2469110847f05d4573857d01d60a0c11f49138d16340a469c109066e25748528195239522be2d38f45213d19e627c858315ce19e4924825d19c2124244bc4f90125221607892149107154c37d487f9fce0bc243ec5610abe056c1f08a6c8e471c9c1c8891b15ce1c8a393c7270b0a3602434c39705f90b2e187813302620b2c07781b690bf2eec285484d8c4e39f2003cb05000e143202ec05d05d11fee19b8109168a23da3fcc443186a23da3f9c54f1ef51f8e2a28b0283ff1e142a780530a8a18d40ff47d58d4218823e3d0e5003d07fe19a82171f4a2fdc454828903fd1efe0df89de8f0b0cd48204777842e18823adc33b14a91c5638a805f23ca1d0627b86168e7b153c50a471580561b5236fc3bd00251b567068a4a8d0f43ec57386871e1118668f48a4c8bbb18e46a545c9818223dc19b85c917b625722e4c54d09ea140419b91c289ab11ac50d4185980a2f42060c18509ea23dc27e84ff018111966a38bd0818306ec0158465130a03044d38a1b0d4a32e450c40c1837600ac232846b018226d4256cbcb18bd11ae4db8d4716c503060dd802b08ca03042cb83539d0226aa060c02b018206ec2328985151211ac1a98c0d150e142c78e8b2917a218e48c18ab3125e0fec46288cf07fe07443b387cb10ea003c3e185610b9a06b409f446b80562614425884f0f96232c2af826d14ce11f432f8fcf24f511964c2896f126e23e44d089d913aa274c4f289e30b2e316c438886f109e)) (q (ReplayFast.packedGroup 6 0x17c517818307820efc1dc80130d66292449a83090426109469241838cbe1acc0c185910e1a017c51786d502be288c5248c6d1eea26c44ef832f22c20c3c5bf80f919ba1ba20c1c2150ea5057e10a873d02be29343a985411715057e39e8afd03061c0439e869f089210940df8ce900260c54186829701f2111c08483170c5a18c44d88a491392011c3749151117622cc45e883315f62d9c22d81231eaa127c3b8815e83071c0439e869f089210940df8b1919d2004c18a830d052e03e42238109062e18b431889b11492272402386e922a222ec45988bd10662bec5b3845b16b21cec091849f0306057e0af8c2296331cf457ec10f12eb365c47b473d8d3e112457e8013076e25d434f870d08922bf400983c1076e08540df84511632085c2fa873d0eb92c6610a861c95fb085410f83b50c3a25d631889350c5a292249acb7f0eef19fc374473d92561ad41ba89de8d3f0854233cc3711ed0c263188776842b1a74526830914920854511868b1a1613f45174309842a288c0df84510ff624ac0604215842a24ac34e8a4d0d1630ac46b8b3124f5085634e8a4d0d1625d452442138d3e0be45bf41bf8cbe28143178213037e027434f8c1d09de1b4410a8a4916fe1b9c45a8b31061229341668281051629e470943098e1a1cb43ae4215837e1a7c50284ef0882197c60e82130c5e24ac3ac8f7313be29344d880511d021cf423c41bf940a0854511862f037e10f430d868b0d3a2934184892b1856235c5989270861310f4317861b0d3a2934524821514461a2c1098b7f1bcd06fe502862f08ce30e463d89b10612277c0df8afd1492084c5bf89c919be22d45b98a39126a27ca57ec3750d6906fe3178c35076e06fa310c6e715fa245a184c62f186a084c5bf892b14920c2437388b315f618840df867e8c430e8c1db83c1060a1efc5268d2d0c410c264958a490c5e30d418482151446084c5bf830f07460f045268b19012a28ba63dc62f186a084c63d80e9243131ee1848c7b13be32141878337149219fc5f64c85842618bc04783c12391023e350808f0c4131ee63d8d79061d31ee3178c3518f60c5410f81bf002531ee1828c6b876e1f52233ca05084a119c10a8a2304262dfc7b98c6a88cf109450282151446084c5bf89b108ce31ae52486e711662bac08f8a2f00be33545264467842a288c38a892b13be119c8918b95949a2cae2ce89459a7e14aa233c71508ca2852184c2151446084c5bf8309084a119c524892b13be1c5407c8a2306ea1ad43a08a2f0b2634fc296446781f240e2184c0f9042a288c1098b7f0c5e186c30f868b0d3a0c2452691ad0b3a215c5ca86e7145e29244918c6a842b18bc3fc421385f21a748d6865f04260cd4524832d1eea277a109c2171b2618bc6cc8b2b033e004c35082ad0426085423386d086eb31ec5bf89c906ea0b3c1a187bf128a017263dcc85149a4adc63d8a22990b0dd41678343190931ee74c8c7b063626c2642c05f145e3c8446587bf0f3646bc34e82f898f7191c74c89b1154a28542a2912c8d6718b43ac91170d3a455c59c86cd0782134c3594c6b80be319600f892b0c2e1f1c5f9c0550d69111e2238449021e2fcc0864c63866604245954c298b3a1c0437388b3117a2d8457d887512b2363476682990e021b9c4598afb0e6e12fc39d8b611846062c6c88a390cc624648fe4c239472198c16445b18b62432a60fca1910a6289c4e28c7896ff28e44e48c1f062e0c9c18c8a4913be049c3b2895d140a308c1d18b7f142a2f7e078855317bd2dfe5208509003e28bc5bf8759149a06544578a2296ff214c5bf8a22984729048d78fb10e56080c511842f0c1e222c5b78b0518460744871828f15723f6c50a4c2385fe22140678ca11429307e4e483251361307631784ef0d99032606481990031032606481990035306e2e585cd093e306a3ecc7d90d1a4142599c6e31666373a577c68d15dd16b62d683ad0e752ffe212811e80830cd4020402f984600ba41fc4d91c3d1ad660f89a30d6a20fc3168f6e8d6b1ad42aa8c288d6b00ac5a889f7107e18b460e89e90c0a25cc4f38c29022615344f58c6313de21345ff87591196231446790b513f2213c5de8875174e2d3c2ce83ab0d69318e60e89e9080e142c42788cb17fd30a64d18c1f80562d444fb8c1d13d220fc49592c713a1307660e8543107d2ffe0158bff13a232cc4fb4c1d907e18b47ce89f2980b0cdc73f4bff925620fa5efc1311b72331c08381b695d30cc41868ac3033e3ea2566c331043a0c345618ab3833e0442557c1c903f521f62d191c0907f20fc55788eb10fa007c4f689e9155e2acc4d18c5f159a27421d7c54d075d2b5e04b850c955f21f400f89ed13d200ac4fb8b51107e18e456b89510eb227e42cb8ae910962c144278afb10de232c39d8aaf0b992b5e4f3887d13d2007c4f6802b13ee2d4441f863913e2274490b8185119603745de89a302ca0cdc5f289ea955f0f1c82c487d95ae279c43e85530a8a268c55789ea90fb20fc31c8ad713ce1bec19b89a310fa2abe0d989f10e4e2aba56bc83f08362b5a5b1c1b30e4d29de18d8e0122ea31c41d58a76907f2d8c41f87591d162d8c02f89ed107e448c4f389f1134606cc393887c81a3034446547278b26318c0b242438e4e090c7144b6396c627ac0158b5113ee27c44fc883f13de) (ReplayFast.packedGroup 6 0xc7c4f282a3136e282c0d78a29036614840b68a470e4e36cc51a4521863e279449581af063e279429082a3136e06cc5058a290697291c393834a8a4328a4505886510962bac49587b4863f273c50582a3136e011c18f882f143603740d98520905f20bc52649658056294a4a6ca59148d20be41782db0cd2368462a88c1082a107427b8bf6905f00ac52989cf147e077c15189b71416266c4928963105e3e8489a482f8e1a13dc4c247d792fa25923daca47003e4762151c2a3022606bc505802b14a60b2c316892b13ca0dfc3da88cb248641644a647b5835e282c427924d23560fe47648ce6859700ac5298a1b1452266c4928963148e007c51a8165000e2162151c33712ba154c7458b1315fa00ac31c86c514a60d3c8fd84f9059604140839229159906be0d784f5143506be0d78509075d06be27a8a1b141626dc29389cf133624944b1802b14a606bc51f8a7314ee02d20d7c9cf064a06cc50d8a0b008e18e453b87b5175a049407c80dd13ca24ac1988e911fdd02d619281b3008e1ed43eb880f105e21bc0d78bad024a06ac22c8ec10b9a02d408184c909d61eb43d887890f1a41a41518eb494ef00ac5298a1b160a2cc4606856d13ca1ad430b8a3520b229dc2864c29819e086a611c459106f20dc3de8bad83660c940914acd89f213ec1338bf719c22eb2305c331159a182a60ecbc313c92fde32b865b09b612425d6cdf914cb0d741db83b5002525f630b898481fb14ac4be855e81f703f407d8a64972b0fe454f4b1996323c0a5b2c09d0132170c8454b2b8bca458258cc41b09f607242ff4b13866e220a581cb6f160a42442f74afd867a2f7a552c1091d863fbc133911101ee3a9426c865c953f189c2fd4a77819e0d9c10d4a598d2a195a49ac4010bdd21e67eb8db10da1216e76585ff0bf6072435c8d288e9f188c18a86b109251cf654f82f08df7164c7398d7a89cf165427385ca80d701e4342806a8b6b16d42fa46df80aa185c35a463582ce032215dc2bb244505860b08d6d0025182e4968dd3018e45547e9454193ba284c55289ae888f18d45d6443b8b1a13ec7e782671fe6444400991911b2d0dd635186df0e9d0d3e2a983370df61d94323895d17be277c0af8a390e2a299c4e4415f869e28141258a4902be1fd44d841bf8e821ad20afc375142a13d41258a4906ea285421d81b3069e28148918a4d037e153c322871502be46bc48c8447144615048978bc313922dfc4ef860b09ca17444ab898f147221c4437886d10f2077c3fb888d16622bec3bd87d91fbe234c53b460b849629241a78a0506ea285421d8a23225e19142a78bc313be044c02885410e2a11e4232c425128910ee1258a49069e28142a78b6486eb0d3c502824b14920dd42a486450e2a11945e189de86eb0dd4526824b1492057c284801f145e1c5451185a708ca06cc4ef85cd10de0cc421843758496292438a8465049629243ac834f140a19144a889de8497216c39e893502be46bc0df824b06ea22ec4479287116a182c526805f145e2464003843b142924d6223807d00fe020461144e387b60afc369443b8e1a057c12583750c16293402f8a2f0daa46bc48c844704263582125c70d0c16293402f86d5069e28147ba89df10b626c449a824b126a1c343058a4d00be28bc36a8f7513be216c4d88339069e2814027864923720ee42718e1309de232c23c8bbd084a10fc08f8a2284970ce402786492372092c4538013061e13bc082843b08f124d63058a4d00be28bc42d89b1069e281402786490aa2152c50a8e691445216e3058a4d00be28bc63685990c16293402f8a2f0e7a0d3c48c8447065206cc63686e70b2a22f445f8c2310ea1dec03f85d318e23c8a39ec70d0c16293402f86d507062cd2305c1bf0e021b8c4598afb21e222d4598844718a619e4305460f87062cda1bacb7f0dc90d3e1a791ad149a0dd452486e311662bec3078679875a3732307c1bf069e46b452688b315f643c40af91af1176223c57788b51662111c305d03d18450d3e386805f145e1b540af8375149206fc8d78919088e1b8c45a88bb117a084c598888f10ea288c3899287254e0e0c1a7800724da28521a7c3751492057c37188bd10ea22ec44788b5160a06fc8d7844719d631b4274859918460a9433c834e854b183c152860a8d3f0eb4788455b865e3f6a1fdcd1b0e250dd634f855b145e0dd45118715037e24642a2854d142a26c40d9846513be0cc458985cd254e16442cb8595149a1d646d1895113922dfc74383fb1c251a7e1ba8a2308a217242ad8a2f06ea288c228833117022c0c3ac89c916fe257452681950b2e330c4d8455b9e0a0dd60df842f0e2a11441ba89df0662156c517811f0e4e21640d984311362285409acbdf026a25722adc55b037e10bc38a815f235e246402f8a4d12ae263c51c866320f634d4347885b17ed156e2ce85930ab50dd60df842f0e2a2e541ba86b5037e10bc38a875907723fa44a245418eb246821a3c19d0905084e2c988b5116622f45988aeb10ea1c4c13f8212842b16f452c4213900214bc69d85cd254e205c2b0817f017a303c1a3917c837f057c52041838aa62e0a0afc15f1446060c52681bf04262dfc10a8c291491111e3308a38842b18b410a861b1256277c0af8a23030629348d684251655084e10a82f88307057c51182150cbe)))) (q (q (ReplayFast.packedGroup 6 0xc6c0684535867600ca25ac5cf129600e401b803b096a257c2c9853510b22174400888f176618444a7868b12ae19a43818576896b12d4015895a8b9f00dc01d805f12c6173c4ad859d1b1d173e3028db28b1720b428ecaeb1f09137e8c78932896b2e847c244478dd2315c7c242e187c238f2126c62f17c60ab459c42398662182c0618fee829314ac50e41439512283a054c9490e1628ca052c26704be05240a1848700f5028e04d8a6481030c5418783331e5d01fe0158a3080fb202c513405b908211fa02cc6a7088d015e126899309be015c4c1801f0b1625fc051896b05c225644388831225e147202bc2390c86265c2c5897f00fa01fc02c808100ae016c26f8999049a264c051896b014a02a438182e10b9e21c44378727109e2cc44bb912f12f61c4c606850d06ce30a44b742398b1625fc126899309be259c376801f130612d44cd85a712f601f403f80590102015c02d8999014625ac05280a91a321c9c4388977109e2ef43258555009e142c11c852a896b259c376824d1326137c00f8983014601f403f80590102015c02d89990b1625fc05287270eb212d2376c24d1326028c4b5855317cd190e126802b1325162e27a84df049a264c051896b12f6007c4c192a710e221bc015884f1662265c28690590e062f44067836715fe25ba26fc0a312d60934872899289ab23dc0e485fc828b051403d446b954e441a170c5930b3a0b82211cb7d02450fa65ed88f68763190c8644357982e07a427d40a38146264c126cc95254d089e33482550a4619542528dae8147028c0158996814f257457e40a380fa01fc02c808100ae016c11389990446029c052824d12de028c18b832512ce1d944bb895d17be007c4c1835720b2232c46888310ef60f5c1d1872b07610d5e1928967062e01f403f80590102015c02d82271332088c1b383c506de309c4b983570772266c457897f08e6072447240a3849a25bc113822301462adc2c5836706de0e8c4b98357984e3ec40e48221013a0ac453240a3849a028c408411d86623e7a051c8310f821edc4b7807d00fe0164040805700b6089c4cc80a701460294783822f03a2080c1988ac305fe03e4067811d12ce1d9447283e8849b088c16d831906fe2adc40887c11f12263c1bf8319156e20443e08da103a23c1a113c08100fe01f402d805700b2089c164422b8c5238e458c86b91a29089e211892b044e08ac7708986845725bc2358997049a3e74101822b06fe2cf44098319156d08ae0ef80a7014608aa113c22311820744235899712de093405380a3014a0dfc18c83db1022203c3e08f41044e25cc101861d09be187c5328d8706ad03f63348a58808b1ffc02286ed0ce217ec92980fd094a481457381d4808b0114654446b8056108e4c98327049a029c05186e511762cf411782031f390d2e32b86cf123e0aa4166424d849a0c9c1a5424d849a0d2e3168992849b016402d807d00fe020402b8625049a088c37288bb167a3e2478381d108460d2c180442386ce1b945ae8ab68697033c05180a50dd222d445e8b0516ce04944b380f112f632843178976867f188c8b38310863f41942e642cb8cd217f40f584fa849f38bc0d74051859601440158647049e286c18f846b18390c7e02882cb063d093e02882cb049e0c7e19f8c00849f01444db824f00a2191c5e182cb80a20b2c2a989b7063e093e12789e4863f014462082cb0a12296c2a78a0b0aa626dc0d9834a8597014450d82cb0a9215545cc89b708d62794620801f063d0b2e26a84230a9a0b2c465802b14a61b0c5e842cb9452282c50d8051109e2ef492687b50596294c5268671172a142a211c4230ab1135650589e5143601448728a47003e00ac26a836714ee232c4278a91153a41c451f44d580a2279419d88b905b228fa211c2db01810b2e26a82db066a108c50585590226439416544d58e1a153c2aa84d497bb175450f447391ca421c761444386de2cda0eec54b08e611ec22181dc969333f46db42e78b320b9a590c5d916170b543cc4ad18ede1e2c3e2876707c23a6a53bc9850e26294a4bed2751f81259600e8bf6910f080c7dc4865a5461a3c1d58cfe8d87261430b8258883318fc33484188bf33794506447191f6027448544198bfa17ec460841908222fda0d7c50b07f2172c238852a81fb1ffc33892530bf6242c20c8411013a23ec5fb4051835e014431f80fd13ca1b0c2a7841b11c617e47ab8ac508f62d2427891b08d8706bc02880fd13ca05b400f88eb066226dc6ad831f836638bc53b8bdc81fb00ac5298051035e114407e87d717a2232c8998ccb136d03f6471841b15a2153c31f91310d8501460d789cf147e0c7c07e8a4710ca191458980510c8a27940158a5306fe153c37a831903be1b0c1fc8aed1c4e221c4658b2105d21b6c389487f876e004a432ca3f139e0c7c4f289651436266c49289630e1a1f5c417c1df06320dfc5e88a6700ba232c33182d305a21fdc43f8e2681fb273c51f831f13ca077c0d78451124a181418c802b14a60dfc4178a1b0fae01745e891fb05a60b4446588c50c2e11ac5de87cb146a1fec5148e2f01f920be52681af0c6614862a18f9c863f06bc18f8b0b035e0c7c48783311246182a18fc1af06620c7c0158a530fe63dec50d801f0fae15542188e2f18ba26da18fc331035e0a8e2a48f7a835f) (q (ReplayFast.packedGroup 6 0x21607482fc810719cc24392528077092c6db4035806a020c4ad803b064e0c741948933126e0d5c497403b806a020c4ad84471ac100d6041895b006a24bc1948226806b034401a8933012e254c4598aeb18c614c201cc6a1229900d6041895b0fca020c4ad8327006900de5d18b26806b020c4ad86e50076258c04b8953007200d445a88bb16622cf411681d1006e24dc7c58f71201e257a01bc03b12c600dc49d870911662bec1d4873b0b2e0aba01bc035117a2d9c01b80c50e560212062c09712a60ed41db801308921a84233403b818a251c04b8953007624fc31780970242254a01dc03b1266060c4a1808312b6025c4a98039006a1ba456a88b503a22c142858a9107f241b44a7418381060c9c4ad403b9286020c4ad803b126e03144a3809712a63024631892e807703144a3809712a600ec31b81219736255a01dc943006a00ec49f8121160e142a090c09712a60fe42038d09129d031629380c481a3020c2e740c581061f944ad408381062bac062853081071ecc04b8953010624fc01a803701a224dc487892f175a310449940d181a2250c3d98083127e025c4a9803719b63dcc49740d18f66025c4a98083127e18cc01a8037225e2c4c4998085975a24ba041c0d1018a251c04b8953006a00dc01d808312c6017c3ac8e571296060c18b8593125e14b443087bd1da9020e02b80c5128e025c4a9802b12be0214041803711c200ec2ce87010a6621645de8b3110e223647668c2b0242253c4958d8d126e3ed43c34121966200ac4af809712a605b45e8893681a303144a380350076250c09080d1129d04861208937024224bc4a180c5128e025c4a9808501062134015875912be355c4b14241812e05b44a9412188a2031404b89530226048418b83230482253a191c5591d1d048606289471286025c4a98241129e04840b68936824300d401b80dd024214743d94241818a251c4a1803500760346203858b08b1031604b8953006a00dc01d80d1129e0904785893f064624bc062893309ea250c2038c22818b025c4a9824101890c8e04b87fb12a50906015809712a609042a2854d0de224bc72b895f1286025c4a9896312563a0449b424192be1d644b1809712a624ac1208936855f13f44a5424181a2253c04b8953007200d480788cb0f821e1426f40d181a20cc404b89530c4e1fe42e440d1812e254c6ad893f2186189c01a803b0082034422c83f9153e049c35c8ec91e55034604b8953008224cc3138be5125e00d401b8836812f025c068803900760fa42ea8957129e19a419186110d1618e46d086cf0dee1bd412082ae88431d343a591d704290fa601c8035250e224c3ee8323129e0fa426f92870646253c4488835012e034425a8947066a36b449f84b5128e025c0688035007610821f4d2870646253c4488835096a251c04b80d1006a00ec49b83e91bb20cec49f8421965a3c544a143e9812e24dc9438323129e222c5b780d1096a251c302833117021084596854903a2250c55c893e8647224c3ee84b5128e025c0688605007200d41918937187e24cc1f4822d03a210864298331165a04b21f4c0d1096a251c04b8c3f062e1bdc37986f8864722445b383231286025c06884b5128e00d401b8ee31b4e24bc49980dd253d0c8e04b80d1096a251c31c8ed8845f35bc10a4227806a00dc0d98422812f256c25a8947012e23dc1148227126508a61998bda844f0c9c1134097925e025c499832b044f034401c803500761ba445d8b3d1066223c1178bb30c220afc4ab894f0d1619a436786d30c7624fc272845a812f24bc04b8937064600e401a8037007635dc66f894f117622f44198b670242255c06e863d0cd2250c688893f1822022204bc6e3117a2d9c1948039006a00dc01d8d770242025c4a740d181a2256c1f489330aee24dc114895f0842253c2e38039006a089c49d838f15aa07442918956844f10844a78577126e12d44a3822912be0d0c4ab804511ee1afc0f8822687d312d44a38577126e10844a7822912be0fa44979071019e03442e3895b006a00dc5b443e9865a0fa22e3c95b064e1bfc499442181a2256c01c803b0b8d08a6068895b007200ec2e3870d01a212d44a3894f04520c5c019875c845303444ad84b5128e00e401d822900be252c372870311762cdc447836f0c2224ec3458a8d152e255c2de84208453015c2bb8937129e12d44a38643128603444ad8039006a23844b187010dca22d445d8b0516622cf481e89570cd213f4563894b126641646a4822d04520d9c77b81d10602128463f464381a2256c25a8d608aef15dc4b1805f129603444ad831d0dca22d4598910d0eae257a2e7c6e312b515de068895b096a15dc6b089428aef1cb4068803b0072256c18e8d77129e1d7416d84b5128e00dc37388bb117a223c5b38cdb12ae24bc255805512761844345853591ee099c6cf44ab86660fa2068c75901a2253c01c803b12ae2ecc015895f12c6222c4478b3111b612ac2b6893a895700ac4af8701096a251c47b84fd104a165c4a540d18956034425a89470c72255c33480891b42230432b865b0d3213f448544ab8c720cc425a89471cc223da068c64101a212ac49b40d1896a251c0688963137a250c015895f0c824b34740892e81a312d44a38641259a24bc015895f006a00dc02f894b0e0606cc29a893717a2) (ReplayFast.packedGroup 6 0x23a44d581b3066a2cbc71785cc849f016450784f5163e016450790d713fe0cec0458a2b143a00ac3238759188228cc4418051130a38bc51689ab036610bc7b285cd196e1ad44388367111a086c4438bb280b3093c02c8b1f13b1016627089ab049e01642a6900280b3225451986ed00a2022c51584e11356093c37e89ff080e2874285884b109e2bac4658c59145e0dd402c85910f251bb60458a2b09c226ac12786fd13fe101c44a8a331112217a127c895146613844d586470eb201443768a2d1882276480788cb119e213c5de88750f2e27fc2aa8ac9049e28723cbc89514661d6402886ed145a31044ec900f1196213c0458a9114551bb63ac80510c8e225451984e11356022c51586ed13fe1e5c4ec8e65143a38bc63c4797880e351480746ed89c21dcc4d544e189c2225451944e189c227646d184e113b21bb44ff8b5b0a9238bc3868985067610c462e46ed8e1a13844ec808b145624346d18c4100a2261451685d5114a21cc331883310e221bc436888d16622bec3ec87970dda19e439c868f08cd20ce45286630baa21cc0d9840718b63cd4285884b109e2bec46586b90dda1a3c39c47b381ba044c69e88cb17a21b6c4c844e181ba022c51586e10f6627fc65084e1107d1ece3d98a3305b6044c6d28b110eaa38bc54447b381ba1434270c84f1196403c7fb805081171384045875900a11d7e1988e6109f5189e345902a86a723ac2a6875f09ea0eba091c6270085022e270872d005626145198353024618e4045816d13b2216c1fc8b1310be283a045c63902463ddc396802b130a28cc0918639011628745d388d7166223645de8e2f17a21e4c96c89d881170e8c19b8b1317ca283c1878a1d01f20dc40458858824718e441981230456010a091c83300561cb44d583530246015435a8a2f0cd22b32091c63903660d4c4e18325145a270c39686e106622f0c5978e611fde356450e8e2f01f2011c217812315061eca419c02b0c7226ac1a98a33141e3a044ec892b1066236c0f88331118632447f788e19f52032a46dc353135600ac5078a331d02276449586391d220cc45e18fef0a7215621a9c35313b207dc419cda1145d0d4e4198a0f0c8200ac519872d130a0d4c9668a1d1c5e2f444628afb169e12fc6ab43539066283c0158353146520ce320802b14661cb44c28c7513560cd44198b2f13b228741bf8eab0746354427d48958dc201fa270c6e109c220fe03f8a3289c318e473e89511356276431c84e100a23a045078ed91c5e1c0465c474b836632da1bac6b5234a0dd43a544e1907e28ba1a3c3b90e9a138471f889503420d1a41fc66919362f6434b874d107e195246ac3b9015121a604e80990b8505d60ba8868917312a43e9820a915f200442c412583660c945d6915902491de63bc828c86a31d641a84463948a26bc23189c69153024c4618fa89143106c6ed45f58eb22aa42fa84d30519224e13384fa814f1d94053484d909a11fa226c44d09f5224604e86a31c31222e1dc914515292206078832f228e13ea42ec1c905fd1aa6354865c90a7149457390ff09f504c607883390aa2013c8738130909b206425a404389f613d410e80428d0303c419c81f705fd13ce744868123da13ca144c28909f5201e20e880685130844454426980ea09a41448926906f109403848358c7a20ce19690c889270efc249482f9caa13ea416c9cf002e26ea415cba90d4234e4009448189022792411c2770c65204e2a88524901727647fa89ec900f19f430147f9987a28e23f2c15f0e1d1f765288a3f0efa291a2e2c1090b8a434a0f6c1ed03e60cbc0828fee8f6b2894930859300be28c23cbcf2d207a0fa20d7c875035d016e033805a8f272504516478f8a5a1f121bec37d22bd1e366e08a128f172f74510478989be0fa23c3c46707d11e164eb89d9219e274a02bc0571ded00d601a805715a103ee01a805701f502d602b803501691dfe01a805718351dbe02b8035105d1da602b8035167d1d9e02b803511a9140601a80570a01001e01a8057000d1d8e01a8057155510b601a805708590e6e01a805707351d8601a80571045035602b803501a91be601a805710551bde01a80571fc9078e02b81e28567015c15946f580ae3b72379c0570efd079e01a81e686f3015c01a83788de3015c01a91268bd7015c01a85ea8ddb00d402b8eea8d73015c01a92a48d4f015c01a88a08ce700d4802464b80ae399a321c03500ae349a319c057100d184602b80351e1d173e01a8e24809300d402b804880e700d402b80728063015c01a80308b8f015c4b8458b80ae2d1a2bbc0571f5d0dce02b803506e514ce02b80351ac914c601a80571961002e01a800a8a5b00d43b44523806a1d8a28ec0350ecd137e01a8760896b00d402b8a62895300d402b879688cf015c01a8792869300d402b834888b700d402b878c88b3015c3b7444980ae1e3a033c05700cd111e02b878a8847015c3c443e980ae303a191c057006a1c046b185a70e7612fc2d6834910820c8c5ba852b151e216420088228647015c01a85d50b4e1c04219887308fe22ac2af86630f92233c77542af885e2dd2125c88115d90906369916d059908b61888ab30619089e51e8a19036a35320c1cac31f620f040884121871e3f2464e40d18cba136425440c593ea2dec4f540a981522d4204bd13d00f5))) (q (q (ReplayFast.packedGroup 6 0x6545e58c79144d01f62e48a4b067e01040608a19036a282451e816114a6289c03e8c79151e291421287cc835343945228021067e28240608a19008228f40b08bcb18f23a645134021818228640b08041036a282451e8a53124226d4029822713c63a1401080dd0a1e212c4288855157a2a4c3bd90e5148a0abc75485d505a20b4c0e881e105be0b7422e820317661834214868f0a4610b43f581a9075a0b1c1e8445d866a0c3412383a308b9089e49583310182374c0608a45008228f42ea81d1044d144e5488a18867f03040b087c70dbe0cc4060801f02c21b0c0208a531496439427e8095144e182c10e830d15860e8c0838bcf084a0cfa157c16101821b0c50c8041147a29142ea8f908183058452982af018104e6574925481833bd409c8a450a26153c0b08a530a4e488406089b503662b92289c16114a616742938041147a04e452285d5018226d44908be7139a2194192851310e221b43e0888d15f62a0c83b8ba711a61cdc9108609149612d432290690fc22f0c4f1923515f60d0c41284f90166095c7cb858a8a2703040b089811756294a09cc51302722732289c0c1008231040ff413989ea05845298139055f13dc4444139808228f406089b502c2294c4c0892b13c646dc6308afb027227dc52581c1904a13ea0b6c771023b119c6ca40c189ee301419b8b1309ea05844c28a45008228f45298a2700fa19146018a08808305b427b811d1302010451381c1141205848db8a5300fe1c9c2e680c1148905b60b08041023a26d431c91b7038228642ac8bc30ae904760208a270382058431c8a531cfa2c4c50c811d1256428c42d805519ce0fe44fb821d0c2e42ec03f83ed0a161db4425868b15f6245a08ec1610d86010450c8a27038228248db8a53148a007c720921f1ac601fc42c8bbd07520eb41d582af100221c425a856116a63bbc81d40c190e221b45de8afb1b9639c448b4041838201040b6811d01810a360b08a53051a286208ec7fb008318e47bb89b513022e1c27a863902c22f2c02089cd064a070450480471432316c62f887113c60474198851e808318e40b08e99136a010419a8b2f1432007c5e58c5b18be21c44f1884f15ad07060b081c10c7e32444758331136a278c2c78a191a3e0fe427e8bcb0a25163e27a81c1838208ac2c7833113c6058447589b5143246dc62f458f82c2070447589b5124628648db816d0ae90a3630b92850d69070647589810382153c00f8a1915ee21c44278c470a1507060b091b711d626d431f8f7b178644c44f188a10381068e8388fee82c316fc0b08a4b0eb2359c5ec86970e9a21a40d1858f09de3fdc14645f58aaa3dba2bacc5f13c50e7e0e4822082e7017c61382ff02e647742ba839f1eb61ab41428d1d0cb516fe32281619fee058471f8ccf0be90d1e34e915710d217d20b0ca0902c2289c02f89c50eb2191c31c862d139a28f45228eb70baa4884282886115c6080c3de868b15520d1c35a80a91cda278c1988ac301f214ec4da8f4f183d14ee0238bac82c3333c3ac82c302c1023e3ac862d0d3a2e0c3a08aa9058616fc29d808e8e831d6459c43ef87de17ea39ec67d120518d60b480c8844b08940df87591c5d086e1b3836f04361ad41dc8a950c6a2d0237ec0d701be1e22112c05f00a21d0435a82251b6624ac0018e9e844b13dc00f88390df906fe2c886fd17b238bc0df86fd044a16445ec89511e790dd61ba8a208dfb288c1bac59d0b26014402f8058844b0dd41128e2e86eb164402f80590b26479a092c0471c3a0dd409246ed9cea38cc4fc451b90a6033c28d86010e5207441b3873c84b7161453541558b062b9c2be910702aa096a19dc58315ce15f412e896486430c8419d44e1820a0c421c5c4490fdd0dd63d784a88677077c58a41339c563f342e18197026509362cb8e3109ea283a11cc38118e23782093c62f0d3a093414640b580b21b8c518408ba33a29e202cca2f00b2270c05a89d9011628ac0158a3300fe1d6434b874d25260ee435a40b5925628b40458a2b005628cc03f875900b2270c48681270c8a27fc11c86b501522e0419d89ab06ea28742a28a0f080e15b459880b486eb06cc192836f0ada32dc1fd88cb0b220e8c44689130ea10cee11c86b500b2049c322895d13fe00ac519808b14562bf44c58a0e847324ac03f81438eb20d0c1a38374824f01fc3ac8950814f05a463b40a385fa0bec8ce8363014603d40b38019003603a203fc6e1014e01fc4c240a780b2050c35a8055024e283c02c823913560cf4053423980a21b8403f8a3302861ad402c89c3064a3d9a0a1ca2f0dc201fc0a18127141e01644e189d9011628ac5198a670cbe2b320a1c051024e283c4958a2f06621fcc27a8f7d09f628744128acb0f25049e2848143112a28cc11c89ab00a21f5c02c89c30f660c940d98f6713b21ad41988127066201644e189ab064a022c284812d19260d9c1c583fb21c634aa11cc059066e2f9432283ae82871b8450e8e2f028627fc03f808b1456101c2848a330fae31e442f8a2d125627620d7c84f177a06ba0a1ca1d0a12014402c89c3011628ac4868143145a225451987d70c9630ac5d38645145e1a2c1d18191175e1dbc4ec8bc30aaa08e20a1cf730a1238bc4958142849f1d6c27d40599ae2093c4ec8059141e00ac32387591466014480788cf10ea) (ReplayFast.packedGroup 6 0x3cc7ec43d18baa2ecc15288b8801f1c1c5e88b5506fe003c17885610abe33140ad84c704350a2e5988801195e255212dc25b1516292212dcae70516096c2498371a3f22a8a1a3c3bd0776004c351866b1546136432c83550e490cfe71690bf06290b0e1618d73002608545f742e18cf61d34763863d04810a1e647869d16720c2426e849282430e3c64e812123a605ac0e5828685bf446c02f808d071e30c464e87210242474c19c919c85bb1c3c389903d04fe128402b40fd81fa1a5443c42af93aa1cac50640238046009c118428d917a21d44598afb0ff909d684e82752125089e79c828d044e0162146c28d003e151c1a7428d8e020dfc8798cb6844f0144380837f044e086c134c1b1196d089e6298a408437403c46287cb0e021cec1d6837f00fa2d4c2b08141169a076e169813e83a716b42d58466835f147441e417f8b4e175455e8aeb0f962a0c9519077217a157c219884c81b33edc227407f8cae36c4369404188fe3a6a01fc07f007e010419b8e56808300fc03f80410e8601fc01f8c830081017606c88f6808301fc01f804100be0164381870f0cbe1aca020c509044a233c43a85cb09ca00fc03f87590c5a352c7fb81270ab100fe03f875900fe06bc0bf850900ba156402f80590e06074c198833503b6010478d8509007d076e19a8331062e01fc0d7817f0a12089402f80590e061c340a186b507fa15042b685db0e5e322411341d3835e05fc284805d177615620bfc05d00fe15540e9817f00be086c1bf89d282ff06bc02e855503a627f45018113044a01fc02f80590e06142482c8cb7119623144278bbd11da1f2c285852f0b363cdc2af849902fe040417087ac83a701742aa81af044a01fc13481d303b6384442c820d966208320e9c07f0286074a134c07f1522213c46581430d6a0dbc106c05f20b201620edc3370eb23bea0e9c36f0d69017603f8143035e01fc3ac8b81237a1ad4112805f00b23fdc6a58b4307fe191402e41af80fe1d6403f8e3f058635520c2c33500650176381805d1e2e32da02ec2cf0e0644341bf8c5f030a232c462805d133e269406b884f0f96076c0e984030a02142a03fc70d0a121b0c02881af00b201fc19882db0b2e057439d84bf0b5a10c443785cd05320f1c25490590f4a03520aec8d911ae237442788751652030206ac8cb118a233c42787cb10ea14342b08c5b1dde02dc070407f80a206bc02c85971eca1c3428486c300fe03540ae85971eca1ad447c816111ae237443a80c082c31cec39b83a30d16277c5d7866918aa195c52e80cd04ca032c24140d580fe01440d780590b2e1c3428486c302c223e457889db13ba089c81e928d1e5a108c106864513a6035469a807c841b01442cb870d0a121b0c10682690d1a01f2113c8cb119e213c43a8a9118b6274c3fa89a082c301440d780590b2e3d9438685090d86058203fc051035e01642cb8f650e1a1424361862d00fe09a439d85ad0746058403f860500a206bc02c859713b6089c62d864310d9089e2cb89a112723b0c18789d701f2089c1b8426980a2165c38685090d86235c46e80d5166221d42fa8bd11d4d083602885970e1a14243618737198a237406a837f10ea17d4753407f8c5a01440d780590b2e1c3428486c3214601fc34589b880ff18b4028850900e23cac212821d1d920fb422f90bb04d23c4c47581fb1d72197c03f41af8a1231920b0c59702bb403c1bf88cb118a33144278afb0f9612fc2d6855f0ac2131c25a8b531032050428883e119f5050605b815b027d04560a08b530969035638685090d86014446b8b310e26352413f880111b2213c2cb855f0ac2126c0ae811515220dfc7b289d30d6a24ac06a41159222015a06ac70d0a121b0c02888d71662165c2ae871306ce237443a88d9109e2a444808a0306fe316c32589d3134a27f474c833d014503062e681b3000d00fe01f88ca80ff37143c8404180be1062010c62d068d000e0108115136a01043b98002808305842b98bca8007008408a89b50aaa058452980c101aa24ac4f186050c8a1b0c50c8041147a0834513800313ee185c0d7807e841b03540109013149506be2288227035e245c25f85b11cb21be208ac1610182035449589e314320a3425640d5818228640b0801f00fe008432286c3008228f45298bcb055e289c06a89e3044e04546b5806c81ab030450c82af144e007c0b08bcb00fe010451e8a450baa008432286c314a60b6c16e89cd233e353420080d5044e04540368ba7066e2f0206aca19124226d410680dd150a212c5ba8abd15d610d485e80d485bb030450c82af144e007c0b08bcb00fe010451e80210c8a1b0c5298227022a01b45d380f907463052157c0c1003e05845e58a1900420b741578c5f0ee626d2157c9cd05ba0b6c06081611432010451e8a450baa00843618c25055e2a144da8a4b066e2a92157c041147a0b740ef8a450182007c0b08bcb143201fc3618a5312420abc425885115f62af43e58a9318a61cec2b08aed030e100406a42dd8042152432292d2855f008432280c10bea083208ac8dd10ea236401080c1143206bc2e68555022a26d2113c859177a2c1446c850b0a1a10043b041af91b206bc46e41a991ae200446c884f0a1a056c2b0407d8b5a12fc25a402180fa06a44ae8021067e28240608a19008228f40b0892b148a)) (q (ReplayFast.packedGroup 6 0x408c507439b805a283c02c8a310dce22cc45a8575000a28d4486905d080e10044ff839b0c660fa459081e704871754121439b805a283c02c8a310dce22d45828b6f0aea00145198367146a0dac13f8a9d13b227b413785e120be47d48ce90e3138607f440588b108da28b435884410c45001602c8a31141e120c37388b5160a142c089848300b228c437388b516621c3c1c0890d0706198422387a5160a10041cd800501c214321cdcb310e1e19842f1839b1639012e548831f00960f3c11845c981e247d22e0ca2f01c60d1c4f645a38e520d7412f8ae68b0b3bbc2f54575945e0a8451980e313da28d41a3c6970eae0d1c3a643fd8c0a11442c8821507431e4c50e4379848628d2016c02d145d0cee169851c854301647ba8a308487045c516402d805a13ea0aac8f704ce3382085ca79151a099410a40d18b0a0552016c0d1005a042c12189d88217042c8c080d08487038c1dc89ec8217034401688d51466120c02c8a310216110c4f6410b81a20ee401640d1805a0e8c2ba8a2d00b228c44868a3501a2099c0858a33130a147c45a88bb11662cc44478afb1bfe20945ac868b0b462efc32b81570cbe19a46e18a2b0ece09ec849410b81a2099c01683b70a521af2068c05914622e8c01683a3146a1bb402c8a31174e3582016c02d19a2016451880d1145615d4516810b1466120c37288b315f622d4598890d146a261494a8c531ac23df45d3882506f227b2085c10b1efa02d4121810b146a15d451680d1145622ec459888f15f619ac32b8f390d1627b480f82a11501090e0858267039627b451a850900b228c407189d904860c5c19482ff01e226aa121c0591462064637288b315f6093479c410b8eae1c8c12185c913d9034601680591462034408589ed01c627640f88191146602a424183fd04c742242fe41918ce20642085c0d10aea00745d782671b5647fc357810b02d2464433a8145083a18040f5839f0629034600e80d113da2ebc6d591ff02d219d40a28079083a163c04486bf0d0e0e82068ca351cea034451986690b92064619d81f103aa107412a40d18906016451883430dca22cc57d84f5143a06445d3401982d20062016c02d0d2e098a016c01d01a2072c5d789ed005a136432a82630e9a170433b871d221e17222e0c65f13da01645188a330152120c1b78de084c713d42e0402d803a03440e682630aea28b401681a1062915d608b8575074601645188a350bea1b9c4598afb15d635847be852b0e7e10943458c368beb01645188317043a02be1888d611efa02ba2bacd97043a03e4186831700b228c46b08f7d189d10a60ce86b6822f045c2c88743143a016451885751466120c37388b315d61dd408b85910e8628742ba85ff13b210a42fa89ed0772365c27d442980b228cc51884830dce22f443a88b315d622d45988b05121a283c78e8c0d085214bc3f68ffd18961e74080827d0f560fa22ffc5f513da0ee402c8a31022e1d0c2ba8a3309061b9c4598aeb143a16442978c6d01f2464c4d545f58aea28cc02c8a3109061b9c2fa88b48aeb15d42edc757167115d608b83b90e8e00bc51744e18bb6138208bc0591462045c10b89c3064e323c02c8a31163615d44f685f5966215b451941178aea27b46478a33090610b445a8b31215e28bc32f811712da135c0a745dba2f6111431144b391ee08741338ccd14c9063e0fb8d090dde12cc895418b8316063c29745c981c627622dfcd691769163e7d3841d105d15d673c8a8c8ae70d2479f4559865e2d2c07a905e8a8f29942a0c63506c905169508bf6814b099412f80a5002612146838144895f12bc423451f890610b228bc6610845120e02c8a3109060c9c4e144838906147c51580591462145c5078cd320e1147e02c8a310a2e283c3868483062e243437188b5116622f45828b3115d621d4194856d1fba26ac4f6851f0cc2150438989850772385c395830f0b221dd450e454187060f342858067080e212418f451f8dc622d45988b050cca350c1b381d11ced145e241805914620ca41ab89aa8a0317543ec876689070164518831d13b10b8645389aa85430d741b283930191056e31a835c81c70da4167834300b228c418e82e1146a1bb40c891151a0a3ce45ac811507aa0f4c0c087690f4212b445a8b730fe20bac1b9876b036206cc071411586d20b3c408880f0fee1fc4175834d0ed60a840c480b702b60452170c3430906164417044ad80b22fb4518448380b228c418e86e7116a3d042278a3285c30164518831d05c21b9a22ecac914590b864f688b511663d0457d8a331e7228d4120c75704821d3434b8a2e848301645188757089e124c3a484d308ba27648c0918b141e446c1708a2b18da26ac19787210d9a09043248b911a2d117624983a300b228c43ab89ed063a0da45f688bf0ef60f4c15f88ff06e1113e84d8aa309250cfe1dc86a31bee3f340ce833e885b01643738a3088530c7438d86e709423c0220cc50f141d100e37388b30e022d3c49e8786845728647ba8a1681df03bc44f841b1de618a42ff8403155e3c0c70188c109ee2db432f84190cf61a5411587db0daa10a4292806900aa29944fa893113ed10a62a8834081df227c20d8ef30c5217fc2018aaf1e062db428b841b158a1aec07787a6883318a42a18dec8807106c27d81f10bfd0ff632f86751bc2) (ReplayFast.packedGroup 6 0x78416987352132148c1ef8bb680d700cc00289d9095a22cc57d808d13da1cb4515806b1c5e090439c83a3145e19c427f88f702aa2ebc6808fcf0d7e2fc2120c033145601ac3968e2f011a27b43458535145d040e32b826711ed01ae00289d9095a22cc57d808d13da00cc39d873707461a2c51788250cd6195c7fc80a506be441c2528de30c7a01aa06ed2050ca9028e019872d020638bc50e80a307560164518800513b212b44598afb0cf222d4582831d0322313c5a784a90a1a1ebc06b80dd0201040e05183a3020626ac08489748207149c01980a307560164518800513b212b44598afb0cf222f443a8b67063a06cc5bc84a90f5e064466d87ed020506460168a0e814700cc00289d9095a22cc57d8679117e1dec04689ed174e1ce45ac8a1d0d1606444d5802d00b228c448680a3141d064608488f71b2e45cc61b40a3863a0df40d98dfd07b20dec14f8b0d0a61001602c8a31000a26ac1948ae1000a26ac0d9805914620ca4019890d15f6028c1d5819114661b9c45a88bd117e2cc443a877b047202d605a85cc832300cc57d80a30746001404689ed1696064439b868b0482184c1d1808d13da2d2c16d880b071e001418a8dbb056209245a58db504d602947fc424181460e8c04689ed16960b6c40580050492090482f4249805a03d20c8cafb01460e8c04689ed16960b6c405838f006600143968191049200b42ac42499c5e09060e588f683230bf418780f5033237ba051c0330cf200144d5808d0e761ce45ac8191014628ca0c8c1b300b228c41948033121a1b9c59b8a57117a22fc1c088750ef60f6414f80b58d722b6c6a440a383660164518832905b61c3437388bd117e2d9c43a877b07b20f5414f876904ee1fa440288430712018c0b185d314fe13b2002c059146202d4519832f011a27b4002814b092a17840c889c3064e00cc4868ce501421b9c50e88b5117e1cac598877b074640f475a8056800b0644197808d13da00141c7855b014500160c889c300b228c45158d2111662bec45a8b31065e02344f682db0066001428480f1049a24b44128a2e83230cbc16d803300b228c40c881f7145602d451984830dce22d44598b3115f62bac00285090262093439d83a30e5636641d04005800a28ca05ac32f011a27b41c782fd0ab6033c05a88b5160a09220c8c32f011a27b40c888cb16c2147c519838f0c2906460c882fa800b00143894191811a27b41b3838f0e2628ca046c0330e5a0164518808d064e0ca44e189ab016a22cc57d8f39095638ba065cdaf18762fa2046c0591462038c4ec808d146600cc1a1872d0dce22cc45e88bf051a2bec43a877b1a0a3ce43458e2f019606444d588e5048201dc03c8969215628ba121c3a90b9e0f3c5a9842304e230ca120c32f1b5e30ec6d441918d160ea448681b3185e0f642e9836b06da0afc3b484e507d213ac33d89ff0c761b42065c059146200cc06586e711662bec79c8d05117e1dec14688b5141e0ea44868a2b032206cc61783d906d60db43b483e9081241720c8c0330e5a016451886e711662bec79c8e2f1a0a038c4ec808d146626ac47284ab032228b40d1c21d11ed0646197872d1c5e2394345860508e628bc0e686bc8197016451880330a120642046c0591462120c2214033806628cc28f88b5166215b42ba89d9048628ac0198a33146a147c45a8b3100b228c44f683b9011a26ac016871318da0d9c2c88a79152a2a3466880f51b6a42dc6c2408d946a15d44ec80331466147c45a8b3118d21102019c243145602342fa8367146a0164518803313560ca40d9842d117e1dec1204033946a15d44ec8243145602344f685f505be29ec08b832f0066141c06580e903450b7e6d7836707ba26ac53d82de87bb01645188685082618040fb89c3064e17ec0e883dd121a06cc37588bd117e29c43128b6710ea1dec4ff8a2d1c3a0f542e9853b229e08141d384e901f604922facced1469179e63782fc880f1cac24981090b7a03da046c57513b2090c5158a350eae0232121c40700b228c412189ab18fa22f443a88b51662178451a8a330ada316c3f289ed0b22239a203c0591462090c4d58c7d117e1dec0d983290aea276451a840706ce0e3c120c3d5074609042c8909a880f28d4203865f1861101e0168a0f00b228c412189ab065215d44ec840703a231bc180446d8bce2ed2203c0591462101c51a4441865e0ee461d8a9501920c3a203c117212628b2121c059146200b450782430dc622d42ba89d9146a045c516909303a248541cdc0cf212d090e51a8243080e00b402c8a31141e1b8c45f877b11662bac45d888f116a2c141cd857513b228d402c8a311cb6243408b832f145a110450e88e50e56080c1d184930efa0f541e9909d097206b40d8829f0f0d110608b8a2d00b228c472d890d159e062c22083a3061e0c3407c82030a5e189c3be444187a6427481283e908ce41bc14f877c831706b40c583d485bf1d5c16f844f0b220902203c02d00b228c450786e3117a21d445988b5160a044c2ba89d9146a243418b84831466045c51685d51cb6142c2868817080e4b2c05c838f13da11043d0884301c206c418f444196062c84220439b80b228c40168a0f0aea27641b3839b064e270c66991f4888310040f3439b805a283c02c8a310dce22d458284411cb60e6a220c8b5160a))))) (q (q (q (ReplayFast.packedGroup 6 0x50c02880c303f603740c289d481bb07ec0fe86170186141c06e8331118623841264185800600fc50985f9030a00120fdc02b0006185c10d80c30a0e00fc06e89bf000a1c0c49586951bf618b44ea8d390c3607ec1668da110c628447e886550cbe299a0fec14300a200ac00186170436030c01f8a0d0bf200140fe803f0e0624ac31689d508ca130a0fec3370056000c30b821b0186141c01f80dd137e00143818fef020e04141fb83f10a5237ec62a8655142207f432f866d14ce3d6c4ea40c38056000c0a180510436037401f89bf0c2e001435280c313aa0c6480788c515f61f2c00781d1245e368450840c381ba0cc449580c30a9a14e412640c381ba24ac198821b1ef62f0c5c083af0c721b1435f824d0536030a0a1c3b90e82050a10dc02b000600fc50a40dd80560cd46a08003007e185c06e8a11120a001438183350686050c50980510d4a061410d928d0e263f741c1842304be236446e8bbd10ea17340d989a71d321d943e7425f8b5601f210dc8cb118a233c5de8afb10ea1cec2e683a303660c3c4d380f9203a0aba0c2c70306fe2f446628cb7118a1a340d88afb04360f2439d40dd800600fc30b80050e060cd4370825f0e26232c5de80dd011a0ee40c2830f1a46283206ec003007e185c3528003007e097c3208617000a1c0c19a8cc5196e1a2c0d98a15134e0224334876501b9097e01f836706fe0b644ea41df835a0eb41ea419187f212da071c6b513e902360288a5080b31b9c4598afb03be20b402c88b315f61e642ea8a4724c62c9a02cc8b315f620e4364802da4622c9a002c0050492186402c8a31005a276407189ed032228ac1388267011a28cc25688b516e60c7436d825f06ce441c1748a7109f607443ff82550962481470290fa84bf00141248619005a276407189ed032228ac138825f011a28cc33884ad116a2c145698b8d15ce283c580850b11820fe431e85fa84e30234519800504921864338802d13b212b445a8b7300b228c418e86db0cb6195c26d890b04aa17ec0e882e906ce1afc569419180b228c400286db005a276425688b516e60afc58282711cb6064215fc31d203109c613889ff00b228c4002802d13b20c7404684ad117a21d445f877b049228d415088b315d61b6448686f507d21124033899d0fde21244e182bf05c626ac16f82e1075a0f1c23384ab1afe2872171c1b3063d0b8602c8a31000a00b44ec831d095a22f443a88bf0ef6092451a82a1121a0fa44ff82df05c2052443e846685c3092451a802d13b212b44598aeb15f6168439f8e590d1a117450e42df800a092430c8a35005a276425688b315f620e42558a2d1c5e200a15fc9c30c9200b44ec84ad117e1dec45a8b7300b228c418e80050db60ba462481d1036626ac02782bf11920f4a15fc1b3135606b400282490c3228d401689d9095a22ec44786d9075620e42558467145a41dc50e42a186fa1ccc7774271805a276425688b5160a2a440c84249811a28cc01685c113b104861b3910707b612540d883e8805b0924016808d146600143ab82e5223604843df4249800a0164518802d141e023451986ed146a09241c782fd062e1b9c45a8b050a1622fc3bd88bd10ea2c7473a82db121a0cb419789c3135606cc06d8c6d0ba61ccc24e8f5f10460f52124c0cf049109361888abb1fdd092602c8a31005a301c50740b1975e2ad4334858f0caa02941af408d800a1c344c28e0d0d2e00144a4808d13b21c344c28e0d00b228c405883bd19a2164463682e0816302c40c84149884641f208bca8d130902c608b80b10025045e00289490e1a2614706826507762ad2058c00500b228c424186e7116a2c1428588bd10ea22cc5758b31163a02c4516870d130a252425c8117143a2a342c885cb16ae465c6e890951fba207a08bc0050e1a26144a485bd151902c6002870d022e2612051c2151519023605880591462120c00286e7116a2cc47fe865f011a028c4ff88b315d61c344c289490e020de41fe8a8c8163001438689850d2e3832051c0050e1a26144a483b900b228c424180050dce22d45988ffd0cbe023438689851c1a028c50e821519a1028e0028e0d00b228c424186e7116a2cc47fe845106fe360c13e86db16e60bac45e887511662bac386898519a216442e5852b093e02c2046c0051c1a40544a44033907216346fd8655059a01fc367862f1c0d001600289d900660a84519406b8cd2195c68886551c0e4622019c059146200144ec831d011a00cc25688b511662dbc5b98afb0cf2028c5168c5321e212d43f0806b0baa052412482d103b2071c8778256849300cc02c8a31000a276425688b30292243445a8afb0cf2028c51690f100d6175418e8d770492287462984b5160a2dbc3cc82d30a460f7c2f784f505c61062124d0790b15052602c8a31014628b40358033000a276425688b315f622f443a8aeb116a2dcc5b7870d121a093439d87370c1206f41248148837b175418e82d103b206f48778eef2132128437a424d80d600144ec84ad116a3ecc019872d1c5e016451880a3145a01ac00289d9095a22cc57d867921e2314c25487d3096a22fc3bd88bb111e22d45b98b6f063a2434120824906fa1ce4299820a8493080c00289d9095a22cc57d80590066028c51690f118a619e41d188b9062a0c3411190728483175418e90ef04ea) (q (ReplayFast.packedGroup 6 0x6540028703209608545138591024a136424885c31f9a12bc1de8ddf035622cc57581830006293c002811f084a186c187823d1bf20cbc4e68bd7136906ae0018051000a1c0c762419580a204d409280a9030b195c052865483070c3c18a8221047a08ec368411780a2045c054416180a202a44c28a8d000601444c280a9026a195c13282150caa13642e183bd12163f342c880050e0604940528a4f06be0d9c0b089e3071a3d3430081f705ee0bcc2c78c6d136a18ec8a04161800600143818a4f063a2a646c141358cd2000c3368a7d00a20014381865f024a293c05489850db20ee4546874d0d8a05840b9803f17160084371833311660c3c57580f9026905ce0018a4f22c63e9c54a8a790216059c13282fd04420cbc4454161800601444c280a9151a00143818a4f0db234e417c904f22c62fac7d38dde82b31a4c1a488a2826b35ec513412580a202a44bc898480a3017c12c80510a0604bc13381250cba0a0c55a412580be0964028814d0a51023e0018ec480a3014402f8259012a2ac414191fe80a3017c12c8051091a194c327836523ae21fa028c05f04b201442bd809504ce196c03488ac80a3017c12c891b0129011e0018a4f144e46dc5d0852a807f09941da82bc805726042e640218006293c4da805f14a9007e0018a48802302a40088005003e00843738bed1be5008600189b313c2293c18d90b2803f22d445f8b310ef609b47a48578802327444fb8f7501c5003e373808c8007007c008800f1cae00ac0018337011e06fa00fc011001e1d6431691231db23fdc010400f801e1ad4023805521ca00460158011003e00fc0288047001e000c35a870517ce44bc2a28225024a27744e992e713ad049600786b501bb3d0487a403f803e011c0c2401f8022448c3ac803f0a8a007a01fc7590022448c6a58647024a007e0238e8b02c100460158003007e011c00786b50dc2275400f856d059e001446587f708c202343ac80dd134e0c6c09a85dd0022056209ac02b000600fc02389d5003e003c35a856d11961fdc370800508c2023406e81bf0eb215246b8812481bb003c35a802b00063d0442c801f007e03742a685551c9e1f3a06ec7590056000c01f800f0d6a177480191e11421011e00786b51256011c19e802b0eca000c06e803f003e284c4fd856d000a232c5de8165141a3a6409240dd808e0cf409a4047808e0374495800f0d6a00ac6d187e30006014400f803f0d4a3d92023c0dd008e003c35a817300a208940158003106a057c69741739b46037209cc05f04910376023802b000605cc1a8892b01ba04940df8331030604e40e48c2706ce083443782250a6d05ce015892b01ba049411280470e2a003c028926b247503760b9803f01b905ce0ca8a15008f003c35a892b02e6007c002870b035607ec0158003007e06fc50989a7008e0dbc0d98da3196e165c02841fb866205cc0d5802b00060a8c0dfc03f001e1ad42b688cf10ea269c0d982250b9905ce0b981958a9e19145e14173805606540d5892b001e06fc6d1833106a2060c09c81c902e506fe0ca81fb163e06fa0cac19503f713d400786b500060dbc3ac8051044a07ec46b8b311e4207f627b800483f7003c79c86b4837f24ac028800f0d6a06ac6d98005002e000c002892b00a2003c35a822508c6237c3bd88dd10ea23645de869102ca11a47c089a483570cf40d581bf15fa03c47a7875503f6093c4ae41fb81e2154c19e888315fa003c2378fdb05fe431c29241bf867a1d940d5802b001e1ad402f82491256000c01f8a1313f615b44658bbd02ca28347328647008d06ae028892b1b6600142cb800f0d6a00ac7b28002832b15145c04183925a22a47f741399586060c09c4185801e2fca0b0c00f0d6a05841ba89dd135e06cc0158f19000505860b089d7135206cc00786b500561d6400181bf1e31058600786b500be0924385859302c210bc0c289a100562514001418580be2d8c12441618b26003c35a870b13a626940158369036632dc0014125801e00ac001803f02c218e40928a130a8a17740289263007e284c2a2800f0d6a0d4c5e189dd238a3d0440741258056000c02381610c72003c35a85450bba2cbc1988054808f00fc293800f0d6a26fc4fd856d1196233c46887b7106221d43bd83af134e0c940239075035604920b0c02b000600fc4ae800f0d6a13d44df89fb142215b446587b70fee23bc4ea8195066209344d380f90a75050e0e58d5c818709942c6886b0d55003e06184f70286003a091c1cd0a8236ea007c00f01bb00ac001400f801e014400280c301ba0d3c2cb800502be454c437853681bb1c3406180dd159a030c02880050e0e197c6db88c515f613d40618051044a070206ec0c3066203743368fa70521037606184fb1126338488885471681003e38680c3001e19a456684fb03e23682007c00f0186037431c88e30a9e44c427a88a081bb014400285970c72003c38380c3024620d419a8b2f01ba2f448f988c48247030c27a80c30c721d7c0078051000a165c061863916261c1c1ff80dd1992089a06ec0050e0e27740b08acb0f09003e00780c301de048a007c0c30c5a1484002805101ba24ac6db88cf10ea2314061862d162607fc0c282250f962bec1ff8ea7001e463451c418589ea030a06ec0c30cbe10ec0af40c38c2e0d0c0158003007e) (ReplayFast.packedGroup 6 0x36dc46588c5119e2ef43e58875017e17542eb8a43018628943da80d90ac2042c3178a071e523b34584410b80061a5c3da817d1449030e001807514761a5c02f80bf0baa290c54b82c30d8a030c5d48012817f29f434b80a7017d032610a87471b7d029e546810b014e085205fc0030162293c32f805100be344c1248db7119e21d446287cb11962ef41a18a7d02ae19b434b8a250f6a03642b08137017e335c54a86c51f4e032452185cb0a56125c2198b088193000c4f087b5144a293c02884650c3502c63358c310eae3a3405883470d2e05dc1cc8285215502c633587570d2e1c947148daf094e1952054c1490b950296324900a80eb043c1dc8003021e01d406486970cd20a6c32a80a50152044404486010c7618f44ae836106be0bcc1c682f7032602c42ab4111821e1a5c334865500be242c26c8a8c80eb1a5c334810f053613ec34b86690caa043c1a380c905360294132805f0b0e01d43a983bd06aa004c0dc848b090a031c0bc814480eb043c1a3805f00a201d434b86690caa11f412485910199043e34b86690caa032402f810f0c7617f42388088821f1a5c33486550152381c03a847d019246243ab810700be09244e286e3116a2cc404ec56d1ca5026604e80990349041e028805f049203363718b6b116902a634b80a90ea60ee434b80a90ea615ac3348655019223ec2fe86010c7613d490240a98d2e29b203ac697015229b40018697015201d44d981b30cd2108432a80cd020e1b4431d875309ea481482183bd02aa0692083c0030cd21a5c2108757149e014406482a90502085416687530f720e8c4f0927f06360fea066c05f0946133c365811081531a5c334865500be02a425184cf1c0e124431d83ee8153000c48e86970cd2195423e85e1020e014452780d9019a219c3e48d11109e233c0918a1680eb000c48e86970cd2195423e80c90bc201d40548a17021e045c0838051149e036443387c9109e233c091c2dd0a15045e34b86690caa01d431d805f022d043e31d805f021e045e25184cf02230fbc248410f8a961b441548281059a013c23c847b087e242a03ac6970cd21954703810700ea03360018a0708fa28943da80cd14862d5c45780d8820f032433486970eae462206cc00300be09243da80510abd0336038862501b10326334922480eb000c34b8a0719361d5c0288a4f00ea1d4c54684f513ea285c1b787131196213c28583f9208616e203ac00319361d5c52780510e5a24742c882150e8e171414b872b1396278493f8713196e0c6403a88cb036206b4407886f0fee3b342e584e908ce116c1f488091cbe0ecc75a40a98cd2344203ac05119dd00ee525801b82be36da00cc3b900be006404c8111062a4734158835d03060d9200cc01f00be0ee400c801b02462afc03a835f06ce0c5c01d80f9026a092402880c9065e258454686a30026043c2838d610152273466e8d208193000c02f83b90032006c0918abf062e045c01d81cb01f20d04083810923b6141c6b086e50d4622cc5468aeb0b2214ba03ac05f0772006400d8123157e0c5c08b81cb01f206648ed86a3151a164410a8507003e1b9442b8d60807700ec03a8a9480770ee46a8833312c22a3418b805f0246045c0e5813500a20d9c01d810f003e0084054c15f1bc101d61dc8d5106662584546805f0246045c0e5819900771a8c8ed401b8ae203240ad401980320ee409a830f065a0c54107803b047608f400d8e2d042a0cfc0ca85c280771a246eb829280370ee41878315042e0c5c09a805f04922a3400d815f1b6e232c5b086e7003d006e51e80a91489006600183b9061e0c5c18a8203026a017c124801b0442073400c8365033a2a343458a49235e1b9445a88bb1662223c306803b1489006e1dc805f1b2e15c4066807504d60d740b4801a80eb0ee46cb805f00ea006e00d84290d3a2a3209ac3b902220c5409a8dbb14f22a541588dd7028618041f880cc832b134c36841358772044418a8135039a0ac41ac8570830705a400d80cc82c3413c546413587720d940b48111062a292c562813502c2060c10a908909a9060e08891cd11ed05861dc83150306058415c88691519060e1dc8365062a017c0e48019033a098a0b0c2210d3a01c43128a8d09ba38b4875413582d22b1409b836707720c3c18a8051047a083c11a860307f223dc27d805f04921c4c46588c5109e1f2c2858e4f0ac104461dc805f022215041ae411182220ee402f80c9056a2a3429e8868824b0fc430040c98ae209ac03a80c882230ee402f811704c2044208bd191003104465258111151a045c08786a30025045e02f83b902462afc18b801f0dce22cc5758a2301f2017c6bd82488223000c02f83b902462afc18b80f900a216440d0821502220cbc08b8a2513c22f444658bbd0a5d045e02886e711662bac2978f7513ad020602f824900a2158200cc35d00320d92028c0510daa017c8ea405180a2261434b80808153000c3458a4f061e0c5418b8e448103000c02880050e06293c3718003116a2dcc08b8051130a02a409a81830cae099410a865509b2170c24383f3000a1c0c0b08a3d149e1b6c0408a450c36377c1b38fa713c60c74318919f05d1020608b813500a22614054865704ca085400287030caa13642e183bd1f9a049430280810041060e09a865500a226140548135022e))) (q (q (ReplayFast.packedGroup 6 0x289493f89e10baa1c4c4658bbd0f3605941678a0701c60ccc324804f0aa204cc54640938dc622cc575808b00be092403a80b10146004401f802f0d2e024c324804f0aa2376c32a84170922133c213409380a203947ba89d702ca274a045c0750162028c008802f0d2e022c1ab809281cb4884085409380be092434b80b100ea00bc00880a3007e022c04982db0a12030e02881350186242450f878b13521b8c19481b318da2cd445d88bd0fce16642ca83830702223c5b38875088e0fa42e987a508ce052407284550549030e2c98c6d11e226b42ea809d8dc6033445a821322a5024e0018051149e28943da809d136604440d9829b196e024c1968c80813b000c09885c9140e0d9c6e381648117000c02f8249007e1424028808b149e28ec51287b51396000c2ea891d018602cc04e829b05162162061c0cd017603dc1f48b5f018610cc08f8859177a2cc440088710ada15843ce813e8187111c41080490a3a0814282840b01862bb462885a481ef0e0c13440cd8cc2454c455886f1c85030e0248447029220842e5840b049621c205dcfdd14be3da204ec52f017a3ca43cf87c90ac1026684e86f481171b8c45a8b6f178e22f443a88b315d622ec4478b3d1002017c124803f00a2022c51e8a27138a27342e685d5023e2b3c6bd879d0b960c9c0d8855f0ac210cc05d84970061022e028805f04922cd41b3855b01320a6c049808b0601026637188b516620274066403f800601445218915148a28dc51085931eea31b44ee89af007e271c1938d2119822cd445a88b30cc619841c1880115d60fa410985611e5219ca01fc003148623342e44011807e026400880a3016201d406140c9a2d62912061c0c309ea03241968ad900a22cc42b6843113d10326028892113ee28f45228a190baa23cc68b86e31c6e100420488bd05ae0b54255887509be2604421831e8187014406189f7147a29144f182cf0baa3922061c10f15b100fe0088697151a00fc10a40998006017c0588a4f00ea28ec00880a3049202644fa856d1196213c06480c3140d03260018a4f09ea000c22889f50ada233c43a88cb109e231452185d5123a285c25589b305ce396c285850d0366316c20080db01a60c7c2e985951086052423384df04a60b540eb8209038d026634b8b2500061a5c01782c30162293c0288a8d00be092410a80c904ca412c1b38659026e1c4c23e85a90ac5004634b8099002103360288c6d164626d422189a2817f000c02880bf13c2278c4e88e3b088502fe00180a704da232c3fb8b611db628ec8ca89f4814f000c52789f7147a3a544e640118022085434b8753092600bc34b88f719c2195412e84cf112100460018697042a1d4c1d180a3005e02c403a805f0c9a23dc14d865711f6073427a80a702120c1c0968010814f017c3a9849309ea0e8c028824901ee0c440088317112e02fc58e86e3019e22fc180877b06ce2cd44c083d4814700bc34b80a70b1a028c001802f0d2e029c14d8185029e11f40588051152a0d9c0668a4f01b216a438940cd805e053c23e80b100a2017c1248107138a0332083c02f0d2e029c14d8185016201444668a94814f00bc0a7847d0d2e195c058805f0492029c0e688f7022e1b8c45a8b31020e02744e2410f9662017c0878248822f000c52789f501b216a42b640a7800600bc0a780b100ea1f6c4b683f309ae112c0538a4f147627d4503856d1196213c061ca9109ea285a053c0a70dc622d459880c2821f46f479040c389ea15b477f9210814f28f450486e3116a2c1427a8512805f017c33780a7018600bc362886b1f3a25a455640c3814e197c058805f0492030c0878111022e04d64e29246822f2d24088c00300a2293c4fa89b30f6a0dbc3a5410f8006017c12480750162197c05380c314fa0144089810f123a293c51d89f5148628943da8db706de17548a98cb7119623143cd8b2110b206b416b852b0a5e040608084330a5a1ec2087cb4902ae01444fb8a3d144e271452286e31542175445988bd212638dc575887503a20b3c16b8d7b1ba23adc8cb89e301f2012419780ed139a36f40b783028187000c0538a7d0cbe02c403a80c30222290c00180a713ea01d451d8a7d0cbe043c4f089950956272a088c157021e241c02884f511ee08a476d8931055622d451e876313c5043e19780ed11ca217447b40c3800629f40ab80b100ea017c12480c3021e24845278a3d148a26044da832918fa22d445e88bf160a21d43bd827509ea144c63685d30fce16540a4410f8006017c12480750cbe029c0618a7d02ae36dc46588cf11a2213c5b088750ef61b8c48e8a3b13ea290c4d9836f03660f5c27a8a170b9a174c45282e71cb6165418f814910860b0423340c38d2e0e8c5368752817f000c52789f5216626ca053ca7d0d2e029c06180bf0cbe02c402f824902222d24058865f017e1a5c54689791402043c66b86c70d8a19b453e8075147a291455085d524420fe40b98475009e0082088cb490215043e1dc80511aea137418a830f0026088418b83331bbe40b401040c3817e19b432f80b100ea014434b8b650186043c7ca90eb0ea606740d08a9510720c3c1b38fa7062e3b6c6f088b5147a278c8cf8cbc821f1a5c06181608217289c5d0811e81871a5c3628cd6817f000c1a18a7d02ae197c058807500a2017c1248a4f1476) (ReplayFast.packedGroup 6 0x89c225817902be29c48d842338c4a18bc0af80ac845f0cbc4be904f0c4a08ae0af8a4a815b02b44da4229861a0c5407c83170452289c05f8c4f0b221a743a94229861a0c5c00c8777003d089e5138b7b017d089618282fa8443109461b421b83660aca10ac757045e113a109c01113bd08363178dec840b239415b872a8327164c0c940fd8c4a03f20ffc7bf247d061614d818483f71d5c14341f58aba16220f5c55d0b0d04be2ae8490800b04bc00241e38b0200120a3c147000905360a6800483bb15bc00241d78afa00120e9c57f000907362db8004838f123400241bf8b6600120dcc48f000906ae2448004812b025400241a58e1a01446e741a18e1a014438941998e1a01445e840358e0e15a2012c0250069065638182128047008c37941938e062512049c6db012503f633480fc80fb1c1c03e418d8f7e48ea0c4c70704bd060e3ab837082fb1c1c0e9412380a2048a0b9c703070902b605680be82e3014443d416fa2c602fa07dc0250df9000600080fa82d31c1c2d6416180521bda013c02703c505768e8808c81970cbc065415b89ea0a220abc6371655053e31b85e4828b0ce41d840eb81d613ea09acb17018504ce92c808c820b44a400f40e795ea030a052c3ed08bd017e18e805e813715ec002405f8136275c02f8e9f062e1b8c4598aeb14c214ba04dc329134212ac71d405f8a4e3a7c71d82171ffe017c84289d280bf38ec10b832913420c5c71d813500be04cc92c804f0c9212ac74f89d7028a039c4ed86e3116622f4575887513be19ac0a789d502ae029423d809b0d32103c3ef829b0209055e272809e829f1424308852b000a1094281847681cf039c4ef414589560512099c649009e12ac099844e80bf38ec02786490a9615444eb89d5029e279402f8e690491053e4ef854b13ae15444ea8e9f1c7619248dc8317029e039c4ed86e30c2222cc0028aeb0a5e03e4335928f00260edc18740e78cd6013c32487ff011229c40f58411220e07d4082872901ce05c4095414f8e5a152c0a2ce9f1746120209fcce513ad04d65d189df0022496409a80511c7612ac4eb8e9f174e0f141e48cb6826b278c18e80be825b1c2439d40038006096a091c0030455045e00187dc8223000c3da40c580060312087c0030f75042e00192b08213000c93f410780064572074c00322810246001809081cb000c6af40d98006155a06ac0031395030e001891c8183000c3ae40bf8006293a05dc003140d02ce0018a248163000c50b40a980062782051c003136502760018a428117000c51d402f80061932010c0030042293c008808d0eba014401780818b2e01d627e8004805f00440468f6501c600bc41288f6805f000c50b8011011a3d9407180f7123a236446b88dd02ba213c3e08b3110ea00145e8870f0e26316c2e685cb13c2197c1c089b3034e0f34272849f031a108c02b905d0f0221142f085e907f216e402591e30a06152c0ee89cb0dae03a41228dea8043000c5278a170022023448e8051144a1ed407b8f6501c60084002803f070200bc03b849509120fa40a98a431ac6016c46c88d70c96213c598812280b719e425f8466807f1c4c65b88cb118a06cc0d6884f177a2bec5a7850d0a5e3cdc25f82b2805f000c48e927f07024ab41d1873b179e236446e884f10ea142c8cb85cb08a612f40a44021802202340ae86790e76008432188c510da32943894021800600440468f6501c6057439d83a3122e1a2c41284bf123a358c12f83231aae1e8c51d80d50cd21c4c0c290548023000c02f82490d2e01d40588051005e028c008803f0102008448e8a4f1476290c51287b5142e016c63c80f7019a0fe4045850a8043017c0288249162e02745138a451432039401086e30c92013c094409d8152393c506878d013a2842054c0a91cf6165447986e3166a345c45a88bd07060e04204800710ea052467540a99eea31b4003886f116a17342e586e7079a1c4c46588c501aa213c3e587a10a16157c5fe919707c22e4a02dc00300be0144124891d149e28ec5218a250f6a285c06680f718f2281c324808b0a161004054887110de2ef459888010b4a3f7402d80d88153000c48e85cb18b613944d98007009e21645ff84748117212c582884f15d621bc46585a50b963f740a440818006017c0288249010224745278a3b148628943da808b142e272c06685d501ee31e43b780bb07d2111c1198b5f17fa1e94071829b016602fc4258b05157a2bac4378acf015102fe0018a170f6a3d8428580e10802316c7a380868103017c12486e3116a22ec45988bd16de2c144008b3d111e2bac43a8bc7017e28f451389c5148a286404089cd05ce047c2d28e5b1dde3ca41938433006102fe37188b516de2f1c45e887516622c1402880c3017e288450985930181030e0918a10817f014459a838107061b8c45a8b6f178e2cc42b6870f100219842ea83e91c6e2d7c77e80938abe15940c48d52807f13e401f408b80061954245847d003a014452780d9022e1f240c28f95119e40c201fc0030022028c01780b100ea1a5c02f808b007e02fc14d8a01077208848ae403f8116017c12480750162028c008803f0a12024c08386e3116a2cc4010805117a2030a083c00300a2293c3da927f0e9626ca049c0030116017c12480750162028c008803f00a21a5c0498a4f1476)) (q (ReplayFast.packedGroup 6 0x473410e874e80b3440c00740439f1a2ac2017c1b11771003e01a80d1005e27940468133039e27e451f800f116a2dcc609805903f900be068802f08a200d40fe84f509f6010c054808b01c6007c05983a9059e015462685d5013a18dc1088f9c80873df4021411da0262772068c03503fa13d427d8f7d0376034408e89e5011a24940998a3f14522fb445a88b3117e2dcc575877b023e2934335872905360d9c34586950a52099408b8a4702f63cdc837858a823b3df427d81fd0e0e0474412826711ae19ac4008fcf19c211f48888567026e47fa08ec035005e11447be801f008707f438384fb0376017c6b086e7116a22cc4008afb15d62d3c25f87370b62372c29784b50952010c1a28523105202f421c8607102d02ae39d83a30b45010e1f2855e805f00d40fe802f008627940468133039e27e40558a3e808713d40fe8707008602ec05980e30752015490f809d0c62056a021c1fd0e0e13ec02f8d610dce22cc57d8aeb19e22c9c6e5868b24d210942178c3724c500be27a8f7d09f600d401789e5011a282c5148bed1166293457582670cd62d5c4a6402f805e13d405980bb09f603447be81fd1dd2047446c8bbd1b962d5c212809d00861afc61b411d83fa1c1c27d8825003d00be27d8f7d03fa1c1c01a805f0dce22cc57d8b2707463584575901d01f2372c2128cf10d1622f443a80d104320c5461b8ee91b76083c38e802f1f1e092a02cc70b00b102ae5f683690e1622d402c80aa81d7096c0a68528806b059c07581d7072a0e5c53d803501e2047409c86eb11662bac442832f025603e46bd8d6082570c3c18883c121c606dc11b812a823b075c6d7858301d600d4936824701e20e3c1b38167065e1b9c45988bf15f62bac3bd827103fa047459383d5141628a40d381651af6291c07c883922e109c60b380eb03ae00d493686e711662bac57d832f071e07f4138811d87460a0c6798a291e7227aa01ad18103fa075c6d7829109ea114424a838f06ce03ac0b386e7116a22cc45e828f10022bec5758875050200d44fc8a29074a321c14181b31afe04742e8429189ea075c6d78495071e0d9c075816709f606ec0fe86e711662bac57d88b510020a3c1408291006b1c1c67883a9006a132c6e589ea852327e45058a29074a164c08f8d7b158210ac000428f916622fc57d877b185a0a064d489a31d4626da01ac3ad07560ea425a89eb103200d20ebc44d21ba075a11fcaf30be508b67f986a883af46042ad844d03ae29ec07587291a1a29a432f868306020bf40e8832d21c6187411641d789ea03ac0b3823f03ae2b9c76b828b051e1b9c4598afb05010a3e075823f03ae2b9c76b828b02ce1bac45a88b3117a200457d887505120a1a145c9b7139e0a0c5eb42898e0e2c9c2d39032850f0a0c34842858b960a0e2c98597145100b64598afb00590a065119231213d09c64598afb164e2932116d1af0ff103ae0b380eb06ce0e3c116424781e2091a116d18101c602341d4870909ea02cc0888ba711b2237c5de877b185e028c442832f09f614bc0e48a6081d7007c33580eb0e5105e6196822c82cf0c5c0b38179045a2c8a0cfc1e9033d05e618b822d02ce49b40bc918104d609b619389c115be26ea135c327139d091e20b881282cf29ec18b816701f2091c442855b051e09a48718310848f0c5c0518325048d09a618b822c82cf46040b3424781aa08b627a84fb06ae083c116416782ce13d4059423f8e5203cc535419f841e35441888247033e0ab41e14167811a0c5c0fe865107460ea4071838f06be0bf417d8167047e423400f426585b602347a882f118ce073c0e88f63139d098e10e822c84c31c1c2cb8b708133246404c425f8c7a40ba12ec1ab0cb5096e0a38253177e001212cc19b0135094e0dc8654849f0f8c0d2424d8caa06ac03d424b8e6e31142e542498022007a122c5d5013908f645680948477017c00f4235a20e0d7a119c62505f201c47c780a50da108be31286a105f201c469c85f123ee11146c4414b865e052a0f3cb0b03cd08ae312882a84530fe467c416b8abe3d1c2e640038eae32d40018cec82870e3c5d281430e7a05ac0fa421f91ee30d429f8d9683f710542fd41eb8c4a010a0e6c757089e0cfc66b41bf95f62d3c02d414386c60fac0a141ad8cf22d6425a40f5871e3fd45a580f505fa0c04196919c834707340df8012833b068c472418381d20f520bcc38f0ab503a60d881ad0f0d02b6511815f015a292c8c08a150cbe2054618844f02ee3f843ab85911ade036637180c7865e22d44598b0515d6143429780cf01f24854188812b046e0e7a056c9b119b204e202ec65f042601740568493077e00560fd87570306005416640ad8bb60176008821300ba2ce488b80190cbe124c1e086b1173e2e7426e8c3704561bbc88584fb073a02b44ae80d9060a0c2c3ef405d8022197c10981790e8a01740ce822b065e0f043a283bf092604e43778881221643e4270830b01d2031c2228070833b1d141e083bf0926006432f822b221602b426886ef0c4a21dc44840ad8c46080c10b83050a86374c0e880ad003e065e33f86e282f305e43a18fab1f36459400941798426004432f81390452080c10f821d0d3a1d4c0bc8eb9045505e62c8916103a208bc119861b209e10946ba8013061e06740cb831705ea0bcc27d83f503d6) (ReplayFast.packedGroup 6 0x22f443a88b315f622ec44783ad07560e8c33581dd1dde059c398877d176e080c0c1809b007a1a6c0d1924483071b8c45e88751dde466c093409b8cd6075401e81ab0a5243f404d41678baa19ac3ec8b710d1600f4093c1e303a61e0c073411f8026075c0f781270306017c37188b5116622fc5b987f115f61dec08f8709205209cc0e08b59035a1f840b389db03e709d4073411f8dc622fc3bd88b50e1a27bc4e888fd04ea0df471a811e8307049c0f7801303060c9c194820b062e004c0bd86050cd61b8c4598afb1a0a1a2c129803d03c6074c38f807b05f607cc0f68b228417075c33589bb13461b8c06588b30356066c57d85910529060e0eb866b0e1a1b9c45988bf15f61dec0c187091a0a40a40e0827316b22e9c345803d03c6074c03d826f01ce01d450f40e788ce039c71a83e8830722fc3bd88bd10ea22cc57d82db13de23f413a8e3503ba200c39f8eef0d1a18cc0c141dd80ea496a093c1ef0026075c0ee805f0dce22d44598b730fe22bec0fd89dd13e20da438481271e7107ee0eb869503d601d404a925b044203120eec01303ae01dc4f8870903ba0c9c19489c7135e032c8ef819b8356074c335803d013614a40cd88a683bb1b9c4598afb1e7201d48d940778cd61a5432a81dd007b075403b803c83df004c0eb800313d21c245e9859d1b3907ae33586951072195402a81ab03ba07520ebc66b01d6075c0d58fcf0129075e883823c8397078c03d40279cb6009a0e0c1b106da0f52013c0270dea424a0ddc5d51c6d062e3e881ba823f1bd43b140138026007a016c87505cd004e5268013023e00b4371414393d2165c7494013949a0d0c08f80130cf6053c0a18a41031223644278b610a161b9c69083f900be097c4e441898b2e1c1c593818902d22d4c07a886f116a338c2e640f5960a03d20a1c11f0b2e1c1c009867b00063dc43128cf90286017c37388b315f62c9c39b83a30d1634e4119411f8026293408f818b00ea07fa0c5c8d9222a2d844ef86e70dfe0d6a08fc0750686000c50a8a4d1232004c33d8a230316167452081c100be277c3738b7b179222d445988bd086a10cc5b98afb10ea200c3ce811f096a12a44e487e10256263412b8f970a6107065d281d318da052c4d8418b8cf6062c7b8418d8d1620da0c5ccf90c4a025410e81ef039630d430e822f1b0e440208fc67b01ff18f45c480948027007c0098a4c81f306c40b1831f07b60f54421829d08cd02f64598aeb116a000c50d8a3f062e09ac19489b7019601d45148b030a560fe453984250c92013c38c403585b61c341a18035074602f207ac8010a1a05042b040139472004c00186111429004e3718a3900ea004a05ec2750c660f52009c8b315f607040098003235e28545208803123222f443a8eef15d622d45b98b0516de1c3451192af0b362d5c72d80990db602f44ef82bf0dea0b2407f8584817b000c0e08013235e22d44598afb117a21d450a818d1482200c57592af1446166c5ab8b051cb6026407c8eef1e7222fc3bd88bb111e02f439f901f0746080c07a832f062502f616d8a410e1a1cc405e8317064e041489d89c903a6032a05ec59b123209d416486330315026633c881702da02f410d85d0802728e4371814f00ea070445e88751dde22cc5758afb116a2dcc58286050e1a2ca451181ff255e14ac07c8e5b084a004c4ef80990db21b6c54882bf140a1bd4317899d1392085c6358b4481332bec39b84bf0cf22d3c2b94013916a2c140e08a231cb622cc5758003255e03e457d81ff117a21d477788bf0ef62dbc3868b97023e0e3c4e483a3076a0edc1938ba70132004c36c8c0b0bda28140e882251b25047e1c7811e8383165c03a91a88377267410541b78baa2be45b98b0516de16840db86db1c6a2a4415090ef08461bd4413843719ed06de2ea8af916e62c145b78fb30e7243c42e382411e3a396c2bb41a78ce2195c32a88c1240a09520bdce2903c6074c6d78d8082cf0b3c1b48f3b1825056e318807e829f000c50a407987b243441ea403d8cee00f403c81d482671284285412786e6341208fcff522c246742ac82fa81a32dbc582881706ee2ae2055c38f096500f633b824c806b1cac07a400f8bb6053c24984ef024d000e01e800f0006003c8bc803d011a00d4054800f023e19c42ef80ab01c60b3c1b48709075207f400b88d70fe20d34128865b0cae338435f81fb0bf6107409740ab89ea00f4046811f03fa165c383800f01a2027433880bb006a02cc21781650c562ef41d188d919e202ac412817a823f007c01ec035007a084c02f800f196a19ec28a85190a3500f6007867b1a2204cc08f800f01a200d40fe803d13f247ec31e86e3116a2dcc0ad8c12807b00d402f8ae115f62bac00b89f1007a279a0adc1d10ffe2932099c00f0cf634440fe80d1006a017c00784f505061b9c4598afb15d6056c0b381330cf61c1c39d8cf1015620941d1817b8d160e44883839317f2378c31e929682cf056c37388b315f60a0c52387070381056e37388b315d60a0c8f8413394160594514412b85a20cea08fc00f006a19ec068805f03fa047c68889d2823f277437588b315d600f2068c00f00b303bc0f5400f801e0924068803500be016400780110f7e46bc37388b513e63a0c10940d1806a017c00786e711662bac27d8d610272047c6bd842501f2)))) (q (q (ReplayFast.packedGroup 6 0x1cdc39d868b074600f4022402d811a1c1c05480c3006200b40718055002e0b3c41c88d7048a205a016c7070b2e0d0c03e88d711ba00b401a407d86861c1c2cb8169097e1cec01a880f10de0a642e685cb00b60f2c0b680651cb6212c0f283c9024100d65828a87006900c638385971522212c4288b0515f62a4c4378169097e0a642e68ecd0c8603a42ea81e11571009e006805f0016004c33580030e1a1b9c45a8b05004e286c28583f9006217ec12a863b0c7a23048fd813d034e338435f846b14c900c602f86e7116a2c1450d89e5181a26dc2858b1d01ae3c7445e887505ce249445d888f167a2dcc5b78a3f1cb61bc42008c1313f200c401a86d90db630f415f86f4806b2c1428584011f661e3c07a40319436279402f8b1d01ae24941418595006a12ac5238031139d009e001800d00be1b9c4598afb0016004c3358707004e165c593873707461a2c01e804500ee050a022c185046900f65388de30c7a069a013c05f0dce22cc57d87070b2e1cdc25f88bd10ea22d44008169002e009c4ea8a110532173403e857303622d4c2ea856103b638da01ac6950205003600980ab001a002c01a808d0e0e165c01e80e3008a005c70288d708fa2daa055c0350116002c001803501620234383859705b600f4071801717f6236446b88dd0352213c40088750a1a142c72d85610abe316c20080b7097611fc07087a9108100f60058003006a02c40468597071e0794425886d0a1a316c0679185014500d60058013000600f450d803504d60ca43dc89b7147e23cc3718a0b009e19242558129145100d60058003007a286c009866b0dce22d44598b0515d6142c1fc80350bf633e472a863b148e282c0b288f7145100d60058003007a286c37388b5160a142c45e8875100222cc58e892505b6004c51f8a731cb6100401a89f90e162c84055855f0ac2172c25d847f016e06ba055c70b0dce22d4582850b0802396c47988bd10ea0b9c45f877b11662c7449282830b2a404c07c8a470baa38dc0f380b90f42210c17180e0806b000c01e800b14361b9c45a8b05147e396c45f877b163a033c4928013071e0bf4197832d051626dc05581b3113600d4523409b8dc601de2cb8707116a22cc45e828d160a200457d864310ea409c285855f097e16ac1f0884c807b00f4005800300ee1c1c2cb8e930b2e1c1c04d88d911ae2374427880110ea409c286850b0abe158417385cb07c220ec0a0409b8b2e1c1c0b48b27097e1cdc0c483c90ae6131c0b540278b2e1c1c459828d15f6009a03bc0770dc500f600580030dce22cc57d8169007a01de4598afb116a200438382db0b2e2c9c00b83a313d22d2c09b8c6d17aa0abc4d3403d8b2e190c00b8188804f0624321400b8026000c00581d7004e01dc02a803d01c501de33580fe807b000c009800b03ae009c02f80750dce22f443a88b315d62bec45a8b73160a27e44e8925b13d607ec3ce89f1100627a478e89f111fa27ac06291a3204e166c219863b096a12a409587ff0846074480b40278cd60034022863b1c0a06ac90281d51dbe072a005c013004e022c00580a9007a075c07182cf011a0ea43848077013a04b42ea8e6e807b009c01e407783ae07ac071400b804e004c0eb80e30116023403b809d0baa00f404d849500ea0ea409688dd10ea236404e8709018602cc3cd8bcf243e358c16b82d50866002c42484ed10fa17440d9812d11b22ef404e8709018602cc3cd8bcf0a5e0b5c16a81008137009c046801300ee075c07183a9025a237443a866b1b5e07540f18c5b00f6028c19782fb03da06e4929403d80ea0442013c01303ae000c386811f124a286c51f89f903d61b8c52388b516de2c145b9802700be073c4f282bf1dda0da417580d70bd6396c37a4027823e000c50d8013147e1b8c45e88751176223c0eb89f903d6291c05e802707460e9c1d280cb1dde00f40c181270b9613045db403d813600f4345869b022e068c1019244807b19ac01e40cb83ae27e41d283a7147e1b8c45e88751176223c45a8b6f148e175438685910136078c0e9807b04de032c5db84c90b8e119c093881b1086018c0d8866718160c7a065c4cd02b1026e335803d01361a2c1018116817b047c51f801303ae27e40f58a470baa1b8c1358329017a26dc2c8819b0195009e0bd8a1b147e1b8c45f877b117a21d445a8b0516de291c0eb89f9038209d401380e70e3e316c4db832f2595039e51f89250cd61c340ea849503561bd467b83f91df229ca013ca3f0dc622fc3bd8a4704ea075c4fc81c105b622ec44788b5160a2494335870d0b22039c08b8bb70406132404d8167024e081c1048026813719ac0ea809b007a06ac12c852881cf05ec37188bf0ef6291c3458253007a078c0e9871f00f6039c14f83d9036626dc19781ed05f5039e26680e702cf167c03a8a28823f004c0eb80030e1a047c1d4923907560eb447e89e902ce017c4e886e703f622d445d88b3117a22fc4f88b6f160a2dcc4478afb10ea1dec2ea8f1d032206b436d87311c6a0afc3be84230dea06f40c541ad8baa1b9c4598afb1176223c45a8b6f0fb23ecc0dd84a90a6204ac0f089348323167439a81b682cf075c1d489e90cd601dc4f885d50dc622d44598aeb02ce0c5c19383291376268c065807503a606ac92d91a3160613c40c841678752075c03b89f10dc6) (q (ReplayFast.packedGroup 6 0xc06040bf800602fa06bc00313c5034600189b4819f000c50c40cb80062912063c00314a503160018a08817b000c51340b9800628f203fc0170e1d01f600b871080e7000c4e64047800627da01dc6630a2d006e00180170076000c00d801102721b9445a807d1495006e00d804713ba2c6c0018a4500cb2cc40cc40478006006c00086e5116a2dbc5988bc7008e294c0cc89e4808f000c00b86e511662bec45d888f116a2cc45b785d5008e278c032867900fd011e37288b315f622ec44780ab15d622d403984f5008d01ce03980170dca22d459885d516de01944598afb1176223c33c8022816f005c3308cc0808f005c2ea88171f660b4c001801714a6248451380470b62162a053cb1b002e231a022c003008901e600b86e511662bec45d888f015622d494a85d516de2cc403288bf0ef6029c0c083ad253a0e2c03c40a7802e01fe307802280cb005c331871104f617b2030c0170dca22cc57d817d0c1e0fa201dca3d237e2cda00dc06100761b9445a8b310272004400d40618006011401d403f814e1b3201ac003002e24844fb9235059e0da488a8d051e722d6408a889d006a0f5414f87690fd20b1c030806520ae3d4c121403d8cbe057c34a86570caa0d2c3178e0708ae01fa01dc03b03fa000201dc03b0d921b9c01f86c10079029e703865480fb057c8a9404d802e2bac57d85a7122e2d3c2d884bf0ae500fe01d80031072292a01dc03d007628fc01f8003002e330451e403f8006005c51e815f0cbe1a5432a847d0dca22d45988dcf117a21d44598afb10022444302859704c205cc5938563097e015c0c384e70ae500ee01e803b00060134529403b807e00ec031c017198100ee001803f007a18140008509124227348cf816f0dca08fc36e8a4b116a22cc1908b6f16e6200465e816300c60afc22388211b3600ec6b04063802e000c24c84050abe28242d39013144d00fe01e803f009b1b9445a8b31221900fe001803d1242467c37280a7116a22ec45e88bf06862dbc5b98801167a21d43bd8063009a00fc0d88b8480c7005c03184a1093617bc80885d90bae3a6c2b287c3016e1472026c003139a197c137909d20d2080452583a30406226434a86232012041a01fc00312421bd201ec9e50c0a00040fe8003002e1b944598afb0cf222f443a89e30b2e09845938b37097e15cc1e38b768077005c5758afb213e245c2d89045054e15ca01ac0170d3d008e00b85008003000c0008021003d004e0018017011a02fc088803f01650006001802300be000c00b8001147a3dd44ed4001800200d40098003002e1b9c45a8b73160a28240da8fb30b76396c01e86dd0bae0afc07d40138dce22d45828b731662004a01ac8f313a5000602f80030002008e09189d48003000c00b80b900023dd451e400180061b9c45a8b31000204e4008803a80031b9c45a8b7316622c1405c80010026000c00b86e711662bec45a8b051242294c52290f10cf23c740d640018dce22d45b98b31160a02e400986050172114401a80231592000201ac6e7117a21d445a8b051166114436e8e5b017a000c00b8a5315d62bec8db8a2700da12fc5a780988027013403e8013002e00d203ec6e7116a1b7403e40138bb2004a000c003002e294c37388b315d62bec45a91b7144e01b411384bf1f66205c5a785b107ce000437c40138bae396c00940238006005c37388b516e62b7445d8b3d160a27348cf8fb306420ba440b8c8d0f2a037c2eb8e5b0ce6008c13b80fa817b404c00186dd0dce22d403e8a4a8173000c00b821313c623e44ed89e501421b9c146815f0cc622d445d88b3117a2cc44478afb10ea1c4c14c838319ca1d9c08e89d68157005c3478e5c80fb005c5b78b0516623ecc40b8fb51b9e0b4c0b08d690a1d01ce00b8387166d014609a8006808b00445254041828e29f4075403d802e034201ac6e9116a3ecc00b86e3116a2cc47da8b331c6e0b4c0b08be12131001e00386e280632c6c7a089f2805b005c37388b315d62bec2d88402800f001c45a40278006292a00bc00300a100562ce8b7b0dce10944598c990c35003e3838cf0801b08141cf88e4801712940974003801e002c6768cb502ee00440068139000608540fa81cd1af9003e007800b002a004451c4015802e003402f800b042604e438686e7116a2c1472d8f1d165222f443a8b73163a0b9c3f6850b00e6304c01382bf002a1b6437a8c3c804f2c1428584011cb63c7459488010db604ac01a87c3107a165402040158dce22d45828f1d16de00547d98e3705a605842df40178006002c0088a14802b1b7437388b516e62c1472d82bf1f66175c009c0fb08da0bb2006c00d001f003c00f400d80160044371800d002a22d4582814f0a1a142c06783f9002623da00ac6e3001604e40a788b5160a143445e887505b60b9c51188bd10ea22cc57585931af600bc37d9066802742dc59d8e54801b002c008800c801f0044005400d8016000c2278757042a35bc2c8911b001a284450f8c6d135a0cbc39081751fc2036400587571ade176c00a8492801b002c3ab911b029e085422785911ade288c4798c6d140a26c4007832f0dc605d47f080c68017000c009800b001a009c058808d0e0e165c016808b007a1c1c2cb80170062038a01ec66b11b2235c42788010a16157c1fc847d0bf618f409e40318cd6) (ReplayFast.packedGroup 6 0x22f443a88b315f622ec44785d50cc61984054405f800209a400b405d80a2284c506813b13f5011e4e7832b136d011667e8176802f005c022804680a700041968217172e12ac8b78053033e0432023c017008e1b944598afb018e3ce4040812c806b04b40104017802e00d402e8062806b1b9c45a8b3100fe005c01a805f0cbe042467c40a781822fd4279407d831e000202fc001006a005c312810b131201ec079805f197e000403e8367216e13ea02fc001002e00d432f8a751d71017602f805c80ab057c02a4035806a029a04cc179000100d6008809902461b9400b86050069048e00b81230dca22d45988139018200f403f41239072005a084c3f902110486000809503d2374a087c15f00c5042e43b800082131b9c45a8b051662142c921836f13d1029e0af8c73014d041e0008217065a0832074c62f0a4101a6000841b01e2154429284fb105e01a485b4017802e0044074802681f7060406240eb880e0002027c0010c9204c402780cf025212ac05e40e9802e00440cb40e19102000206ad187000102c600389a680ab2cc4792401780aa005c06380470162000441a82ef00e5015600b80470162031c02a80010f72009a02ac0731a4222cc57d8f3900ea04b200bc017013100ce162827d0461005e06a8777000202c43dc80331a62038447e89e900aa005a019c0b101c234c43348d1109ea00ca070c099018202c403a80010dce22d44598b3115f601fc093865f0d1607fc3dc86570caa0d2c8c4863b1c0d035669889f0816303540588047018e1b944598afb025a3ce206ec3830201035627a80b10196011c06380b9019e1b8c45988bf15f61dec139902902e2047c0e081f281631b9445a8b6f16622f1c8b592110132175445a8b3100fe198433188bd10ea22cc57d88bb111e02a660c8173014301fc35c877e813334c44fc405f85b6000202dc8d901c1006e2628086802b1a2c6f34001802a0004008823a8003026402f80a9017e005400083190212035400d80128003026402f80010222023405480bf01ba038c00f805b026e13ea04dc12d017a032c84280c48133017c038c4f50005017e02f80148063031c04d80ce802b0054008801f002a004401380150426004400c803080cb02f448b818d1b950186250838100ad01560808063116a22cc1c08383160a200457d81630b5605a403084b50942126c5a981150a2100ce4f889eb0276279a00bcd211375005600b80330c4a005405f80a9011a01542cb8065021203040cc8013021e23145d4868b15f63a8407d85b480cb005404680550b2e02fc00b80330c4a26240778109018201940874055802a02fc0fe810900ea004e00980b0802b00cc00a80990c0a0152032c68b192e34e43bc807080ab00d43734015813200cc00b8625002a01d409e813e802b01d400a80bc806b22f443a88b315f6165c0708141030603ac2b940338066000c04c8033006a019402a86e7116a22cc45e8afb15d621d405080cb0312039e0b180d780ea01b201ac033006a000e001801e806b00d404cc0c7027a279201ac033006a019405080cb0dce22d44598afb15d622f443a816301ae01b60b88b05017a04b4036852b16ae038481386070131035e37388b315f60d0c0c4807481431b9c45a8b31160a005c2f080a116520684048c27f020604cc02b40658246275201ac2230dce22d45988065012201dc09080348123033c7a089e88067005c019809d0036015407180c109ea007c05980a9017e19a4688806b01761a64217810b032601048ff84fa8037006c00f40338066031c4f2837f020100ce0198055002e024427a86e7116a22cc5988afb01ae009c520928b083618ec4ef8bcd1ff9035e27d8f7d026d024602391bd020100ce00b80330036277a032c12101ad00ce00b813d004e006e31e82ca802f006c12480c1003602fc084808d0152022c06180e9022202cc00b803300b7019446b4033813a02cc08880c1011a02fc61580e71e721a2c1d180e300661c5c7fe80d50122232c1848315177a32b2019c65f0066007a00bc5d500b6236446b88df111a2cc43bd9077002e077c25a83ab0d1e41bc645405b8baa05c40b3814100b612a438b8ffd161e232c0ec888d07a210cc095810681f7038434582f8807f1a542c68655007e381c0ad40e989ea000202dc6610cc6197c0b381711006038402d80e9096a1a2c1f48017049e2344272877b09c5005e07d928d034a108a00ac0170029026600b8098830b005c0df4021802e2f4a001c0030041016e00b805a81ef005c07b40cd802e0332064c0030191006600180188057000c015416d802e05b20c1c017051905fe00b817e8303000c28941238006048a0bec017047105ee00b8cb682ef005c3f2417580064882012c017004905ce00b87d882e3005c629416f802e16c20b5c01710c9059e00b867882c7005c8784161802e2cd20acc0031301053e00b81c28287000c0b8410f8006043a0a0c017097d04f600b8f74826f005c4124135802e487a097c0031a6504b600191b6811f000c047412780064832090c017242d047e0019234823b000c8ee4117802e1a9a08ac0171d3501b6001806c820f005c6894103802e40f2080c017166d03fe00b85ae81f7005c7da40f9802e178a07ac0171ac503ae00b829881cf005c5d340e1802e1cda06fc0170e71036600b855e8183))) (q (q (ReplayFast.packedGroup 6 0x6ac0a9403581be2e3c08b402b8012031c01180cf000e034463e88bd10ea22cc57d807715d622ec44788b5017202ac06b40298036009a011c009004e002400380d106521b9445e8875002207f406380070b2e00aa004c0190011006e00b84f5000e13ec133821d04c608b444c803514c90026022800700121b8c45e8b6700362c8c7988029009d0026004800700362c8c37288b51662008a01dc4f509f6010c61b4023802e0304074803e803720e40044005829a18bc6c987d502a210f400240098012006600880a88013006400480071646043a00cc009000e0064011804f00761b8c00d88b51166269c5088a13137e283494a817e8077001c0048a1b139e28fc4928a47136e011c514871b163a1b942ea84090802036c06988b5117622cc0248b6f167a223c57585ed00de41ac2d2803b0969008e00c8009000e2c8c37288b5117622cc5b7888f15f62f1c03a8063020209fc00d8a1b00462842014c007003602b4058401989ea00240fe800716461b9445980190099009613c827d0bed0066004800716461b9445a8b6f178e22f443a88b315f6200400b806302020a1c1b38289147e175433081948013005c00480250031006e00b83430dc6058468b88b507060e040148b0516622004286807f0942019c22c88410f8a04541f0801a804b0044004c0450132020c37188b516de2f1c1118079015e001c37188b516de2f1c45d888f10022cc458288b3002e0d0c2869059009a02c408183810a1601fc06984a1004a015c03384590012053c07c88410f8a021c2648092815f003404c80070241020e00b808311ed01e600389a71436284403c8a12812711fc04940ad916e286a054c019002d01e61948078809b28840268a4681030edc04040019caa0002053cac700010286758800081371ee400040979ba60002042ce9100010206453800080d3484c000405f9f4e000202ed0a1000101567dd800080a703cc00040518602000201cc38d000100d61798000806307c4000402183ee0002006c32d0001001e00b800700220062003c00d000e00e405080210062032c312810b006a029c3348026806300c403484f5018a24a405e4021802e001c01c802100be0144312810b014d014600b8007001a0084056400d8002003400b80070072052c33e805300020cbc1358a1b02c20d9c2f3400d8002001c006862510ee00d400b8039014e19f40a5400d80aa00d40038001002e00e4089814b0cfa0034028805c801b0004197800c80bf00043348ac5071a051c07690b71f89015603a8017006e4a02029c00100a3163c2ad404b8cd202a201cc0010672035201ac007002e00860008a710295001e01080070172028437288b5160a00d407d8007006a033c01080a10dca22f443a88b315d62bec45a80c7002e00bc065803101cd008e5098169004500be01c8000800f044c00b80c1005e014c01a8b49000e197c0af8055143500d60108034807f01fc0bb865f007d00d600080f1065e221449681c9015d00be010811308a200d44928a3f139e057413588b5117622f405b8b051662200459e8875009607f427a8a2905063f74142802f01b212ec0a4404b816e249450d81430202040c01d8781108a4aac0254035804200d402940238706008a01ac001002e014401a80398c5e00e201ac113000e00d201cc039076e229a029c6e3116a2cc40bb804f802e00de0278094806b1b8c45a8b6f178e22cc57d88bb111e2cc44df8a110102284c0b3816b11ea02dc02980228043000401a80c7010a0ce4010803707463664395809a804300d40104055807e015201ac035010a044c04b8051000e015450d40518002017c2ad40358002021409884510446044c04b84ab00a200d2042c0850042025c056c075013500860008131019e031c04b84ab019604b43718021116a22cc45e83ab15f62bac43a806c812f000419c80c8809f0004020804e810b011400b8095010700040f48f6280ab1b8c45a8b6f178e22cc57d88bb111e2cc450889fb0f1a284c796928d15de059c055876700a71ae407b404f84ce22b47d3866d04b900d64828a1b1422283450986e30b3a01e445a88b3117a008494a8afb10ea0f241d683ab02da174200bc0350022005c0828001002e014c0568317009e0284040816100aa0d9c0fc81f1012e02140418c72815b038402740558002005c18b81610dc60d9c45a839b0605014e000804f03ee05143408eb1025e04743008125083d013e00b804f006a00445bf404f809e00d4008808f0dc622d4582805500a5023e1ab8000809f00d409c80ad009e023a056c001006a03ac0ab8011015a041a003cd170052001a083cb490271014e07d80b8806b014c00b8317006a350405090f719ca09aa064c631042e310c8b04053800200d400b8053033a2c8a029c001020e45845cb8053178a0aea039c07306560342040c327137d00d600b80350102028619380728103005c01a826b01020282054c6550cae0d2c0d581c7038a4622050c26d002d0206000801716460c5c006c00d05f6017e1b38160806b017c063811f006a017c00b83290956034202fc05f002e0c5c06a86e3116a22ec45988bd16de2cc44478afb10ea2f1c064807f14de484433186610b5602ac050405f80be01d400086e3116a22cc5988afb22d629bc04092110f7207fa040c6e3116a2cc403f8b051762) (ReplayFast.packedGroup 5 0x2c0b2868b177a016a006c001003e00dc002800100ea038c1b7801300020234071800d1a0a235c598856d0009003600080090d16007c005c0c100d50026000800900160274000808b000202340008005000e02cc2d380cd01ea03dc00683ab0d1e200c406813511ba0e040a48caa801b001407a85a7019a00348a9885910de235c0b2879d02da027a006c005000e198c3bf83e9030a21b2005c00103fa000a004c00100e1001e00080c2800b02fc000c0190002001c005800d001201f403986e911662bec57580c7002e0014032862504560edc10f40018016002400680270196031c00380d118fa22cc57d8163117a21d457588b50002033c03680c6801b002c014800b004e003400580090196031c00380d10cd2000468880bd02ea31f42d38ebc801b005c0058037004d002e006800b0012001c59183170042025a006c00b062e0024003801716460084050805506ce10746e486648017003c00d8015000e1b9445e8b670012002c79888b516622c142f080dd001a286c031850b0cbe08a2006c00d1429003e00d80150012002c0778007002e189400889890216017c03d805300a2074400789b7139e282c8a782031e56187c3508d871535006e00581fd0012005c002c625012a00c410e8085186a249c002861d0072361c1af40158012002c00a807d0c4a1a5407e8089014a186a00ac01b0015003682c8d4900c2142a005c01d0016005452686e5116a2cc40818007160a2ca428488bf0ef622cc5758afb11762cf400485e113622904511816301fe24f40b7802d08ce0e040be881d0cca42741d1800d13920094019811b02322ed481b8433081900360038021001a0174187401d803a002c00386e5116a2c145948509136e308400389b70dca22fc3bd88b5160a00242f091ab0366018c250817d00ad007600580150dca22d45828b2911662bec5988103009e41646a4804d0b5605a4285827f02c6119c25083e8802b002c0048001149a01d437288b516622c1400485e120b235245948090801700540058a4c802b002c52080070dca22f45b38f31117e1dec43a88b315f622d459889b102c606cc0be80b48023008431e80a7100e2b140298068801f001c45b89b080171b9445a88010012002c00786690136286c506801101820054025400f8016002437288b315f6005c01b800f0099004631085a70d163bf406c400f8cd2344400380c100d61a2c00789b714522d8c505400b80120006334801700ea23dc0aa801d0002002c7e740098012009c0088009004e005c0048023019e001c0688c7d117e1dec4598afb0652031c0ac807702ce010401580cb006a0e8c1af805f0072)) (q (ReplayFast.packedGroup 2 0x34051808b036613d4059811101ee07f4005817b019a21b41c0818507d100360008249000200340048081005e1a8401d801e801b000400280e30182023c046800901ca00f4697400980020924004400b8002044462d80a2801300040018001003e0004004800d013a13d40598001011a169c3348d110176) (ReplayFast.packedGroup 0 0x10006002402c8001049200040028007011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h53 h58 h59 h64 h91 h96 h105 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z4106,Z897,Z897⟩,Z1701,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z287 7),Z3778,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1086 70),(R (R Z1876 u5 5) u53 53),(R u120 Z2793 120)⟩,⟨⟨(R Z495 u27 27),Z3915,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2106 105) 121),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z694 7),Z3996,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1496 32),Z2365,Z3352⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z947,Z4126,Z947,Z947⟩,Z1743,(R Z2645 u123 123)⟩,⟨⟨Z315,Z3824,Z315,Z315⟩,(R u7 Z1126 7),(R u6 Z1924 6),(R u120 Z2839 120)⟩,⟨⟨(R Z551 u44 44),Z3935,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1390,Z2156,Z3204⟩,⟨⟨(R u71 Z730 71),Z4016,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1533 u96 96),(R u48 Z2390 48),Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,(R Z4153 u53 53),Z988,Z988⟩,Z1778,Z2688⟩,⟨⟨(R Z391 u41 41),Z3866,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u32 Z1165 32),(R u7 Z1968 7),(R u120 Z2891 120)⟩,⟨⟨(R Z602 u5 5),Z3956,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1427 u96 96),Z2214,(R Z3237 u59 59)⟩,⟨⟨(R u1 Z802 1),Z4038,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1579 91),(R Z2429 u112 112),Z3443⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3724,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1041,Z1827,Z2770⟩,⟨⟨Z442,Z3895,Z442,Z442⟩,Z1275,(R u71 Z2004 71),Z3052⟩,⟨⟨(R u6 Z647 6),Z3976,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1478 u125 125),(R (R Z2299 u41 41) u46 46),Z3318⟩,⟨⟨Z863,Z4060,Z863,Z863⟩,(R u1 Z1647 1),Z2541,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z911,Z4111,Z911,Z911⟩,Z1710,Z2613⟩,⟨⟨(R u7 Z297 7),Z3784,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1095 70),Z1886,Z2804⟩,⟨⟨(R u91 Z510 91),Z3919,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1356 91),Z2117,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z701 7),Z4002,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1506,(R Z2377 u112 112),Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3645,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z973 u52 52),Z4131,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1749,Z2676⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3835,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),(R u70 Z1941 70),Z2844⟩,⟨⟨Z560,Z3940,Z560,Z560⟩,(R u32 Z1394 32),Z2188,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u32 Z745 32),Z4022,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1538 32),Z2395,Z3420⟩⟩,⟨⟨⟨Z162,Z3696,Z162,Z162⟩,⟨Z1000,(R Z4159 u53 53),Z1000,Z1000⟩,Z1789,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z405 65),Z3875,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u120 Z1196 120),(R u7 Z1976 7),(R u120 Z2900 120)⟩,⟨⟨Z618,Z3960,Z618,Z618⟩,Z1438,Z2257,Z3257⟩,⟨⟨(R u65 Z821 65),(R Z4043 u53 53),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1593 32),(R u48 Z2444 48),Z3462⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3739,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1051 u69 69),Z1835,(R u120 Z2780 120)⟩,⟨⟨Z450,Z3899,Z450,Z450⟩,(R Z1291 u58 58),(R u48 Z2016 48),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3980,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1482 32),(R u105 Z2303 105),Z3323⟩,⟨⟨Z873,Z4079,Z873,Z873⟩,(R u1 Z1659 1),Z2560,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z4116,Z928,Z928⟩,Z1722,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z303 71),Z3791,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1102 70),(R Z1900 u69 69),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z522,Z3925,Z522,Z522⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R (R Z2142 u41 41) u46 46) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z709,(R Z4006 u53 53),Z709,Z709⟩,Z1516,Z2382,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3654,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z977 u52 52),Z4137,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1757,(R u120 Z2680 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3854,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1148 71),(R u70 Z1949 70),Z2849⟩,⟨⟨Z577,Z3944,Z577,Z577⟩,(R u91 Z1405 91),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3226⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z4027 u53 53),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1550,Z2401,Z3427⟩⟩,⟨⟨⟨Z188,Z3712,Z188,Z188⟩,⟨Z1004,Z4166,Z1004,Z1004⟩,Z1799,Z2730⟩,⟨⟨Z424,Z3879,Z424,Z424⟩,(R u57 Z1225 57),(R u71 Z1991 71),(R u120 Z2908 120)⟩,⟨⟨(R Z627 u69 69),Z3966,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1452,Z2264,(R Z3261 u125 125)⟩,⟨⟨Z845,Z4049,Z845,Z845⟩,(R u32 Z1608 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3500⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3760,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1060 6),Z1846,Z2784⟩,⟨⟨Z463,Z3903,Z463,Z463⟩,(R Z1295 u58 58),(R u120 Z2049 120),Z3097⟩,⟨⟨(R u70 Z674 70),Z3984,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,(R u105 Z2309 105),Z3328⟩,⟨⟨Z880,Z4084,Z880,Z880⟩,(R u105 (R u65 Z1675 65) 105),(R Z2566 u58 58),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3623,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z935 91),Z4121,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1731,Z2639⟩,⟨⟨(R u71 Z311 71),Z3816,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1113 7),(R u6 Z1912 6),(R u120 Z2835 120)⟩,⟨⟨Z532,(R Z3929 u53 53),Z532,Z532⟩,(R u32 Z1386 32),(R u105 Z2148 105),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4012,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1528 u96 96),(R u48 Z2386 48),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,(R Z4148 u53 53),Z981,Z981⟩,Z1769,(R u120 Z2684 120)⟩,⟨⟨(R u1 Z376 1),Z3861,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),Z1958,(R u120 Z2887 120)⟩,⟨⟨Z590,Z3948,Z590,Z590⟩,Z1415,(R u105 Z2200 105),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4032,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u91 Z1573 91),Z2422,Z3436⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3718,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1034,(R (R Z1823 u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨Z433,Z3883,Z433,Z433⟩,(R Z1237 u27 27),(R u71 Z1999 71),(R u57 Z2923 57)⟩,⟨⟨(R u6 Z635 6),(R Z3970 u53 53),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1462,(R Z2271 u112 112),(R u120 Z3295 120)⟩,⟨⟨Z854,Z4054,Z854,Z854⟩,(R (R u32 Z1612 32) u64 64),(R u57 Z2497 57),Z3510⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3764,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1073 6),Z1850,Z2788⟩,⟨⟨Z474,Z3907,Z474,Z474⟩,(R Z1316 u89 89),(R u121 (R u105 Z2098 105) 121),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z682,Z3992,Z682,Z682⟩,Z1491,(R u105 Z2320 105),Z3337⟩,⟨⟨Z889,Z4089,Z889,Z889⟩,Z1693,Z2583,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z898,Z4107,Z898,Z898⟩,Z1704,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z293 7),Z3780,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1089 70),Z1880,(R u120 Z2794 120)⟩,⟨⟨(R Z500 u27 27),Z3916,(R Z500 u27 27),(R Z500 u27 27)⟩,(R Z1321 u122 122),(R u121 (R u105 Z2107 105) 121),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z695 7),Z3997,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1497 32),Z2372,Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3641,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,(R Z4127 u53 53),Z951,Z951⟩,Z1744,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3825,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1127 7),(R u70 Z1935 70),(R u120 Z2840 120)⟩,⟨⟨(R Z552 u44 44),Z3936,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1391,Z2161,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4018,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,(R u48 Z2392 48),Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z993,Z4155,Z993,Z993⟩,Z1780,Z2689⟩,⟨⟨(R u65 Z396 65),Z3868,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1168 32),(R u7 Z1971 7),(R u120 Z2893 120)⟩,⟨⟨Z609,Z3957,Z609,Z609⟩,Z1428,(R Z2221 u123 123),Z3245⟩,⟨⟨(R u1 Z806 1),Z4039,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1584 u96 96),(R Z2430 u112 112),Z3445⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3733,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1043,Z1828,Z2771⟩,⟨⟨Z443,Z3896,Z443,Z443⟩,Z1277,Z2005,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3977,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1479 u89 89) u125 125),(R Z2300 u46 46),Z3319⟩,⟨⟨Z866,Z4061,Z866,Z866⟩,(R u1 Z1650 1),Z2547,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z919 u27 27),Z4112,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1715,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3786,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1097 70),Z1890,Z2806⟩,⟨⟨(R u91 Z512 91),Z3920,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1365 91),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z703 7),Z4003,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,(R Z2378 u112 112),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3651,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z974 u52 52),Z4133,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1751,Z2677⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3837,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2845⟩,⟨⟨Z574,Z3941,Z574,Z574⟩,Z1395,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨(R u48 Z746 48),Z4023,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1543 32),Z2396,Z3422⟩⟩,⟨⟨⟨Z163,Z3707,Z163,Z163⟩,⟨Z1001,(R Z4160 u53 53),Z1001,Z1001⟩,Z1794,Z2693⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3876,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u120 Z1202 120),(R u7 Z1977 7),(R u120 Z2902 120)⟩,⟨⟨Z619,Z3961,Z619,Z619⟩,Z1440,Z2258,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4045,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1595 32),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3477⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3756,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1053 u69 69),Z1836,(R u120 Z2781 120)⟩,⟨⟨Z457,Z3900,Z457,Z457⟩,(R Z1292 u58 58),(R u48 Z2022 48),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z668 70),Z3981,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1483 32),Z2304,Z3324⟩,⟨⟨Z875,Z4080,Z875,Z875⟩,(R Z1661 u41 41),(R (R Z2562 u52 52) u58 58),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z929 91),Z4117,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1725,Z2626⟩,⟨⟨(R u71 Z308 71),Z3792,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1103 70),(R Z1901 u69 69),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z527,Z3926,Z527,Z527⟩,(R (R u91 Z1373 91) u123 123),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4009,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1517,(R u48 Z2383 48),Z3382⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,⟨Z978,Z4138,Z978,Z978⟩,Z1760,Z2681⟩,⟨⟨Z368,Z3858,Z368,Z368⟩,(R u71 Z1150 71),(R u70 Z1950 70),Z2850⟩,⟨⟨Z578,Z3945,Z578,Z578⟩,(R u91 Z1409 91),(R (R Z2195 u44 44) u59 59),Z3227⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4029,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1560 u27 27),Z2419,Z3432⟩⟩,⟨⟨⟨Z189,Z3713,Z189,Z189⟩,⟨Z1006,Z4167,Z1006,Z1006⟩,Z1800,Z2742⟩,⟨⟨Z425,Z3880,Z425,Z425⟩,(R u57 Z1226 57),(R u71 Z1993 71),(R u120 Z2909 120)⟩,⟨⟨(R Z628 u69 69),Z3967,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1454,Z2265,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z847,Z4051,Z847,Z847⟩,(R (R u32 Z1609 32) u64 64),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3501⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3761,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1063 6),Z1847,Z2785⟩,⟨⟨Z466,Z3904,Z466,Z466⟩,Z1306,(R Z2059 u112 112),Z3098⟩,⟨⟨(R u70 Z676 70),Z3987,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2311,Z3331⟩,⟨⟨Z882,(R Z4085 u53 53),Z882,Z882⟩,(R u65 Z1679 65),(R (R Z2567 u52 52) u58 58),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3629,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z4122,Z937,Z937⟩,Z1733,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z312 71),Z3817,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1116 7),(R u6 Z1915 6),(R u120 Z2836 120)⟩,⟨⟨Z538,(R Z3930 u53 53),Z538,Z538⟩,(R u32 Z1387 32),(R u105 Z2150 105),Z3198⟩,⟨⟨(R u71 Z726 71),Z4013,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1529 u96 96),(R u48 Z2387 48),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3663,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z4150,Z982,Z982⟩,Z1773,(R u120 Z2685 120)⟩,⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),(R u7 Z1962 7),(R u120 Z2888 120)⟩,⟨⟨Z596,Z3951,Z596,Z596⟩,Z1416,Z2201,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z792,Z4034,Z792,Z792⟩,Z1575,Z2424,Z3437⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3719,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1035,(R (R Z1824 u44 44) u52 52),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z434,Z3884,Z434,Z434⟩,Z1269,(R u71 Z2000 71),(R u57 Z2925 57)⟩,⟨⟨(R u6 Z638 6),Z3973,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1468,(R Z2272 u112 112),(R u120 Z3301 120)⟩,⟨⟨Z856,Z4056,Z856,Z856⟩,(R (R u32 Z1613 32) u64 64),(R u57 Z2502 57),Z3512⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3773,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1074 6),Z1851,(R u120 Z2790 120)⟩,⟨⟨Z478,Z3908,Z478,Z478⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2100 105) 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z686,Z3993,Z686,Z686⟩,(R u32 Z1492 32),(R Z2326 u125 125),Z3339⟩,⟨⟨Z892,Z4102,Z892,Z892⟩,Z1695,(R (R Z2588 u113 113) u122 122),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3598,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,(R Z4108 u53 53),Z902,Z902⟩,Z1705,Z2594⟩,⟨⟨(R u7 Z294 7),Z3782,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1091 70),Z1881,Z2796⟩,⟨⟨(R u91 Z503 91),Z3917,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1353 91),(R u121 (R u105 Z2109 105) 121),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z697 7),Z3998,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1499,Z2374,Z3359⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3642,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z954,Z4129,Z954,Z954⟩,Z1746,(R u120 Z2674 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3830,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1129 7),(R u70 Z1938 70),(R u120 Z2841 120)⟩,⟨⟨(R Z553 u44 44),Z3937,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1392 32),(R Z2169 u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z735,Z4020,Z735,Z735⟩,(R u32 Z1536 32),Z2393,Z3415⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨Z994,Z4156,Z994,Z994⟩,Z1784,(R u120 Z2690 120)⟩,⟨⟨(R u65 Z399 65),Z3873,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1174 32),(R u7 Z1973 7),(R u120 Z2896 120)⟩,⟨⟨Z612,Z3958,Z612,Z612⟩,Z1431,Z2252,Z3246⟩,⟨⟨(R u1 Z811 1),Z4041,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1588 32),(R Z2431 u112 112),Z3446⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3735,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1045,Z1830,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z446,Z3897,Z446,Z446⟩,Z1283,Z2011,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z656 u46 46),Z3978,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2301 u41 41) u46 46),Z3320⟩,⟨⟨Z868,Z4062,Z868,Z868⟩,(R u1 Z1653 1),Z2548,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z924 u27 27),Z4113,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1716,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z301 71),Z3787,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1099 70),Z1892,Z2823⟩,⟨⟨(R u91 Z516 91),Z3921,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3158⟩,⟨⟨(R u7 Z704 7),Z4004,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,(R Z2379 u112 112),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3652,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z975 u52 52),Z4134,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1752,(R u120 Z2678 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3840,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2846⟩,⟨⟨Z575,Z3942,Z575,Z575⟩,(R u91 Z1403 91),(R (R Z2192 u41 41) u44 44),Z3211⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4025,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1544 32),Z2398,Z3424⟩⟩,⟨⟨⟨Z164,Z3708,Z164,Z164⟩,⟨Z1002,(R Z4161 u53 53),Z1002,Z1002⟩,Z1796,Z2697⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3877,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R Z1210 u96 96),(R u7 Z1978 7),(R u120 Z2906 120)⟩,⟨⟨Z622,Z3962,Z622,Z622⟩,Z1450,Z2259,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4046,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1599 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3488⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3758,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1054 u69 69),Z1839,(R u120 Z2782 120)⟩,⟨⟨Z459,Z3901,Z459,Z459⟩,(R Z1293 u58 58),(R Z2034 u56 56),Z3095⟩,⟨⟨(R u70 Z670 70),Z3982,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1484 32),Z2306,Z3325⟩,⟨⟨Z876,Z4081,Z876,Z876⟩,(R u65 Z1670 65),(R (R Z2563 u52 52) u58 58),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,(R Z4118 u53 53),Z931,Z931⟩,Z1727,Z2627⟩,⟨⟨(R u71 Z309 71),Z3810,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1105,Z1905,(R u120 Z2833 120)⟩,⟨⟨Z528,Z3927,Z528,Z528⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u105 Z2144 105),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4010,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1525,(R u48 Z2384 48),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3658,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z979,Z4139,Z979,Z979⟩,Z1763,Z2682⟩,⟨⟨(R u1 Z370 1),Z3859,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),(R u70 Z1951 70),Z2858⟩,⟨⟨Z579,Z3946,Z579,Z579⟩,(R u91 Z1410 91),(R (R Z2196 u41 41) u59 59),Z3231⟩,⟨⟨Z766,Z4030,Z766,Z766⟩,(R u91 Z1571 91),Z2420,Z3433⟩⟩,⟨⟨⟨Z190,Z3715,Z190,Z190⟩,(R (R Z1027 u5 5) u53 53),Z1806,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z428,Z3881,Z428,Z428⟩,(R u57 Z1234 57),(R u71 Z1994 71),(R u120 Z2910 120)⟩,⟨⟨(R Z631 u69 69),Z3968,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1456,Z2269,Z3291⟩,⟨⟨Z849,Z4052,Z849,Z849⟩,(R (R u32 Z1610 32) u64 64),(R u57 Z2490 57),Z3508⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3762,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),Z1848,Z2786⟩,⟨⟨Z469,Z3905,Z469,Z469⟩,Z1309,(R u121 (R u105 Z2093 105) 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3988,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,(R u105 Z2313 105),Z3333⟩,⟨⟨Z884,Z4087,Z884,Z884⟩,(R u105 (R u65 Z1681 65) 105),Z2579,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z939 91),Z4123,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1736,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z313 71),Z3818,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),(R u6 Z1918 6),(R u120 Z2837 120)⟩,⟨⟨Z548,Z3933,Z548,Z548⟩,(R u32 Z1388 32),(R u105 Z2152 105),Z3199⟩,⟨⟨(R u71 Z727 71),Z4014,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1530 u96 96),(R u48 Z2388 48),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3665,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4151,Z986,Z986⟩,Z1775,(R u120 Z2686 120)⟩,⟨⟨(R u1 Z382 1),Z3863,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1158,(R u7 Z1965 7),(R u120 Z2889 120)⟩,⟨⟨Z599,Z3952,Z599,Z599⟩,Z1417,(R u105 Z2209 105),(R Z3235 u64 64)⟩,⟨⟨(R u1 Z795 1),Z4036,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,Z2425,Z3439⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3721,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1037,(R (R Z1825 u44 44) u52 52),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z437,Z3885,Z437,Z437⟩,Z1271,(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z641 6),Z3974,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1476 u89 89) u125 125),Z2276,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z858,Z4057,Z858,Z858⟩,Z1640,(R u57 Z2503 57),Z3515⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3775,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1076 6),Z1852,(R u120 Z2791 120)⟩,⟨⟨Z481,Z3911,Z481,Z481⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2102 105) 121),(R Z3103 u123 123)⟩,⟨⟨(R u7 Z688 7),Z3994,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1493 32),Z2361,Z3341⟩,⟨⟨Z894,Z4103,Z894,Z894⟩,Z1696,(R (R Z2589 u113 113) u122 122),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3602,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z4110,Z905,Z905⟩,Z1707,Z2606⟩,⟨⟨(R u7 Z296 7),Z3783,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1093 70),Z1884,Z2797⟩,⟨⟨(R u91 Z506 91),Z3918,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1354 91),(R u105 Z2112 105),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z700 7),Z4001,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1500,(R Z2376 u112 112),Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3644,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z4130,Z972,Z972⟩,Z1748,Z2675⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3833,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1130 7),(R u70 Z1940 70),Z2843⟩,⟨⟨Z557,Z3938,Z557,Z557⟩,(R u32 Z1393 32),Z2170,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z739,Z4021,Z739,Z739⟩,(R u32 Z1537 32),Z2394,Z3417⟩⟩,⟨⟨⟨Z161,Z3692,Z161,Z161⟩,⟨Z998,Z4157,Z998,Z998⟩,Z1786,(R u120 Z2691 120)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3874,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R Z1186 u56 56),(R u7 Z1974 7),(R u120 Z2899 120)⟩,⟨⟨Z616,Z3959,Z616,Z616⟩,Z1434,Z2253,Z3247⟩,⟨⟨Z814,Z4042,Z814,Z814⟩,(R u32 Z1590 32),(R Z2433 u112 112),Z3458⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3737,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1048,Z1832,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z448,Z3898,Z448,Z448⟩,Z1286,(R u48 Z2013 48),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3979,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,(R Z2302 u41 41),Z3321⟩,⟨⟨Z872,Z4078,Z872,Z872⟩,(R u1 Z1656 1),Z2551,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z926 91),Z4114,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1721,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z302 71),Z3789,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1100 70),Z1895,Z2824⟩,⟨⟨(R u91 Z519 91),Z3922,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),(R Z4005 u53 53),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1514,(R Z2381 u112 112),Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3653,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z976 u52 52),(R Z4135 u53 53),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1754,(R u120 Z2679 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3841,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1146 71),(R u70 Z1947 70),Z2847⟩,⟨⟨Z576,Z3943,Z576,Z576⟩,(R u91 Z1404 91),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3225⟩,⟨⟨(R u32 Z751 32),Z4026,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1549,Z2399,Z3425⟩⟩,⟨⟨⟨Z187,Z3710,Z187,Z187⟩,⟨Z1003,Z4165,Z1003,Z1003⟩,Z1798,Z2729⟩,⟨⟨Z421,Z3878,Z421,Z421⟩,(R u57 Z1223 57),(R u71 Z1988 71),(R u120 Z2907 120)⟩,⟨⟨Z625,Z3965,Z625,Z625⟩,Z1451,Z2263,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4047,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1601 32),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3491⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3759,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1057,Z1841,(R u120 Z2783 120)⟩,⟨⟨Z460,Z3902,Z460,Z460⟩,(R Z1294 u58 58),(R u120 Z2043 120),Z3096⟩,⟨⟨(R u70 Z673 70),Z3983,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1485 32),(R u105 Z2307 105),Z3327⟩,⟨⟨Z878,Z4083,Z878,Z878⟩,(R u65 Z1673 65),(R (R Z2565 u52 52) u58 58),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z933 91),Z4120,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1730,Z2630⟩,⟨⟨(R u71 Z310 71),Z3811,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1110,(R u6 Z1909 6),(R u120 Z2834 120)⟩,⟨⟨Z529,Z3928,Z529,Z529⟩,Z1375,(R u105 Z2147 105),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u71 Z721 71),Z4011,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1526,(R u48 Z2385 48),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3660,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,Z4147,Z980,Z980⟩,Z1768,Z2683⟩,⟨⟨(R u1 Z373 1),Z3860,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),Z1952,(R u120 Z2886 120)⟩,⟨⟨Z580,Z3947,Z580,Z580⟩,(R u91 Z1411 91),(R u105 Z2198 105),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4031,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u91 Z1572 91),Z2421,Z3434⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3716,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1028 u5 5) u53 53),(R (R Z1820 u44 44) u52 52),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z431,Z3882,Z431,Z431⟩,(R u57 Z1235 57),(R u71 Z1997 71),(R u120 Z2911 120)⟩,⟨⟨Z633,(R Z3969 u53 53),Z633,Z633⟩,Z1457,(R Z2270 u112 112),(R u120 Z3292 120)⟩,⟨⟨Z852,Z4053,Z852,Z852⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2496 57),Z3509⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3763,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1071 6),Z1849,Z2787⟩,⟨⟨Z472,Z3906,Z472,Z472⟩,Z1312,(R u121 (R u105 Z2096 105) 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3991,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,(R u105 Z2315 105),Z3335⟩,⟨⟨Z886,Z4088,Z886,Z886⟩,(R u105 (R u65 Z1684 65) 105),Z2580,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3633,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z942 91),Z4125,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1741,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3823,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1120 7),(R u6 Z1921 6),(R u120 Z2838 120)⟩,⟨⟨(R Z550 u44 44),Z3934,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1389,Z2154,Z3200⟩,⟨⟨(R u71 Z729 71),Z4015,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1531 u96 96),(R u48 Z2389 48),Z3408⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3666,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,Z4152,Z987,Z987⟩,Z1777,Z2687⟩,⟨⟨(R u1 Z385 1),Z3864,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1163,(R u7 Z1967 7),(R u120 Z2890 120)⟩,⟨⟨(R Z601 u5 5),Z3955,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1421,(R u105 Z2211 105),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4037,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1578 91),Z2427,Z3441⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3722,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1039,Z1826,Z2753⟩,⟨⟨Z440,Z3886,Z440,Z440⟩,Z1274,(R u71 Z2003 71),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3975,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2297 u41 41) u46 46),Z3317⟩,⟨⟨Z860,(R Z4058 u53 53),Z860,Z860⟩,(R u1 Z1644 1),(R Z2511 u53 53),Z3517⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3776,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1077 6),(R (R Z1875 u5 5) u53 53),(R u120 Z2792 120)⟩,⟨⟨Z487,Z3912,Z487,Z487⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2104 105) 121),(R Z3104 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3995,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1494 32),Z2363,Z3351⟩,⟨⟨Z896,Z4104,Z896,Z896⟩,Z1698,(R (R Z2591 u113 113) u122 122),Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
