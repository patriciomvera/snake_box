import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2457789 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 11274616839) (lf 286739) (lf 286739)) (lf 1035920284480454790) (lf 13356277955) (lf 1908841)) (node (node (lf 1433759) (lf 136349643374616) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 1679437) (lf 139104127590573)) (node (node (lf 252215324504653832) (lf 138552827412566) (lf 252215324504653832) (lf 252215324504653832)) (lf 4362543157) (lf 990910679573102740) (lf 17249050873)) (node (lf 8191210140627843104918) (lf 95509714830349899919622172) (lf 778327) (lf 3342661))) (node (node (node (lf 172037) (lf 15301640199) (lf 172037) (lf 172037)) (lf 6789194545579406164104) (lf 97926090784102505085681668) (lf 136904835915945)) (node (node (lf 3422724115) (lf 12080185396) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715651750) (lf 14832738501) (lf 1076488969238724782)) (node (lf 102814874558611) (lf 66524816023593) (lf 136354006220952) (lf 3178765)) (node (lf 1335331) (lf 139100905971885) (lf 6308986960) (lf 3162479))) (node (node (node (lf 40134926082057) (lf 12483436602) (lf 40134926082057) (lf 40134926082057)) (lf 129205167022243) (lf 56630687883331) (lf 495454789460115498)) (node (node (lf 46732801187861) (lf 128655343566906) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 13893198023) (lf 1153052362061512880)) (node (lf 4093878293) (lf 1116998273120665752) (lf 6241869909) (lf 3162391)) (node (lf 55528357437477) (lf 516127) (lf 59930162520133) (lf 10201636888))) (node (node (node (lf 1417373) (lf 15704662122) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 1663051) (lf 13429788191944845393964)) (node (node (lf 5838675991) (lf 15435874376) (lf 5838675991) (lf 5838675991)) (lf 103366442524820) (lf 1794263) (lf 8389492796)) (node (lf 4228128799) (lf 35738222026797) (lf 121510733455565) (lf 3227943)) (node (lf 8412490009117514285188) (lf 106115691323553) (lf 1892455) (lf 14630821978)))) (node (node (node (node (lf 1204357) (lf 12482723847) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 1630403) (lf 66527500755017)) (node (node (lf 1187857) (lf 105564391079976) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 6241787981) (lf 7449960527)) (node (node (lf 119307817394325) (lf 136354072559706) (lf 119307817394325) (lf 119307817394325)) (lf 4362543145) (lf 5839044630) (lf 141304157634752)) (node (lf 35736342732825) (lf 106115557187741) (lf 6376087631) (lf 3195211))) (node (node (node (lf 1220741) (lf 15704342535) (lf 1220741) (lf 1220741)) (lf 8560118009301034123400) (lf 125908377182403) (lf 16712016041)) (node (node (lf 10403094675) (lf 125356405981236) (lf 10403094675) (lf 10403094675)) (lf 11215841098488869093392) (lf 1695823) (lf 16040927409)) (node (lf 120409073868947) (lf 106115288703129) (lf 51683221266458) (lf 3293453)) (node (lf 6644080675) (lf 9298010295745849426076) (lf 6174670880) (lf 3342703))) (node (node (node (lf 684626317392527492) (lf 1187912) (lf 684626317392527492) (lf 684626317392527492)) (lf 1053944578930204834) (lf 127007486173379) (lf 1071986469458493610)) (node (node (lf 99516339626131) (lf 116561118134336) (lf 99516339626131) (lf 99516339626131)) (lf 417811) (lf 8781650092566125297862) (lf 2039929)) (node (lf 10537361557) (lf 279256166205636634) (lf 51133398294605) (lf 3293463)) (node (lf 88255274378863047984037892) (lf 105565935583390) (lf 486445941139456068) (lf 12080685108))) (node (node (node (lf 647185) (lf 16912621692) (lf 647185) (lf 647185)) (lf 11879686309) (lf 12175328513094859710530) (lf 15906726061)) (node (node (lf 87421443301523) (lf 117661971955796) (lf 87421443301523) (lf 87421443301523)) (lf 4228325415) (lf 1794195) (lf 139104127525053)) (node (lf 6375596059) (lf 33539064504349) (lf 139103053766813) (lf 3309867)) (node (lf 2751782947) (lf 141300197728417) (lf 495453140528414758) (lf 15436128358)))) (node (node (node (node (lf 1335431) (lf 589831) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 55530236715075) (lf 66527500738601)) (node (node (lf 663569) (lf 119858042454056) (lf 663569) (lf 663569)) (lf 12819243183) (lf 7315628109) (lf 13503516619794991923246)) (node (node (lf 7969822190145161576596) (lf 136354743648356) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8120639529) (lf 119311441649815) (lf 3219847)) (node (lf 87045020344130017658339344) (lf 139100906021045) (lf 122610245099727) (lf 3342673))) (node (node (node (lf 73735) (lf 16912449543) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 1026937276495052932) (lf 61030211084363)) (node (node (lf 1269907) (lf 138550545711156) (lf 1269907) (lf 1269907)) (lf 12953460911) (lf 6375989323) (lf 17248919729)) (node (lf 1286173) (lf 136901614280857) (lf 122610379350219) (lf 3244303)) (node (lf 11476967587) (lf 4362592303) (lf 6778806307) (lf 57349))) (node (node (node (lf 630813) (lf 14362484822) (lf 630813) (lf 630813)) (lf 4094009387) (lf 1035945575395639430) (lf 68726792478821)) (node (node (lf 117110136316053) (lf 126456722931776) (lf 117110136316053) (lf 117110136316053)) (lf 29140480991253) (lf 5436448841) (lf 140754200363224)) (node (lf 12684894365) (lf 105015911211163) (lf 6241820749) (lf 3277083)) (node (lf 99517413499043) (lf 35738356260897) (lf 486445941139210276) (lf 12885991488))) (node (node (node (lf 647199) (lf 105563317338136) (lf 647199) (lf 647199)) (lf 15906218149) (lf 129206375243971) (lf 139104127639757)) (node (node (lf 963853893275631750) (lf 128657088397396) (lf 963853893275631750) (lf 963853893275631750)) (lf 3422871575) (lf 6174711828) (lf 139104060407996)) (node (lf 10805829787) (lf 35738221977645) (lf 995415378645057692) (lf 3244337)) (node (lf 6912548903) (lf 9445602264933595480224) (lf 128108608413863) (lf 16644087928)))) (node (node (node (node (lf 1597603) (lf 14362001415) (lf 1597603) (lf 1597603)) (lf 3837174995301750325256) (lf 46734412161093) (lf 136904835916005)) (node (node (lf 1712273) (lf 136350717116456) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 15906480331) (lf 16040911055)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 136903762026649) (lf 3350935)) (node (lf 725166411895472272) (lf 106115557138589) (lf 122609909481630) (lf 3178861))) (node (node (node (lf 1122439) (lf 11275477032) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 56629748359235) (lf 61030076801067)) (node (node (lf 46732801122323) (lf 117660227125306) (lf 46732801122323) (lf 46732801122323)) (lf 12953460905) (lf 7449862223) (lf 1153052362330144976)) (node (lf 6241361947) (lf 136901614182553) (lf 14967070875) (lf 3178773)) (node (lf 29139809902627) (lf 516155) (lf 7181459523) (lf 1187845))) (node (node (node (lf 1417361) (lf 15302008932) (lf 1417361) (lf 1417361)) (lf 7315267629) (lf 468418346611163204) (lf 68726792478765)) (node (node (lf 7822230220957683957892) (lf 14227767368) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 252230719546621972) (lf 1761493) (lf 1153058409375531192)) (node (lf 14832607389) (lf 103366643761306) (lf 8389369885) (lf 3195173)) (node (lf 125905692598437) (lf 292766964886405152) (lf 129757943210148) (lf 14228168788))) (node (node (node (lf 1695889) (lf 119856968712216) (lf 1695889) (lf 1695889)) (lf 3288719403) (lf 129207314768067) (lf 15906676909)) (node (node (lf 13745439023113) (lf 125358687682646) (lf 13745439023113) (lf 13745439023113)) (lf 30789681332246) (lf 14832804037) (lf 901182)) (node (lf 12819095707) (lf 68723839311901) (lf 1826911) (lf 3309885)) (node (lf 127004935774371) (lf 5033730115) (lf 1071984270166769830) (lf 1105937))))) (node (node (node (node (node (lf 548883) (lf 11275395112) (lf 548883) (lf 548883)) (lf 1035923583082487942) (lf 13624713411) (lf 66527500755045)) (node (node (lf 1695903) (lf 138548666662936) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 5167996997) (lf 9298226494919463764140)) (node (node (lf 252219172996694024) (lf 125358956118106) (lf 252219172996694024) (lf 252219172996694024)) (lf 3825639465) (lf 1761367) (lf 141304224751809)) (node (lf 1318945) (lf 95509714816837451367415836) (lf 778319) (lf 3227975))) (node (node (node (lf 303109) (lf 15301927012) (lf 303109) (lf 303109)) (lf 8560118009301034123428) (lf 97926681079912863791333380) (lf 16712016101)) (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 15906480325) (lf 17248936173)) (node (lf 120409073885339) (lf 66524816023577) (lf 1794139) (lf 3195149)) (node (lf 2617548835) (lf 139100905971869) (lf 6308986912) (lf 3211631))) (node (node (node (lf 79790579942186610048679940) (lf 12885426193) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 837765199746654370) (lf 56630687948871) (lf 130307900137643)) (node (node (lf 83417800140907063963435012) (lf 136351925076026) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 16040714443) (lf 1153051262549885104)) (node (lf 6241361941) (lf 1531963) (lf 6241869901) (lf 3211543)) (node (lf 55528894308389) (lf 106115691405487) (lf 59930162520101) (lf 11274616837))) (node (node (node (lf 1679517) (lf 16643981329) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 58829979623499) (lf 15906726117)) (node (node (lf 5838659603) (lf 15704342600) (lf 5838659603) (lf 5838659603)) (lf 101167217803412) (lf 1761475) (lf 8389361724)) (node (lf 6375612447) (lf 35738222026781) (lf 139103053766869) (lf 3309863)) (node (lf 8412526040113556504708) (lf 141300197744817) (lf 61029808365607) (lf 15301640197)))) (node (node (node (node (lf 1335429) (lf 12483354682) (lf 1335429) (lf 1335429)) (lf 31338833174565) (lf 1663171) (lf 66527500754985)) (node (node (lf 139273) (lf 11274879016) (lf 139273) (lf 139273)) (lf 7449600047) (lf 7315529805) (lf 7449960495)) (node (node (lf 119309428007061) (lf 138553095848026) (lf 119309428007061) (lf 119309428007061)) (lf 4362543129) (lf 51682885550102) (lf 3162371)) (node (lf 2214830105) (lf 139101174472891) (lf 6376087583) (lf 3342667))) (node (node (node (lf 1351813) (lf 15704580202) (lf 1351813) (lf 1351813)) (lf 8560118009301034107016) (lf 125908377247941) (lf 1117020816129425576)) (node (node (lf 1220755) (lf 126455917625396) (lf 1220755) (lf 1220755)) (lf 11215908654132681342992) (lf 5436465223) (lf 17248936145)) (node (lf 837756402579759250) (lf 136902151184565) (lf 423388948615217178) (lf 3326221)) (node (lf 2886000675) (lf 1564735) (lf 6913040483) (lf 3252619))) (node (node (node (lf 756683911430455428) (lf 14227767313) (lf 756683911430455428) (lf 756683911430455428)) (lf 1053944579064422562) (lf 127008023044291) (lf 129758144315562)) (node (node (lf 117110136283283) (lf 117660629778496) (lf 117110136283283) (lf 117110136283283)) (lf 3959840787) (lf 1712209) (lf 141303956185305)) (node (lf 12684861595) (lf 270248416591036442) (lf 68725718605909) (lf 3162395)) (node (lf 95119098552483) (lf 105565935485086) (lf 486445941139456036) (lf 12482723845))) (node (node (node (lf 385031) (lf 92369177608216) (lf 385031) (lf 385031)) (lf 12685025453) (lf 12175328519692063703115) (lf 139104127639781)) (node (node (lf 118207768879251) (lf 119860995244116) (lf 118207768879251) (lf 118207768879251)) (lf 4228325399) (lf 981902380739608722) (lf 140754468831452)) (node (lf 4228112407) (lf 68723570860085) (lf 139103053717709) (lf 3326251)) (node (lf 56627600613411) (lf 7121298999747529801888) (lf 468430992672604198) (lf 15704342533)))) (node (node (node (node (lf 1597575) (lf 1105992) (lf 1597575) (lf 1597575)) (lf 2066251531580122365960) (lf 46734412128323) (lf 57731139051561)) (node (node (lf 1187977) (lf 125355600674856) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 14027432139) (lf 16040943847)) (node (node (lf 7969822186296669536392) (lf 138553766936676) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639513) (lf 136903762043093) (lf 3227907)) (node (lf 106113677910173) (lf 139100906021037) (lf 122610245099679) (lf 3178845))) (node (node (node (lf 188423) (lf 16912539772) (lf 188423) (lf 188423)) (lf 129204361732267) (lf 8412670172895966150788) (lf 61030211084331)) (node (node (lf 1220629) (lf 105565599039546) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 7449731147) (lf 15906513073)) (node (lf 2214830107) (lf 106115288604825) (lf 14832853195) (lf 3260687)) (node (lf 11476983971) (lf 532543) (lf 7181492323) (lf 1105925))) (node (node (node (lf 630829) (lf 14630469649) (lf 630829) (lf 630829)) (lf 7315234859) (lf 44535120453701) (lf 59930565189709)) (node (node (lf 117110136348821) (lf 128655746220096) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 12396576851988690042896) (lf 140754200363192)) (node (lf 14832378013) (lf 104466222637226) (lf 8389369941) (lf 3178785)) (node (lf 125905692565667) (lf 292768064666533936) (lf 130307766132933) (lf 589829))) (node (node (node (lf 9961593105864873607174) (lf 10201137176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906349229) (lf 129207314784459) (lf 139104127639725)) (node (node (lf 963857191810515078) (lf 136353669906516) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228177943) (lf 5704810516) (lf 1153060608667254972)) (node (lf 10805829783) (lf 35738221977629) (lf 1135028616763703452) (lf 3309873)) (node (lf 6912532515) (lf 9445602264933327044768) (lf 131407143297191) (lf 16912449541)))) (node (node (node (node (lf 873787397950718084) (lf 14362402902) (lf 873787397950718084) (lf 873787397950718084)) (lf 3837174995301750308872) (lf 55530505183301) (lf 128108608659625)) (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 14027432133) (lf 16040911023)) (node (node (lf 10404224882845128286226) (lf 136355146301546) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 136354006221012) (lf 3178761)) (node (lf 864779649745649808) (lf 139101174472885) (lf 6376104017) (lf 3195245))) (node (node (node (lf 1237127) (lf 12080021521) (lf 1237127) (lf 1237127)) (lf 102816082649251) (lf 47834058006599) (lf 495455339820105802)) (node (node (lf 29139004497941) (lf 119859250413626) (lf 29139004497941) (lf 29139004497941)) (lf 7084346957107568115856) (lf 14027448523) (lf 1153052362330144944)) (node (lf 2214830101) (lf 864792845361676440) (lf 14698504347) (lf 3195157)) (node (lf 55528088969251) (lf 4228341807) (lf 7181459491) (lf 1089553))) (node (node (node (lf 1679505) (lf 15435874321) (lf 1679505) (lf 1679505)) (lf 4094009381) (lf 468414498119122952) (lf 68726792429645)) (node (node (lf 1237015) (lf 14362001480) (lf 1237015) (lf 1237015)) (lf 270245118056103956) (lf 1794261) (lf 2072701)) (node (lf 8117414157133615939732) (lf 104466155389082) (lf 68725718556749) (lf 3227941)) (node (lf 125906229469349) (lf 106115691421873) (lf 127558718357668) (lf 14362001413))) (node (node (node (lf 1302663) (lf 125354526933016) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 981897982156300482) (lf 16980484301)) (node (node (lf 18143619768329) (lf 126458199326806) (lf 18143619768329) (lf 18143619768329)) (lf 34088618868758) (lf 14832803989) (lf 770110)) (node (lf 12819095703) (lf 68723570810925) (lf 6376087639) (lf 3350935)) (node (lf 127005338443943) (lf 6644342851) (lf 127558852591782) (lf 1187975))))) (node (node (node (node (node (lf 548899) (lf 12080021511) (lf 548899) (lf 548899)) (lf 1035923583015338118) (lf 1614019) (lf 57731273498697)) (node (node (lf 1695919) (lf 98967321215016) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 7315497035) (lf 1957999)) (node (node (lf 252219172996677640) (lf 126458467762266) (lf 252219172996677640) (lf 252219172996677640)) (lf 3825639449) (lf 6308945990) (lf 17249050817)) (node (lf 2214846489) (lf 106115557187765) (lf 778271) (lf 3342663))) (node (node (node (lf 565253) (lf 15435874311) (lf 565253) (lf 565253)) (lf 8560081976655523119240) (lf 97926681115943859833552900) (lf 15638241449)) (node (node (lf 225194276496244755) (lf 117659824472116) (lf 225194276496244755) (lf 225194276496244755)) (lf 35737416622121) (lf 15906611405) (lf 16040960177)) (node (lf 102815008776339) (lf 66524279021593) (lf 52233044189259) (lf 3244301)) (node (lf 2885984291) (lf 7084401006900703232156) (lf 51683221176352) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 12886089792) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053937981860438178) (lf 98530627489893313900199942) (lf 130857723322570)) (node (node (lf 83418980732527781374738436) (lf 138550948364346) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 483379) (lf 14966972615) (lf 811059)) (node (lf 6241624093) (lf 34638710399019) (lf 8389369947) (lf 3227927)) (node (lf 55528894341157) (lf 106115691405471) (lf 55531981545509) (lf 11275378728))) (node (node (node (lf 1679533) (lf 16644186232) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 58829979607107) (lf 16980484331)) (node (node (lf 5838725143) (lf 16643981384) (lf 5838725143) (lf 5838725143)) (lf 103366241058964) (lf 1761427) (lf 141304224653533)) (node (lf 2080595991) (lf 68723839311931) (lf 121510733455517) (lf 3162411)) (node (lf 8412526040113757855876) (lf 106115557171377) (lf 61029808136231) (lf 15301910628)))) (node (node (node (node (lf 1597573) (lf 12885426183) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 1613893) (lf 57731273269289)) (node (node (lf 270353) (lf 116559507521576) (lf 270353) (lf 270353)) (lf 11879702699) (lf 6241755205) (lf 7449927759)) (node (node (lf 6789122479188201341064) (lf 126459138850916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120705081) (lf 14564384967) (lf 3187075)) (node (lf 4362346525) (lf 103916399665325) (lf 6376054863) (lf 3178833))) (node (node (node (lf 1613957) (lf 16643981319) (lf 1613957) (lf 1613957)) (lf 1400875) (lf 954875284410613892) (lf 1925227)) (node (node (lf 10403111059) (lf 128654940913716) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 6376005711) (lf 17248919785)) (node (lf 981871590655615122) (lf 101716973658265) (lf 50583642390554) (lf 3162383)) (node (lf 6644129827) (lf 4362592315) (lf 7181475939) (lf 3187075))) (node (node (node (lf 237585) (lf 14228267092) (lf 237585) (lf 237585)) (lf 1417261) (lf 127008023109831) (lf 130857655943338)) (node (node (lf 99516339658901) (lf 119859653066816) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 5436465229) (lf 141303956185273)) (node (lf 14832345243) (lf 279255615845777434) (lf 68725718605901) (lf 3195163)) (node (lf 99517145063587) (lf 105015844126878) (lf 468429893160960036) (lf 12483338298))) (node (node (node (lf 647175) (lf 98966247473176) (lf 647175) (lf 647175)) (lf 15906250925) (lf 120410416455883) (lf 130307900350669)) (node (node (lf 118208171548823) (lf 125358553464916) (lf 118208171548823) (lf 118208171548823)) (lf 4228276263) (lf 1744981) (lf 140754468831420)) (node (lf 6375596055) (lf 68723570860077) (lf 139103053717661) (lf 3178801)) (node (lf 3154452519) (lf 9445602264933595545776) (lf 495453140528185382) (lf 15704563818)))) (node (node (node (node (lf 1335443) (lf 14227767303) (lf 1335443) (lf 1335443)) (lf 3837174995301750325284) (lf 55530505150531) (lf 66527500509225)) (node (node (lf 1319057) (lf 126455112319016) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 13758980293) (lf 16040943823)) (node (node (lf 7969822190145161576584) (lf 128658296356966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542185) (lf 119311441764505) (lf 3260675)) (node (lf 106113677910169) (lf 139100906021021) (lf 122610177982670) (lf 3318163))) (node (node (node (lf 319495) (lf 10201735192) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 1630279) (lf 59930565173323)) (node (node (lf 29138736029715) (lf 12482838586) (lf 29138736029715) (lf 29138736029715)) (lf 11879686313) (lf 6375989319) (lf 17248886993)) (node (lf 1946378261) (lf 136902151184553) (lf 14832853147) (lf 3293455)) (node (lf 93469629776035) (lf 4362592303) (lf 6913024067) (lf 1089543))) (node (node (node (lf 9887797121271134814212) (lf 14630920282) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703013) (lf 44535120453641) (lf 59930565189677)) (node (node (lf 6641530511650192507012) (lf 136352327729216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 270246767524986916) (lf 14027448525) (lf 140754200232120)) (node (lf 12684861589) (lf 104466222637210) (lf 6241820701) (lf 3211553)) (node (lf 125906229436579) (lf 292768064666533920) (lf 128108474179749) (lf 1089608))) (node (node (node (lf 1302673) (lf 116558433779736) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 129206509461699) (lf 16980484325)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 34088618967078) (lf 50583239688212) (lf 7449862207)) (node (lf 14966595743) (lf 68723839311925) (lf 1135028616763637916) (lf 3178813)) (node (lf 6912598055) (lf 9445602263833815416992) (lf 130857454854342) (lf 16912523388)))) (node (node (node (node (lf 1089541) (lf 14630469639) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 55531042054213) (lf 16712016103)) (node (node (lf 1543675923) (lf 102266661453876) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 14832771277) (lf 131407411994831)) (node (node (lf 10404368998033204142098) (lf 138554169589866) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 119311374647448) (lf 3211529)) (node (lf 864779649745617040) (lf 139101174472877) (lf 6376103969) (lf 3309933))) (node (node (node (lf 1368199) (lf 12080783412) (lf 1368199) (lf 1368199)) (lf 129204361715875) (lf 56630151028807) (lf 495455339820105770)) (node (node (lf 46731190542357) (lf 125356808634426) (lf 46731190542357) (lf 46731190542357)) (lf 434227) (lf 14027448519) (lf 1071986469257216176)) (node (lf 4093911069) (lf 1116998273120764056) (lf 999920078253801626) (lf 3227925)) (node (lf 55528894275619) (lf 4228341791) (lf 106993846205060452603936802) (lf 1187973))) (node (node (node (lf 1286277) (lf 15436226662) (lf 1286277) (lf 1286277)) (lf 7315234853) (lf 468418346611163144) (lf 68726792429613)) (node (node (lf 1677910035) (lf 14630469704) (lf 1677910035) (lf 1677910035)) (lf 270246767524872212) (lf 1745091) (lf 68726792364093)) (node (lf 1302559) (lf 1548349) (lf 68725718556701) (lf 3309861)) (node (lf 125906229502117) (lf 106115691389105) (lf 129757741613220) (lf 14362386518))) (node (node (node (lf 1433735) (lf 126454038577176) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 1053955576194228418) (lf 16980484269)) (node (node (lf 18143619751945) (lf 128657222615126) (lf 18143619751945) (lf 18143619751945)) (lf 34088216215574) (lf 121510599237829) (lf 7382745150)) (node (lf 14966579351) (lf 68723570810909) (lf 6376087631) (lf 3178821)) (node (lf 127005338427555) (lf 5033746499) (lf 1071984270166769830) (lf 10200743943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080701492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 13624729795) (lf 57731273498665)) (node (node (lf 927837191354318982) (lf 102265856147496) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 5436448837) (lf 7449960551)) (node (node (lf 88520954912905) (lf 128657491050586) (lf 88520954912905) (lf 88520954912905)) (lf 8120639541) (lf 6308945942) (lf 17249018049)) (node (lf 4362346527) (lf 106115557187757) (lf 6376087639) (lf 3162443))) (node (node (node (lf 1122437) (lf 15436144742) (lf 1122437) (lf 1122437)) (lf 8560118005452542083208) (lf 125907840311491) (lf 136904835899561)) (node (node (lf 10134659219) (lf 119858847760436) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 8707854109071898132676) (lf 17248936169)) (node (lf 120409073901723) (lf 106115288703145) (lf 51683221266506) (lf 3260685)) (node (lf 3422855203) (lf 9298023808194401632412) (lf 6308888608) (lf 3309935))) (node (node (node (lf 79791760605864921497911300) (lf 589841) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053944579064430763) (lf 98531217785703672605851654) (lf 130857723322538)) (node (node (lf 99516071190675) (lf 12885491776) (lf 99516071190675) (lf 99516071190675)) (lf 417827) (lf 16040714439) (lf 802866)) (node (lf 10805813403) (lf 279256166205636650) (lf 6241869853) (lf 3277079)) (node (lf 88253503491431971867082756) (lf 105565935583406) (lf 59930162274341) (lf 12080021509))) (node (node (node (lf 918828892453732484) (lf 16912449553) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218155) (lf 12175256455500821782594) (lf 15906726093)) (node (node (lf 84023517438318590189256710) (lf 16912449608) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846777897163456660) (lf 1794243) (lf 141304224653501)) (node (lf 4228112411) (lf 33539064504365) (lf 139103053766861) (lf 3195179)) (node (lf 1368103) (lf 106115557105825) (lf 495453140528414790) (lf 15435874309)))) (node (node (node (node (lf 1204359) (lf 12886007872) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 46734143692867) (lf 66527500738633)) (node (node (lf 401425) (lf 117659019165736) (lf 401425) (lf 401425)) (lf 11879702695) (lf 7315497029) (lf 7449927727)) (node (node (lf 7969714099905612644488) (lf 128658162139236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825541145) (lf 122610110881991) (lf 3195139)) (node (lf 4362346521) (lf 103916399665309) (lf 6376054815) (lf 3211601))) (node (node (node (lf 1105927) (lf 16644104312) (lf 1105927) (lf 1105927)) (lf 10994520702001000833058) (lf 1026932878448541828) (lf 61030211084387)) (node (node (lf 1237139) (lf 136351522422836) (lf 1237139) (lf 1237139)) (lf 11879702697) (lf 7449747535) (lf 15906709681)) (node (lf 981886983818403986) (lf 136901614280873) (lf 51683154018330) (lf 3211535)) (node (lf 11208532131) (lf 4362592315) (lf 6778806339) (lf 3219847))) (node (node (node (lf 368645) (lf 14362001425) (lf 368645) (lf 368645)) (lf 3020251173) (lf 963883583311200390) (lf 1941613)) (node (node (lf 117108525703317) (lf 125357211287616) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834773) (lf 5436465225) (lf 141303956054201)) (node (lf 10805813397) (lf 103916399583387) (lf 68725718605853) (lf 3244315)) (node (lf 125905424130211) (lf 1581121) (lf 486444291670442020) (lf 12885426181))) (node (node (node (lf 385055) (lf 102264782405656) (lf 385055) (lf 385055)) (lf 12684992677) (lf 129206509478091) (lf 130307900350637)) (node (node (lf 118208171532435) (lf 126458065109076) (lf 118208171532435) (lf 118208171532435)) (lf 4228276247) (lf 6174711876) (lf 140754468700348)) (node (lf 6375858207) (lf 68723570860061) (lf 1135028616763703500) (lf 3211569)) (node (lf 56628003282983) (lf 9445602264933595545760) (lf 495452590436827174) (lf 16643981317)))) (node (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (lf 3837174991453258285064) (lf 55531042021443) (lf 15638257893)) (node (node (lf 1450129) (lf 128654135607336) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 14832738507) (lf 16040943791)) (node (node (lf 7969822190145161560200) (lf 136354877866086) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542169) (lf 136903762043033) (lf 3318163)) (node (lf 106113677893785) (lf 106115557138605) (lf 122610177982622) (lf 3309923))) (node (node (node (lf 581639) (lf 11274616849) (lf 581639) (lf 581639)) (lf 129204227498147) (lf 47833655337027) (lf 59930565173291)) (node (node (lf 46730922074131) (lf 116560715481146) (lf 46730922074131) (lf 46730922074131)) (lf 12953460909) (lf 7449731143) (lf 17248886961)) (node (lf 4093878299) (lf 136902151184537) (lf 121510733373595) (lf 3326223)) (node (lf 1351717) (lf 4362592287) (lf 6913024035) (lf 139269))) (node (node (node (lf 1286289) (lf 15301640209) (lf 1286289) (lf 1286289)) (lf 4094042157) (lf 44535120437257) (lf 68726792478797)) (node (node (lf 7822122132367603810436) (lf 138551351017536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 270246767524986900) (lf 114912791199888) (lf 136904768684216)) (node (lf 14832345237) (lf 855787295844155546) (lf 8389369933) (lf 3277089)) (node (lf 99517413531813) (lf 292768064398032928) (lf 129757943210180) (lf 14227767301))) (node (node (node (lf 1433745) (lf 117657945423896) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 129207314800843) (lf 15906676941)) (node (node (lf 18143619768341) (lf 119861129461846) (lf 18143619768341) (lf 18143619768341)) (lf 34088618967062) (lf 50583239688212) (lf 901214)) (node (lf 10671579287) (lf 68723839311917) (lf 1135028616360984732) (lf 3277117)) (node (lf 88859811084653856798556166) (lf 4765294659) (lf 130857454854310) (lf 1187847)))) (node (node (node (node (lf 73733) (lf 14630838362) (lf 73733) (lf 73733)) (lf 101716705222821) (lf 55531042086981) (lf 15638257833)) (node (node (lf 1812111379) (lf 105565196386356) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 15906513101) (lf 131407411994799)) (node (node (lf 102815008792731) (lf 138555109113976) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 1117012018962530456) (lf 3227913)) (node (lf 864779649611399312) (lf 139101174472861) (lf 6241787937) (lf 3342701))) (node (node (node (lf 1630343) (lf 12482723857) (lf 1630343) (lf 1630343)) (lf 129205167055019) (lf 56630687899719) (lf 486447590205374506)) (node (node (lf 46732801155093) (lf 126456320278586) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 16040730831) (lf 1153052362329948336)) (node (lf 6241394717) (lf 1116994424494424216) (lf 1810525) (lf 3277077)) (node (lf 29140078370853) (lf 516143) (lf 1876069) (lf 10200743941))) (node (node (node (lf 1679493) (lf 15704342545) (lf 1679493) (lf 1679493)) (lf 7315365933) (lf 468418346611146760) (lf 13429720636300764741676)) (node (node (lf 2080579607) (lf 15301640264) (lf 2080579607) (lf 2080579607)) (lf 103366442524836) (lf 1745043) (lf 8389492828)) (node (lf 2214846487) (lf 35738222026805) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 6641602578041397330052) (lf 141300197744825) (lf 1062977070777794724) (lf 14630469637))) (node (node (node (lf 1695879) (lf 128653061865496) (lf 1695879) (lf 1695879)) (lf 7449485359) (lf 1053962173263995074) (lf 139104127590605)) (node (node (lf 252219172996694036) (lf 136353804124246) (lf 252219172996694036) (lf 252219172996694036)) (lf 1515577) (lf 121510330671253) (lf 7382745150)) (node (lf 14966841503) (lf 95507501207548606221221916) (lf 778331) (lf 3195205)) (node (lf 783718705347707014) (lf 441393450110713923) (lf 130857387475110) (lf 10201653272))))))
set_option maxRecDepth 524288 in
private def p2457789 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8840f38a398d0e17a251bc83d064e211251ac319057e0d7c16a4a338e420152518c3ab0df128be05f84f0945b183c5104a2b850a08ba49cc70d127128a61d5835d07e1289e21f8504944b0dd43714a23817e0b5a510c41d0b91287e03986910e6a1e543d347878f5a1e1a219c403092a10ca4d1c705143a262433d89a2943b1bbc376856d13b926261cf89889437127c24d85d6942b1a6c0fe85f6941311345044a13894210b2507c019089617d42fd869b03fd266634d86c0931f263c33f8681133127be4c7867d0cf626664918067132f0e7c377498f8dd61bb41ce892292cb0104082494192822384309889492831814303888a924715a44a0404f9332248c3e18311009d1ede1cd82e0809f26644c787db12461f0c3e9861512ca013c3db8023003e1ec410b821b12c209ec155876d0e1a1cb40728072931f248c3e18999132e25943e7898f004a008426c89ef0fad265e3e3831d132d259649189990f861f4c30a8a0f0fb60c84011801f004a116c21a89650fce085c0f38a070bfd283e0128021141d254e34d895294231a1437b4a0d875a0f524f7c9ef09ed248e4cc89230f8e27b618389969247009401089231419271e0a984a5138d248e4f689690f7e1ecc00e892293db25a43df82ff065a27b24fbc2b907d9263e4cc8a110fae263c18687cf135627da508c98f05d613644dd87da94131a642fa498f931e27b24c8c64f0bad263e50486011332009400f89910fa6259422d87e7086a1a9c30f87c3131e079c2ff49919426272c504899912d21efc06d87b90f66007406884d90fb6264408987d30096259430f87e6932318044cc89690f7e009400f832d0f8626444c787e703ce1a9c3e9845b086a17fa504ca11141225a43df8a13133a1f5c0688a1494330ee44dd4a15942a0b8250bc7eb0ca21f8a50aca0113761f3c1dc83850f952596012801f0c122592509c9690f7e1f6c28a89ca942328244b487bf01b61ee43d9801d133a1f5c06881131246012a507c4d9141b13cc3eb4a0b84de019a504c99912d21efc19487cf065a1f0c012801f13221f9c50387d30c2a116c4c785fd886a079c2fe4a078d0a28161d986f894070cc436a49c586621b4a4ccc7ef138a26644b487bf14060bfc36a4a038a32272e4ce87d693331fbc4cc87ef138a0bfc50183091395280e4b487bf0dae145c3ed8a01133127163f789c513db265c3e349c5938a1f3c50189c912d21efc28c89ed0fad280e4cc89c5938a28061d989ba938b1f6c4b487bf0662145c4e286d693ff180430e862313e327c43f349c58c521f0c3008023003e271410b496981c225a24fec1db0c4a17624f3c3a30742279a4bac43f0bcd25a64b489750fde0c7c4cb49fb83b6189433185d8939b12b44e649f9864e26324f3c67b00cd25a63ed89e712d127de38287f29357009401089aa93eb0e1416f499183e226424b4c9690f8d27c64c087e292d31f3c00f802112ea1fbc1898105030627c437d83ab05e60ee43e5838512d227ce19382b907d527c62bf84e10fbd279e4ba87ef0626279a39bc0730e321cda4bac0e112e927a61b5834892eb25d44f482ff0da618a418787c293df14fc2a989e30fe527a6185899892eb1f6c4f489750a261f5c4f387cf13db009401084f70046008429f85530fe61bbc1ae839b05ba1f1a4bac9e913ce1f3c4e487c7057a25d24f5c3b30df527a64cc89e78042007c0c7810493cb19dc03349e387361bba4f0c6630d79277e34686f693bb19ec4e349db887e27662d585ea93af1a3c37c49d5898e1b024e9c29b010d274630e86d0939f160c2d389cd895e1bda4e5c6290f85272619586d492eb008c01089750da9271e33e80668bdf1a1c2f7474b8f5a1d2a4e2c61d0c521f9c0f887c293871bec25c86f8938301cc08e872f137f1ebc3a649bd875626ee2c086fa93730eac37d49b785720fca4dac5870df526ce1b286e293631a0403349af8c4226b619a86d29357154c27b49a98d1a269e2c186f6934b15e437b49a38ad61baa4d0c5130dad267e28986d4933b009401084f293370cac36949998e0e1f3a4cbc02300420af416c4995866a18a44b549938afe1bea4c8c60b131d25a63e18969131f008c00f8216931b0ae41fa498b866a261a4c4c39d00cd261e15c8228930b0cbc36b49838b661a1c2f349818b56009401185cc92ff1514371497d887a179a3b0c7ab0ec125ee28284b70ded25e615f89778046008416c497586560b643e349738c321b424b8c66b0dd925be34286f892db0cac4b5c7070da525a630a87d28f071eac3c149678b661b1a4b2c43f08b52586012801f12c1258e1cd83f492c3116c255845e92bf0afc1b582d492bb1284033495b883a17324acc5ab0b95253e24b894e92af176c2ec84a30cf2019a4aac5db0bb2128c21649538d32021a4a8c6930c99253e24c86ea929b07cc0fa892b9256001a4a5c0b309e125260db85dc928f038417b494583e20bd2499c007038a24ca4a1c4e909ce006a4a0c56700cd24fe323864d04e61264033493d8e5e24ee02a87110e4524e63858006926f11e43254935800e24ce02a870b0f5a1c82339c72d0f5a1e32338c6730ce2019a498c38506a924be1dc86f8925b0dd4370492b80e61c3c3d7872e92531cbc039492788061912492c4e309ca006a491c4dd09be034400d81cd05c52486183830d113d) (ReplayFast.packedGroup 6 0x20f43a687570386046c51a81908dcb2abc42a857b0dc9293e55b8a4f155d2ade42e8aaf10aa15fc37b8099012e1a1434386bf0cca2182547caaf15722ada51ec099012e1a1435f8a8f0cca28f442e4ab790aa15fc55b88450df6062604b809503112ae65578703108a2ade1d9899310a92ad608788349567026404b864f0ca21af43498860956307e42fb4a4d949a2abe02b805b0ae92ab630c85f69557193c36f4aa58b0e27aa526c855149a2a92554c57f13d52a965548099012e2a92554c68514a22152550c6750132025c38086230d8529462bf86f692c7025c04a832b12c513ae00a801909d528362d685ca85e70bcc2f647318e6201ca229c6170bad042e42a805700b615c42ba8aa10a2a2144424853f0af6141421f885d141a026404b8a510c02185c42c85a10dee141422986850d7e193c332810b0ba12a0604c8097012a14fc2d186f70df6063c34283ab108a1c145404aa18afe20d429f8aa90e0a2a82554c8350132025c04a853f14fe211437b86fb0d0a0eac540ca810d7d2a9e34386f6954b19d435f4aa387721bea550ca7f10892a7e06d82f6953b0dac3714a9b81a2045a54cc5b30bcd2a5e15e82d4952b0f442d14a9383862562501c51714051b9650886e49523076c11546e58132025c36086e50d792a3e04c80970e0218743604a8d817e0b62545c5ab151307c42f44a8783860b52542c3af0df52a0e33a85d88d9718043654a818dd20fc253fc18f0b4529f61ae86e294f710fc4244a79883a13ba53bc0e10a0d29ce34286bc94a3026404b8a110d81292e42486cb0c02184c41c8a77066a29ca365c861021616b42e588610132025c03c80770c9e29443658a4a94ef1b4c53ac70714e728044224a518ca22944380886894e310742794a6f8c1e256a536c35d0de129ae19786d294bf0ebc37c4a4f90aa29362bf8a0d8e0a27ac422476b875e264a38bc099012e1b04388c6850e17160437b46cf857a147e1d982f48597038441a418987560ee41f8838b1081042e43085ad0d9e20e40e1883d0a3e042c42283850e21042e43086cf10721dac4328a4d0e2e147c0858835038620f41ae861105fe06ec0e085ad147e21a41c88841059628342d687f70f7202240c4884900821c2a085c35d038620f42d68a4f036e042a386c2f504120f4a28fc6cf1072147c0e1883d036e1c3441a8a5581a20b92386c6cf1072070c41e81b705ca293436788390e2e02cc0708a548e17297c003870b0e1a1c8402a865314c3106c2e44a5f882210dc22d4a5585fe040402088488e2f1b3c41c81c3107a06dc16f835d036e1b3c41c81c3107a147c52a88350ed6219438b839b07222114420832114a5295606882e28e2f293c430451f8d9e20e40e1883d036e213428f871914a9147e43081b70d9e20e40e1883d0ed6219452685ad0e2e21a4281810b0a3d1c5e42685ad14c10b2e16586c68217042c38b82e4949b1b3c41c876b10ca070c41e88610b5a2144526851514be213432786510b8e21a4277853f0e2e1bc2534c3b307a929363b5886510c216b4531884d149a21a4530c65114c1299e2a986de94cb14fc3784a4d8ed61b3c41c81c310a22934531884d107a212420e84ef0a7e29941cd834094cb1bbc382834094c713644284a5d8c9e1bc2526c76b10ca21842d68a4d10d2194426c8a5c94c328b44244a5f8a2a29764248a2d109929363678839038620f40db8a4d106a1454424884d083a295252dc0b309e5293636788390ed629344324a53831e2832526c1c3107a06dc16f835d073621145298a4c94b316b4329841f0b912936192818f07b20844082476b8d9e20e443085ad0ed621243098a4c94af187438086d2949b17243278651149929562798a5381660b8a528c099012e193c3614a4f90d228fe32886e08ed7212451f88510b8e1b3c41c81c3107a06dc20e884d0a3220d4020876b05fe0cac42280e1031e040a3b5c5bf10c216b402d80590ed61a0c38b82de949b2934434476b85be0d743b58a4d8132025c03c80770e021b0c525c6bf0c3a1a8238bc3910e232104373c2c50d8d1b3e0db809701261c4442e86e710ca188411586cf066a1c5c4224a3f8a26212420e884c8e2f026404b8a070d811b9e388885d036e025c049807700b21c5c30f822503ce07e4122822b10c216fc30f82ff0132025c03b807500b6016451f884507960ecc17a86f9058a1a1442086bd0d821a0c3738352947f187c2d68a3f0b9229263078848948f1bdc34285f4947f026404b864f0ca21b0c3828868946f0bfc17d82f907660af451b470f8f5e1c3a49ec93d00e51dae37088688e2f06dc388885d012e024c30f822503f21c5a38cc41d10911c5e43085c70b5a026404b87fb0f7a1c5c38c86850d821c144228a01124a214238cc63d0c761bdc37c892f049e0694141822f07f2120c2c1857f0ed6119c38c878a8e2f21842e385ad0b7e1ee404c80970112016c02c88690d061b7c37085590d7a123412d868500aa18f437c892f0e520694141822f0e2e1da2515ca2b0c7d28ee15e82f68e2306dc43085ad147e28ec41e81bd0d0e1fdc3dc80890bd2179c4248439087a1bdc37c828702de01cc39787110e1e001c522c2c30d8d290e320863d090a119a51dc86114760c9c4228a418d0e281251dc5ad012e024c51d40bb81760b5a51fc605109128f634388609477)) (q (ReplayFast.packedGroup 6 0x2bce34280fd0c0221343ec82b90e0e23cc596835d070a0e241f4838711462bcc03382bd11b2183c47689e50d7a126c57f4b2d8e0a23d438388f305721a1407e860110961f5c40a884d11b2183c4768b2d05fe0c9c45182bd16662cd459f8b3d11e12cfe59d868900e61cbc3d787230e422cda59ec6630c8a1af425d849309ad2cb607e870711e6236430788ed0c121c1447a82b910961f5c40a83eb15fa060c45182bd060e2cec59989cf166a01cc39787350f5e1e5439187a7166e1a44390c6590cae0152212c66d0c8a12542eb40fd8e4221343ec82b9165a0ae44ca88f311b203f42124b2d91ea0e2c1f889c78dda271c3774b098cce19a40334af58ce21bb2578c44d099110964ca88f30e42236442587d7102a21343ec82b907da0fcc1ae838507160e241c38183114623d403382bd060e109416a86e1090209745998b3b0df2273c5964acd959a01ca54cc46f0c891dfe13382448e5b10fc54c4721932a23cc46c82b90e0a23d43bf80fd85fe0ccc193887511461c8459d82bd1666081c42587d7102a1cb437c86f7077e160c039872f0f5e1c8c3ac8b3d167e1b8c1bd80550916123c2d4845f01f603f417c82d903460722396c2bd166610943968583095e12dc2d0845d0dba03f416b472d857a2cd4342864f1676212c3eb881500e61cbc39a87af0f2a1c8c3d38b3d167e23b4371862506f61af402a84cb091e195c2d084590d221bd42f282f48e432ccc42587d7102a2cdc39087ad0e5a2bc437c86f7077e160c0394af18fae212c59b87210f5a1cb436f82bd166620543428425166a167c039868d096e23bc22e861f01f62c242fb477f932a23cc38288f511b20ae41e7884b0fae20543bf88e90e1616045578af115ea228c15e8307084a2cdc0c18b3f168329f41f54af58e0a23d446c877f11d226ec1df884b102a160455783cf15e21c2c59987d7070a27cc57e818311da273c2d38b3d00e61344370873500aa1e5412d87a712b2172c2d686908eff2654479870511ea2ccc15c884b0fae20543bf86f90dee0efc2c180730e5e1ebc3918af511460af41838b3b166e2cfc371837b00aa0d7424583eb030616a259fc5570dba0154598c25d05a92bd640b884d070a27cc57e8af512620d4c476829902e22cc432880870d2a23c23bfc99511e61c1447a88d916660ae41e7884b0fae20543428af511460af41838b35167610940c183eb06ba1b8437182d705aa155c2cf825d00aa1c8439387ad0f4a1cb43ab8073032212dc07e845c884b2cec15e8307166a1a14599820710961f5c40a89cf00e61cbc39687af0f5a1c8c3bf871b166e193c59e88ed0c4a1af426585a70b521bd42ab86dd084a0bdc16b80f90085109622e845f07ee109259ec65b0cba015259dc55916730df43714b378dc21b7c1be837b0aae015259ac28b05120bd2599c3c11603161437d4af58572205c42687d9070a27cc57e88ed1662193c32888f106a62c0411c8241047e06540438af50c892cc636f8545165f13844754b2d877e24f257fcaff0bbd2cae0a182d6965306c41a940ef81de0602394c0550f2a1ca2593c5870a092c962a288ea893f1aec24f86c096472bf44514b21857a038418282f8963f145c36a4b1d8aae1b7a58dc9af11dd2c662d588ec8e1f1c3c0034b1784fa09ec17a4b1586ba02cc16b4b1387161bb2588c0a902920362587c1b103c52c360d983529617151436f4b0983ce0be2583c1f30b6e17a2582c57f154d19ce269867300e52c0e120835296030d540a383ea95ff06dc16a4afd83b627d20a3c171028e066257dc1830b4d2be631386d295ef0d743704af588de11d4033801b071204841aa493f86b60d4c0a5893e95e70bfc18388a3070a0faa4f2c67913c90f2616283b906910f1e1e48081078d142e21f850a95e31c9c3d287570e421eb439686fb0dee0a2c1e08073139e12dc0c88aef81c2142a557c559155e1b8a576c3c10b1f163c37d4aeb889e12f426386bc95d315b42b5806695cf1504572c57f14fd2b8e30185ea95c30b8c16f815501ad2b7e460836511a525564aa802d0bb5249601581cf12492b7624f84d695b716ac5104ad9858a0eb417a4ad78c5229aa56ac41d11b92b4e0e785d893a700f44e94ad18c46177a205c53d081611f2567c5ab0b5a2452566c7ad0e592b2e201847c93cf1f944f388a895931c644348859158202243dc853f0b021b8c36f85a10b461c2c4dd813d04be194432d89cd0516015434887210f431eb43d0471990b2042c2b1884d0a7e1c642774ac7857e0b5229acac10a6a2174562c581144e2122561c6870e1529d632886de928707c42f646cb81c2142229ac6cb021629d43de87fb128614cc29a8ac3108228645604ac38482192c374835894eb042c02b805b09b615da4f0c6930be91c5e04c80970d262782365c61d0d962b0453a86d08d971b2c5608a750e2e2b02365c6190d962162560c10b157f13844284abd831e0f5255dc685125d2ae638389d0956f1c1c4e44a9f87562a7a557c13d0b452a3e2d9868715112a065028844949f0ee417b4a4d883a13da3a6c33307d5042e02b805b0ae2042c53146e583860b62085ca8f10ca2abc5278855149a216408587f7012a024c044853f0af61b9430f88390dee2a0429385290b461bec41a85070966028c0b281330516036c039810f0e5e1ccc06887af0f4a) (ReplayFast.packedGroup 6 0x222a5d3c4d10b412e960c183f09747176c2eb827103bd286e50d84d697430d9c0df82d4973f188c3684b9d8cd6191437586ed129e2e625cdc3b916c12e660ac8570972f00640d78954972b02fc5c9c54109e12e4631185d8971f0cdc36c4b8d86062512263c4c7089d2e2e30c85f4971312f426b4b878b9624a4329893a970b0ef41dd893c970718743694b798a322de25c0c091011a169a5bfcb770ada15ac33889890dd92df647c857b1205215642a8013001e00443ca4b7b8fbe207442988911212070c18e8b7296f30cdc36a4b6b96d6046a5bbc6eb0dde0e7c33847458e8a1cc25bac1910e2a1d5a5b9c2bf0d8e0b6456385af0b62030405c8367127228cc5b8c551083e13ba5b7c5ab0d8d2db65b18aa296d726fc4944b698b46273c2a8893c96cf2d9c190831911092d9e444831d113d2d9618883071109204e1af881296c715fc2c088f696c30b1417a4b5f8a8a24225aec36507a524fe120893e96b7034c1cc82e096b30c4c188886a96af0c94020821a96ab27940338b53885617725a8c1fd0bfd2d3e55188c2969b0904584864696972c243224b499546230251cc5b314712cde5518b3696872b3c32885c8966f27ac4594b2f8b5a17222cbc02b00520b8a2cac59701061652587c6a70d5a1912025c09300952a1e184830b10d520ce3f8886500cd20be07088789057098432348278a8a1e5240dc0151035208e01f803d0bfd207e2ee880f8362203a40dc0cb102f0b8c170826f03c1204e15f8315150d203e13181de90170b141d683091289201e0e089588e471c1439148038c06260200dc7dd00351ffe3ec88068ff71f4440147f58fea1ffa3fcc7f10ff51f863f687f88f671f543d947af8f921eba3d6c7c10f591eae3f487aa8f4b1f943d2479b8f8a1e6a3cbc7cd0f2d1e563f087948f131ef43c4477b8f761dea01cc027007100be3da802e8ecf00743b3408780562c3a025c027009501260138048808b022c02240438116010a023c08b008d01160188044808700c402140478062011a009c013010d00460088086801f003c043401b9036006a403c8170035200e407801a8fff20cc00d47fb905e006a3fcc82b00351ece409801a8f5f201c00d47ad8ffe006a3d5c82700351e96411801a8f37200c00d47979016006a3cac81f00351e263fd801a8ef71fe400d407d80fa006a03dc07b003500fe01f801a807b00f400d40398072006a017c02f00351d9e3d9801a80ff01fc00d403b8076006a02ac77b00a901ce3ca80728e931e543a447278f4a1c9a38ac7a50e29001e3d280068e271eac389475b8f561d6a3a2c7ab0e891cf63d5873c8e3f1eac38f47658f5e1e6a3acc7af0f111d063d787668e771ebc3ac47358f5e1cea399c7ad0ec91cae3d687408b7b1e5c2de40738e6a01ca393c73300e5015639580548e4b1c9402a47158e4e0152003c715000d1c4e3898006964716b43634adb8c0a2b6a507c013141d253601a894c938f02544e34aeb807e2baa4f7c70513dd2b8e2d58ae293cf19d44f345ef8b6617ba4d6c62713592a4e3038a9281cf00cc07342ab811e0aaa154c08f055106460468190818b008406241c78046071a0e4c023039107de01a81f6888b00dc2224447806e111a211c025084510860128420808b007c0224043803e010a269c09109a5011e00f8046818700840614b0f84c62c3a58dc70316252c4619589f495fb0c9c57e49638e06258a56ec09915b91c5e30b8716942700b4509444f807e113a228c03f08a110c60168430809700e402544d78132135a06ac02901a9035e01480d681b300a406c42bb812e0aea0cec0950339067e04a819e809300e40244199812a0662078c03b01e1080e01e820283ff00f40ff40f3807603ca216c02d0859079601581e4833702540cd4201807a0802102c03d040910be016842e83c700ac0f141e1805607820efc02b03bd051e04a814695e700a45884acb892a2b2a219c02d0865254e0c7831707a9249622685fe8e5f199437647238716271c1fa4721832e0fd225fc6bb097e1b0a0c9c9bb11d103be07783ab13761bec474857f165d03f6182894681df0ae446c8b4911de03bc07e8601102e21343ec87210e4623cc30788ed0d32254c591872f064e228c15e819306ba0e241c382d513ca019c0db86c30936177a0c9c84d0fb20fc40c989e50d86286c26b472f81de23645a488ef01fa1c8c479860f11da213440b89530e422bcc30087d907e606545a18049124a08aa391c72111b22d2458d472191b22d2447780ef15e6205c42587d7102a213434989530e0a23c40ae88f50df21bdc1df85830afe01cc475872f024e1ebc498872311462cdc59d8720969303f4304860511e623b45a3c3350e0e2be25a2c3bf0df103be57980fd0c02213407788d9168a23bc15c86bb0d822d0c5048adc968b03f4300884d0fb2182430288f311da0ae435d833513ca0e241f64b438e1623a2077caf301fa180440b884d0fb21c1c47988d90c1223bc37b870b0af215fc47488eb141217dc2fa8b4303f607e422583e9010e006c09380ee96470bfc1838b229687205c42686f70e1615fc47488eb141217dc0fd8087167b049c1aa4b2d83b21762579c2b915e61a1407e8601109a1f645968389070e127c0334b2d95e61a1407e8601109a0fb419a88f311b21824477849f0d82135c57fc4bd0be9))) (q (q (ReplayFast.packedGroup 6 0x30a62a98a9c984f18e41184c258b1a141a4bdc58d12f5308e25b8504984316344ef4bf58cba196c49a4b7b8b062fd2209cacd082624a22decb7b0b7a30661dc8c190df5307e2d688ac9833160427088a4982f12fc26b4c138dde1bb4340892297ff107422d4bdd959a24a45ec84f1017a02dc209ca3308261c3a5cfc5b10b5e1c3a409c5810a0d16f65bd8bdd0b7a226c4098b9f11052ff65ec8a2e8b3f167c22f4bc19716112c4aa4b9f817e0c6c4338831057e148c16c83b918212da60d982429027226c181889b0a462da448f8bc111ae0ebc4098913173e2fce4dd89009783148c44d8b69123e2c7c5b9ca1912012da6433883116d2235c1d78a35982228d25b4c7f310ce0f3c41880f5147a0ee41094a3d97422ebc0dc8c1117fe0ef41dd86f50e3d16f65ee85bd16f51fb61af89528b7b28f42de87ed16ca22623f6c5bd147a0c7418a870d91aa21943f889ee8b7b28f415f85230e1a0f3c5f985bd182625dc5d78ba1158e0b641ae80b9017e2dcc60b8c1904260ef41dd83450e3e160c2c086f5159a24a43a98a3317b206445e085a909a2237c4b887ed131e2b04377471f97fa06445b44213857e0b6405f80b917422ebc4bb86f90df616142c1871f15a22b34494871b0ea61db451989bf17b2064408e85a9069a13440d580450556084a38fc27f050a0a24109834d042a047430a874f0e3e01125b9c2bf12ee184460f8b73006200d410b4c1f8116023c10d4c1d84fe0a2410a4c139826218c41687ef16e5306e142893c8b7b0f3c15f85230046070c0dc81bf175e305c60c8bff18221bd41de83bb16d22ff40c880bf15a227344ef86890b42154439483fb8d8e13cc1fd85bc98331ed43fb898f1041304637d85830b0a1be45d781b900460afc60881bf0372070c01182bf0aa22f6439489290d8e1a2c34782850b7a0fec1a382d309e5305e3dd8089131e215a608cc0f182213bc60ac3fb0d8d304600387130ea21cc408e8c1098271fc4432898f12213046142834c97ff2ebc37b86f90b0a160c1dd8ad1959a1cc44948a3317b2104c60787128e1b148c5688bff0b0a160c2c0870d108620343e78c130dea2dcc6088baf057e1bb4375835d0a7e0d241a38c0f1381304e5d08baf0f9e203442182bf0df20eec566873112521d4c5198bd90826303c38981b905b202fc0c885a909a2231a607c0b909e1104e20984ee8e1b0d7c5638ad1075e0afc1af870c98170afc16b80b9105a218c3a2c2f7166a1d140734bff857e1bec1de83bb075e2114421880d0f9e2ebc5d08b6917fa064405f8c0b05ae2ffc1ae86ee97fb1d4c3aa8acd17b22fd64e685a095a30afc2918837100222241d7835f0df21bec2c28583175e0b5c1a483470172270251ecbf506062fd44978ad117fa2a8c2c08a3d057e27bc3ee8b1f151a1f025fecbf5125e2b441a18c131546160437a8c1517fa303c3774bfd9822193c2b48bfd06be254c54989dd0fba1f043f4851713a130563768c0f86ba2b1a603c41d0ba12b460db81c3181e301c37686eb073a14d4491802d15a21f92607c1c3154616046088c0e9827015c02c8535074a1bba608c6751819303e1a186ed0dd615a41d285810dda09ac0e18685181a188c35d4c0d89c223e2605c6ed06ba288a604c623119d301e6038a3d13dd301e33a87e4980b16b447e4c038fba2c7c3e04c0190f623e458fc337163d2ffe2b48bfd8fa227725fdc6230da52fd65fa858117f313844474bf7846e191a5facbc517e71f1441c89ee97e3061c1ea4baf857e0da406082d6841b004c007803c81f32ebc44d891f0b06161418e8bd7057e24bc37a80f906d20b5c09a834881f31a1444d891f063a1fcc4338831041a0b6417b82f5166a02740f381f11252246439a893b0bfe0314473843501f22fc2106c6851136247c18e87f310ce20c417a8b3503ce07c41068929123224ec2ff88e7086a2fc6268845c97df010410c4bc197da16e45e04bed8c7a12143204beb8cc62f925f4c66f0bb92f9e020845e97cb185c2ec4bcb838616ac549868f17952e1e2d6868b170d04ce15f83af06be04ca5f1c1c3158d20ce327840d09461744308883297c3070c2e84bdd96f62f7447a8aa30b022f7e26c890097bb136c5ee49c1850a2702099c2d706920f4c4a983d5013e04cc15280c50e7a1cc25eecbdd0b0213844744bdd8fb2213454289ef11912dee5bd8bcc97b710744504bc78b6a16dc4954bc18b761c3c49483bb173b1a2c37c4b7383862dca5bdc2bf17822db45e18bc7154615fc2c2858311d61f7c40e885312162dec4818b9d12521cc456687530d8e2f5c5ec8a2f09de13c41fd80c1017224ec3898487035216a451a819097b315542a8893a97af0c745d0c2bf17412f5626888dc96f71b245bd4bc7977e2a8c2bf85850b0623ac3ef881d10a624245e38903173a2b345cf8879145e02fc18d85550aa228cc1b381bf05b92e7e28b8b9e973b0eec37c86850d162e744834bc78afe0afc5e988790a2e1b5419b8bc697a7070c18d8a8c97a315445d34bcf8a8229e25e6cbbd114d2f2e2e68929091e24ea5e4c66100aa1e7a5e3c81311992f16542888897872ef44484bc189b22db25dfc90b177b15fc5514bbb8a261b425dcc85b104a24f25dbc61511bd2ed6343892e976706442d44bb183de07ac4954baf8c2a239a5d6c543174d2eae3058ba98c12) (ReplayFast.packedGroup 6 0x1b1a642c037127631f2641c6c705ee0bd42da80dd01be2532640c36b05ad31fe19489f498fb12d40b7892898f70bdc14382f898f30044009803a98ef16244ef4be3863a2f8a63ac6930bed31ce014802d0a0131c6215845281170244045845f108d31be2c486f698db06941278230835306a40e44633868e18cc37c4c6b862e288a634c92918cf2e7c3634c658d0e1be2631c4070982113a630c031006a20840e18216936319fc4d84c5f806e00cc2844c5d8e36011262dc21b042e09ec1554c598c3a1b5a620c559187f0dbc3714c31955e2e9c5194bcd80d62f32617c36d0dc130b610c821704aa0aaa60dc6590dc13046035819311621c0403588b1107620143e38885032622bc60888a318361c1444f8b67075e2a144e186f9137616146168a35858a0bdc3a2809d014628d42784c2d875e063c52983d706c60d84152892917b224ec26885a883d716dc0f585e8983701ac4504c1180d6064c382889f17f32efc5424bdd924e10b221bc4370a092f160c681430b452e8604e80e692d309f410c41ad835a25a2035c06b17422f14614888c978b2e841dc89bb09b2223a5d0c06b17420ee4614830318812e8603583b906062e825dfc4d909b62d8a41bc8d1154e234a035c06b03262fe444d883710021c0c44483af06be2efc4468bc50afe160c1808bdc978b1c0c5e24bf980d6064c5df87011062219c47a870711ae0ebc1af8315150a15fc2c18bdd975e06e44974bd78a2e1b5a5e0c61917812efe26d8bbf03261c040354a838afe2cda035c06b17ae22641818a8296bf198c2eb4a83950630a44794a8391322a0c5af8a9c97af2d940358bd710021f0c41b83b90df6270c2c28b3b18352f5e0358c2917ae0ee44c98c3f11d52f5e0358aa30afe2a0c6178c2c950713b41dc8c30947b17744e0c80f0c95210e30b8a828eaf246c2d6891080d701ac55144898082116a109c1910e4e1d5a099c5a70912168a07cc61500823142035c06b01f215fc26d890881f301ac276813301f2226a099c57f00d604cc26d88908267084c18f85830b0a15fc03584ed0326136c40e885302651c7e0f88b60842716042c1858500d60afc109883110ce226c18e83b9125e2cd43a282f705ea01cc05181f10f4e1b1c1a686390d21084e2c185850afe13b40c984db103a214c448831d026704cc51e41b9857e0b5c1a48347017205a44e0406b8326210c03586fb075e06e444d8705111106e637d83af04261c7c5ca8c5b121215542a881b884271bec1d782130e3f304447a42138df60ebc62e8b810e3d01ae2bf881d10a6224448588eb121201ac10983af147b1c144664843832628f44218aa287f719ac37841b9817e0c6c37d83bb077a1bdc15f8bd712f20b645c081c303722f7439489df0d120fea421c58110862fe251ac34d069209441428bd91251210e2c1858510860c6c51a8c5e9817124449d4a358636167405f8a350116041251ac52318b1210e2c1858518c216742918a35011e218c433831d07720f5c3828842946b16042c18585146928f60c98aa3057e16142c18581147a20dc4008899111a2d941dc892f181e28bc3a24a3d8b061614605831b147a317e47a884b102a317a51ec523147a3166035891f07723162035c5830b0a2f741dd806a9817160c2c28c0b18c323d4425881511e60c7462fc13318231c144644c0b947a16042c185850a4628d651a891f07720c0c4978c0b06be304251ac2bf0772084c019803505f9084e18e8979146a084a62dc6fb075e0eec1de8c5b18bb304448f4c5b947a2dec5ee43698cd6177205dc2bf06d202ea62cc7ed18231c1446a406b817e0c6c2c18585057e2f740358c1105b12f7605f831b057e2f5c4bc82d903722f74019803102011c7e37d83af07760ef418e8bd718b225e438f88310e0a203251ec091011a16a2109c31d147a084a62cc31d175d315e1b686e104a60d1a62ac3bd077624a2629c4cf08761172628c9cd096e1172403c65d100d293e1628a4e8327064c5e64c198df60eec1de86e30dbe16845bd836d091624f25e6cc191799313e1b28abc989b20f4007801300221eba624c8a9178729e44504bb396f62b3461b875309162eca2dec48f09dd064e0c98bc3060616f2592c553164916f60c98bc3032616f41dc8993185b1f7c4298c2c985f214c40e87df185d30ae0b280a30239267e2d586070b99064e61585bd0772064c4468c49133e1bea625c0110f35267e17f8581111e2d944cf889898931bec2c18585167620043e1883718370dac54e86e10aae0afc56383470df2097460d41938606064a623c09f0189311600887f88327064c5d0c6fb057e16044bb8ba1188713644274ba196760afc5d0803305ed30c62918c31185a27b43f74193987e310418a831b119221d458f819298832cec37d881510961f5c5d0c5830b0a2a742ab8ba1127624a437c82bf06d60a141a34c3f90961f5c29188f3063a30b615f836b153a2cec1a486fb0aae16146164ba78aae2e9a61ec09d0a0d30de49d8c37125130ee343891698731d544948191099e169a61bc58316f627342ab8b750b4d25a631b8230803f008400f8969020130d624984d6986727342d24c3189b6212a617ca9d0aae2cec1dd83bd057e0dac5638ba1185a06e449d8729069624a43b4858304622cfc37b4c2d857e2e8416b8715013e1d4408e4c2b8b7a)) (q (ReplayFast.packedGroup 6 0x17602287d10766017207fc3751445017602287d10012002c006805d0fea0dd44a9405d80120034005805d00361f5405284d90fb202fc02287d112a60d7438086ef0dda14fc33a8792814b011466d405d801a002c004805d0ffe136c3ca805f8af629da02ec0e1008a1f440c78301017e03fa022c1930012002c00680a50fea0e2c02287f10e061bbc0158b110f5e017467287ad00be1df626c8cb10fb9017e29f8a2f0fb101761c587030dde002c004800d00ba017c3be801b0a2613842b847c1817e1b923c9ca4d0fc91df63818cb1195e1f02052c00b0012003402287f10db602943ff877d0a2614643ee8cb10f591df602e805f18e6136c2ba455f83e22c820c1c183054628a2052c0450fe202942af87e48e9713843ca455f89da0034015862312a902960058009001a00ac0c980450fe22c443d780a50f820cdc3ea874b0abe1f123a5c41d057a1eec3da801d0606070c309895b0dca2f842d885af018202e45fa40a580160024006802b032601143f88b110f5e0af418280bf014a1fa43a586e50f351d2e19a86211969029605287c5066a157e3148cb4814b16ac006800b0012070c3038ccc808b064c014802b008a1f241c282e4808b064c006800b0012209c3cd8045014a1f9222bc68915990296016802b014a1fa4210c6170bb50296029802d001a002c004802b03e228e43f086630bb9014e016802b0c02176a022c343001a002c00480a50fea0e2c3a587930eea1d4c0e18611060e0af41e782d905aa05041c0805304ae097c10d8cc517c216bc67a804516ae107422b81910b52169c2bf855e808b1df438d8045017e10823a5c009001600340e18307057a1eec3da801d05b233d43a58cc50b6216bc49c809f017202743ff8c7b09b62b343ca857f0dee12cc297474b8012002c00687f50c9e1cf638286ec814b070c3088307057a0d0c3dd801d19160b6416a837d19da28cc3a58cf50e7a02d408d80a499eb0f0417b8cf382da1bea676c65b17c228d624686de8e7b070c51a873c99af027c08d473d860e322c00e82bd05aa0df43dd86df0cb61c9439e82d9079e1ed42e080c5013a31ec5d94a35860e070c15e861105aa0df416c8c8b079e1eec3da801d0dba33145f085b10b5e123449c809d18f630da413c00d0016002451a882719ad029615e87b5003a1b1c64385af1272037405a80a499d70f0406f82f6904f33b44134cd7946a0c1c15e87bb0f6a007437186df16762ccc5bd837b0c9e2e943f2865b19ad2e96016802b0c4a177a51ac193001a002c00487f5071628d43d6870505722e9467987d8974b0034005800909b61bbc3ca853f0afe1bec2d183ab1749338e2bf86fb0a520eac08c8354995b0e04601c7150eed28d619981930716009c005802b057232d44fb82210c3e0f0c10249f78e0a27da0c9c7cd19d6064c60187c1001a002c00487f90fea338c3d78307195a0ee43dd87b5003a26ec58086f9138628d2656c00b0012003467187af060e0ee41628029004e1ffc035833305ee036c089851513761f72601c00d001600246568c030ffd32b6004800b001a1fd43fc831319c61ebc1dc82c5005a00ac05f82f519ea1f9433a8be50bbe1eac3128cac99eb29c43ea4c03977e2a8a0c9c0090016003467587f519c61ebc0c98c03060a33d400d8b9519ef13643ff4c038012002c0068ceb0fea1c0c3e08c03195f0cdc65787d483270024005800d19d61fd467187af0e061f34162819306061f144d787ab0d8e26b42d587e483270024005800d19d61fd4381879509b61f6467187af0f9a0ee40c980bf1376300a657c6d30b0232ba67ac7cd07720b144a34ce58052009c0048337163e045c089819501e5064e67a87c1066e1c0c67183b9058a009c01582f705ea036c0f38ce519ee0f9c110819299ef1c0c377853f09e133d6381800b0012003467187af058a0b5c1ae8cf38dde14fc5174cf1883213da677c65b0ab61b7a675c7cd07720034005800919d61ebc4c98795153a33b6006800b0012154c26d87fe99d71f341dc82c50f761ed4014801d00560b8c17282ff06ba1b8c6208c57068e2ccc4e182f50aae28cc1408acc99d30fe42334ce78e2a1ddc1bf4ce58052009c19b810c990302fc6404ce3805200ac1cd82e499c30e141a94b01877a2c0266fc1fb055a0a8266ec36b0dc1336e1d987d099b307141b882d499af24ec66ac92919a70efc59a86f899a308fc3234ccf8b821b7a2e2c5c509e533364ad87b28b831b1c2e084ee99970b642e384f699931b843fa4cc78d3217da65ac027005632d2662c6110386172a661c57915453306187871e997f17d465ec5fb0d3607fa65dc5af0b6224e265cc1c3133d32de28b83390da932d615c822a996719943224cb18b0229da657ca270c3a1fa2656c1f10f3532ae21f8aee926b107c20b8934995328043ee4ca78aa61b8a652c175033528362c08b368cdf0714506466d8cde19b40334ca383e216d417c80e30e25328606882e0993f018c0308682993b0d741724443887e1b2a220c441088624aa64dc3a10746019a4aec6ed0dd60e841d1895c94171bb437585d902b2282a64cc14d06b1325e1aa826506b5325614081ab045d1dfe1aa8359052e1dfa649c1db0bb132462e58c8f8d8a0b52646c1db0cde19b416f82e302aa019a499c1bd1265322e1bd8c898cba1b82643c5b10582) (ReplayFast.packedGroup 6 0x1bdc1d5816b0d0a0a2c68a864f0dc21b7c1ae81451a3221342ad843b0a0a24a421a893b0bf20dec1b68377107a21044228d1b961a2bf40ff4d1989ba140c03c8d17889e17d268ac099012e1af255ac675158a217440980db0a0601dc03a80790bae103468a8c4d156a2134214844f00ee01d403c84db10aa161c5234ab5812a024c27980b3017e2ad268ac5d90bae103406d80950126075468a884d059713cc059810f0595345621484df0f11264620689910dbd29ee32786bc8af729ec2bd4d1382d61cc2688c5cd0d8a0b62687c2b90d75343654788c09a0b0904325415585c60b7c0aa8d049a170b7c684c38d071e019a683c2e305be17642ed8155094634161398066888f160437b8505096e111a681c5450afe14aa680c621130933fe252815900cd19ce2bf8a5109de107c20e85290df62dec2d08167051619ca5b5c52f0a4e059c09c8b6a99fb1bbc375839513b933ee10883a30ddd33e60fd85f694c3196c5304cf7974e16842d184cf027a24f2672c70505721b0a66dc6e3199b16741ea4cc98df2270c005827f125132d601280230ba1327610482c70e25326e02a879f0cbd323606580d3025931e641a80110026003c3d64c53857a2dba609c2bd06020bd2603c18d0aaa168a5fecbfd05ea0bdc0f880e110f92ff647d871f1171257617180ab143915ee03b807500f2136c282857b10a90026004895c974b002464d4b7f801231e24d8c009136119b6004866c95eb002457a4b7780122dfa5aac0091919282e0048a0a969b0024609420d801208325a5c00916a92c260048b7695d300245a6493f801224fa03ec00900f92b860048b4a80f7002403d403b801200ea03fc00900fd00f6004803c807f002401f48238012208a4e3c009138d1c8e0048722957b002457449e58012279254bc009161128760048ae093df002450e49dd801227724d1c0091345263e004898e931300244c44957801227ba491c009124519c6004895680cf00240334211801219c2023c0bf031e08440828bfd0e3a011a4f3c4a3085d1bf62bf86fc9267125423d47e984c6090a3f2c5870ded1f361cd87050f9a1f7633e86ec8f9b1c141cd86ef00121f3419387890e0a0e6c37689dd0cea055c0f082e48fb3054c0cc47d1829a04b23e6c7890e0a0e6c376800913ba0b840ab86ee8f930c1c54b47c58ff629043d547bd85c20b9419781e08f770d340d581f68f6b107c20b89328ee31a4c2fc459f837a0b0416c4045817e01122cbc6290db10dc634f8cd0854b197413dc3770dc10116309804484230dc40e282dc841f161c51341638a9e1b8a0b0c58b0df502965b186f680bb152c277405387de1adc1f5404583861b94362895a805b10442d785cc8057289c3d94029876e24f2013c57f0b4500762bd8506801b154c277400b82c2058c37d40098f7a00a4006800b001200ac02e87c9004e1f94172835d003a1f145d2864f13ce332200ec00d0012002c01687ab00ba1f24014802b004e1f94172835d014a165c02287d10f761ed400e805307a60f5415382a503e20bd436282fb0bd617a40af8ccd042212dc09f8491127900b601387e5005a00ac2104027801a002c00480270f65082616486c6804f165c02287d1014a00340058009157a1fe464e83d30c1e083c108827b004e167c20d85d10b92068c10485ab03ee0aa43b08770804f00340058009157a1fe464e820f0422079c3078597008a1f4405283d30546009c0158255054e25643e287e90c3e08922cfc597008a1f44052800d0016002455e87f9193a0f4c107821104f6183c1ea87bb003a336c09f893b0ede1f7415487d90412301a108c00d001600242cb80a500ba1f245b087970dc2314a107c00d0016002455e87f90c1e01143e88597014a32741ea83d300ba1eec3da801d04b21f3409f84910e4a28cc3ad820f05f60bd40af86c505920b1c38984110b9a071c10882a508be116c2558acc841f1eec3e68491003a165c02287d1014a00340058009157a1fe464e83d304b20f5409f893b0ede183c13d87dd05521f64107841d0b3d1f362cb80450fa20294006800b00122af43fc8c9d07a6096430783d500ba1f24014802b199a336c20d848b0cb6117c3fa820f196a1f1417187cd065a0b143d680fb05ed336e006800b00122af43fc8c9d199a183c02287d10b2e02941ea83d314f21f743ff4ccd801a002c0048597014a01743e48b610f2e1b8c629ccb50fe91f7662980450fa209ec0c387dc98a701140c687d08fbb1eec3da801d146624ec566876f0552083c26c8c530fb9327602e87c9005200ac64e44ad8b5212b42694abd808a1f441d9800d0012002c02e87c9005200ac17183310f5a0b941ae8597157932d6014802b195f0e441724ca9882e13ba2cbc05d0f920bfc2cb4c738a961b8a5fac70113a12f862a584f080bb01143e8805d195128a61b882d5144709541e9405d801a002c004805d19ed209e2a98a2480bb01143e883b300ba0af418087bb0f6a00744138b330df61be44e1859d166a0f54494837117b1209e28182bd0f761ed46078b330df21fc64e187448fab12d42f34793853e0f2a2c6c37507a510ee2c6843b0a091df62d78712867b05cc07941938c421b5a02ec00d0016002402e82cd008a03d419e82bd0fa20c04013802b031e029417a83d703ce0a8c110879b041e041405f877d0ffd)))) (q (q (q (ReplayFast.packedGroup 6 0x3544328a4900f201dc03a8119189a024c41c81c30fee02243dc805710d22cec6458ced190e1c9402c82c30e2600b442440598f72022406a886500f201dc03a8119189a1cd441a831f00ae21a46458b3b012620e46768725190e070c3fb82d90d8e02d43be40578b7e061456480d510ca01e403b807502323134049806b108220e40e18735106a0c7c6a7884500b2015c1c583df05b22a34059884d0de220cc1fbc50109b214821efcd4f108a0354432807900ee01d408c8c4d012601ac420838b10721b142178cc4830b01e403b807502323134049806b108220e46a788450b7e2a4c327818510d21c641c586f0830b01e403b80750232313404988391526070c4cf848f0b561cd441a87f701121ee459d8c8b190e1b1c5198055058624e43c883f7005a179c3468bcb09a606142c285a681771d0c5664093812601e403b80750232313415f8b6f01aa219404983df0e6a20d403c807700ea0464626831f01762c0415f82070fee02241dc8aa3125e0bdc5b0857f166a24a439889bf0ec230ac3dd43df8b062a8a049c735106a353c4228097012a2104049886907be160c4e189cf13be1bdc1d5885d0d0a187c55986e106ba0fac2fb884903ce314407d8a3687bf0354432807900ee01d408c8c4d0e6a20d4049886919162cec04487b90af6196c49d83de8e871a3c37c82871ab50f7e18f87f701120f7a2bdcb3b063e1fdc04487b90dbe155c49d83df857a33ac66a409380f201dc03a8119189a03544328735106a0c7c6a78845012e02541c580930af616fc38c8d4f108a0f7c377409380f201dc03a8c4d07160af404b809501260fac1d5894705ee0bd442881e7044206dc16c80f71aad1cd66a7884500f201dc03a8119189a1cd455a82bd109a03d406a88650fee02243dc830716661f04199883903860b6406080b90d8e2e7c3a1875501ce064463d89cf12511f0606a886500f201dc03a8119189a0c1c6a78845057a025c04a80930f8206dc0e188390442079c17a82f90756036c1f58b1502191cd603c807700ea046462680d510ca0c1c39a4a638b021fdc04487b905860b044dd86f712f6141c389828b1a251cd639a807900ee01d408c8c4d01aa21946a78845012e025404982bd0f8206dc0e188390442079c17a82f90756036c1f5810d06ba35123e0c2bd012e025404987c905b20d7405983eb153e043239ac7c10a2a21442c080d510ca212421b84ed01ea01e403b8075023231346a788450fee02243dc83331072070c15e87c905b2050461e80c50e721cd449c81e905ea0efc1e08c388f830b2c531453586da322208cc7c1109a01d403b80790a6a21a408c85451ab104666a7884501aa219429a88690dbe1b8c53a864f0cb619741ae88611a622dec5a082ff07be0c9c41c86111a0604644204d0396661fdc04487b9188224bc1628a33166a2b325a0cd4f108a1f044268097012a0fac545c3ab14bb2efc37d47c181aa219429a88690aa6353c42280950f820e1452e89f31072184436f8a750c9e218408cc3531262046432286850d262a2c42e4119823201dc03a807908c2340c6a6885494bb01dc03a8079075626ec37d8a4b90a215fc518c4e110a91f0629a886910822c042a98d4f108a025c04a807700ea24bc55183cd0b061f0417f8b408f830ee416285530fee02243dc86df1882315c59a865b127915ee38283f08a6b353c42285bf0e32278a217c5bf0e32297206ac7c1109a14d46a788450b7e015c02d857b09be10bc38380d4885f10bc28049638e2217d22bdcd4f108a1c1c3e0884d0a2621442bd8a4b0132025c30e86930d8115ee3e0884d10ba13642bd885081fb0af407e442f89ba10ba06acb79139203523e0ca3110ba1f044348d5514cd1f06518885d1a9e211403b807500f21c0c4b189af189a20e430e86d305fe0cdc3e04a319ad2353c422807700ea01e43838a3105fe0cac19a8337189a20e43e0c835057a1f02518c097012a28c41f94d698b56353c4228099012e1a1438386bf0d82193c3008a211091359e28c8c589acb096412f83d89ac7124424585a89ac3095c1544d5f8b0a35761db86fa9a9b11e46a64d5b8b5617a26acc4db10a9355e03b807500f2138426c8855109a15fc2a085a29aab18745594d538ca216b451f85cb06ba06dc16f4d518a8a29d26a7ca0100ea01dc03c8aa9157f2afc42a4d4d80ea015c6a68015048204aa6a6c07700b21e2409482429a9719943754d498a360b2a6a3c13f07a9351605982d701a220f26a1c9650551350604c80970c9e194435e861710b134fe21f850895ef193c57b4d3d82d6141a698c099012e025436f86e30c9e0d7435f8d3107e134ee1bc8d398aba1b8a69bc55b083213ba69ac30d05f534ce30c86d29a630eac4b74c238972308a697c1d505c934b61da89d69a570d943704d2981ae0b92693c37707a534961d9894693c71c144f14d2384b20f4a085c5630215348609483589a3f196c36f4d1d8a9a1b7a68cc6510b95345629386310ded1e3e3c784d298cf152c36f4ac5961a07fa165cac510ba0b2c30b8859156b160442488130df61bdc145816b0fee022421d89290fee1ee407182ef18cd0b2e4248ac510ba204c2818079156a21642c082cb109a1bdc34285f509ba113a165c0db012a024c20e82ca956b2124562885d10261fdc04480770f722ad443485810df6) (ReplayFast.packedGroup 6 0x13e2646c579098a1bdc2ff8c898d0e23ea640c54519c531f606982e4870f0e241c3806689f3177421584f90de22d4e1ca839300cd28de03389b116a502ee26c84db11ee28dc638890101760d7454583528177213c40c87db147e1b8437188fd0c9e197432d854f0c8e28cc34286930df21bdc47d816f0b12180c05d4c7189b2136c4d18c5191962d8c4f54a3789b2137c26e801b048223f42d684db11ee06cc11a8343109e20643638c510d0a1a24343868b11f617dc30f888f146e240455e8bb90d5a2d8c1ef8993114a3314161863116d528de34284d909be137400d81b3048223f434388fb0bfe17dc227808311b6187c44786010d12136c0d8884f10321f6c5b48a3f146e070c1ae86fb114a0eac1aa8c8d05c931465df86f6898f17dc26385fa98971be44e18a1e988b097c6914a2384b6288a61ec309058e07a428f4c39825a019c0bc8393046a0d4a61acc351126182c4864c358c06184444a4c119226184444d4c038a822422029c05319fd2f2e0298d0a9773014c67e4bb380a6341a004c05300112e960298ba496ff014c5bf49b180a626c2336c0530cd92bd60298af496ef014c5bb4b5580a62d52505c05314152d360298b4c9697014c5a54b0980a62c22574c05315d124fe029893e95c3014c570401180a60042007c053001d004e02980128e47014c3914abd80a62af24f2c05313c92a5e0298a9693df014c4f749dd80a627724d1c0531345263e029898e9313014c4c4495780a6255a491c053124519c602986708093014c024406780a6019a108c05304212ec612f8ce68fa30d641a981790fa12e3e2d586030b912da62d68d1896af09bc0f14b4380a62e94376827105c9128e02980131889055602981db1926176c251815496832a0458ac6c505f12b260298d089583033419482e0957f16042a9870b1676168c5178b7b0df6002c1458212956b154c53a4ab380a6004c62542438c96191414c82429543014c008800f00261e5a54fc05319f61baa540c1f10c1a17aa2cbc3350e0e165a536c4c1080e11ea23ac01908ea0912339c5410ce5298e2d58a2c9497185c2fb4a498c1e107422c4a378b5a28fc3288a750d16172c530814504b624ec2c289289463048c1ac49d383e207cc0e341698a5a149c0b48cd6939f079c6ad499f897630d217ec3b9058a0bf2074c0e900f521a65e6889c90cb098415d486183f2089a42ec68711592166137835290a31bec37b8527051612cc50f4849858a2272422c053001e2dfa420c0530022004c00787f4907b0a7403bc05300ed20e61038bcc906b0f3c506483386163492409c62d168519be32a866e8ae7014c0a480668adf15bc0318572900f1b1464e47b580461ed2220c03708811fde1668bcc8fd300d45d847c1857e3202109c08d04251ee63f38bb881ff0c5c07f46078cee31c227ec61516ad0b2e303880684a700dc63e41ad84a606b2106c29516d1042e0d887e88133014c008800f00261eaa04bc0530022003c00987fa8113014c00780130022208a03cc05313a501de008820c80eb204c480406b83be177202bc38b0ddd014e424805310ca1f0404b809900ae216431186bd0d0a01ac540405b816613da029c06b108a014c36487c10132025c3848a070d7d014e035884500ae216455087c100a6016c03a80770de20e4442083af13760b2c42840779582042c2818d4880eb015c42c806b108a01dc03a8079189a022431286171072217419fc3b303e2304a165c40509b210b2044c05710b22a8443287c10bb206dc044806b108a015c42c8aa110ca0c643e080530a061604165843714c6146c27e8a6d05a9022656086f106ba1f22035c7c100d620f404481a387361cf2044c07700ea01e4434808910c2068c19f471798822e120d1c1a30d0a1a1c6a0885c8113015c42c871710ba068c3fb808900ee01d43dc807910661bdc513868f10a2138442a85450dc6168c12f800b19ed20ce03b807500f2160452546a18afe15142d0406b859a01ac3e0886900ae216404c809700ee01e438286bf0d86189430b8c110d4221041c5897082330b5416e82c3018901ae41a8833059a01ac42081a30c9e015c42c8099012e1af430b885d0e3221444cf868710c2191c1208118933f01dc03a807914a228c2419c07700ea01e4419484d836e1f2241ac1a30c9e015c42c8099012e01dc03a80790c4a1af4419c685067f1c2c5288abe8313196432b893c80a7015c42c80530f82175a04ac44f0bf5014e02b88590c2e2174029871910a1014e02b88590c461894432883906221f0402b885900a620f42ee81d50231014e02984d91099014e02b88590c46185c42e8625107207c415e82f905ea05ac4198845031221a42a98869034621141d582cd0fee025404487b9077e2cec371835d04be014c5d980f5067d062638281888f83015c42c864f0cea1f02419c05710b2185c42e8625107207c436747c1834621a2095c01702551eee311896c8f2302fc18282d68f130c14546477d8af226e23b0c0d1065a0b8a3aac44f148d1cd612d82570429068e0d186de8e3310fc2c085048af7188c36b4521977e27aa280c707171d10be0d881e087bf0e4437843d998060e0a154c2410c8d068e03b807500f2154c2a28d59109906161ea83d904fa0aa208cc4e509c61e2206ac2bd05f1024e06f810280b316c40d185ca80af)) (q (ReplayFast.packedGroup 6 0x22ca6f8cdc71c4222720bacdfb0c2e05d26eac9571be105d66ea817512ae3776270881b1c5e377445a88bf0e3222e2717c8cb11a21c644634ddd875e37745424dd582ea1bac58784db1b8505d66fd860102ea185c3128dd51b4238bc719c503017538c65e68d0c9c5f36846868d491c5b2ed47134dd589c23752713c8c11c0a225a6eacdfb0c2e18940ba840d0c0237fc6ea8d0c9c3722d41d788c69c031bdc6ff8687123200344774dff923a00344784df9925e381c37c4dd5976a35266bf8e0a8fb32b0c45c46a9918a154c45b43a9917e0ebc468417782fa05dc29e417589b605d211ecdff14be37520bacdfb0c4a185c2ea8351081a370c2168d490c8a192c58786850d521a5411e84e10fb205d4270835d0752389c0b883f3065237e470d86e30b0238523ecc7d91c0138ae55d879682eb0fc40ba81710a79381616283111c0938a62c088b89c4f269429e4e25925e230a711c8c9001a235a1a5c8fb14ee21f2141c34b06920a0c1184e2186ea22ca70fc9770f8d387621f8a809c37003470cc8ef11d2289c46c4e17817e13ca70ac55311d1384e3ad81c696a313cc0a184ee904702245a888229c23038c22040a7814e00ea1d6c3ad1191383e1a088168533191414c864a9c1b24bc45e4e0b954622fa704c1cb0369381e1d988b28fb30e9c17280b3125e13cc45b43ed87e20fb419487d89c0b0ee44a24e03847a191a700cbcd1ba937fe38588ca9bfb240448c8a2711cd212615e88489bf7136c2184def917e35fc54288d0903723f46f789ba867b0ee44624117822e206c19e81129bf3231448f890111060b141dc8b59128d37de4618a1911fd37d64628919176a24726f5cdeb117920d646b8835120137ce46283af11ad37c646188d5075e36226f7c8c1075e234a6f6c1c311611c7e462891f1136235c18883ad0e3d37ae1d688ce9bd336a43718a7515bd379e19582e09bcb0c1c4544de38472192a6f0c58111f9301660288f89bbf1bec6df8ddd98ca35fa07ec901116203f44414ddb92460e4c5a64dd98abe21ba6ebc4db1425375638588b89ba72f345504dd191862a744574dcf862225124c7c703131d0d4627383509b9b055c0ac82e49b33020c6cc435189b60d426e5c8b901c221ba1a8ca1306a1372645b87f71145371e1b58365113d2a1e5b38a8711a91c7e46289190e3e226a6d4c8bd1366233a6b8c39705c12b2e3818b1e8efb0adc6d2435189b61df45658d711b860d426d3cac905c90d4629e83510c9535c626d8acb1ae2139c6a4cdc31a9210b26d1caa3117935260328242959735c46d48da315960eac27484e71b4e1f8401f86f918ca1a146a480989b7f238c44b891511fa36fc43f4dc5923a2464547889a9a1b22fc68688869b871254201842c9b830e5c1724dbf887e12226dec01f0f7d36ee27384e91b3b1fd400687fe9597020c5658d9c9b730afc1af834892f325e43e54db791a631944684da989b636a26dacacb080601fa42ec85d115536ce34386fe9b6310042274daf923a1a1c48c4dad865a0b826d5c921060223526d4c4e70861369e27384e900fd369638286be9b47139c274807c874f018c03283a69ae3136c6b84da1922e230c5da891a8a1f143c2274d9b847606d26b8cd711b35367e44c88391185366e00c8431085a175424a8d9b1b3b05fc0bc853c9b37004403c8297036935c60418d711b3302141e64d97979a23124f4c2bf13d136560898115029e03626c9c5b30bd136462a988ec9b1f243c47c890d11be363621f89829b170ca46504d7189b635c26c4c91b18ca245a6c3cd750df130ee61d891a9aeb243c343890c9ae31df46ba83ab09c225bc6b84d859232209447788ab11f62a5455f4d838b0224026c0c58111f135fe2c088fa9afb243c553890c959f2b3c48785b3121935ee487890d151e224a6bcc91d154e24626bbc58111fd35d600c84309ae70af44a24d718baa00642168495093614f4264835108a217c40da4d6f925a35b636f85531191320e24d842c978f320c36383bf178d35ae32d825f127935a6033847315c135663238667152e28c65648a30815b05dc05680f28753018c03283a89aaf076c19382e69aab0ae430f82288fbb0e843ee4d4f8d7e1ae414682610c4a0aea430c1cd10c1353631281549a9317d42ff861b03fd351630d81cf12a935060eb82e69a6311e43224d25889600fa691c83d0bf534662ff86990d360042689cabd0de509b636086b904da0aea3adc75b0e49342e23c82429a13112c226800f007d341e009800f0022006a50eca1d01ae01840f04d03864a010410b4cff897a113a67ec1d505c5051e252870319fa0fc41f68153066e019c133814706ad33f6252826d00ce33ee0a6835488af1a2c22b4cc98c3e339254ac5810aa61b8c54a89ba9817152c296439787320e5c033458d8766178c37c425986ea16341ea892d144a0964664813f181533b627384e90f55335e189830d10e131c64f78c710dda1bac2b58ba4848f09941234cd59422191a64ecaa711f9320637786eb18e319ec5d24a8b83aa177211ec23d002128de18388a48177136426d8b6309b202ec55188b889f307441d082e4874713e41d083a3146d13e61728c7d09f626c437840bb89b202ec47c84f906ba136c47b8c7112fe240227cca8b09b2136c47b84df09ba006c1a981b109f2320448044f98cea) (ReplayFast.packedGroup 6 0x368624786de9a730df469c4d1f8aae347a217c263085d34fe5338553155e30645d886e29a1b34ec0144ce9883e196c2e44cd18e2a1ddc51986f70df61a2422b8b85076e0dfa651c95702ed2fb62588ce896ab2da44098a75147e260c3a18c6504b612340a28c8492d30af43634641992a19024a4c1c316d1129e190832310d50fee45f868711810a8645b8a5f119105d60ba80d90cea0a8425389490bba07740ea892304860fec2398ba4929325244b44b4d8b02232a4b4c1750cea0a846ea494982ea19d415089570c4a390c71688d1150a13846bf44a782ea19d4150862501b2180471886750bba129c3758b4d04de248a3f4c1db16aa17723cdc0cd05cd0bce21f82f31a7d1ade18388a08ba70c1c45141758ba6198c0ba80d90d6e17740ee81d5048611e43cd84e90ff11e6e06c86b70ba6198c2ee81dd02ea0754312824308f21fa46768e0509d21e6a3f4c4e90f2d1ade0ba85d30cc6189406c86b70fd2230a35bc1750ba6198c31280d90c021ada4a2c36b057e0d1a4a1c5b71945207e0f789688d6f1fa435b88be8fd31fa449746b790922d9470f8809107e221c44e81f1128a0be41df86b70fd31a1440f86468d6f1bdc2f481eb0bda094c2da870f013a252416c45d382ea37d40ba86250c02174a1a2c36d06de0d145f68b848ba7174c6d046438622221a2e9cd0d0fd2174c48a82c50772190c31986e08c872454497882510b60b143f4831119ea115c1dc8c570fce0dbc3218a330aae1ada2e9ca8f1c4d03662e980d88fd322545da88968c87216c41287e7122a195c1628cf5125e115c51945d58a7a190c1ac41758542180433186250cee27940ba81230baa334449845d589b613842ea46b78dbe37120bac12302ea2b24668835482eb136c27081748d6b239c236c55311b110c6473843f12010a8606c8431054217744a1846d094f1894353880f0c8d11b66ed86ea8543189406c84310bba250c40787e903a606bc49186eb0de21ad435386b7072a019c253846d054233461d584e116cf1bec6bf8c651bc10a861ad82a1024e00423f4c625086203642ee8943101e077c1378d210fd1250e1ef81dd12451fa606c84310bba255c312860103be09bc378853f0ac6139c3f087b30f561dec3b3879b0ff61ebc3ff8983147231941db8b7b0fd1128e00784a288632d9c06c84310bba0754270894309ce13a403d494399a238bc04c8013001e341c38c87b288632d9c6688e2f0c4a036430084e10bba203c49b86470d0a1be41d58431013200440078d070f361ecc21f894299a31a5c668485990b2077a717c4770d2a19126c4c37b183536161bd86e296cf136c5b342ab959a1db41554b678c4a036430084e10baa139c27485dd03aa2d9c67645d59b0a362447e85810ba93626343898314721c2c37b84b51c6a213c3ed888f11d2236c45285850fd3303c21c87e896cf1e6c54787e083130d541ac8297048905d60ba87ef105a218c48b88f3123e246c46a88af1b1223fc1db83b5184234ec0c4892c82eb18040ba458d92f61ee20bacb671c9213240bb86f51c8238bc0ba88e311a616344ba4e499b6e1be442e8e4918ca216c41287e704b22462724c85f10521fac12c891c9ae7246444d891f11ae22c41908d729c8f04a44984e4584ca1bb2721c8c1117e29044594e41911e23ec47e81f11b25036626d80d90942139c2164e3f83e2223271ec8ad144a234a717cd930bda10fc4714dff8b6617aa6f6c5810035377e15b838704e9036627380d89b7f1b9c4624d9d916223d444d891317a6220a5f3c89311be2f9c43d4ca58766227a646c8a3038622325bfc0e101a92a1e1d988d48f8b27ac467472d954e243a2eac8e3122a289c47e45738dba13da29cc30d06222222264c6fb0dee05dc3438a1288a32254343889688670ecc4694431824e0d6a1a8c9eb012d0d3e48d890f115a225c0e187c883fb07f400840d989b610c431184db01b210c211dcded1135036606c84db09c2146a0bac72d02e905de1d988d082eb238452088c681b3185c06c84e909b610346ce84e109b610cc06c8dc302ea10346828d851bfe1a1c38588e91c6a13ba06cc1750de20e2c26d843309d210b403180d9081a05dc01c87ff0f5e00ec03d84f3017e066c08787ac82ef138426d81750de20e2c375843309d210b403180d90936370c2ea8351081a180468286250d4e012c1a78539194a0d6c11d81b308a2043c06d817716fe15e42838c8d11f911466ef83b31c5d0d3e02584e109b60d7427480d908a214f42648127069e15cc0cd81e701e6043c54384e109d21f146df8e2f1472063c43e4e2384820d6a219c4db0865361e46783b31b0d362e1c28d8a9c030ecc6ddc8cf0ca2234a509c9eb11a510ce5098433086136d62a988f09b371d0c49e4d2991f6232c52088fc94d323bc4648a4111e110ce2ea8be5086515ce6cd8010886717540ba8351086613a41ef840d085a018c2b98a6909c238046bf8e23148237fa534cd051b751f166948a6903ce06d43e24a69947229a44684d2994d2234a2b9c38518fe34a2219c49508662b242ea835306aa369c0948573047208d46da417589b605d23ecc7d9118138ee4598a01117138e66ba8e0c82eb10c431181749c6f38844774e359c2a2402710c5531231375e17282df0662035a0bacdd702e937ee27788c89b8f1b8c6e3889d144a))) (q (q (ReplayFast.packedGroup 6 0x1a240de87330f0e08bc233863e877b18040ba8d79159e1bdc37d89df0d0e1a3c42f88290fd6238c1de83ff8cba172c12d86e0877b0ef4618438d89b618b416981750c02148c1c687ef105a218c48b891111ca247c47989df083e22bc20e85ab12b633a46458d39037a28cc392878708d61b1c161871308720ffa20fc8f3169e247c30088e50b56277c20e895b19d2172412e864f10c620b43f786f70df61a1434783ab1a1a34c472388d4871b18b416981751ca218041c684af083e368c31684af0b5615cc46287fb116115ce31686b513be15cc40a884b0fae22dc45182bf06d628d454e85350df631545c28741028604e416d81bd050515ce2d589df083a29bc0118a35145a022c69386fb0cba15cc61f889c8d6b1f4c4088847116a23644508a350a6a34e471644af90b61f9c470890d11de24644558c8b1a721bdc37d828b1a6e28cc3d08691096e12bc524441f883e175646f8a271819107e31685ab083e1fcc43388e711ea298c458841d14de071472b84910f55107e2d58601146a26043a18d2713be1bec5c0841f0baa03bc45188c9155e322c01445d58df6277c51a85ab083a29bc516825d183a15cc69f441f883e23622b9c6c705a30b4427943bd87822b321c6c62d05a605d41c683bd1062219c48c891311ce23d453188c50b56277c537825d0df631543b28bd10cc10ef61c682d302ea17542b9885b104a1f9c47088ef117e14d437b86fb05160ef47108cf70dc5175616687e310ae208446f88ed117a2a145e88d3e8ae70e3416682d30c0216ac2ea89df146a26043a18d270df62e042b988b70c8314d438b45738df628d42d58573145917562d5838d059a0b4c30088b511b2211c40887d3150a33a469f438d9ca20e3416986f70df61a141d58d691c9d15ce32e8c1d1a7d107e35a841e8a77154c53c42d385a614ea1c6c6690719072e11c8d2103961fe229dc4e11aed0d1651c898318ca0a1c25a825308721d043ac8a430772325432a824f0b950b4e26d853b02ea2b3c300852305a61f8c42b8821121a35d446f890f122623b451c898318ca0a1c25a843904a61d043ac855314ce1b8c32c8657068a119c32042d382ea14ec30085730baa2b3c3d782d3159e1ebc67482cd1bda160c2c28c41156a299c4d5885f1052245432e8d9a8ae714ec0ba8acf0c0215cc2eac7f310ce246448e88e711ea298c51c898318ca107452c86550ba915ce3d7857305a7154c16945738f5e33a41a182cd156a154c53389ab10be20a448a88e30dc6393420e8bf70ae51ebe47788f110961f5c5aa45d5850e2d4464242d394ea1b8c47188f1115a256c20e82d309ed14ee0ba85d50c9e14ec26d891314ce23b229dc5d5152e193c29d860109b604c43d78a631a171b7c66e86a88f5f32d43d78ded0dc21b7c1b685830b0a154c2ab88ef102a212c6cd45d58baa05d44e745d589b617543d747fb857e1b1a3d7c8f511ce24642d58a6f14c6097420e88670fe618b45b887ab96a22f222eac53b0baa342c30087ab0ff61aa42748abf0f5e05742c18c410aa6155c477881510961f5c4518743159a29f66458a328ff71b8c36f825f0ff51eae2ea853b1ca213a430082cd1bda16042c185850f56138471a47ab8c02342c62086e30dbe0d7412f865b0f56073416f832714f91ebe71787af002137b645a88b70d5222fc56d8ded0dc5342e00c8d0a8f571eac017877b0ece366a6f6c65b116a22dc3e58809107e22fc20e8e4d09ee2fde0a08bb094fb26cc6fd8ded1077107446447af8d2e380a2eac53b0f5e136c0ba88bd122636442ea8a9d11511ebe26d87ae8ff71b8c36f865b0b0616143fd8a9d06de22ac41d87c7100a366a3fdc7cb113a202441f87fb117d1ebe29d87af09c2360a3d7ce5109ce175453e84e90f5d29f615a8bf703961a141ae86e3125e1aa22eac4e71ca20ad427485d50d522afc55d8bf68bab075c53e81cb00fa17523d7c7af0f2e1eac13ac2bf16dd072e0e5823704e9395e4738a7911e9382645f89b311a137b645a89b3118d17563cb807b00fe00e401e89b304420c9c04b453b8af205d429d864f152e136c09185d514c6244a2eac64f0dbe1b8429f835d0ba9298e48c88e714c623d229dc1750a76273a518c4731a09273e2708d808a77136c29d47fb9676366a29dc9cf0c02139c2d58d270ff613a42708d830a7609045188abf8aa61ffa29dc6470c961a1429d86f907560d6a518c4e109d2360c00d87af0ffe289455f47fb8c0239443fd84e709d2138451882411bd935a60318d68946328c4239864a946328c403347fb856a0e3427384e90ff6273e47088ef1c4229e23fdc23900ca16ac72b87fb17ee382434289ce8ff71ebc3fa87ff104e1fea72bc3871cae03ba6f1c5331bc5395e13a8d21036e072c53787b2871b0e3415a82391cab075c13a4d31927e34c43fc4e53876a3432728c1750c55393e5648de09c9b28d415287431bb5392e33286f09c932f3445e4ab3801e2aca20fc5a30b42002c566878d09a6107c24585c89c632e943784e2d93be2e1437d4e278f1a134a61fcb850aba30fa6f0c35506a6048c6a34c1d946a343213ec95711a1085660e86f904fa0a1c10a4ddb8b061614494893b1ab715641bc86e283df07bc3478d5a9bab12442e44d478472019a5c7c3791a8e1b8a51ac65b146a2e3a693c037006a17aa153c2a71a4d) (ReplayFast.packedGroup 6 0xab638082ac871b08f438081ef071a1df44ab87010dd61bbc4ee867b09ce052c369853d08160ce423e8085097609b23bec5670ad2248c4ee86ed0cc309ac1d4438d89c20e321d4cc170d850e3611e81ef0e0214743684345917232c443742ad868a19d4505423d847a0ab41c68335065607bc550881b179a230445a83fb110e16cc3068a88855b07bc1c682ad169e390c33087aa855b08f415688c511ae22c46cb8df307510ab65fb87d71096205446488a30eca25aa11ec1ef0da61c1c11e42278fb2076c1158227055a081211ec23d071a07bc5a78df503de0e3411e8b4f1c8607bc1c6823d169e1df42a989ff03de0e3411e8b4f0cc32d545da86608efb22dc477877d119108f60f786d30e0e08f40f786d70a2e2ecc3f48bf78aa6371a5d9c38d03de22dc47788c915421df23ecc1d5176508f60f7823d12da1f625e8cac310fd2e165fe886a8fb30e340f78aa11a921f641c6823d168e2f32550caa113812d560ed832f1765270633185d70bb2370c4e04b5186721b62579c7ed061621b211ecdef03de0e34579823d169f198c2eb85d91b8607740ea824295e70e340f78e3b179a08f4550c663039f175c2ec8dc303b2073c1214a6383aa2552521cdc305330a64085864a94630ce436943ad875a232443a830b1192313c43a496b8602096241ac31b00891fb6180830510e11eae48c8e371c110ea63f6833911050e363d5838d075226ec27088fa871b13843d58835071a1eae518896b066a0cdc4248dc91b3a154c3d5496b83de25aa518c1ef12d9035e054814901ad13460c783b914a60f5c5bd85a9160224bc1b0836304fe134449e49ff9c1224624f1c4a5093a1b0a4c0caf30219219e306889290c7360c6fe485b9156228c4548adb114107be27080290c5207ba409c8bd143223e20f7c1ef1026255c6f7481b979a22fa3d5ce49179a1eac45b481390262f343e9481380521f740f747fb937623e23eec7010fba248c64047f9853608123f4c8c51106235c4588df30fd911ae007846a83df07bc2708d4883df07bc0148623122616ac6df411781a20cc428c81168e332a0444341ef89b607ba20bc1af007907be01481ef0e0e13841c6c7d3082e231c1c68a84882f105c1b283af1376329c47444178e32232a0f7c029082e13840f787d391721c6445a41ef83de0e3455141ef8b5618a430089ff14c2310429a8b0103de1ebe50c888e83df16ac69381ef150210fc21e884f12791eae53c88b4882f00a4311862911be36443d58d81082d1eae01485031b52224c45e879d180108f640d868704791e8621a89828f3b0ee466047858d6a1c2a3bec6b514bd1d961dc88b68e6710fc54088968e2f1a1c47e470d8d0e238a35ac68711e10d1633f83448d4f0c0c457447d898611f2330c91511a6202c44b45d591fa251c43f459b891a37522ccc8a90b5622aa2b9c3270fd114ce1938d70895f31341b58aa088d7004400987a4888b105c46f42f18bd60bc4363441f9b6a247220bc90d144e23e21f9cde90d5236446da86511a562ad446443bd86660fca1cec9011c6a232c4d988b8872b240445c8c4f11950e4e0be8598868b159c37541b9938606e2169c24103690a5e0a7815105c109f638286f307ea065c4ee41cb8cce28c20c2c28d0d7d05d614b8354805719f41ce86f280530614014802b1236245c6328957150d00ae0148175005618042708d8e805718040ba81850052072c13e802b117e2b3c3fd88ab13c6377213ec60102ea39440c2802903962b3c103802b122a09f465186fa84fb238430084db0fce216c477841d145a193c32a83df115629e42cd8bd908be1c74045ce17008500ae0c28175005200ac1de84db154e2b3c36d885f0fd623c45378a2d04ba2f443308a790f3a1554394402b830a05d40148acf09b61804291827d00561a1c1a2884b083a022a015c9810db6217c4788a6f145a097401585550aa22f2213ec4e10719072e56785230a7e248c2b1824d04fa38e429181ca84fb2b3c1a181cb10ae24346ba88df121e1be46c985e7154e160c143843904a609963a08759192a290a0e5c1cb00562a9c4718a7911e1072e4708a7911dd00ae4c08d27005629e4478884b0d0e0d12015c84711c623646328983147216042c1858514b20a1c39b8acd14661e14222841716a100a6728802904ca061401588c3150a1c32015c66509ce072c49184e905a61fe2014c265030a05d401485d5121900a626d8601005200ac1c988bf150a09f21c9c66519da0b4e37582410d4e191a015c60109b616ac01486650dee1bec34283ab0056138432289570de2386436384731c362e94513841d14de0b44452422f954622da015c4e709d224fc270802b003500a6332853f124600a42d086f70df6132c342877d02ed00a62d589811a4e08bc491824d0a7e1bdc37d89df0d1e255c70d8029150a29e44644029970222dc4598bd1180e00a20e5c2b50cca139c1c981ca84cb05d40c289cf09c235fc2d5866505a61bac37886c70d4e2c3c323847304ca38c403383950b0222e415f88a4871b160446d42d38cca248c2998b0f1c8a192a117c9230cca378a0c2c2d3071a08bc37b86fb07720fea09fc13f03090ef655388e2845f0e3416981751afa18040ba8d7906862b3c29183bd10b620943f388e1122a19442e58aaf14c2204c1ff8a3f0dee33442088c310d16)) (q (ReplayFast.packedGroup 6 0x1c045dd4e5183ce0352727c1af098d24ae21c843d125532562a38c949c9b2c94485854111e9391e65d85b90cbd391664382c10cbe390e2dd86c69c7318843694e37917234ac4654e2f91722274590886e9c5b12942b84d41872e35040334e1b802e03ca0bdc17b0799330e15d828d05220d4a149c4bf010a0a4c50d86b8897f12fc661427185c22f2c069827100cd386633685dd03ba0754121849700cd20f641e88f29c2f0c2c440482b8cd220ac35d4e1183ba1762704c61b1925380e437879111391f86009800f00221f826fec889064a21c26fdc5ad119d0ef60ca83bc9bef18845354dd79b9a375a33cc6790d7937d630b85f498f706cc0ff4205835e0812612c72514661c4c61280e318f537ce1318244984b2b3449c80e3184932be0598cae932307e4663483d91ca107448841d98ce2076403344ab8c3220f207bc553155e13c4282850718be16842d184ab01ed057e36385b70a0a264428340f782be03dc1094def9b5623846f6c60f12190eb645b83ad11e9378e47888ed147e23d25f1c35f17c52dfe21a85f89243240444188b1063e2dfa262c4c5124222ba6efc307062621b2246c48d090e16826eec91d0b5a244a6eac8e71202276c4894be983ba2fa26e4c2b503ae08aa539c4cb14e536fe025810c83a7074c2ec4dab8c06182446f4da981a20b9a399c91511fa1ccc4714da3922622c4662889a8e9b06543a64d9d92362444328891e9b37183c308888a99f306341ea4407880e17d234fc69f19f1363e227883c943b25545d181df00ca10b240bca1d102d0f861f088a883370a5c0cd4bfd81022ff211ec23d0da535f650a80109ad310bc1ac4c978766235a5fecc9706b52606149828f0bed0f864768d2317f90f6e11c86690c8d025600d861d012a35a400a8019142a35f404186991412331c2fa81f9035e06cc67f804b079603cc58887070d820f841ee83db0db20d644c0851c9afb006c6b48019012a0eac270844f0c3a25bc2fa4c55846a0d62130c08501060f2a04ac4e118aa13a400d861d012a021434c8cc70bea112425e807f127e07e40d98b0d06b6048c13087070d820f94369426186ba18741308aeb13ca24dc6bcccb1120135c62c08a110bf1025600d861d1ad2006450a8011024e0d6c0d980949ad313a400d861d09ce00f601e803f0bf53566203803e9a8b1c0c02b4d23857a22a24a0cd23104520f62fd883d0be9219e26184c10be91c3638688e084d7250446f88671219098615d826104d60d4a69fc27103c534de00c8ba29a63341c3d98a27013134a60a783f49a4301241154791857a1e42686c6b511dd340e3f5882910be24f267bc7e31042215c49e4ced921a22544558a3b10f933a61ae893699a31c0c0a3805690c7246448985ab10c53026314871682eb05d41ac4bd3923222c446b833f11352d1e36186b905260aea51dc2bd17a5270647a88831162244c44d883511cd263e32888ac926f1b8c370841f0ca23642431c60512b503fe15e80fe8037138400d477d86622f5a38bc33917ad0ab61808a3a84df02fc080401b90c623ec47482ad0d9207bc38b88f912ae24043be88a5131e2c440e5899504de006c21781e10cd224da4c7cc0911f91df643188fb0e2e314c47c4717855a1eec43182ad11f61df44e0888f0e2e183446d471791f61c5c7204863931e0ab436481ef10c60e145888995085e26f41a9498f90c60ab44ab898f11de22ac48689191c6e0af4667498f90c6263c2c08a2718a622824c7c5810889218e15687bb055a263c3be878510c6188c3e949c1968e0ab23bec6230efa198c4e087070c460ae4661ca1b0d8530263288cc2855b30241568d2899872b6c46d42ad98121b240f782ad0396330627384e900351e163c288ee9963280446b41cb848232c46ac86950022049c1ac81cb159132c634b823f1ab109be21781e104de3482651c1d505a5307603081dd0ce1302660485811402289c4634c0d86622f725aac62716a92f765648bcb05c207740668066855b0ab446588fb183a281434287170c462f72604ca0111a10ab660e82ad181a280446b85bf18121f4a5eec4250d9e198c5ee4c97992e0912367c62316bd0c5644683151c7e1b3a64ac18b0b45307636481ef183a31563808bb90ace15a45a989dd0dd9313e4f588ca983b307461fc8a51402227a60ecc1d122630e66298918983b30744678d911449307662988d11c6e289260cc6fb0dee0eac342893e982f23a4606ca01119126460728e1083df07bc6fb47d38aa6264400641ef83de15e43e98e0a9803240419e89ba8fa71f4c66181ee97fb233c635887a97db1b0456ecadd0d751ece007801300221eca5d9c33915f10ab631182ac94631c043148a30970f03042aa84f0967f1a2c59f42f38c120bca155c01505552d3e30a8d02828f051c58d4ac187322b025a1cb811831011e18b804696832e0467b46e98d122e1a155cc39025d023e04782aa828f1ba40a34af380ca2d0a550c1f11681290e301874290730b3441c49ff80ca377a499c0191a89143e1e78af280571c14015448389062fb2262c2cd1b5511d6262850e8807021423a4273880624ca029c27300a5206e33585d88f5719d4375477d8cc638ba25dc09f050511f633585d714861762205cacf0d8d0e3646988cb0b022a9c468423d866e14720f7c23d03de1c041c6877d1a95) (q (ReplayFast.packedGroup 6 0x25b462648358c52262a255c0110026003c01f8bf31816025442a88351a0e161c62c846b095634c262cc7b30022004c0078bcf0ffd305e2a084ee906b1ecc0088013001e302c3ff8ab3059a00e44228c170f4a20d463c83370a2e365260bc0110026188c50e4c0b8e0e2de463c800f0022004c26c8d07156600fc03b855f013218746b84bf3859a374a5e0ca8f0fc12e2e1d9896a8e5f1c1439747a78b721b1a27ec60f0022004c00787ad09fa2f043bd8767005e2ccc5c585570ab224a4039893b0f4e1974370825b12b22da434844fd948613f25e0c68d09fb13f404c4b8b96660044009800f0f5a1d9c01786df0dc6097c27e809914862d042bf84db0f291eb6007801100261ffc55f8a7889fb13640078013002200fc03b8d070e161a142fc861f0f662acc38589bb0516160436d800f0022004c3bd8767005e2a8c5008b330f2e025c56e8c8b0cba070462686e10dbe362c12b84fd0f592b765d38aaf186230dc07c8acc942b003c00880130ef61d9c01787ff157e1bec59983bf155e299c3718b7b1ad52606197839c875b2fcc703801b012a1fa46808bf31c0e02543f48d69003509b64ca8d78840b081411540eb97da0eb4136403b81da03ac6be803a82b7056c4c0869b15b9219e05e84f089a30c2c2684781997a2e2a31ac39b0cea1cf2211c9bb1171103e3088b68859f31cc36f84ef04be05042478a330e2a015439f87810f3e103c21180c3059e219c72386c68847000c0508ccf0845103e277848f083a103c32f88670186028404f86c70c6a302a433c4ef091e303c72289388eab000c04f8c0b0a5212c62588468843b2e2c2258619178206bc10e8a1c875b135c03282ba86b718744b6839d065e1b6c6b483ad09b6137c4338a15003213645df84c706b6020c3aa435b83660f2c586835b071e04b252bc8cf1552240a433c61d12da0e7419786db1ad20cc426d8cbf1a4a219a1d6c39d065e1b6c6b484db0c3a25b41858b370afe23344d988ba873b18744b68a57075a31641ce8d670afe233460b88ba873b13841ce4c17861626ca1cecc5914ae0eb430e896d182e16041ce4c59875a305c52b8c590616029404a8b631ab2345c36f8d678afe242a68bc57f13310eb660b861d061625b468b83ad119223a43be8a7f10e9356630e850d13c10eb6052830b1a2e35641d688f89ab318744b680a506161df42778d59083a233c53f887a9ab3231c53f88729a2f029452b8c170616345c47a857909dd345e30e896d014a0c2c68b8de913c210d42824d178c3a0c2c0528c170dc60d7468b82e1016603340638d5909e237ea6acc9e10d262ba46ac8ae09a2f140c60b851d18b1305e62c85131ace18744b684db10cd2616293852916863962433cb631cce219c55488ca90cf2d8c5008a7710e1101e20388671a2d0c2e30e8e61065e261452b830b0a261384726430b9cc20cbc52b861d12da0c2c6bc403d89ce13a401e81f9098d0c2e730861d130a0c2c28c896d072b154c60b430b8c3a25b4730832f14ae0c2c1ca80951c990e56197804910c20e545008cc191ae151473647ad9106151443c84e709d21eb21cac9010a8a330447b430b8c3a25b47308c0d0c3a0cbc52b896d1cc60c2c500887686170c2c50083949cc7232c50c88b29cc314fc7318e610c3a25b47378bf391ae13641d98bf29cdf398c2a28e6f1ce538de47e86511c6d39ce30e896d09b639aa738ca01119939be26c8e629cdb136c4664e6b96c6399a734c019098d399e0ce86fa9ccb260415d4e638a7e35a4730c70119012fd673188c88fbb24bc45d44d197ea35a452b82ff014a324c3ee861d0efa25b47338e65155220743ef88531176134446e4d699ad23934052861d12da3984733c8cf119229e44634e65955221e2730ce4d014a3984731caa911d539865548e5f9206397653c88dc9c0f235c554890a9ad313845facbf5012a0294649861d12da2d8c4f58d689bf723b453a88f09ad3235c46788c90a76231a649c70117720e4437689dd1b9a05346b44bf58c3a25b45fa833114ae324a5fac61d12da14745fa8c93941a0e72628c433076637ea3c9c35906a605e43c94c0d8772381a4ccc90312161944483482f905e23da351cbe109e615e6473841d12250eb653c88da833b0ecc466419b8af214f45b140b197762552052c0a503aa2f9433b861d0ce200644b6895501a6369c055cbbf166d029605580b1089602ac0588401014a18742eb864f0e0210d4351896d13323164198819d012a0eb40cd8900875b299c1d6419d833a3142058c61d1bea324c05849998c3a02ac351851d12da175c33b8c0d09ce1b2e5b18b368d47137405540a5815618744b68a6b141e02c422486a309b6286c0ad826d0d0a0292351c0ab0c3a29ac3688a0f138a147224dca051199067659386cb10f1066e3658882815718745aa8e5f015602c467f844f02b607fc663415b93022662058ccbd1be902ae72f861d16aa307405589e500ce175c24d8e5d0d321a6c73040ab8c3a00f426f8063015637d4351842d0bad02ae380861d007a137c274856f1cbe2d8c05880af01562d544b68e63033606740ad838f166d066e198819b1b7d398e72f8083089d398622781ff0bf512ae6fa86990955397e30e84e50079324e56b86a3192539762fb86bd130207fa72dc6291309396636f86e3090a04dc5d84e578c52) (ReplayFast.packedGroup 6 0x3a11ec619047a25ca411c89f154a229220ac70f082a24ea3ffc6470986192a3fac69d12491f8627284e300f51f365a987010ad62ee2089c519066203440894571812a15bc38085708f5b2aa44644797914e2aa444f43cb86b20d4c0bc83ca8ae31eb404a856f011215c43cb87bd0f9a14fc04a856f01121f8450088a50fe328bc43b47e1913e1f4651788708f9b02542b780890ae21e5c3de83391c721f3446588c7119a083c46847cd9552237447b8a2712091ef65fa8cb713d6227c4668b9510e11ece55488c68f5b02542b88bf48f2f02543cb87a58afe23aa3cbc0950ade15c4044853f0afe1c0e45388dd119a06745188879017e254c1ae86ed0cea293452b4571812a15bc19a838b16361c0c252857102a626323c4c38706a90a5e15e878883330a5c0cc479584820d621ddc68f07761be23bdc5d90bae077421580668ee3186c0aa47679a4a11340078385078a04941aa474b977a22da2f5c57f120515ce65a87e289fb0f141a944fb878a003a274c4e909ce01ea27cc4df064e01f425ac1f90927073403fc61f0572088a03ec4dd00f701ec03f807d001d08a634986670d7a124c32242058c5214640248205045112be34d8699001d12ae16288b8894706bc0ff448d919e183c46343518afe1322159c033006a0352133c6f705161bea113c333136d05b633580df8dd6175c2508a0a81532af427d84f881331074439409787220d640c4806100ca099c2b883de81131c041c886ef012e02242b18094812f0e4437686ef094a00fc00a809715ea019c3bf80a915e5025e03081570f7902261c886ed0dde129401f87d104ce2af40338dd702ae06c43de403f87221bb4377897113621a040a68dcd03aa0622017c55b0027195c36f401185b20b540a0825f1959003e017800f0026004404486f6805f1a140078013002200bc04c803f104500e624684ee805f12ac25180391566037c04b83210c160044009800f0ef61d9c01781f1076630f417d851f0d8a0b244f582f30df217ac0b6868f12520acc38740df86a20044009800f01be1fd4113879708d70e2c39743518956128c01c8ab30c162f02113c039001e004c00880df0fea1f343fb8c4c81bf12ac25180391566004c008800f03e20c4411380df06a212ac25180391566182c0088013001e07c42f58767005e1b1c159880686a31ffc3b3802f0d8a16dc2da82f90e26027455f84f0844f089c01c8ab30956128c30580130022003c3bd802f03e20efc1e082f30e61089e0098011001e1dec01786f90df6270c34785850e61037e25584a300722acc30580130022003c3bd8767005e0c440f882f3044e1b1415e82c505920b1c5448c4d0f2e1a3c6c58c7906a21c4c39883c101be0bea1a8c2270956128c01c8ab303e2182c36285eb056710e43d942278956128c01c8ab30622004c008800f0ef61d9c01786c71b9e0efc11382b285e7277c34684b50bd90ace26c8d06844f33d44a18c210e6108863058a8e83d719ac51e416b83e20c4430585e90d8a0be417a816b0b6a17b40f582f301c2038c220893918ba207a06cc31904b100e601c80130022003c04483508073004c008800f007202262c0857f0e96341a01cc0130022003c11080390f2e2bf43d2838501b21f3442083270df628541d58b5b033227ca01cc4ab001e004c0088221064e00e403b892f07721a144c98795011200a44c340d98956128c0078013002208843e68841064e00e43d984af0f2e24bc1dc82b30d0a13f44c987e108d61e54044857301b2089a257c2210f66003c00980110f9a210457e8d8b0f5a1e92159c92f0d0a1a1c0448098844312ac2518c4d060e313411084af0026003c00889db0f2a1bdc2c082b2895f0044009800f007e01dc34284af0fc21a1c04c861f0bf112be25582bd166a004c007801113b61e54675803f0ef600e43b3802f00ee12bc37a82b90ee2255c04c802910821a341128acd036e0b541bd8c310f6512be4a382b389c2341a110cc4d057a003c00880130072211403b8c7905660ccc1ae82d505ae06dc059822107ce0432159c0110026003c15987f518f20ccc62689f707560af417a86f90d0a022404c85e30d8d0ace62680110026003c3bd802f05660eac37c89bb0df6270c342858501120af417a87450132178c10442b3989a004c008800f0ef600bc15e8cf505661e5c2578c0b125e0ee450c82d7013e1fc2159cc790666004c008800f007201dc1a98b45048a0acc13182209817004c008800f0f2e12bc1e44b458022004c0078c4d13b61e541e78de1090211cc0098011001e136c15e8cf516761dec3b3802f0ffe2afc53386e30c9e0dec3228c370d0a2d124edc3cf00260044007802f0afe264c37b83ab05160af467a8aa30f2e276c63c833318161fd41c589f6981715fc2a28b3b17e72dec10985a293b70af467a89930afe1bdc14586850022004c007877b0ece00bc5ca8c950ffe022404c87b318ee2eb45668a331346210440bc5451b091dc630f87708957205c26c8d070956280404b498b857a20ca40bc98b0c3a205a4c5c0110026003c2558097007e01dc55487950036025471585f8902f006c42a84ab1552025a255c077002600440078039106a2acc38384ab189a0cac1ce898b0c461ecc3d289db1a0e280c26c881693b7026430081f113b5262e03b80130022003c01c88350956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x280c18a88a2874b055c06d809900a618a406f8acb134623b446c888d11d216ac70e41578132014c30e88ef13460264029861d11de136404c80530c3a23bc06d83f10c52012c06f8117074a11fa06dc15700a6187406d809908ea23ba0abc0db02ae11d63808c7082af036c044809900a618a44468875116e38fc187876516c1036e04c80530c3a055c06d834911de093e62988a281b702641f880530c3a093c45588ef09b20e9406d440b86060be21face1d1149093e0ab85ab10921b1a0abc09900a6187431480df1152224c48688ed10f613642af88f88133055c029824f07e21c04205809915960cdc5b183f50dd614fc06d8bc28133037c029862902ae13b41f882450a820262205c15707e2037c2f584be8133037c02981570c5213b41f8824509de02642bf84be82af014c127870102ad0266276841d013223745ca88a087eb19ec3578989138e0fd2127c05307e2093c46e861d01be18a42bf840b192611d2205c8c7150a22d2127c3f10e02102c04484eb02ca093c50189bb11ed093e1f8808900a61874314824e89d72f3c1f880df14ad102e02986290c3a0fc4204857f08fd10264488905119a0f9e19f88a682af0cac1cd89530dd9051e64e88fa821b232c44788fb101622e206dc47f134611fc15e80530c3a037c38080db0a7e0f9a06dc70101be014c30e84bf057a11fc0a381570c52043406d83e79612102a0abc3b902ad043615e810d111a2e34477410d857a170206dc0df00a618a430e83f1097e0af423f81470a7e13ac38084090816253c24e87bd0772036c181888b15b6225206dc72f057a014c314804b0c3a0bdc51784f101b602cc5c28337021a0f9c0ca86971b4913ae332840a828f0fc4029861d0c52037c6a28b1b028e14fc32786650d5e0eac3918337142912fe23f80df1152348c06f80530c3a24343148893060607c417a83ab0772334445e447f87e2037c52b80530c3a11fc46880530c3a0fc4554890488ff014c314861d08ea11fc4f5888903e20c0c5cd88b319720d2441d447f87e21e5a23ac8a11116231c19f88e087e3014c30e83e189b6006a1a4c7010f9a27ba140caa91165093e448887911761e744824245920622444538879147623aa0accbbd113903c655488ba808b227445b88bd110e011445a40538e02014c64080f102b2199406f8bb91c92212436386a50b5a1fdc46041ab8c2628820b2c8cd075e22ea0a9c8870c2622d20a8c8971116363444740f182b2277438080530dde0e7c5dc86650da21b4c17f8a3119022124103835d0262193c06f80f10a3a140c0a886a507c216b4469887f18d623c20a8c3e1048a1784606884902a60bdc17a8349068e028c0b281ab050207dc3af8763137e1cec3a48c2b01ce148c5fa8151172a093c0e34245803636f45fa8245114221cc4238047118d091620e84ef0b921504302890482a3173c5638bda81e305644ee870100a61bbc1cf8bb9181a0f1c33286d305fe28c4640884902a2052c06f84db1cae2d8c2ca84dd09be01ec078818107e209140ab43f19322363a122cb6103ce175473486610695055e44e88bd18a622fa0a9ce03116d014e1f881590cfa2af4491847500a615c415c86ca80a7037c0ac86650cfa11d455e83f113ba055c0a9814d00a61c0423f89e308162124661817506aa0d641ee83c5048a1b6400a80f3097d11fe06f81590cca19f44918475157a0fc429f8701170613447328b6307ba0cdc668847f109229dc27546a5983e22a2275c84510f511fe45287f111d111d60ac83f10d661a944ee8153029a19f455e892301be199429f867b0c9e1c0436986d113c6145c381899505620f7466884eb141e11fc23a85f489d7212427587bd90b6228a275c4eb143a22a2275c26b159e28bc275887a8a232a3c448447f941e11fc578800f030214442fa47038e02278c0ac867d157a248c51e87030f7928f638086d10a2e278c19d86d28e0714fc38143f182b219f455e89230a7e1c044f183f10ae2265436587bd0e071c042bf870311d5216e47788ed152622321f8c1590cca037c1f889e30cfa2af4327885b057a102a50ac26b159e13ac6ba8a3c89d7172c50a8c8c881322fc45a8adb116d0fc64f187010da61b440ac89dd02a619f455e892301be1994029853f08120cec1f883ab0a3a13ac34284af078a212453186fd11d5298e50a8a3d8bd61bfa50aca15143b2c8c4564a15945e2116591887e89d728245f644098da2145c2758019081232fa275c84509d632fa4f1c70102b219f455e892301be19944ee864f12da2b5c2688dcd036e09ac56785cb14ad19861dc8db2897f36fc28e43a591f6161c48241598e021bac3768159074a198403343a58e021b4c0ac806513c615ac24e83e5168e15c456b83a481bf19d4311870101bd0a3e14e828f0d750a4e25f82930bb1282e53f889e93ef225c328889293b710a42ee4099813221d23cdc32d0f3527563778e2d0dd926de2c088a4931b006453149878c4e29aa4a9c39b13ba1abc69482e0929f1bac5cc86ec85270a4c13482ba807f12fc14982ba801300fc3358a9f12e200240ac8e188193032403d46818d023842224cba30f0228742248db0928f2c1447549258cc62e4238bc6210e2d21de4a781eb894207aa422c44f19fe2752420c2410bae1ffc1398d04898f331c2fd84c71b6234da34bc6950d2e) (ReplayFast.packedGroup 6 0x160413589990dba136c49b478184ce1bec1e087638eaa243c32e8d028eab19643288cf684d72e0437b8267041e2bb462f843b0e6e1ea434885451a29082e10589f704d60c446ce47178ca2197442f858f12290c2647e865111f109ae3aa820b06121c5c17f8707073a2c7c22280f30e92006c4cc854b073a006c277841d04d51d5610589f706061c623a4c8f10ca223b2222c8e30ca2237a135cb7d0889082e44d820b060622c2105c89b06121c5c17f83111b3a03cc383839d04d623d4501891911ce3754105886286131d2444d830911ad1d264fb87490612233a3a4c9f70ca20c244694719931e22a238bc71711360c3c441471793ee0c3c381c87f0ca221ea380c9df0d1a1f5236bc37b16621b8236ac307057a33d2365c68d12f91abe15e83070b170df459586e2865f31d4415820c8617187c15c8281933e1af20f7c3b301b1054e2c58d5c81e3014c46280f102a60d6c44e4153865e07bc078861d02a622dc4b687070b2e227436c8973110e0cdc45e8a3b10dd07be0788153116a07bc28b8281117a1abc17cc70704790a0602988c502a614ec45b41ef90de07bc45a421d843a2ab20f7c2811166054c45b80f10c3a25b444e80bf00a62314685864f02a622dc0f784f7149a10342eb88bc8503014c17c415380a60a0444e88c502a622cc0f78a2485f30a0444e81ef0615054e02980f102a618643658281113a1c1c4ca8b831776131c17f8dcb1ca1054e140889d118a1b2c07888bd0c3a1c1c4ca86d31776054c44382ff1092372c17c81e718ea252446046cb8d5e1ace3838b788d5f0a0444e832f83de22cc029830b944a2312140c0f100a60d6c46241ef83de22dc078830b0502144c197428180a62314078830b113a18743e5883f10121b443838280865f22e444e80f10c3a1464437898b1166265435788c1065e31d2357c0f10d5e0cbc26346af913a22f4211c5ad12d10cbe0f38e2e840b06bc0ef41ef89da014c35440f183de22cc197801b01e107be102832f003622ec45b8053118a152c0f7886f0f761aba197c6b3113a0cbc3838c0d09b2108a197c2050c4622fc1978887177622e445a80f3087e21bc6e5830f15411ace1028623117e0cbc44381f10d661c1c5dd88b91bb21ad628c85008d6722cc6068c12865f0cbc26c88b8865f1acc197889d06720cd4437898b11651ace10286270d66268445c870714191ace57c82048d4b079c41a4281916630344b54205916a22fc45e86a5117216ac38586850b0210fc1408b37040a1c62352c4d90503006c45d8281116e1a9443746af945e2272352c5410afe2cdc1e787cb107e202402988c5155e28bc4c24281803622ec45f828111760cdc45a820f1172145c38386d483df0cdc45f86c90c4614045eb88b50a3222e40f78b63144d198628c86d68bab12e413f8acc80e314a42938755023601c423445cf8c1e2cba1d1c3a30b83075403e455d8aba219a2cac55b1b4213ba017cd3b005e28cc72984570df1163e51a8a43127915c61db858e8a3b0ed437c450f8b0a002c2d1450d828213da167c2cf17c113ae16180b905b110565cf85cb0b9206f420a41b9975e06e20b9c6db02e50fce36d83f289a31b144a1403d89c200f2097c12517f9032e4c084d080f7032c03d4121824201ea092c12500f5031e063807a825304a403d40af815e01ea04dc09b00f5005e00b812e825b005c0964015802a04b226fc89b169e239a20bc327082d0cc60598be081b7036c47741b583aa06d203ec4df00f905ce3548d2b1ad903de13380f682270c440b58aa115020394362894318462cd439840f38096044c1988519153605cc26f84d901e51396184825889c701bc0388690897f25cc5d986190a322714224c449172e131a23fc01908961e0223ac68514a1105e1cc83ea840b18a419a85970e0e0ae4102808517d910262898e5a87e312bc2fc41e39a7e078c03283a8874b136c18a43498a32064e19c8192862b025400d8315132a014c38b8c0d0ff62cdc4dd8e371b050c564ca8095062a014c1f987e8862b260400d429b889617d2122ca0111f9045e14d820281631e9437b404589b2138402280531c9a02c446488750f4a29fa058c0530162393408b8a2f1105045e02980b11c9a289408b40b19c9a21b4453857f1415011627084e509c61f843838995074a143402286230162105c2fd8245114e22ac2bf8869154e3064456424589c21364022870709c6188c05883a50a1a139420b85fb00a639343f08157048a28bc43c887d10de15fc5538c1910fd091647787a5116e2a9c47886631081055e4ca8bcc808b136402984e11c9a0d24270899509b209140298e4d02ae01141818bbd110d055e4ca84d900a627041d2850d09ca138c3f08157062a187450489e1128217ec1e28ce91619055e270899509b209143f085e102ad0e964ca870709c213640298e4d0fc21b4436a89d10c460bfc12283a5008a055e2bf83151832055c37b43a59c9a0d2662488a2808b2704371836b008a21ba18acced11dd055e6ba86870d6a225c51d887e822f1f4446440df81be23c2086c50f0fda227a06fc87f120e2e5445640db90fa24145ca88aa8133235c5fb88c880a70e9404c80530c52037c02580db09b2045c23f861d06920fc40868587081102661d2815701b60264029862901be1c0447688d9111a23242d58e1d11d2)) (q (ReplayFast.packedGroup 6 0x103418a433b96fe14220fec7e10bea17dc22681fc862f186423f43158c32175a184c6930c8d0bb61da8b9c85cf054c566845718dd0316062800109750b3e55e83a1157a07741728abd03ba15b44d884ff0bb90a1e2be8543099a1682035c0650cfe01aa13bcca50df109ae45083f51109082e5998b3e83db225c561888e81f3152c167404d809a1112041c5590dc501360418dbb1abe01340418dbb0db603e46ce8d2d007a113c56786cb0c82356c3b1418b876e2fc207cc6db031603e44cc418b807a006c3cb818a8107013436d80831b3a082c135851306121464024870303da1c642af8b210d4a27da135c20b03161b6c0418d9d0b2e27dc222804d007a2b3c70e41ed83da1112132c6b50c5203ca0f6c6db010636741058253061207b413542538a262ada105c7490db6020c6ce803d003626642a581ed009a111453c872c83db1b6c0418d9d007a07b400d8d1683db16040c5c4d90611020e0f680830972062c381804d088a00f43208d75148616143b185591676310437187190fe205046c58a4d0e91020e0f6818b0e0600f4567804d1b56111432085e90bce10f40418a430b0a1be4328865d0ec612f442f8b3b04a61c6439d89d31b1629bc3a441ed809a36ac222803d159e1b2c0268dab088a2abc041803d159e349c50b8b330e2d062e0268dab088a09942f5804d1b561b6c22281ed04ca00f45678d270d92285c327857f0b0a266438b80290ab2062c37185a90282132c13b86850d7a0ae44fb820b12c909de2f3845506260412132c04d007a2b3c36541ed809a36ac2228083921e196442b804d007a2b3c50b86410d9635d451c8983154e31945288287087232141298c4104c901b617686c680d3153c59c404d87ba00f603486db009a1a1401e8d9d0c3a24bc37b86f901e2380404a87071776160418440698db60134257815d0d0a00f46ce861d0c8226640348dbb12da1c1c38c86f70df21f942c483bf06121d8c5dd8d390e9101a6503804d8db600f46ce8069009a1c1c7008a5c80d31b6c01e8d9d009a1c1c6dd83150fa9013636d803d1b3a187432786b9099601a4078804d00da0c5472686db007a367430e89c50e322e0c19b8a251b7501b628c89d0809b1b6c01e8d9d009a1b6c01e8d9d059a1a844cc83a500da0cec5c1406d8db600f46ce861d0d42266404a8bbb01062e0a034c6db007a367418b804d86b61c6201ec6db007a013418480f90ff501365008dba807b1b6c07c8999007a154c26d8748807b1b6c07c899900da00f4371804d06ba0f1459e403d80d21b6c01e820a81f315fc2a28aaf16f6171a036c0f9001e12a436d806d133219041f240f9895e193c03486db00da266415886bd09961a82026c7f1058a0ee42f08cd3009901b62708797061101a636d85e10c82180430f89f7041609dc173806903da01b425b885f121e0d3c00784e709522ccc3b187cd0b021abc25e83090e32113407c434f896e217c03686db0c02187c4fb820b00d207b417386c90bc219040ae87cd07721fc43aa8719069e0df43c044b780da1b6c300861f13ee082c03481ed05ce190432884b702ba18cc3c0c5830ec518ce35787190eaa1fc41dc82c506de18ca3aac127126112de03686db0c02187c4fb820b04ee01a40f682e70c82003c27384a916661d8c6c086af1882113438c87f101f30e141aa8ac51a3204a2036c6db0c02187c4fb820b03da190437b86fb078201b432c86510d122abc67b406d8db6180430f89f7041609dc37d83c10dee07b42f0882910be01b400784a9143d01b603486db0c02187c4fb820b088a2a8c3f886fb078207b417383cf0d92190409389310e320d3c1be87c10ec501a63c082770eaa003c0ae86db1332187c4fb84450d92178432082670dee2a8c3f887ed0ec601a403689cd096e03e43448703121e29243a48d8b069e1b7442847ed8a9e1b8c09b85288f031b6c68b41ed99a60efc16286f90fe21a2c0f647558db626642bf84a90bd72abc2e3c6410f01017620e805c85cf0eac37d82e70ca217ac17383ab0df619444e742e78c02187c4fb86db04161d541d58b330df2178442f87cd03db243c2228cd303da085413f82bd043206dc2e3871900820e1438183291b160b9c52d87488eab0eac30f89f70db6082c13b85e10fe21d54414885f0fda2d840f68c4a8fdb05741e647558fe2190416283ab079a057431989c319a60dbc3aa404d93861bec32085850ec6013462087ed0f9909de599879706121b6c30f860104ee11144fb83cf0c821f043b18aaf0afe1fee27089988fe323043f6c65111791f364148c4a8f8301a4036858312c21bdc56e86890cba243a3cbc7970889190632d8657121d01e625780790bf112f6328865b1052217c3f586411181113e6d58dec87cb15142bf8aaf04ce168c005876287bb24343288914862f1fdc1f2830907ba0c5c6dd43dd87ca0c243148707177630a43a4431798120f7418b870287cb1604314864f0dee2a143428dbb0e0e343a1eecc090e061f0426c874881071c1c30e864f010612bc3e686b90d76021425e83dd07ca2b142fc40838612187404187ed0032113c4b147ed810218740ff87110bed1f565548998862b006c0658095062a1f465e680f08f9b12bc00782b10d751ef61638e428f3b127426b403b8896113401d47978b0209ae5578ba704d62dec3c0426b8db6) (ReplayFast.packedGroup 6 0x293c6698cf509721d1403980a30ed21b1c1e4834d04a2309a115c0c705c1087e2c089bb05de141a0f1c03104ce2abc5f941378032090a080c4ab19e900de1a3834d026e30aa01ac19707d500c6080882d0062317c05d40338e0a181c30b898907521bcc15b8abc806304044168035006600c41fa880c806320544088031043e2082018c101105a00c401b81e2843f00cc01a82fd1012087c400822b15fa113a115c21f10020404416803500660bf4183880915fa201210fc101105a087c30a8810843f04044168311006200d410b803305fa035417d8805076606dc404880d070a00c401982e518fe0aca0f1c60f17fd040640881011032078c10f882500a620c430e8035063e1ff41ad8b211009078e11587fd043e209413781e3101909be0808a01103108ae115826f060a2012137c22b05fe087c1ce88248457205410f882504e620841158031006609ba139c815043e209420e84f3017e20141398981100109ce40a841d006200dc309845a820300c401b81011042204414988010c2609cc5ff881484e7087c41282730a262742149c30905261ff410f882504e600c40198df70c4220145dd810d04de2052184c21f104a09cc4d782930ffa087c4128101104220041848513102a28ec402832b07390c2613989c9100a040440888210c260a4c3fe831b18c10a4e10f882504e600d401985171406201415e829308162002149c62116a109ce383880d1552138440e4101843e2094052810105fe113a080c21f104a08ac10f88250c3226845eb87fd102a02fc0188033060a0402115c0a51009087e10f844518be2064139822b043e18045dd8815006200cc36986d110220bfc28b860d0ffa20044c3826f1009087e62f881904e608ac01a80371a4e16cc2d588291042198c2f686850c46249435d86d3043e0a4c3dd8bbb0bae17646e1880f0c9109ce41685e1006a00dc1398307061a0c44402880d1002088c4108dab13b109ce1398309100109ce01b803515c620842f0803305f603541d9827310090c26305822b006a00c401b82190bde27642f682a31052208434286630d7e2044265845c84e7088c406422b86d600d401b830904e608ac4084273811a16fc13983350e0a20c43d883e5102220742bf8545154e2abc36f86e3175a097c64d422b86d600d4018803708b617bc2068b5f1051088e0ed8327057218943ec822b04460e646ab87f90092041c4f943998c4a076c1cc8670866b09cc4168335101a09cc416830d08fd0dae139836a88ff00d40198b151a4d0fd61d98d34856702cc08087fc84e709cc4108035006e0fd44ec427388fe0acc62f8819006a00dc31185ef1052198c5af8925101e191c325869509c209ca23fcc5f1032178423f881d0036144c24a86cd0af5125662f8819006a00cc4d082ff065620341d982fa88ff188c23f832b1552203223fcc5f10321f643f042b385662d5440242b398be206402988310bc20acc40a801b103a152c23f8707101911fe0298a2510610ace31389a105fe0aca227c2b31009111641083f58c0a20421b5c82d066b1824408431f8a321404500880c8613276441042db811a141c071897b0df6099c1778c6883d7090411c8125023e11c403341c981020f2a0b6c2db0cca1c140e4805312221bac4b8816d1312189424b81ea85b7014c472805312ae1c145bb88f3083a300c27741c987361bb2048c053121102360e48091011a16a44278c431096150427088528533048403342838ec2073403e41e3866e1c1c5c141c9811a02442c085a6835b013436f41a98cc60c2209cc81b0d0219ac2eb8299092a370c55e8e30823b12b42d140c5818a153c2a68728818b1b8c36f83790cb61ca205ac3350e0e0ae4314883515ae08ac0d781e280df33741b586e3092201bc01183f5057e2cec41c81390d8d01be1fa836b0dc6337424882bf05b6008403785bf028602d464d86c7077218dc4a240b5857e0c02037c2bf06d60b6c371814319ba12440108ac701320fd4363806f063e02d44168911197629f2037c2bf19ba0134316836b05b62b1c04c82cd00de3794488406f86d61b8c0a18cdd092200841fa82bf1916321c38a87290ea21cfc3b480c50506152c69c8cdd057e02e4363811d02ce25144f4806f035904e612e875b0351026604c813906d61b6c37181c9036e1fdc2228cc083930724311836b01322b1c17f89a109b62db2197c2b90fed07261b586e319ba124459d83f5057e013431681c90fc6326c180c3b918ad072666e804d0c5a0dac3718491167625fc04c813907ea322c18087df119a1ca438a87690e7e07240db81c3088a22420e4c4ed06d60afc56381c905b50c0626d809880df01bc08e41c9860a031204ccc290132072400d836b0db60d0c66e864f060216fc49b86930e0e1874197864686030dac66e864f003623b430c85d9036e2b1c17f87071a65026609c86db059a0d0c04c41c98db6393454e4139857e24b41d7864f128a08b409c85bf009a30a41848bf916de23ba09cc92d057e0ebc62b8a2509220fd44f48139060225dc394895f128a1d740d28839039111162cb8629066a0ae428c8d20887b187c68743f59852212c1fa84db10a50fd61b5897e8353170c0d443e58c2e00a21eecd2f0fc1041609e814102090e9600c83a0802b05e400a43a18c8e192c261847a86fb1fdc078434f89de))) (q (q (ReplayFast.packedGroup 6 0x22c219cc0a511ea006c022891311ce0c3e7268a7885f32aa446b421b954a235a079c88301e60eb20c1cb7301e103ce05288f5008a244c2cb8ab7113628ec45840a591ce13640228913014a24642d5890104da387444d40a5808a244c052889b01e6184c473410388ae0c22052c995014903f64e6840b1c4d03ce30e80a512da03cc45840a5814a0eb42898d7881e7011448981c3014a220c30e87071776239c02088831202038415e82cd061e040c10d82d5030603f2052c3390d6602940798bd2814b18745ef86b51961011605280451af1029602280a51232188c4ca870712da226c36983370d01029630c80a50122011448082f90d6a017c44140a589b6025460080458a02029402285010a2e2ae446b84e115520242280c6230ad6145c28088d715521384485456b8c46220c2b5870712da2eec45888f500363934517456b875a144c00d8e06852b0a5463d409981322d8a1f0c0b901821a9204cc56b01e20f841ad80988ad7136c04a4099813226da2b1c3291b5113962b689dc855715ac55e856316a60aac62a43a58ad62af42b1823707490f9e18e86e484cb0dac3b9425386ee359437040ff8a7e13ba048c3e704ca03c45e680ff12061b24048890b06b6241413280f107ce22443ef8253119a2a141658d2d1366160c2c2855706371564350425384ca03c420488eb04a62db2132c6c90122242c20488eb09ca0c6c453835b04a6099447b431b881223ac3838b7910f20f9c448831b01fe240c0e188dd0082184c1e786c90122242c3ef8c8b1676347c18f876f18b5139636480911216188445388cd07ce22443ef819d09c9188646686c90122242c1ad89050c52188448346298d0e1cb2310c40911d612fe5df8443983201f2204c6c90122242c07f890315aa00321f3c725081239341f34409881221e419cc6290671102625f8905081223743148bbb088623da25fc4090c4226bc33044098e4e102445384bf04cb140c5b182651ce112fe2048981114d102625f87df1cae242c383863711990f9e1f388eb081218a44ca8661977639aa204c409114e014c383890b144a233219cc3390cc110261f388eb08122b5c25fc8f70e0e39c21f3c0ff1cbd08f650c88f681ff08f407f8707119903fe1e7819d01fe02944538c130df2079c3428a4a81ff188c07f84bf11222414394877d07cd1cb61e7849a81ff1cb407f4737901e2162396c3cf1ce21c9e26c88f681ff21e439288eb121603fc4538623131a28043f088f6897f1c94485872d16aa229a11ec7250e4e241425f8879047a23dc22188dc847b188c11e88cd12161cb44538bbb0e6326343f0472d8fbe18da393c23d119a1c9c394ca0111ed1c9e3648091047a18645dd88eb097e21e4466890b01fe0d6c45344bf8e4e12fc48247279766224411e88cd076607c460988a70c462712392c6c9012112fe4b98517097d0c5e1488bec847b1b2418b823d12090c5e48487250f760c5a392c33717f50c5e48489ad1122229c43c855f008a23da11ec909135a18644cd8d33066e21e4453823d177623dc26381e7164108f64d68619133634cc17f8337114e0af443c88eb047a0c5c4aa81b71519176672785d88e33175418440338cea00ca38ac783088911a638a8468815302a403e40d181a233f403e4717810a02046c747158eb2113a33cc67900f9177e21585de8cf307e4734406180c219e413486708e272a2c03e43d987ae095c1ec45df8cee177a0dfc1bf06f61f22387c7e70d0e1faa381c91b060e22b2374c6530021195e32c865706111a9e5b286a7113114260ea8c7e89a3271c4fc416b8d8a0c440b584d1166a1112178c2f10a11099648288dd04ca10fc57788788da3125422246cd8c9e2c2a003c0070ea10dce1b98cf88d5f2c644774217842e086412a808e8d4b11fc18446a188160c22340c9011106157c45842db81c20c3c17d40318062201a062c03105b5023604680c48cff023464d4673811a2dd20f7c031011a07ba07cc031011a03e2173c031011a0b9a105c031011a082a20ac08d006210522eac08d006217522c7c08d0062163a272c08d00621392089c031011a044a017c031011a00ba335c031011a24aa0b5c031011a05aa06cc08d00620362320c031011a24d231bc031011a2e2a008c08d0021057e046815e8c67023470946278062023461245f7811a2f222f7c08d19cd011e0468046811f00c404745eb8062023472945c7811a00c46ed45c3811a00c46254259811a00c412c44578062023422b45a7806202345e3457d811a2ec22bdc031011a21421ecc08d07b1150e04680310ce51466018808d16d513fe0188b4089cf00c404687b489a300c42684441811a1102266c08d17b1130e04680310dd106e60468031037112f6018808d15a112ee018808d186d084e0188212882700c40468412896f00c45a144ad806202343a240078062001a24bc0310e1d1256018871288ff00c449c444f80620234494444580620234398440b811a00c456643f58062023439b43e58062023439340738062023403943c9811a1c521b5c08d0e5101560468054866b0234392431f811a24ea184c08d14650bf60468031167d0ade046894c85672a8c0784293870a13f20b9c1730dbd09ce6cd8bb7112500f601e86de84df0e4464c89d484a30b14461424394a21f72051c08d00620b144978aa30772) (ReplayFast.packedGroup 6 0x1c143278d1282ab07540da82df13ea091a08ac0911212242c481860f1aa501de21a80911212104c226844b0be617c446e846f00ee0454448832703f20554481860f0b5a05746a9890a82bb0244484839b0f6e0b7c03d81b714de23aa08ac8dd03ce081c0ff804b0122242430a831102ba0f3c08a8879075a010412a82a308ba09fc58b827909961b1453d863c822b02444848329032a03b43ec8115120614544758ab504022924485864f09961c1435c446f810207f212ac615169e0eb4020825508ba133c047441383ce10d44828dff0823024448489050c06182c1d2c50112050da61cd872e85571f8412087fe847b104c3ef85ad165e1044104847e845b075442141658122242426c81651216006405d89070fbe2efc3858ac315da399c55785070a0a1a1417e890508ae10d445386570bfe1b8441781af06ba158a0b2cbbf1346399a0a5c56d0555006600c83ab047a241404889090fbe0594120814b12161be460c89c30d0a161457486470262193c33186e11206180c2c7825b12b1059611e890500320eac45d8165120608b448589a3078d08b604889090fbe1bec2c285831882177200cc23d120a024448487df0032240c0a5890b135208b44538369117614d45808c410b1d0da649f82410d0a338424d422d812224244d487df191601bc59d88bb0b1e161460c414b977e052c3328cd4829708b412088bb046e2af431086650de20d741d782c5068d006600c80911212059445d8b031c460d740a5866d074201942378b4b109a229a0b2c61d1216198c0b283a503aa38c4215836882cb187448588a702ca18864d188cc8c3b0244484823d120a01bc453866313fa381444845dd8a6a163a11ec23d0756024448489bb017508f611e8693127d173e16283b90892170e55185850b2f334c2e1456b805e0ddc60d45138b5a240a237cac908561c4a1d0cd4707410ade5278ceb01ba0ada201c2bd19a50a660488513121107ae11f823903d6003c23784030531152604886d5121113ee1e184fa8a8723dc53b88788a2f04841aa450184462242082c6db0fbe39341374083820a020a209c09108262422224c0911212112418888908893024415f89090db611244758e4d0a02240c0ed830d119a1b8c36f835d0c9e355c02d85dc8a27183c46e4501889213d647586db1c9a3972224c091057e24241868313119a21e46c5823d917602444848e3304790d7e2d587010b1d0afe0488909060e229a02cc059058e0bd20dcc1410bdd05961af82bf068602444848319079e059452f8a8507aa0f4c00585d50e720b5c0dc8db9031a063c62344138c2a2372179c905057a1b5c0488909057a334c36a8d3909da1f7c17981f31352113c2248c0f08250bce3ef809112120af466986d51a72140427a82f28a03102c2ca830889eb182446e40e581ca0bdc0b7850689cb23d451288c8896f0c9c0aa44a78d261af20f1c50f03c509be55785a10dbe1b8c25b848b0af9025e1c889d504de37340a681b1012d118e2538dfc876307d41d882f4889311242a6854b0fae0c7a224c7df11d6156c18f440983e234d21d6c32517dd0d3e18683b3199a27aa197c0cd0ce1072e0e584e884fb118c2a4852680570ccc3904029805200ac1a7873c80570d3c342839b13120e2c42e849d07f60cbc6d2402980a61c14342802b0d0e09f4379898908120ae468786bf0052132c48383ad0afe2bea13ec02b0d0e27740cb83ac805700ac0298c3b0e0a09f422884091312019c379864f0cea35d45678cc5158222aa204c705081109f638282b9066609f44c4867b0dd50eb602987050d0a0eb422882b90666089c13e83ab1312127c0148993120d0eb60298c3b0e0a081c1d684098cf61bcc1cd838b10ba1fdc1fd43ad80561c144c480670de6193c33a8d75159e331456088ac83d32e6c0f480a286fb0fac35883ee869f014c61d864f0cea27742728d750ad20d3c34388ef0e1a10742e7434f91e2150c48343398c063114511895881bf06fc0f880de866f06342d140138aae004a14ec8c711a20a740488337041e232a19bc0db061f1364464429d81b6136c464428f82a631dc205426d915a02fc43f409d813a0bda101c64710ca1afa100c41d0c262cba0d9c6190891045e1008203022e0a7449f4157804a008427a40df811e086206dc4ed01b6102404a80f10036154c0658bcd132a371a02dc40d00b5036e2bf852302ae13b42a981b309de103436784c90f76060c19b80db154e037a0d9c1570aa62c2c327834e833f027c09a811a82af055c048819f0afe1bdc34285530366149c36f84610c9e19120d9c70d14f235d20cfc19f0aa61c1c30e86df035a193c4ca869318ea1ae4147899f03fe06cc324415789da006c065819f09da02540ab80f0833f154c136819f081109b62a9857f0f8a29e43d9419f89da1b8c00d8095019637c20c1c70717f5053e632867e81e7053c0cf40b5824a0d52052c15304ce113a022c0a501e6011428b826d012a060a022c0451226029447a80b51136220c51d88b104da032c00d426d808a244c47380a503270c3c47a40b5808a064c024826d016a381a136c0a5032609b404a899501961fa2136c0a500362654703419381e6145c13640f381e60ce41be819311350df6052837d012a024417c833901e60cdc383861d0db10df61d6820706f90eb619c80a50196)) (q (ReplayFast.packedGroup 6 0x19a0dec0f11185067618c8cd882cb0c7c3c7415d86ea0c6451286e10ab2155c32c8259063e357c1da815c8143198c035c6470c8a267c6a74019884a18940354001803206740004091863210dc30784970cde167c0de8bc50985000604889090032233405088a713860c646af87df057a100c514844f000221e40b288eb099a28ba000c0911212006446680a1114e0c6415e8a29080626ec47b86f913860dcc6af87df01ea12b400084bd09b223aa0dac2530267102c0f48aaf02660c22050c019033a00644668d5f014221e40da86fb0df2270c0fc81c1121507e600c88cd031e024448483230fbe336c1bb83d704fe07a62e381d59ac62c720e0c019119a063c048890906460b3436d83d707aa09fc2ea82570eda1dd43c6838300a205040a285a91a86134a050c2cd003203d40ce81c10db6059404889090032233418681b50fbe23ac6af89eb14021be44e1809d09e215542ce855107b20d3a04ec1d50e720274061814119f10276050809c83ab1cac2058ba105120bea0e0c09112120064466830d033a1f7c485816511d6393453385950a1e2e3c0e086e306ee270c017867e838313d448541b58122242400c88cd061a06d400c88cd075e143c52f8a851376028c00c88cd075e1f7c0c78a5307ae16a41b083630baa2f5418440a393860b140518001095906d600c88cd075e1bec00c88cd012224240d08361075e1f7c5b185850b06167452f83d704fe113c2668e3311d506861d78ccd150905960b2807c80ef1bc41a982391579015e16184948033015c4858077114e11242018057121601dc453801916761f7c48380131b120c7c599815d8116160c227401980ae06d400c40df8b0a138c37b4019803201dc45380571216112459d87df0a1e1b7c3718b7b04be0c7c201844e80330064482805712161a4c24085571a3e1b7c481864f0c2e191453685f481170bf437b405781162a8c45d86fb0756268c02b408b811601dc15f408b9346022c48388eb00ee229c2c185850fbe0af4669844f01be16ec2dc8b87097a125c05c84eb04b60b5a06fc07712d2229a045cb6300ee229c15e80190c5a022c2c288bb0772165a045c38b00322414048890900ee229c15e830703820eac27d87f503ce0bd200cc0191216022c06f83ab18ca11ac48340df8032242c06f808b00af1c141c589d519f6015a045c019121605740d0890311ba107404889090b56180c03b88a70fbe256c0e2808b0e3a1334277408b8c0616ac4ad81c3083a022c30185ab12b606f40e28a2d083a117c22d848b08720f8427941a180ee22ec5e680df0032242c5da8907023b189423e40df8032268c485401980ee229c00c806f11750066048890900ee229c3ef8b3b135200644818c8b1666163a00cc1a10b0a024408e88eb11ba26a403b88a71676112448483cf0fbe041422781d50df20eac06f88910c4a006448380131b120c7a00cc0190cc62d7c214842b074204843c440df889e18240f881bf01be17b418f84550082155c10985a883ab01dc45382bd0122242434286f50d0e373c48388910cc60ae431281bb850219120d0c8dd135201dc4538b3b08921f7c1338ba70a920af422786d7063d047622485e100ee0bcc45340dd81ba169a082c3bf13ad020e12f87750f1a1e641bf8051028204f408e865e80ef06844828077120e2ccc4d48105037622ec1c280830d2a13ec0e0cb030fc1020e041890b1666068448289a9037622ec0828077120e070426c82ab11d6193c53341d1870a0b94170832703c107061c28077120e13ec5818ce1126208fc0f58855023e2b820ddc1a1120a020c485809112121f7c6208e050bba0e9208ec4f7083a0472082c08312160b341e788f716c6286408288bb1b16150a0d0c077120e1784041890b059a0f3c2e788bb03422d8c2218104834301dc4838083121617842e788bb0342193c36f81b59c9a006403e41a18d260dc4323864504820c2c0ff87670bfd020e03b8369120d01de03b8083121501de03b88f70f7a087c03b88f70892004c3ef87a7034222ec0da887916c629da0dac3850db60ca46c582e111d639344a541a195da310431380978cb230ba03bc0831216025c03b82cd079e06840da86171bea1a1434c869b0bf6090c1c284fb1a3506d61e782cd012e020c48581a1120a088c28841a19666004c31687df120606b451f8b690ab2096c18485ef02ab115c49740838c5a020c45d82c50d8e18d428941158e0a0e6c2684097812e1804048890911ba012430a860f1122240c19382b91521025e30080911212237430a860f1122240c1cc8d5703b60cba041c70500ae268c04b407782aa242c04180130c5a01dc21a87df0342260c482869b149623744818999035a045451f8b690ab20c9c12d8891061206ec11e41a188221a6c5258299120505560418155078622ec14f82910756021403b84350a0602444848c65120a1c1452588dd17da240c300861f11220c440f481b50911055604182b10e0a0e6c04083ed0ddd020e041890508221e82041c8dd00ee1f840418891064e124a041c1a10122242403b84350c5a1f7c188861502aa0ca443c804109121174206848703a2242c04181d51206266420781c1047a0c220eac1d5084107460da822d120506d620e815d934623aa0aac091121218b40aa8903022a16b41cd82df036e074453785cb11d6) (q (ReplayFast.packedGroup 6 0xd54090877a85bf10a42eb42cf8c362cb2128c5eb18c908d61f7847683470b8416f80d702e904d60d1813504aa0f6437d422b802a095437c41a3836604d4500820a826b094415e8171026a04240d18329070a2bf4327850904562f7421385d7045a0f7410041a3826a042415e81710346170432781350212094415e8171034611cc16782351b9a1044327813502120af40b881a308e61284389423588020fdc03381dd13fe08d46d3847b93b601ea239c1a3043a0f3c12882bd02e2193c1ef81eb0a8a089420743dd8c02185c23941a3857a05c4128864f03460f7c09a83dd021111e600a8a5087bb0af40b88385028e11ec1ee847888f706640f585531295103e2bf826e8347051c15e81710c9e068c207839b08f306cc1448a7688ef0f84033417586b205d40864473951e04b222ecd5f1386113a12cc689134d04d6239845d040209642a0857f0caa194c11284f10a5204d41e487510a4e14a4318809f0236059c37f42598b7e117410082590caa194c112864f073606cc144846f041615c460381030ded0e2e382838b08be332437986990f3911ce551828907b315fc1cd43ad87b20eb4007446f8e0a11ae37686eb07c2262222fc7050879108e211820088bb16fc12c81991346066422ac4210439112e1008c65025911264dd81b288730a2421bc2550df5108e553812c830f06340c386a0884309544c9437386e6220a20ac377063d104e0718496866f156419b42f18d8a0bc207bc58101ed044e21f811281130aa404444118a4615d200bc523002d103e291856e8253148c23d400182520002201c531000110062b0800087ef159400043ef8ad200021f6c5370001048e0918000824f049c00043e18ace00021ecc59300010ed623b8000875b164400043a588f200021d0c47300010e7627480008737138400040718a9601c21ccc30708050e0e65a841482b702140ad437f8db624da0c9c52303250dce26f81ea86c724840f543619b4607aa0ecc62503b10d6e01083e0839313f40e44349804a19021a0c0230c650cbe26c867886570c9c6a04323946e06ca18cc6b703950c566f281088607174c0cc42fb8c8606f217acc1103d50bce4f68224857f200c11242b38802320a158cb6504590aae29e8000853f1af435c82b103f1032603380c91b8214cc0f04015802a30ea14ec0150e050a6600a84c4852300543534289802a35da140c01507ed09fe00a8e0e84a300541284279802a1d5a138c0151c4909ae00a883c84b300546ce4257802a35ca12ac015150d093e00a871e848f00546e84243802a367a11ec0150a3508e600a8340845b005444c4225802a1fba105c01511a9080600a891a83f3005438441eb802a247a0e5c01511c906ce00a88fe833300544794171802a22ba0a3c015110104b600a89168213005448840f1802a18aa06dc22506660122065c9eb002a15fc000891f11e6154c51289b3115e072c0de40bd8a8a22c204cc015123e23144898be31135025600a8cd71c2e2352044c64703d61912029c3f50f5101164808d830a09006e27784f1017a190200ac0150566006c26c809903f1006e096804500a60cac00a80f1073a006c3d28aa280a701144ca8088808b014c02280db002a03c404a80cb00de228a065c053008a136404c8108812b025400a8053008a026459b409581960252084c015166d032e02981b2812b014c02280db002a03c426c88c900362c944d940898fa2005600a8089012a014c0228099028e0664383809500a6011404c80db019602240848895111a2de44458cab10d5042602980450212022400a8171122a1f9c0ffc20b0e1505c60848053008a036c15e801502e2259c478417183321c1c00a8b7917a2157c08440cb819602240298045132a0a72084c089012a00540cc8995021222b445585b304d504263838995012a022400a8b11070a0cac55b87bb1bce10bc5b383ab07de0d5c0b881088333025402980450132032c0448015106d04360d88df2821304240cc40cb83f20f3c0448095002a0264264409580a6011426c808901b623bc00a88f1012a251a044c10d01120804327822d0196186418a842909b21764263871703fd08b61008015009a07e2100c0cb0402087626d80008403014c1004089811206ce1ad80448307232c02f8870821b26044ca810d09b2032a086c0cb0692014c022810d187e026400a82bd12ee284c10586f68293013458540cb819604b606d81f8819708b404a800101de223409688d90196060c3098148830704b40298045012a032c45180ef111a0054478800112920526476818308ea0872096c0cb01de005447888a30366108c47640b1936a23a200ac4bf00a6011406d812d016223b400a824e8163014c02280db097e08f4077866301621a1432382a904721eec0ef89248163014c02280db097e0254058412d80a6011406d84bf047a03bc04a800111de1e940968619148e11d430c8aad084a0a54536864c825b12fc04a8053008a036c3d28c19097e014c02280db11da08f407787e101320254446801511460c0c15e8c8d1c9a0b541bd87d711b21bec1df83c109fd0056029804501b612fc11e80ef012a0e145888de7085e0d641a9829301ae05240968015018d08f6029804501b612fc116c8c9012a2aa4000421f8a822322100cb0b008907e6029804483d32b2413841c19532) (ReplayFast.packedGroup 6 0x1f1a134c187099a16a2108c3910dd90776161834905a217320e4c8bf0c1222d20d7c64f13ba172c2e4813109cd02ee0a9859680f323b430788d880ef21240218df9138601dc03c88ca80ef212402180bb00ed052e30f8202825323c42d688ec824f0f5c6b083d482031b1c168895a81cb0c3456c40bb861a2bb408040ab84220c0a054c241016901e60728077966a014e0298690803b077465740198156148400e807911a219d4054821d14a2264c58286850756234c49f807716a610ac00c409191fa289c47140578582015a03cc01d0c2e19d416f88430c0e02a45a986f1157a052c167826904c61f8439b81c915d6098403c404f898204a2001c00307fa146200ec0ab08aa08745df807d0152264c60c801d113e0af462886c6803b136403e8bbf043a02a460c80bb003a013c4bd8aed04ce113c4c98a51104610cc3d987c5012216b452240018002049c34b40a981520e4405540a98152392c26c83a30de21bbc4ee80d305021ab4327845500fa31f414181b7035e09cc7348acf0b96361a140c281080a279a14ecc0d0df60a46144830d169905be0b78d3c84db09b42794227809a299a0ffc63f0c7a1a24233412f8742192a076c0891261000609181fd15d2000203fc19505721b0c1d48227093a05fc0bc82aa8087010c076804300fe0a242148291053204bc14e842302e2117c0ff81ea825f010c14c816d03d601fc14481b302e20894214830501ea0f3c148812f0c4a0c5468f8aaf19160f044dd40ed80fe0a24508407f80860a641488305085201fc092812d02da07ac0b8822501da04bc31283151352347c59d81051666113c645831e83fb0e94322412f857204bc35e40ed8d0a1a5c34a892f032a03b40de84fb134a06045288126825f0ae44cf812f00c613540fe81bd125e1a1457041fd857213ec57086970d560ef2097c99f07521aac32241258572187c4f082291712129a03fc30505220a6418c831b03fa01fc34284af0d36294407683c5075a049203fc2ff05320a44182842906320c6c0fe861f05360a7c27d807f156204ba14fc44d0be901fe1c5861f05720a7c27d8d7d001e0fac5ab81fb00fd07f60ca81fc86370a64148830508520c640218135037a0cbc21e83e306350cbe0b8870519ba07aa18dc043037a0ee414c8291060a10a418c861f057210f436183a9044e1a14257899f093a05fc0bc86fd05550c66021801504e2010c14c829105720bfc18c872303d50c660218015026a294436f8553043a0662183cbbd037907d62aa855107020f243bb4159960e17a42f381f50cd504960938180810f0dc41548645076a0e941d084fb001e0e1c05a4043860e049444e815900860c6c1ae829108520c1414c82ff05720c6427d874d095e003c14f81fb19be021c03f43198522010c30f829905720c1c18c89b706360d7421482ff0d321af4265832f15f60faa197c307063226f44524319860e049444e804305220a6418c83c509f6113430f84af0be90c8e34e840086330a44021831b06ba0c1414c83190e9a07f6257861f03f90c6614882b905310c0e2398644824b124c181830702b222c42a98319024a29e418a412580860a6414882b90852187c092869915fe1af2174c61f065d05661488307053210a417f815880870c1c45580430c120c62021c3071156010c14e885d05d2364a021c291060e0c6c17f8305053210a407a8207079e18b424d83150c4a056445889a916660414205871b00860fd41818b5f0632103422d843f09b20c8a1fac3f50f3e102c2a98a6704be020c32f8c410426358a24dc62d05220c1c18d82ff05321f1c21483cf09260c0c0ac88b1146a154c5338a4313522ccc32e840b06120dbc0414493860e0c1414c80f5079e268c45883f704390ba617486f8890319141ed84738742019a18dc3070f8e0a64239848109260c5424d88ab0d1e1a344d188b1146a1b843718b330cba0c6a24dc493062a0c1c148829908521204342845f061622c451f86450539125e37086e3166619742ac858e89270a44312847308520a44243cad300f91206239870b017511f6528846a88ef25ec576844e88e70c0c148830708520a6417f8159194e22c20acc2b90e0a1c8c0ac846a888f1bdc53985a0885310a4148830705320c1401588b10c9e03d41e783f714ce0874181442985320a44182802b03d6193c2148a6706050f061df83c1097507fe11281ff036510a626c81b305320a441828171005607ac1128429032e2a5c0ff829c88530a6417f8289085226e41be442985320a44182802b15ee07aa015c2b913ba1c1401543059bbe0c140b84427824610463ca839c873f1894197402b873e00aa14fc00f0c4a12bc0e9829f0c0e135a200c3b50c890fde2bf854503c50f8e0ca84ae87bb1c1415c8ce50cf627744c4802a863b1f941338aed088e308c38a42b1859a0c7415843c3877e102a182c305028d0d5e0aa830885670b8417281db047104d6100813506ae0f64159435785120ace363862f0ded0abe00681ea81b70ae406d807e83a7186c34d81fb055e17e435e82b30bad06c600a8270824b286c55d86bc823f28640d9410d97ca185c0e981b11afa019c08f8356810332fc1e18081024a04341ab43c3895e0a7c68441218c0e185c16f838717ca04841e283c3095e128c1f88cff15d60f8c35c41218c2e2f9459482df0e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x240208ec007116214ec450410b800e0f3c0858c8b1a72047470f804700fe180c7108a671a3e143c5bd8ccb02ca02fc33985a8823b001c69c8c8b0d8a0b04161807f0692180c71084ee8217001c61c40478b62011a084c64f01fb1a4c04340478b5e33bc02340ab853203bc158400182462a5c000407f990e322c69c81dd0d8d01de00388f50fae03bc019c1ef119100ae01581ef119500ae2ca897b15da0c7c1cc844e8053001c47a804d11da04a4662888d1bc633741ba88b701de232200ec335005a1252003c0fd000e00a400e8369030e15fc4c98aa316921d943e58114803b001c1b48705003900a607e80330052090c03b80070e0a19d401540778066001c0b68033021209e409a81990052042c11640338052001c38280ab0cea01fc0c3802b023a00cc03b88ad110a0884455411d800e1c140558675005600a443480070e0a02ac33a802b030e01fc014857f0fee2d241408115116d02ae00389a3030e001c3828029179a04743328b130155047608e801911e1047602182810052001c1e786db022a228c476888d02520af464686e9198904562bf86f70d12099c2a08b930a52149c28787bd013e1194368410b8356072a03fc0070e0a00a44b88d4b10ee262203bc7f707f62942015cb13000d00a600382b9005600a433a862519ca001c3828675075212743d5402b822a001a014c0071346001c085802b00fe01dc0038705005211f203bc10b023a001c316801900ed0476003802b08dd042e03f8007027204740a6810b01de23c4477876518c9042e03f8def159e27c408588a1115621741048b3302b1042e03f8def13e205d443d8d75052e1e44497810a82eb01fc6f78acf000e1c142358209035d053656781090396066409a812d0c0a288209cc0070e0a1994235811d80fe001c03b811d0d8e067c691411d8b3204742d5813880ff001c4d1814d000e01fc07788ed11e22124591407f800e187c382817500560f7422f899f0d0a12bc528807e82eb05340ba8187800e1c140c3417582ea21ec5ca88a882eb05d40cfc969179e22820c3c46b0cfa277411a899682eb16b4471841d04d9053600387050d26199421e413991da2e5443d411d91de2e5443e410b84b6001c1e786db03ea28ba07ec9a3000d039e051892e81cb150467140c3917a22dc51688b4815722f445b8bcf116901de077874a808f0d6c2e282d8807308e40d1401d99020e4410889dd1b9a05340ba40198a8200262bf850f0af600e4277852704ce31dc1fc8468800f01dc004801d0c5a006402387cf1192087c44f857f181e0af4551850f0d8e039c2bd85b70b6a001a03bc009003201dc023821f11660e446714077977a0022023caa9001100c61d986c70b5602ea004c01d0062006403b8009008e05c40de811d0fed011e00c801d006201dc0048047023a2f32053c1a903a6042a023c2991092303400e8019116622dc28f82f71376079c02388bf1b9e0ec407989ea808f1a4c52540098cca002409c8b0f0742370c7188be9008d01de00e866500ee0074332800116a61042018c03104aa1bec01880fc80ef0e84682839c808f0fbc0334031803a18b400c804700ee029c60680ab0062233c44f88b304ea2342018c8491bf2030c01880e50d8d029e03b8047014e233c44f8c5311a103ce2c1858507ca01cc3a38773024e063c2ce8ba109e1029e00e83b30cca1be434280a680ef011c00e862d0bc203cc606839b00ed03ce00e86650d26029e154839c808f007402380a701e6060646788b311a203fe2d586e681e70064023801d014e02ac606862d018600c46fc86e701cb178c0724031917a1f2c18685ab020a1bec2c1858508ba0ce422284cd0d8e32a401840c3917e0c3416285c28157232447783b3061a22dc1508aa3101628641dd8b010972028c20580c2814f1994000839107be0d641f783e11a8d011e00e86650d260c8c65981fd0c8e0e845d28e3107de100c1f680ab090208dc1318233078e0b9400780c7014e03cc0c040398aa200e200ec01d00321eb41a880470cea114c2068c168187063c3b68126803b007421989bb073623f200ec39b01fe16cc0cf80470cea030c229840d003a3034362867509de37e459b853f0c7238a4378835d068d007633a801d0532061c61f40c3818623420c3c6751086114c0db840d191e13bc1ae8a64803b0f7c29f83ef07c213c400e806681ff03fc1cd838d0187030c26440ff833e011c42181b701fe0e6c0c3829913d6357c2c08583136e0ecc10482bd052e12b437c40ff8cea114c206839b04d22cdc07f83de84d3160427786c70a7e0f7c255419f80322324500839b11d1011e0238421008e10dc02380fd87360a22073c4f1033e14a2023c269008e006413380e71192234c467821f04fa2f3c2d0850f01f909a607388cf008e1f3c59980c50736313a0c3c969113d039e4f580478afe0e6c2c088fd180a011a061ca411afd011e2c0801911d223e45a680c3140a2d3414c89b70b021f6c2c285830d161bd422b83e5089e1db43a381870c1e184402381270b3a303c07382ac8187160447c8b4d052228142c185850d16115c3b68739089e1bd416685810fb600644748b4d030e1844093818d031e167410480c309e1061e3c68a59059e13341848269030e134c1ea841d0a190b3e32a8a230b9500860128021004634443e3428185e6) (ReplayFast.packedGroup 6 0x6ec42e41f383e608c20a5c09700260c7a0a1c2b9000618940a581850286082455386f7035e1a143318b5f0d7a1034265811d0436182422c41438296061400182bd0286259c0d741bb8cc606ea0e0c609023905663128663090d052e0018625057201fc10e41438c4a198c56987e080430f6c0e040038042000c0a18438813f193c014c69306e2191404f899f02950086001814303660a240148159154606f40d180290486068c327813500421a4c2a2824f8c8a11842934159825a0564221824d95860802121cb0b043908ee1848b3305fa1bdc37c85830785001e00386a28103001c0404235800e0dca065c0070195064e00381928467001c272421b800e10c210ac007192d0846003841e841f001c12b4209800e360a101c0071b5d07e60038dc483ef001c71a41f5800e1aa20f7c007049d07ae003833c83cb001c71041dd800e0e9a0e9c0071b2d01d60038074838b001c64f41c3800e1fca0d7c007123906ae00381f88347001c0f5419f800e235a0cec007116106360038882830f001c47a4185800e24620bac007120105be003857682db001c3414167800e244a0b2c0071135058600388c482b3001c0b881eb00de06f20a6c20f11bd011637b86df0a4a18ea001c007008a244c00188a90052050c6c088f90e1635d403784431179050e26c8028827b356c1af4045808a050c0a68603000627c430185ab07fe0af42c5813c829b050c301800313e2011401484d90c0616ac1ff89b7114a2abc576835e828701140148003115613646bf88fb155e347c6458267027f2bb42c64045800e000c01488b11232136430187430b561b1c64382c3000e1fcc480804515da1102093c6030e8628d42d583ff027e002c1db8b8f04ca049a09fc6030b561c043a1835f00e60de43b9813f0dc505061dc8160827b1b541af413b851e0c2409cc37902c5047600388e682170d3c3714109800e35e2080c64f009a1a4c3238645133e061410140b58c8e20ac35d828d057502ae07e8667152e0e1c2134057800e240444183630bfa2bba010c64f01fa0132001c029043a001c02b80031226008446785451449026e47c85870f89008600380210006187c48982b900fd000e00380030042026c30f81f9161605243278693013f1ae44cf86448137000c01082b90c3e01fe52889930dea2c2c2a2864f088d009e2c387e512f62bb413380528023001c10d4003800e009c003802100ae0e6436a82bd0022187c3f985e10afe264c5288aa307560cf4342800312020a6c558809b11ce2eb404f807f0a8e168c09e813b05ad027e003861f0d0a2ac42f081c50cde324448e805306ba1a7c2548099816a003a03fc3830792113c3a884b3023614ba001c9930afe2c9c03f897b00060c7203fcb2300590046003802100ae004417c4069800e0be2028c5871a2a15ea013c60f11cd0046003864f0afe0af415c83cf0c3e1fcc52886850d7a1b5455184cb11ce2eb42d080110a8e071408185f68043015c0108027000e2c2c4894047808e05bc4da4027800e244c026864f0d26191423080690c5a1f8c2f085450afe294440b89930a56099c33f8167050e014a010c0211616009a018c1530211009e003802100ae0bd444d823b06c217443628ddd0b5a16c42d783e7192201fc013803111ad009e1e78051004d01fe003841b11cd014600382f5113600a412683670e6a079446281e705a601f2013c00702821fcc1b583090ed21de423f8381013e0ee41a686f9050a08c2010c0570156009c13985e1004207bc44483990201009e00380ab00ae1fcc17a823b11ae02641a18051023a042c0c6807f004d047600388d7192e3112028c051091e124424285cd1a2216c42d781690a5a1d3c04f84948217001c0a987f30bee0c24084c4570a3a0b9a055c05704e60084055865d0cb601a41cc831f0daa113c2a28b7a82031974034865b063e19440e187c90daa1b7422785890af502ae0038021079e178411d82bd0daa2f34008857f0ca612442bd407f8286051416e405780ae08740144057915201fc44f85e100ad01fe03f8007015622c205ec31f0bde1d7c16283b91736334c02c81f680ff001c03f82b9079e187c45487c71162193c026865b094e132c05e857f0dc62a8c2d2813d0af901fe014807f0439037e1dc8cf50b2d01fe45485e100fe015c44f407f800e22c403f80ab817a1b7a03fc007079e22a43e388b10cb601fc3718bcd0afa15fc557407f800e02f202bc0071abe22c405e857f14a2264c6a886e304ce014c1e88c32808f00b422b87e4805b26d43f28aed08760a2c029402980520664135802c80672aac092402d800e0aba014c007008e228c47a806f116e02ac0038047114623d447688d90fae00a43168033000e23d44518c8b16761f5c68f831f0f461dbc19a806f116e183c1e780ef111a323462d8215005a010425d805701be143c16a86dd1525011e0218007008e1f8c4898d911152237c5128d39035a1b8c36f862d06f619fc20c8d630a1e2dec27b80bf0732084a023c007023a042403f810b1bde107402389190b560402084c109008e183c2a98a25118d042600388e70af2235c3078c8714e22dc408086c50b5e06741ad407f823a04e403780470c1e154c55a88b5035a1b7c0048108808f322c03f86c5008d04e600388e7179e04a61cd80c5800e2ccc3f98d83018a)) (q (ReplayFast.packedGroup 6 0x1da43a88c15006e31b42e6409999a61ee2049c0890a8a103a048c8bf0f96049c45e408f8a6a01fa044c2cd0005002e005809280e312c403840438ab633c2001c0430005021e1b7816281032944343801880ff3104580835e80ef24543f588fd11c6044c44b4011802205d2030c48f06ee19fa02bcd2d02750146444822111a5012e025822111fa161c048402b805634aa025cba902a100d6446822111e100ae622814e800700ac01a81a30a8a05c400180890096068c02b807f00a1015e0d182b9011e014609a8b0a806b00ac0b881a3043a06642a980350097289410540358056068c10e81990006022401a807f047d00d60d181990006021c11f402b806a0224015804b0afe01440ce819f030e2e4c2a0850f018202e4294876b16f6046c4df80a480a315fc2f085450116289453f87c701f2228a025c02b006a01a40018089005600d40d586170bc2012c504815b073e11d4075404b8a8a143c0458b0b144a0144452402b811200ac01a8003009604240d58617141208540ad86f90d0a03aa025c089043a00ac01a81ab0006185c025805700c235bc327806f00ee154c6da87d702ba232203bca25046601d607b88ca80df1a4c05a40578356185c504815b01d6015c342827680af0a046b7864f0052015a015c21d006a00ac1cd810880570e6c01580619146227c54a88a48057012c59d80770502154c6c2802a80af04fc06c404b9b8e086c2a9815e8077195c68e8308806b01bc0e18075006a061c2a08115001100d603780750afe000c0448617023a264c37b8685006a059430a803b02ea2c9c21a85f48077012c0b2811d0c0e185c5048a4b1bea286c21a806100ce08142ed840d0912063428a8197019e00ec08740358756181c30b82b903b207ac1c3808100ae0ccc01a40818c0e076430b829b1562145a03ac06f033a070c0018089043a020403f839b035e05d4104807512f6099c5768445057a1ef407187a7092902060e18087035e0e6415e839b02ea01d43d384770f7a104a037c3cf011217840458003011201bc03f808107360f3c04c81ed114502661e78097050204fa04bc8f101ee23f2040c06f0006022430b860700fe025c1c3821d1616193c09082df17ca282427d8a1b021a0202045c5450afe0fdc37b82670a1e2dec00f8053011609ba04bc003011201bc03f8bcd039e21a203fc1a9101e2faa037c0890132000c15c83cf0c2e01fc043806f01de0a0407b839b11fa04fc452406f80de2274620809680df25e403740878d26198c04380a717d50266001839f0111025e140806f113a22b4580892f012e004c081406f80de050a047c6170d2606ea044c003011203cc5e6808f02e204b411681590332068c11f81bd0cc6068c2a980990afe1bdc342824e811f000c2df808901e6023c08c81fd042a083a047c08901e6023c05f81d3033a06140b2860b04ca18b400c8001057a373c1d58e23073902fe04480f3011e0f3c001855314ce26ac07b80bf04de0f6445240bf8aa61b8c12f89ab0b7e2cec08583cf0b7e02fa047c3cf1146061c3eb88ef111a182c59d89a91c7e041436a81bf01aa102c184808f0ea6155c10c86df1ac603ec0c840f3811203cc118822b8416032c11542318332068c0018231047608fe09a8a6684770ae40d186250cc608ec04cc39b0512112437b83ab0d0a026211dc57f0aa6111a118c1a30aa6091a085c62d046103ce0018089021616fc08c81fd030a067c11d820701e508ee500817481e7067c696819d0a06085437d80f3055907f600185bf0aa6299c4d5850f0dc62dec12f81fd113e34ec01782318b7a19fa0fec5531356209c07b88cb049a04fc71e41199146061c3eb88ef119208cc6b78b3b13520dd40ae8d2d1abe155c205867f0e72094c12e818f0231057e0c3806f116d042e04481fd021603bc1e780030b7e057c11880f7017e22920afc99d0c5a006411d818502ea082403a89bb04ce0bbc0af423b8002154c371835d082107f60858089047603ba04cc0011c46191c322848103fa08fc1da8389013108ee0018625047606740c2824d035e16cc4b4424d8c5a00641cd423b857201fc1cd40bf94ce154c371825f16f6143c4d58d3904c604fc4d585530cfe123c6b1810509ee02fc10941ed81ee2292085c10b03da22ac44e8bb5115907b60f6806f040624ba0f6c161039f1f2c0a1c13f1181042e04480030cc618940e740898006042c0b8812d028608b40448159867e082a044c10b0006050c5e681bd025a13640d98289049a198c37b80890df5050e09684d903660564126413f967608ea085c13f02862f3408584d9097e077e1c683b316cd05ae52081ae81b322b421980d911a5042e0b08df1021622ca09fc4d902862f340018269027e077c118413f82862f3426c800304d2077c09f88a510ba1c2a09fc13f135207b411082f316661ccc0b588fc827f2cec6bf88e111f624541338ba71b1204fa0efc1df043909a63e588bf1172221c08988b484cb2a3c0d742639676245411dcd89002608ea0efc57f0cc6264c37b808998320eac34283db0112077c5a5838906a9050e00181430356136413188a50e161a14050885c84c713640a1810909b2050c00182f302b22d9c1c6815d0865095e34280a0846306141048aa7035d086e44f819d113a37c40d08dc68287000c31282b902861364452870b0d0a) (ReplayFast.packedGroup 6 0x3340cb841702221a7c0bd40a383d6082437d408b8506000a02ec00b00ba028c1e7808a81470c440b240878d32135435e405d8056002c17f87e1008f12d4001402d8056178402e89cb010e03e447488d911da00b40238535007500ae01580a3053a002a051c0c301450326186819e8187000c0058e330a72189439840a380160c340c04073833e0c840b2402b800600ac0b0818500160c440b2822300e5020e01388fa80830c4c43a402b879e002c04180a30056020c06185bf00162d6407a83cf05f62c046208d49077626a410981d5125e1a1410e807f0081030e00580c316b1020e001802b0446030c0058083062621ba061cd4913520f3c07a8def13e2030c62083bb1602084c0ea84bb058a0c02061c00b1c5222e445a86fb05d6142a051c3f701260c943e140419396310458080a30b02385402040a383c61bdc2a98d0c80570f3c005802b01172d6407a83f70735010636f80410dc500ae001802b0016088c04180f5073637bc4f880f91c661d2a041c3131602310443e87bf10f626a42ee402b800602241e7800b117e1f2c17d8223117a07242d589a9020a125c26c802b166622dc0fa80c30c5a01262058082801315fc2a08d150011002e00581eb13261bec1cd82088017028c005808b02e5002e00180490016185c05a808b0c9e382401fc1ab007d028e10e808b150502461e780a301ea0fda045c00b079e17840458091000601240058617131a0e7205fc0890dc606e427b40bd8006185c25b40a78006181c1cb8617016a019c0698d2f00f9012605e8049009a02fc0538d2b091902fe05e8049009a1b7c2b986e115be0324024804d017e1b82064c8b3117a37e459b82a50aae1a2c2e340bd8016012404880bd079e09cc015803d009a1b841b6836f0ae636440648210817b024402480bd01a306b46c8860f08d902f6005820701220f3c024804d0bc200ac370836f06da022402686e10ae61b7c1088d9108da2cbc20d80bc8123002c10e83cf012102fe36f836d009201342b981450016178405f80d11c1a2ccc344868b0aae33da068c36d028a03262d6859b16020d5a015c04d0ae606b43708145118222f42d6859b0055029e45a860f1179017645a88b700ba22f2024c0a715060122016c8d9005a23a2060c6930c3e2ac43f040a780920f3c00580918bc2022a024c049014e0e6c04840a78092002c30f821d0736029a024c62d0736012454b80c10016178405f834480930e6c00580490d2619143238c63052a17fa024c00300160c9c30f82b904520e5c0928a970cd203440248d5510c208344a883a501910346001879b039a0e72067c4f9000503065608002817f0b1406f40b980060e740e6895c816b307400140a782e6193c71d8c0d0356002c1f986930d760a8c59b8b5d1699024671d81ab00162cdc5a681011a55023e6a68002810303e443a4077933a03e2015c089117a0ffc2f7400b800601dc005819f005607bc4fd8203140901fe00186630c8a0e746e18a8a80ef002c0478c0d035600ac2df8c650df21a1405083fb0e1e0244469401f8102061a005c003001605840c2802b044638140b2400b80162ef4001801f0056088c005892f0d0a352434380770cc6191432383a1073a087454582370169014e3c288e880830db418481550cfd00de5d588e10c2a225200fc0370016140c1e78041003e024a020c14100fd00de01b800b00821f9c4778e0b18822c045338583058a24bc669840b0cae014a020c00b014e010205acdc3026e10b2053c00b0a0603d4580807f8772039a01bc07f005600dc051c3cf013336f4049407f801601fc5808c411c16160c16283b9125e334c62b805300261ee203fc02b001600dc020cdbd0776310458089a9089e26fc3a0814b149e30ac16283b917360d3462b81f2801700ac0058003117e182c1118886801700ac00588b703ea299c371850f0112000c45f89a9079e088c443822101060414205400b8056000c45f89a9006e21bc1e788b500161be437d868f0b0a088c20588870eda01040f88c2c801700dc005886e806f000c19480d08017000c45f89a9079e088c44380410016207c0f88216805700ac01b807f02c2067c1048a8480ff00dc03f890d119e22f43f18deb012326cc0488d2b18ca3114248867e80ff00dc03f808f917e23441b281a1136501fe30185ab07fe27c403f808e81230ebc5c7408f806e180c2d583ff13e200ac45c88b30ae204f201bc037030a0584039c0ff02cd00de0158813006e0f3c015807311f603dc4774073806e0f3c0394037879e08740448a5113261bd470582bf0a8a09ba015c4d9006e0264606808f121a233c45e87e30055023e01b8099181a1364048808f0fce028c468408f806e0264048860313e2023a048cc0d117e1f2c459860301220b2c2048b8f19e60d7a01bc503006d02960448c7303722f8204cc089079e136404c890d117a1f8c70688ed1b220eec59989a9058a293c34386e301ba0fd204cc4d9014a22fc47785350aa631045998d1f16f60b1404c40a589b201ce2d58603057e0ffc03f8072805723b44d98b8f0ab600aa051c8ef06ca26cc5c7855b0a6a2a1452f818b0e320f4a039c089117e22dc0fa88bd1486299c4d486e314ea020c287840a806f070c0c2816102ce07ac30185ab058a04144c986f9138631945808b9b149e01cc1f280a3056e))) (q (q (ReplayFast.packedGroup 6 0x94464807711d902060048545004a03ac04040a58066017601c801b00b9020e33380c0807300e426c801b043a18b404180e713e202a436f86e304be0de400480a500e2123c2458be6815300e426c821d0c5a020c07389f10a9a0296696813b054a053447c407182a60d7a01cc00709ba00e434b80550dbe193c154807c80ab151410e4039805603341e280a8806727c41e78093073500962a580070686029437184ef06f20ddc0128be10dbe123c02a83c90f161d440b483f900e1006e00d8acf009a02e401c82070dbe27c43708d870066051467783ff01d2172a00dc62d017200e4103806313e200cc2a58c730dbe097c07c80a517c213bc69d80b7091e19fc00d82c7199d03ae57288c88173001c01c800b81de0f3c00580a58a96029436f400b8012002c05c40a58a96001c1a186e309de097c012848f01490116567890f1aea0112074c089034e1b1a073c009030500e64f8821d1552024a001c0390005038e4fe800281bf03b400140dd8566000a06dc9fb000503660e8800281ab09fc00140d39a5e000a068c22300050336149800281930b8c001407b80f6000a063c77b000503164c680028187382400140c183d2000a044c089068102ce6518002816302242f740af9b16000a056cda70005028e044857c813f2b24001409d9796000a047cafd0005022e0698002810f24c4001406b8112071a034c2e5000501261708002805f0e3c001402b870a000a014c1db0005002e19380028013002c0158069000e0024014802b009200bc30b80b5007d00be0038009005200ac0058165023a185402481ab042a07e437c868500d5002e00180090016185c60e802f005200ac366803e810b000c08b8ca300f9002e0178009005606ac00584d903be095c528400b805603d42a2800b0f5900be0018007001200a4015802f0c2e307401f80498006198c4f2838f02460334697877e808723ec57688fb11de24544bd856a805f00bc0158007005a077a017c0890056002401485390a0616fc07a81ab09b201244e186f90d0a02846868db708a21c3c3868d3b14ce357c153802f0cfe0274021404982ee01cc1d98089000e0d0c444822114ce154c2878b7b077e0124371407387662322014c003065a023a004c02b001200a40b38073010a02240c3811d0056067c07a8d5f042a26ec4e186f9013a29c2042c0290056085452e407791de054c03b40578a96087c2a687d7111a23b447782cb00ad00f63808250805300ac07a8007035600f404285451616002c32780290099021601e802b0356001c04285450dbe027c0d6408580060024078802b007a06ac00385450dc60d7452a842f06a60f2c3c98261062d00f60048273005606ac10e805d0a72018c080803d06fe01666da80591b2101de1bc835e80b302242d686df028a001c1a18cb5165e166c1ff805506d617bc3c58769076627ac502848300b228aa02ecc35008e018c113404793e2232444688ed11de357c69682cb1a3e011c1af400980120212019c8c911da23bc1868126801301dc043803300f20024533403380ee021c2a2802b0356081c07a8007161600cc005864f005300a402e408780060cb4650835d12fd01de03b808582ce0224015819f01ea04746af80c9042a1bec4dd86f91386082404e8e3314e2061a03bc2070116019603180d100670224026800706861b8401981ad06f20ddc6c88211061a0ecc02c85ad16d2166c1a04063800e00b61ce8003000200b202ecdef13e2232447688d90d5e23bc1528d1f0d96357c3a1858f008f171c19b402d84821e545648667025d00ae001802d000e362c0c38329070a0b840598b93005500b60018329000e0e1417080b31b160f3c015809317c21f5a015c0030056001c284839c8057000c0038d8b005a000c003802b1b1609cc020c3cf000e0d0c01980171396024a019c089009a06b41bf85731b2211b40a28db50b5a0ffc53085ee8057000c0038d8b01ea00ac016c167023a03140c9839a8057001c077822700ee005e0018007070a0004208400f88f6000a005c4ef004a03e2003c00b000e303401581ab053a000c0058539012a0bfc3b8896f0006187c14d8ab1018e003c0ee8dac801f187c00786c10d720ad4060816c801f0a7c26b4007800e002c17d805d06221eba003c02b017a002c02e80a3000e0ba40208553006606b2003c05d005602f405182b900160bfc045823d0186001c34284af0df20eac3a6835d06fd001e01580bd0116002c17f805d047a028c07a8047010a018c0078499094a005c0ca80b1000e0444056817d005a0aaa00bc085005602f4045800b05fe017411e800f094a126415c861f093e018c02380651c36001c00b406580060214015808b00160bfc02e823d0572187c24f8047018e02bc00bc00302220fa46d6400f810a0ae4015861f0d7a1274043830b00160bfc023805d011608f406180650492018c05e80a3009a003c0ca80b1000e0444056839316160aaa003c0b3073a005c003819b045d02c600180c701d20442007c61f001e07ec66f83f1075633fc095819b0df50216001802b017a017400582ff011608f406180470c3e0e5c04281c502da0cac0b781d71b9202cc06d810703f60df41e68407075605fc0bc82ab000e02c2042c003072e0ae435e84d7010a366412589f3032e395403340c380060ae430f8125152e) (ReplayFast.packedGroup 6 0x60008005000e0f3c049400180060014004821d0332154c001800b00020e6c04389bd0365002e0d680048013000c0de839b023d001e0018224800b068c001c0090016006c00280030c02003c0098007042a004437c86850041001e0058003000e00d400c401380120014005801b031a067c0018601073605d410a80e10df2004c69a401b8016000c003800f011e00660b286150239003e005800302ce183c08e400b8016003c00d80030c0202d400c803f0c9e2c2c36f839b0729006e00783cf0032000c30080c5073a00240058b5900450066007800b000a000c3008009000e181c00d809f0092006411c400f801609cc001400b801600140018601005219c400380c30cee02b401a800901ae00bc06d80b512660622005c01f0016003c001848d00f22b9c00e401f801e081c032400b801e002c003400f843a015400781ac803b000c004887b0c1e21ca007c4d9001e00142f080030c5a009c04d860f11b5003e0678005800600140e08184800b000c01b801d000a036c014800f00061804534801f0dc60d74034805b0bb5007e007801d0aa629a200ec0050006001c01a80368037022c4f280c6801f00140018007011e00da002cdef00070024001800f000a006c30b801f042a1be4342801d0022008614d8a4b12aa079c0db802904690076001801c803f061c0e18007006606bc08a801d801206341cd801d02e9006e0048003031a061400280070036067c10a8a410df206bc342866301b60aa40b281f105b61f840ba401b8006003c0c28005000e023c0fc801f0059003e002800f008600140078019800e00ac30b8607016a019c04580d300f9003e00c8003033e06140028009000e00d411c816b030a001c01a816503e200243318117016608d40db800f019100660018005043a006c0c28007011e05940f8802b0012198c08b80b3046a06dc00780688007000c00280190012025200cc0070012023c5ac4003803200f40018039001200146de85bf004a04e4018802111e1009601288c8803300f40028043003100c6018803b0cae09ea01ec3cf0046000e01e8019000a00e4021839b0005004e34281e70675000e020824505da00240028dbd000e357c12c8013089e102c022800306ba1b8437185590cad011630b8029018619c43278131082a1b82021c009000e185c01a8607016a08e404f80670116012201ec019007a0e6c1e780390012025c02180f70b0229dc43a4043802600240028dbd000e0d0c47481f714ce193c32c8453081a02fa01ec019014e001201cc005003200e401e404180ea232201ec61701b6198c0d5806e8073006404880ab000d00ce05e81a90c2e198c349829516be03f432285f9084a249c02740218a9631cc633806109dd006600c8033004200e44ce84ed007a0104021899d008a23f4219883301c21be417885e51a6901161768d3b0b66319438083b7008900e60198009003200140038039005900860108032808b102c22786570dbe1b842ad8414804300841cd4041801221f4520887e807b23444698db70b6601b451c4021800a16fc2a58c7318ce055c12f80251a7613bc24780210cfd00e6639835d06620372019c033003229a40038005006a00246de84c90072357c2c1803d10fa05dc44a8915031e0a9c1768132807b00246de803d1a5a26a40c78d5f036900f643f8a8f10d500e602888d0806b00a431280e30bbe279404580ac80670064002800701b600cc04288e903561c4405040338066001400c81ab140e0282019c30f00330f3c0028007011e0064019803509da025c07b8c891c8100d600c83cf004a0e6a019c019000e0f3c0168025801236f400383430a9631cc07c86df09de157424780a280330014003808f003200d4012821d0012012c1a5858711f500960028007011e006426c80348047002404c4019801236f41e78007012600b200bc08f010900160028019035e005c0c381c3022a00140948166803318b40028017030e059c00c8128803b082453b401b8406294200bc009000a063410e84d900be05d2002c01b002e013400e86e10ae606b40a280050a9a087c2a5837711e200860188308800b006c004800508c6005c026801d0dc201640d64005802e013400e86e1035a081c0a2804d0ae608446c88b690b5a096c2cd830901121e1c00281a503fd007610e8149002f006c004862d0042005c2318dbd0102018a00bc009002e0084316801b0bc2081c04a8dbd00c6009447688c900e60a945c780bb0d8a0b1c16488d914c2022400e4021800e005c34983db0036002401082390106002411c80070c8a0aa406a81e100f611c404e40218036087400b84d90c5a17840048207012a026c0138dbd1196236c15283b3011a2e3c05d875d0d8a0b1c1648a6100d6007200dc04100360134121401b800e005c349801b0c9e090a00dc3db01be0aa427d80d90116008200bc01b002e2b3c0268039008a00cc36f86e10b9615342a7837700460c2403880311229006e1cd8039043a005c02686df0422364400d8a5900a5006e00d89f1009a1b8401983770dbe2b3c1088047007a079201ac03511dd00ce01988ce8073005c00d83cf1af600ce4f88acf009a001c1a186df0dc20ffc2cd81450161005e31680390066005c004802510ea017c4744017802e0172019c0390c5a006c01989f1014a015c36f86e304be)) (q (ReplayFast.packedGroup 2 0x82c55480068003000c00384790012005c000400980060c1c003c003043a08ac001839b000204b4068822d0012001c10080030b6606cc0e5860d12e9001e01680068013000c003802d0029001e00181b10006001c3428270800f087403f80018006000421c80030002082c12a800709b2032a003c0030895) (q (ReplayFast.packedGroup 1 0x9ac00640078006001c0a384d90366017c10e40078006115400180af037a136408f40018006002c0048001000e000c01580e50331000600180010017) (ReplayFast.packedGroup 0 0x6001400381990002002430b87d28013000c00280070332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457789 : (runProg 6 (evenMask 217) (s2457789,get4 s2457789 0) p2457789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h48 h58 h59 h61 h63 h64 h91 h100 h105 h112 h120 h122 h125 h127 h188 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457789 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3945,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z948 u91 91),(R u65 Z1670 65),Z2647⟩,⟨⟨(R u71 Z311 71),Z4029,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1122 7),Z1905,Z2797⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4130,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u27 Z1376 27),(R Z2169 u122 122),(R u120 Z3301 120)⟩,⟨Z735,Z1505,(R u63 (R u48 Z2388 48) 63),Z3641⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3965,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z998,Z1715,Z2682⟩,⟨⟨(R u1 Z376 1),(R Z4051 u100 100),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1158,(R u70 Z1949 70),(R Z2858 u127 127)⟩,⟨Z612,Z1393,(R (R Z2274 u100 100) u112 112),Z3372⟩,⟨Z792,Z1525,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3818⟩⟩,⟨⟨⟨Z161,Z3988,Z161,Z161⟩,Z1048,Z1760,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z440,Z4085,Z440,Z440⟩,(R u57 Z1225 57),(R u71 Z1997 71),(R u120 Z2910 120)⟩,⟨(R u6 Z650 6),(R Z1426 u91 91),(R u48 Z2330 48),Z3422⟩,⟨Z858,(R u63 (R u27 Z1553 27) 63),Z2547,Z3904⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4006,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),Z1852,(R Z2777 u56 56)⟩,⟨⟨(R u27 Z484 27),(R Z4107 u100 100),(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2102 105) 121),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z694 7),Z1483,Z2360,Z3501⟩,⟨Z894,Z1621,Z2594,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,Z952,(R u105 (R u65 Z1681 65) 105),Z2655⟩,⟨⟨Z315,Z4035,Z315,Z315⟩,(R u7 Z1129 7),(R u6 Z1920 6),(R u63 Z2820 63)⟩,⟨⟨Z566,Z4137,Z566,Z566⟩,(R u27 Z1380 27),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R Z3313 u112 112) u127 127)⟩,⟨Z751,Z1510,(R u63 Z2396 63),Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3969,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1002,Z1727,(R u120 Z2691 120)⟩,⟨⟨(R u65 Z399 65),Z4056,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1186 u56 56),Z1958,(R u120 Z2892 120)⟩,⟨Z625,Z1413,(R (R (R Z2299 u41 41) u61 61) u173 173),Z3378⟩,⟨(R u1 Z802 1),Z1532,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3825⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3992 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1055 u69 69),Z1784,(R Z2750 u125 125)⟩,⟨⟨Z453,Z4091,Z453,Z453⟩,(R u57 (R u27 Z1232 27) 57),Z2005,Z3052⟩,⟨(R u70 Z664 70),(R (R Z1451 u61 61) u157 157),Z2334,Z3428⟩,⟨Z868,(R (R Z1583 u91 91) u127 127),(R (R Z2562 u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4012,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1095 70),(R Z1875 u5 5),(R u120 Z2783 120)⟩,⟨⟨Z501,Z4113,Z501,Z501⟩,(R u27 Z1327 27),(R u121 (R u105 Z2109 105) 121),Z3204⟩,⟨(R u7 Z701 7),Z1487,Z2365,Z3524⟩,⟨(R u27 Z900 27),Z1629,(R (R Z2616 u59 59) u179 179),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3955 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,Z1696,Z2662⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4039,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),(R u6 Z1925 6),(R Z2829 u56 56)⟩,⟨⟨Z576,Z4150,Z576,Z576⟩,(R u27 Z1384 27),Z2205,Z3320⟩,⟨Z760,Z1514,Z2419,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3975,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1027 u5 5),(R Z1743 u100 100),Z2703⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z4061,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u120 Z1198 120),(R u7 Z1973 7),(R u120 Z2900 120)⟩,⟨Z633,Z1417,Z2304,Z3385⟩,⟨(R u65 Z824 65),(R u27 Z1539 27),(R u57 Z2497 57),Z3895⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3996,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1065 6),(R Z1796 u100 100),Z2758⟩,⟨⟨Z463,Z4096,Z463,Z463⟩,Z1277,(R u48 Z2022 48),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u70 Z673 70),Z1468,(R u48 Z2340 48),Z3446⟩,⟨Z876,Z1590,(R (R Z2567 u58 58) u178 178),Z3914⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4019,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),Z1884,Z2787⟩,⟨⟨(R Z524 u91 91),Z4118,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u27 Z1336 27),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z714 71),Z1492,(R Z2377 u112 112),Z3547⟩,⟨(R u27 Z907 27),Z1637,Z2630,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3959,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z976 u148 148),Z1704,Z2675⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4045,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),(R u70 Z1941 70),(R u120 Z2838 120)⟩,⟨⟨Z580,Z4156,Z580,Z580⟩,Z1388,Z2265,Z3328⟩,⟨(R Z787 u112 112),Z1519,(R (R Z2433 u112 112) u127 127),Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3982,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1039,Z1749,Z2713⟩,⟨⟨Z431,Z4080,Z431,Z431⟩,(R u120 Z1207 120),(R u7 Z1978 7),(R u120 Z2906 120)⟩,⟨(R u6 Z642 6),Z1421,(R u105 Z2315 105),Z3412⟩,⟨Z847,(R u63 (R u27 Z1547 27) 63),(R u57 Z2505 57),Z3900⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4002,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1073 6),(R (R Z1820 u44 44) u164 164),Z2762⟩,⟨⟨Z472,(R Z4102 u100 100),Z472,Z472⟩,(R (R Z1293 u58 58) u154 154),(R u121 (R u105 Z2093 105) 121),(R Z3104 u122 122)⟩,⟨(R u70 Z679 70),(R (R Z1479 u89 89) u125 125),(R u48 Z2345 48),Z3489⟩,⟨Z884,(R (R Z1613 u64 64) u160 160),(R (R Z2589 u113 113) u122 122),Z3918⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4023,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1113 7),Z1895,(R u120 Z2792 120)⟩,⟨⟨Z529,Z4125,Z529,Z529⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u105 Z2148 105),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z726 71),Z1497,Z2382,Z3603⟩,⟨Z928,(R u1 Z1647 1),(R Z2643 u113 113),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3946,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z949 u91 91),(R u65 Z1673 65),Z2649⟩,⟨⟨(R u71 Z312 71),Z4030,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1124 7),(R u6 Z1912 6),Z2804⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4133,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u27 Z1377 27),Z2170,Z3303⟩,⟨Z739,Z1506,(R u63 (R u48 Z2390 48) 63),Z3645⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3966,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z999,Z1716,(R u120 Z2684 120)⟩,⟨⟨(R u1 Z379 1),Z4052,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,(R u70 Z1950 70),(R u120 Z2887 120)⟩,⟨Z616,Z1394,Z2276,Z3373⟩,⟨(R u1 Z795 1),Z1526,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3820⟩⟩,⟨⟨⟨Z162,Z3989,Z162,Z162⟩,(R Z1051 u69 69),Z1763,Z2736⟩,⟨⟨Z442,Z4087,Z442,Z442⟩,(R u57 Z1226 57),(R u71 Z2000 71),(R u120 Z2911 120)⟩,⟨(R u6 Z651 6),Z1428,(R u48 Z2331 48),Z3424⟩,⟨Z860,Z1562,Z2548,Z3905⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4009,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1860,(R u120 Z2780 120)⟩,⟨⟨(R u27 Z490 27),(R Z4108 u100 100),(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2104 105) 121),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z695 7),Z1484,Z2361,Z3505⟩,⟨Z896,Z1622,Z2607,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,Z953,(R u105 (R u65 Z1684 65) 105),Z2656⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4036 u100 100),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1130 7),(R u6 Z1921 6),(R u63 Z2821 63)⟩,⟨⟨Z569,Z4138,Z569,Z569⟩,(R u27 Z1381 27),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u48 Z752 48),Z1511,(R u63 Z2398 63),Z3670⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3970,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1003,Z1736,(R Z2697 u100 100)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z4057,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R Z1187 u56 56),(R u7 Z1965 7),(R u120 Z2893 120)⟩,⟨(R Z627 u69 69),Z1414,(R (R Z2300 u61 61) u173 173),Z3380⟩,⟨(R u1 Z804 1),Z1534,(R u57 Z2490 57),Z3854⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3993,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1056 u69 69),Z1786,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z457,Z4092,Z457,Z457⟩,(R u57 Z1235 57),Z2011,Z3095⟩,⟨(R u70 Z667 70),(R (R Z1453 u61 61) u157 157),Z2335,Z3441⟩,⟨Z872,(R (R Z1585 u91 91) u127 127),(R (R Z2563 u58 58) u178 178),Z3911⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4015,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1097 70),(R Z1876 u5 5),Z2784⟩,⟨⟨Z504,Z4114,Z504,Z504⟩,(R u27 Z1328 27),(R u105 Z2112 105),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z703 7),Z1488,Z2372,Z3525⟩,⟨Z902,Z1634,(R (R Z2618 u59 59) u179 179),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3956 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z972 u148 148),Z1698,Z2663⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4041,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),(R u70 Z1935 70),(R u120 Z2833 120)⟩,⟨⟨Z577,Z4151,Z577,Z577⟩,(R u27 Z1385 27),Z2252,Z3321⟩,⟨Z768,Z1516,Z2421,Z3742⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3976,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1034,Z1744,Z2704⟩,⟨⟨Z421,Z4077,Z421,Z421⟩,Z1200,(R u7 Z1974 7),(R u120 Z2901 120)⟩,⟨(R u6 Z635 6),Z1418,(R u105 Z2307 105),Z3386⟩,⟨(R u65 Z830 65),(R u63 (R u27 Z1541 27) 63),(R u57 Z2499 57),Z3896⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3997,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1067 6),Z1800,Z2759⟩,⟨⟨Z466,Z4097,Z466,Z466⟩,Z1286,(R Z2034 u56 56),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z674 70),(R (R Z1476 u89 89) u125 125),(R u48 Z2341 48),Z3469⟩,⟨Z878,(R (R Z1609 u64 64) u160 160),Z2579,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4020 u100 100),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1103 70),Z1886,Z2788⟩,⟨⟨(R Z526 u91 91),Z4120,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u27 Z1339 27),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R Z3210 u122 122)⟩,⟨(R u71 Z717 71),Z1493,(R Z2378 u112 112),Z3550⟩,⟨(R u27 Z913 27),Z1638,Z2639,Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3960,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z977 u148 148),Z1705,Z2677⟩,⟨⟨Z368,Z4046,Z368,Z368⟩,(R u71 Z1153 71),(R u70 Z1944 70),(R u120 Z2839 120)⟩,⟨⟨(R Z601 u5 5),Z4159,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,(R (R Z2270 u100 100) u112 112),Z3351⟩,⟨(R Z789 u112 112),Z1520,(R u48 Z2437 48),Z3811⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3983,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1041,Z1751,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z433,Z4081,Z433,Z433⟩,Z1210,(R u71 Z1988 71),(R u120 Z2907 120)⟩,⟨(R u6 Z644 6),(R Z1422 u91 91),(R u105 Z2320 105),Z3413⟩,⟨Z849,(R u63 Z1549 63),(R u57 Z2506 57),Z3901⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4003,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1074 6),(R (R Z1823 u44 44) u164 164),Z2770⟩,⟨⟨Z474,(R Z4103 u100 100),Z474,Z474⟩,(R (R Z1294 u58 58) u154 154),(R u121 (R u105 Z2096 105) 121),Z3158⟩,⟨Z682,(R (R Z1480 u89 89) u125 125),Z2346,Z3491⟩,⟨Z886,Z1615,(R (R Z2591 u113 113) u122 122),Z3919⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4025,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1116 7),(R Z1900 u69 69),(R u120 Z2793 120)⟩,⟨⟨Z532,Z4126,Z532,Z532⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u105 Z2150 105),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z729 71),Z1499,(R u48 Z2383 48),Z3613⟩,⟨Z931,(R u1 Z1650 1),(R (R Z2644 u113 113) u123 123),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3947,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z950 u91 91),(R u105 (R u65 Z1675 65) 105),Z2650⟩,⟨⟨(R u71 Z313 71),Z4032,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1126 7),(R u6 Z1915 6),Z2806⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4134,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u27 Z1378 27),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u120 Z3305 120)⟩,⟨(R u48 Z746 48),Z1508,(R u63 (R u48 Z2392 48) 63),Z3651⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3967,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1000,Z1718,(R u120 Z2686 120)⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z4053,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,Z1168,(R u70 Z1951 70),(R u120 Z2889 120)⟩,⟨Z618,Z1395,Z2278,Z3375⟩,⟨(R u1 Z798 1),Z1528,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3823⟩⟩,⟨⟨⟨Z163,Z3990,Z163,Z163⟩,(R Z1053 u69 69),Z1768,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z443,Z4088,Z443,Z443⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨(R u6 Z653 6),Z1430,(R u48 Z2332 48),Z3425⟩,⟨Z863,Z1563,Z2551,Z3906⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4010,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),Z1869,(R u120 Z2781 120)⟩,⟨⟨(R u27 Z493 27),(R Z4110 u100 100),(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2106 105) 121),Z3198⟩,⟨(R u7 Z697 7),Z1485,Z2362,Z3517⟩,⟨Z897,Z1624,Z2613,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,Z1693,Z2657⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4037,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1139 71),(R u6 Z1923 6),(R u63 Z2823 63)⟩,⟨⟨Z574,Z4147,Z574,Z574⟩,(R u27 Z1382 27),(R u105 Z2198 105),Z3318⟩,⟨(R u48 Z755 48),Z1512,(R u63 Z2399 63),Z3689⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3973,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1004,(R Z1741 u100 100),Z2700⟩,⟨⟨(R u65 Z405 65),Z4058,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1194,(R u7 Z1967 7),(R u120 Z2896 120)⟩,⟨(R Z628 u69 69),Z1415,(R (R (R Z2301 u41 41) u61 61) u173 173),Z3382⟩,⟨(R u1 Z811 1),(R u27 Z1535 27),(R u57 Z2493 57),Z3866⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3994,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,Z1789,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,Z1269,(R u48 Z2013 48),Z3096⟩,⟨(R u70 Z668 70),(R (R Z1454 u61 61) u157 157),Z2337,Z3443⟩,⟨Z873,(R (R Z1586 u91 91) u127 127),(R (R Z2565 u58 58) u178 178),Z3912⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4016,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1099 70),Z1880,Z2785⟩,⟨⟨Z507,Z4116,Z507,Z507⟩,(R u27 Z1333 27),Z2117,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z704 7),Z1490,Z2374,Z3545⟩,⟨(R u27 Z903 27),Z1635,(R (R Z2619 u59 59) u179 179),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3957,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z973 u148 148),Z1699,Z2667⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4042,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),(R u70 Z1938 70),(R u120 Z2835 120)⟩,⟨⟨Z578,Z4153,Z578,Z578⟩,Z1386,Z2253,Z3323⟩,⟨Z771,Z1517,(R (R Z2429 u112 112) u127 127),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1035,Z1746,Z2706⟩,⟨⟨Z424,(R Z4078 u100 100),Z424,Z424⟩,(R u120 Z1202 120),(R u7 Z1976 7),(R u120 Z2902 120)⟩,⟨(R u6 Z638 6),Z1419,(R u105 Z2309 105),Z3388⟩,⟨(R (R Z840 u89 89) u113 113),(R u63 Z1543 63),(R u57 Z2502 57),Z3897⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3998,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1069 6),Z1806,Z2760⟩,⟨⟨Z468,Z4099,Z468,Z468⟩,(R (R Z1291 u58 58) u154 154),(R u120 Z2040 120),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u70 Z676 70),(R (R Z1477 u89 89) u125 125),(R u48 Z2342 48),Z3470⟩,⟨Z880,(R (R Z1610 u64 64) u160 160),Z2583,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4021,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1105,Z1890,(R u120 Z2790 120)⟩,⟨⟨Z527,Z4121,Z527,Z527⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R (R (R Z2142 u41 41) u58 58) u170 170),(R u63 Z3231 63)⟩,⟨(R u71 Z721 71),Z1494,(R Z2379 u112 112),Z3598⟩,⟨(R u27 Z916 27),Z1639,(R (R Z2641 u113 113) u123 123),Z3936⟩⟩⟩,⟨⟨⟨⟨Z35,Z3961,Z35,Z35⟩,Z979,Z1707,(R u120 Z2678 120)⟩,⟨⟨(R u1 Z370 1),Z4049,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R u70 Z1946 70),Z2844⟩,⟨⟨(R Z602 u5 5),Z4160,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,(R (R Z2271 u100 100) u112 112),Z3352⟩,⟨(R Z790 u112 112),Z1522,(R u48 Z2439 48),Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3984,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1043,Z1752,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z434,Z4083,Z434,Z434⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1991 71),(R u120 Z2908 120)⟩,⟨(R u6 Z647 6),(R Z1424 u91 91),(R Z2326 u125 125),Z3415⟩,⟨Z854,(R u63 Z1550 63),Z2511,Z3902⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4004,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1076 6),(R (R Z1824 u44 44) u164 164),Z2771⟩,⟨⟨(R u27 Z477 27),(R Z4104 u100 100),(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1295 u58 58) u154 154),(R u121 (R u105 Z2098 105) 121),Z3178⟩,⟨Z686,Z1481,Z2348,Z3495⟩,⟨Z889,Z1618,(R (R Z2592 u113 113) u122 122),Z3920⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4026,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1118 7),(R Z1901 u69 69),(R u120 Z2794 120)⟩,⟨⟨Z538,Z4127,Z538,Z538⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2154,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z730 71),Z1500,(R u48 Z2384 48),Z3632⟩,⟨Z937,(R u1 Z1653 1),(R Z2645 u123 123),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3948,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z951,(R u65 Z1679 65),Z2651⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4034,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),(R u6 Z1918 6),(R u63 Z2817 63)⟩,⟨⟨Z564,Z4135,Z564,Z564⟩,(R u27 Z1379 27),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u120 Z3308 120)⟩,⟨(R u48 Z749 48),Z1509,(R u63 Z2394 63),Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3968,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1001,Z1725,Z2688⟩,⟨⟨(R u65 Z396 65),Z4054,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1174,Z1952,(R u120 Z2890 120)⟩,⟨Z622,Z1412,(R (R (R Z2297 u41 41) u61 61) u173 173),Z3376⟩,⟨(R u1 Z800 1),Z1531,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3824⟩⟩,⟨⟨⟨Z164,(R Z3991 u100 100),Z164,Z164⟩,(R Z1054 u69 69),Z1769,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z450,(R Z4090 u100 100),Z450,Z450⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2003 71),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u70 Z661 70),(R (R Z1450 u61 61) u157 157),(R u48 Z2333 48),Z3427⟩,⟨Z866,(R (R Z1582 u91 91) u127 127),Z2560,Z3907⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4011,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1093 70),(R Z1874 u5 5),(R u120 Z2782 120)⟩,⟨⟨Z496,(R Z4111 u100 100),Z496,Z496⟩,(R Z1321 u122 122),(R u121 (R u105 Z2107 105) 121),Z3199⟩,⟨(R u7 Z700 7),Z1486,Z2363,Z3519⟩,⟨Z898,Z1627,(R (R Z2615 u59 59) u179 179),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,Z1695,Z2661⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4038,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1142 71),(R u6 Z1924 6),(R u63 Z2824 63)⟩,⟨⟨Z575,Z4148,Z575,Z575⟩,(R u27 Z1383 27),Z2201,Z3319⟩,⟨(R u48 Z758 48),Z1513,(R u63 Z2401 63),Z3690⟩⟩,⟨⟨⟨Z88,Z3974,Z88,Z88⟩,(R Z1025 u5 5),(R Z1742 u100 100),Z2701⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z4060,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u120 Z1196 120),(R u7 Z1968 7),(R u120 Z2898 120)⟩,⟨(R Z631 u69 69),Z1416,(R (R (R Z2302 u41 41) u61 61) u173 173),Z3384⟩,⟨(R u65 Z821 65),(R u63 Z1538 63),(R u57 Z2496 57),Z3868⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3995,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1063 6),(R Z1794 u100 100),Z2753⟩,⟨⟨Z460,Z4095,Z460,Z460⟩,Z1275,(R u48 Z2016 48),Z3097⟩,⟨(R u70 Z670 70),Z1462,Z2339,Z3445⟩,⟨Z875,Z1587,(R (R Z2566 u58 58) u178 178),Z3913⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4018,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),Z1881,Z2786⟩,⟨⟨Z513,Z4117,Z513,Z513⟩,(R u27 Z1334 27),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z706 7),Z1491,(R Z2376 u112 112),Z3546⟩,⟨Z905,Z1636,(R (R Z2620 u59 59) u179 179),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z975 u148 148),Z1701,(R u120 Z2674 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4043,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),(R u70 Z1940 70),(R u120 Z2836 120)⟩,⟨⟨Z579,Z4155,Z579,Z579⟩,Z1387,Z2259,Z3326⟩,⟨Z777,Z1518,(R (R Z2431 u112 112) u127 127),Z3773⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3981,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1037,Z1748,Z2707⟩,⟨⟨Z425,Z4079,Z425,Z425⟩,(R u120 Z1204 120),(R u7 Z1977 7),(R u120 Z2903 120)⟩,⟨(R u6 Z641 6),Z1420,Z2311,Z3390⟩,⟨Z845,(R u63 Z1544 63),(R u57 Z2503 57),Z3899⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4001,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1071 6),Z1812,Z2761⟩,⟨⟨Z469,Z4100,Z469,Z469⟩,(R (R Z1292 u58 58) u154 154),(R (R Z2059 u100 100) u112 112),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z677 70),(R Z1478 u125 125),(R u48 Z2343 48),Z3472⟩,⟨Z882,(R (R Z1612 u64 64) u160 160),(R (R Z2588 u113 113) u122 122),Z3917⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4022,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1110,Z1892,(R u120 Z2791 120)⟩,⟨⟨Z528,Z4123,Z528,Z528⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z723 71),Z1496,(R Z2381 u112 112),Z3602⟩,⟨Z921,(R u1 Z1644 1),(R (R Z2642 u113 113) u123 123),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3962,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z988,Z1710,(R u120 Z2680 120)⟩,⟨⟨(R u1 Z373 1),Z4050,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R u70 Z1947 70),Z2845⟩,⟨⟨Z609,Z4165,Z609,Z609⟩,Z1391,(R Z2273 u100 100),Z3353⟩,⟨(R Z791 u112 112),Z1523,(R u48 Z2450 48),Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3987,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1045,Z1754,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z437,Z4084,Z437,Z437⟩,(R u57 Z1223 57),(R u71 Z1994 71),(R u120 Z2909 120)⟩,⟨(R u6 Z648 6),(R Z1425 u91 91),Z2329,Z3417⟩,⟨Z856,(R u63 (R u27 Z1552 27) 63),Z2541,Z3903⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4005,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1077 6),(R (R Z1825 u44 44) u164 164),(R Z2776 u56 56)⟩,⟨⟨(R u27 Z480 27),(R Z4106 u100 100),(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2100 105) 121),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z691 7),Z1482,Z2354,Z3500⟩,⟨Z892,Z1620,(R Z2593 u122 122),Z3921⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4027,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1120 7),(R Z1903 u69 69),Z2796⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4129,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1375,Z2161,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨(R u71 Z732 71),Z1502,(R u63 (R u48 Z2385 48) 63),Z3633⟩,⟨(R Z945 u91 91),(R (R Z1661 u41 41) u161 161),(R (R Z2646 u113 113) u123 123),Z3944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457789 ok2457789)
