import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138548666662936) (lf 286739) (lf 286739)) (lf 12819226791) (lf 7449731143) (lf 140203773452495)) (node (node (lf 47832446984211) (lf 119861129461846) (lf 47832446984211) (lf 47832446984211)) (lf 12819325083) (lf 122060220711062) (lf 3449251)) (node (lf 12684894365) (lf 4765294659) (lf 140202699579599) (lf 3408183)) (node (lf 56628003266595) (lf 1035945575865442498) (lf 136355080093896) (lf 3375461))) (node (node (node (lf 1679533) (lf 102266661453876) (lf 1679533) (lf 1679533)) (lf 1532067) (lf 663631) (lf 24831082578)) (node (node (lf 1253401) (lf 138553766936676) (lf 1253401) (lf 1253401)) (lf 8389107757) (lf 1794139) (lf 3260687)) (node (lf 6375858207) (lf 55530236715075) (lf 7181492323) (lf 3424579)) (node (lf 10994520702001000833058) (lf 7969930299079227113608) (lf 130857723322570) (lf 3375473))) (node (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 6107586579) (lf 208915598770236)) (node (lf 1269787) (lf 4228341807) (lf 121510733455565) (lf 3424537)) (node (lf 270365) (lf 125907840344261) (lf 130307766132901) (lf 3162443)) (node (lf 3020251173) (lf 129207314784459) (lf 8389501005) (lf 3449251))) (node (node (node (lf 117108257235091) (lf 117661166649416) (lf 117108257235091) (lf 117108257235091)) (lf 136901614280857) (lf 120960574849172) (lf 17114833145)) (node (lf 981871590655615122) (lf 140200551833759) (lf 6376087583) (lf 3227943)) (node (lf 11476983971) (lf 56630687948871) (lf 13208364209366475784230) (lf 3424599)) (node (lf 3288719399) (lf 14832738507) (lf 8523735147) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 1523770) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 14966989007) (lf 1076488969238724782)) (node (node (lf 87421443301523) (lf 136353804124246) (lf 87421443301523) (lf 87421443301523)) (lf 1548349) (lf 136903762043081) (lf 3383707)) (node (lf 14832607389) (lf 5033746499) (lf 1144036915530088606) (lf 3522871)) (node (lf 1324114368627269666) (lf 1477224663142154248) (lf 61030076801099) (lf 3506533))) (node (node (node (lf 148439304618014) (lf 119858847760436) (lf 148439304618014) (lf 148439304618014)) (lf 169328817643556) (lf 663625) (lf 3080313)) (node (node (lf 1261025489527668744) (lf 138553901154406) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139100906021045) (lf 1558297154224209946) (lf 3178773)) (node (lf 14966595743) (lf 55530505183301) (lf 7181459491) (lf 3227973)) (node (lf 129204361732267) (lf 8560262142083443753096) (lf 130857655943338) (lf 3482023))) (node (node (node (lf 1237139) (lf 138550679928886) (lf 1237139) (lf 1237139)) (lf 170427993604118) (lf 186922681647172) (lf 139104060407996)) (node (lf 50031738740763) (lf 4228309023) (lf 139103053766813) (lf 3244315)) (node (lf 10805805208) (lf 1026932878649893058) (lf 129757943210148) (lf 3342667)) (node (lf 7315234853) (lf 129207314768067) (lf 130307900350637) (lf 3187075))) (node (node (node (lf 117108525703317) (lf 128656283091016) (lf 117108525703317) (lf 117108525703317)) (lf 136351858458776) (lf 1540282755446358086) (lf 2081016)) (node (lf 2214830107) (lf 1144019321196232862) (lf 8523604047) (lf 3244331)) (node (lf 55528894275619) (lf 118210990497987) (lf 130857454854342) (lf 3391835)) (node (lf 4228243499) (lf 15906513101) (lf 7449927759) (lf 1245208)))) (node (node (node (node (lf 17716936713) (lf 1785946) (lf 17716936713) (lf 17716936713)) (lf 1450156) (lf 16040714443) (lf 7449976881)) (node (node (lf 118209782161559) (lf 126458467762266) (lf 118209782161559) (lf 118209782161559)) (lf 8389107771) (lf 119311307448473) (lf 3195149)) (node (lf 2214846487) (lf 97322144410151951708749891) (lf 23623090256) (lf 3277117)) (node (lf 100067236438178) (lf 110514274869385) (lf 13355938164705535475754) (lf 3457383))) (node (node (node (lf 13825851550) (lf 136351522422836) (lf 13825851550) (lf 13825851550)) (lf 12416622757) (lf 5839167571) (lf 16712016057)) (node (node (lf 101715094446217) (lf 139653681234026) (lf 101715094446217) (lf 101715094446217)) (lf 139100905971869) (lf 122610379350171) (lf 3326229)) (node (lf 12819095703) (lf 11953940561512800755778) (lf 59930162520101) (lf 3227975)) (node (lf 129205167055019) (lf 58829979623499) (lf 7315742797) (lf 3424627))) (node (node (node (lf 46731190509587) (lf 117660227125306) (lf 46731190509587) (lf 46731190509587)) (lf 105015777091751) (lf 121510599237829) (lf 210015244501054)) (node (lf 102815008792731) (lf 34638576148527) (lf 995415378645057692) (lf 3359011)) (node (lf 6644080675) (lf 1630279) (lf 1892455) (lf 3342675)) (node (lf 15906218155) (lf 1679437) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 954848893111279762) (lf 117661971955796) (lf 954848893111279762) (lf 954848893111279762)) (lf 1414164371881812010) (lf 1540282755446259734) (lf 3195139)) (node (lf 4093911069) (lf 4228259873) (lf 69825364418639) (lf 3440943)) (node (lf 125905692565667) (lf 127008023060679) (lf 130857387475110) (lf 3375457)) (node (lf 7449600047) (lf 8707854109071898132676) (lf 69826438291535) (lf 109961363914776)))) (node (node (node (node (lf 630829) (lf 2031736) (lf 630829) (lf 630829)) (lf 1482899) (lf 8781650092566125297862) (lf 1657385143260282928)) (node (node (lf 819742003801809042) (lf 139652607492186) (lf 819742003801809042) (lf 819742003801809042)) (lf 68723570860061) (lf 977398781112287384) (lf 3326221)) (node (lf 4228112411) (lf 111063963566275) (lf 6913040483) (lf 3408193)) (node (lf 58827831877675) (lf 128107668906181) (lf 131407546245323) (lf 3441003))) (node (node (node (lf 5570207763) (lf 109963377180726) (lf 5570207763) (lf 5570207763)) (lf 12148056213) (lf 6107619411) (lf 2072701)) (node (lf 7969822190145161576596) (lf 1135011022429847708) (lf 122060556427418) (lf 3277079)) (node (lf 1318945) (lf 117111747289283) (lf 1603340847750594596) (lf 3424585)) (node (lf 1053944578930204834) (lf 12175328513094859710530) (lf 59930565189677) (lf 3252619))) (node (node (node (lf 46732801155093) (lf 136351925076026) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 120960776315076) (lf 17114718399)) (node (lf 120407194820755) (lf 140200551866551) (lf 1826911) (lf 3309861)) (node (lf 10699552938607316860963) (lf 56630687899719) (lf 1612349146651181126) (lf 3473749)) (node (lf 15906349229) (lf 7315497029) (lf 1135037413930401964) (lf 3539325))) (node (node (node (lf 30238247673875) (lf 128657088397396) (lf 30238247673875) (lf 30238247673875)) (lf 12819341499) (lf 122060287959238) (lf 3293443)) (node (lf 10537361557) (lf 1441185969645944864) (lf 140202699612375) (lf 3424565)) (node (lf 125355869642914) (lf 127008023109831) (lf 136904835899593) (lf 3490145)) (node (lf 16040468655) (lf 6376005711) (lf 131407411994831) (lf 125354526933016))))) (node (node (node (node (node (lf 548883) (lf 139648178307096) (lf 548883) (lf 548883)) (lf 16040452263) (lf 7449862223) (lf 140203773452463)) (node (node (lf 47832447049751) (lf 125358687682646) (lf 47832447049751) (lf 47832447049751)) (lf 105015911211163) (lf 119311441764553) (lf 3482023)) (node (lf 14832378013) (lf 5033730115) (lf 140202699579551) (lf 3424567)) (node (lf 56628540137507) (lf 1646665) (lf 136355080077512) (lf 3391845))) (node (node (node (lf 13691617436) (lf 109963242962996) (lf 13691617436) (lf 13691617436)) (lf 1532051) (lf 5436448841) (lf 2039929)) (node (node (lf 18143619768341) (lf 139653278580836) (lf 18143619768341) (lf 18143619768341)) (lf 68723570810925) (lf 52232909905947) (lf 3293455)) (node (lf 10805829787) (lf 46734412128323) (lf 6913024067) (lf 3490115)) (node (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 130857723322538) (lf 3408241))) (node (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 1396149973036613654) (lf 102157552558725185994768402) (lf 16980484317)) (node (lf 32437673631771) (lf 4228341791) (lf 139103053766869) (lf 3490073)) (node (lf 270361) (lf 125908377215173) (lf 128108474179749) (lf 3195211)) (node (lf 3288703013) (lf 120410416439491) (lf 8389500973) (lf 3473785))) (node (node (node (lf 117108525670547) (lf 119860189937736) (lf 117108525670547) (lf 117108525670547)) (lf 101717040857240) (lf 1761367) (lf 17047716088)) (node (lf 981886983818403986) (lf 860289795624386718) (lf 6376054863) (lf 3309863)) (node (lf 1368227) (lf 12027664488512367419458) (lf 131407277777095) (lf 3473751)) (node (lf 4228259887) (lf 15906480331) (lf 7449960527) (lf 3473791)))) (node (node (node (node (lf 1597603) (lf 1638472) (lf 1597603) (lf 1597603)) (lf 401455) (lf 16040730831) (lf 1144045712696787118)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 4094124085) (lf 119311441666201) (lf 3178761)) (node (lf 8117414157133615939732) (lf 5570617411) (lf 1144036915530023070) (lf 3359035)) (node (lf 127005338427555) (lf 1477224663142137864) (lf 61030076604459) (lf 3359079))) (node (node (node (lf 1433759) (lf 125356405981236) (lf 1433759) (lf 1433759)) (lf 169328817643540) (lf 14027440332) (lf 3080313)) (node (node (lf 101715094462613) (lf 139653412798566) (lf 101715094462613) (lf 101715094462613)) (lf 139100906021037) (lf 1558295504352788506) (lf 3195157)) (node (lf 10671579287) (lf 55531042054213) (lf 106993846205060452603936802) (lf 3342661)) (node (lf 129204227498147) (lf 1663051) (lf 1941613) (lf 3506545))) (node (node (node (lf 1269907) (lf 139650191573046) (lf 1269907) (lf 1269907)) (lf 1396149973036613654) (lf 186922681647124) (lf 2089087)) (node (lf 50031738707987) (lf 8523341879) (lf 139103053717709) (lf 3277083)) (node (lf 1335331) (lf 1026937276696404162) (lf 127558718357668) (lf 3391821)) (node (lf 7315365933) (lf 981897982156300482) (lf 139104127639757) (lf 3219847))) (node (node (node (lf 117110136316053) (lf 136352864600136) (lf 117110136316053) (lf 117110136316053)) (lf 1531963) (lf 12617996332616565440534) (lf 2064632)) (node (lf 1946378261) (lf 1144019320927797406) (lf 8523603999) (lf 3260715)) (node (lf 55528894341157) (lf 127007083520195) (lf 130857454854310) (lf 3490139)) (node (lf 7449468971) (lf 14832738501) (lf 7449927727) (lf 98966247473176)))) (node (node (node (node (lf 17717329929) (lf 1867876) (lf 17717329929) (lf 17717329929)) (lf 1499317) (lf 14966972615) (lf 7449747505)) (node (node (lf 118208171532435) (lf 128657491050586) (lf 118208171532435) (lf 118208171532435)) (lf 33539064504349) (lf 136903762026649) (lf 3244301)) (node (lf 4228128799) (lf 13356277955) (lf 23623090208) (lf 3277119)) (node (lf 126455515504802) (lf 128107668906183) (lf 109411845445267746617638954) (lf 3506535))) (node (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (lf 12416622741) (lf 6107603027) (lf 16711884985)) (node (node (lf 119309428007061) (lf 138555109113976) (lf 119309428007061) (lf 119309428007061)) (lf 851282596235411612) (lf 121510733373595) (lf 3162391)) (node (lf 14966579351) (lf 112713432342723) (lf 55531981545509) (lf 3342663)) (node (lf 129205167022243) (lf 58829979639883) (lf 7315742765) (lf 3473779))) (node (node (node (lf 46732801122323) (lf 125356808634426) (lf 46732801122323) (lf 46732801122323)) (lf 101717107859607) (lf 121510599237781) (lf 1720444884026638398)) (node (lf 120407194837147) (lf 34638576148511) (lf 1135028616763703452) (lf 3522851)) (node (lf 2886000675) (lf 47833655337027) (lf 61029808365639) (lf 3375445)) (node (lf 15906250925) (lf 5436448843) (lf 1135037413930598604) (lf 3441021))) (node (node (node (lf 954862087250813074) (lf 119860995244116) (lf 954862087250813074) (lf 954862087250813074)) (lf 1414164371881811994) (lf 12617996332616565440534) (lf 3219847)) (node (lf 4093878293) (lf 4094042145) (lf 69825364418591) (lf 3457327)) (node (lf 125906229436579) (lf 118211393151171) (lf 136904835916005) (lf 3408225)) (node (lf 91277957943850287122169894) (lf 1695823) (lf 69826438291503) (lf 116558433779736)))) (node (node (node (node (lf 147339658756124) (lf 2064508) (lf 147339658756124) (lf 147339658756124)) (lf 1532087) (lf 1712209) (lf 202317522141232)) (node (node (lf 963857191877664914) (lf 126459138850916) (lf 963857191877664914) (lf 963857191877664914)) (lf 4094074925) (lf 1117012018962530456) (lf 3162383)) (node (lf 6375596059) (lf 1613893) (lf 7181475939) (lf 3440961)) (node (lf 32438747488291) (lf 128106595131529) (lf 131407546245291) (lf 3457387))) (node (node (node (lf 1812127763) (lf 116560447045686) (lf 1812127763) (lf 1812127763)) (lf 103915996881045) (lf 5839151171) (lf 25502392428)) (node (lf 7969822186296669536392) (lf 1135011022027194524) (lf 999920078253801626) (lf 3326231)) (node (lf 2214846489) (lf 125907840311491) (lf 1603336999258325028) (lf 3457353)) (node (lf 1053944579064422562) (lf 12175328519692063703115) (lf 8389501029) (lf 3375481))) (node (node (node (lf 46732801187861) (lf 138550948364346) (lf 46732801187861) (lf 46732801187861)) (lf 855785096552431766) (lf 990910679573102740) (lf 17114587327)) (node (lf 120409073901723) (lf 140200551866543) (lf 6376087639) (lf 3326245)) (node (lf 11208532131) (lf 47834057990211) (lf 1612349146651181094) (lf 3490133)) (node (lf 8707709976289488486564) (lf 12249124497688531386436) (lf 1135037413527748780) (lf 3359103))) (node (node (node (lf 30238650343447) (lf 136353669906516) (lf 30238650343447) (lf 30238650343447)) (lf 12685107371) (lf 122060287959190) (lf 3326211)) (node (lf 12684861595) (lf 175926021586976) (lf 122610245099679) (lf 3473717)) (node (lf 125356406513826) (lf 963883583378350274) (lf 1117020816129425608) (lf 3514795)) (node (lf 11745452199) (lf 5302214727) (lf 131407411994799) (lf 126454038577176))))) (node (node (node (node (node (lf 141841429446674) (lf 1474612) (lf 141841429446674) (lf 141841429446674)) (lf 16040583343) (lf 14027448523) (lf 1144045712696983758)) (node (node (lf 10256632915856673923090) (lf 126458199326806) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12550758555) (lf 136903762043093) (lf 3514795)) (node (lf 12684861589) (lf 5570601027) (lf 1144036915530088654) (lf 3473719)) (node (lf 56628540203047) (lf 44535120453701) (lf 1925227) (lf 3424613))) (node (node (node (lf 385055) (lf 116560312827956) (lf 385055) (lf 385055)) (lf 837769598329962642) (lf 5436448841) (lf 3080313)) (node (node (lf 1261025489527685140) (lf 128658296356966) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 68723570810909) (lf 1558297154224275530) (lf 3326223)) (node (lf 10805829783) (lf 55531042021443) (lf 6913024035) (lf 3178821)) (node (lf 10994736881380318609451) (lf 8560262138234951729288) (lf 1071986469458493610) (lf 3441009))) (node (node (node (lf 1220755) (lf 128655075131446) (lf 1220755) (lf 1220755)) (lf 170428463505446) (lf 1744981) (lf 16980484285)) (node (lf 32437539397651) (lf 8523341883) (lf 121510733455517) (lf 3162395)) (node (lf 10805821596) (lf 125908377247941) (lf 130307497435301) (lf 3244363)) (node (lf 7315267629) (lf 129206509461699) (lf 139104127639781) (lf 3506553))) (node (node (node (lf 117110136283283) (lf 125357748158536) (lf 117110136283283) (lf 117110136283283)) (lf 136351858475188) (lf 52232641470535) (lf 17047716088)) (node (lf 981886983952621714) (lf 1144019321196298414) (lf 8523604055) (lf 3162411)) (node (lf 1400995) (lf 12027736546106405347394) (lf 131407277777063) (lf 3490135)) (node (lf 7449485359) (lf 14027432133) (lf 7449960495) (lf 3506559)))) (node (node (node (node (lf 13020446866) (lf 1736788) (lf 13020446866) (lf 13020446866)) (lf 401453) (lf 13893198023) (lf 1144045712428351662)) (node (node (lf 100615985504407) (lf 139652339056726) (lf 100615985504407) (lf 100615985504407)) (lf 4094124077) (lf 136903762043033) (lf 3227913)) (node (lf 1302559) (lf 6644359235) (lf 1144036915261587614) (lf 3391803)) (node (lf 127005875298467) (lf 119310502125765) (lf 58830516477995) (lf 3408231))) (node (node (node (lf 1695903) (lf 126455917625396) (lf 1695903) (lf 1695903)) (lf 169328347742228) (lf 14027440328) (lf 3080313)) (node (node (lf 101715094462601) (lf 136355146301546) (lf 101715094462601) (lf 101715094462601)) (lf 139100906021021) (lf 12765570287405265141786) (lf 3227925)) (node (lf 12819095707) (lf 55531042086981) (lf 1876069) (lf 3162439)) (node (lf 129205167038635) (lf 43435877294147) (lf 7315742821) (lf 3359091))) (node (node (node (lf 1220629) (lf 109963645616186) (lf 1220629) (lf 1220629)) (lf 12416639143) (lf 1531270608053633044) (lf 210015244632158)) (node (lf 10404224882845128286226) (lf 8523341871) (lf 139103053717661) (lf 3391773)) (node (lf 2617548835) (lf 1026937276964839618) (lf 129757741613220) (lf 3457357)) (node (lf 11611234469) (lf 1053955576194228418) (lf 139104127639725) (lf 3375485))) (node (node (node (lf 117110136348821) (lf 138551887888456) (lf 117110136348821) (lf 117110136348821)) (lf 33539064422427) (lf 1540282755446358038) (lf 3162371)) (node (lf 4093878299) (lf 9371806279240076607646) (lf 52232909938767) (lf 3309867)) (node (lf 1315079681447600162) (lf 118211393167559) (lf 127558852591782) (lf 3318163)) (node (lf 4228243495) (lf 15906480325) (lf 69826438324327) (lf 100065759117336)))) (node (node (node (node (lf 1245321) (lf 1884262) (lf 1245321) (lf 1245321)) (lf 1532085) (lf 16040714439) (lf 202317522370640)) (node (node (lf 118209782145171) (lf 136354072559706) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860085) (lf 136903761928345) (lf 3260685)) (node (lf 6375612447) (lf 13624713411) (lf 193520355377184) (lf 3350935)) (node (lf 1400875) (lf 128106595147913) (lf 13355938164705535279146) (lf 3359083))) (node (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (lf 12685058213) (lf 5704933443) (lf 136904835801273)) (node (node (lf 6789122479188201341064) (lf 139654620758136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1135011022429913260) (lf 122610245001371) (lf 3211543)) (node (lf 14966841503) (lf 117111478853827) (lf 59930162274341) (lf 3375433)) (node (lf 837765199746654370) (lf 58829979607107) (lf 68726792478821) (lf 3506547))) (node (node (node (lf 29139004497941) (lf 126456320278586) (lf 29139004497941) (lf 29139004497941)) (lf 12819292311) (lf 119311307415701) (lf 1720444884026638398)) (node (lf 120407060603027) (lf 69823216705591) (lf 1135028616763637916) (lf 3178789)) (node (lf 6644097059) (lf 47834058006599) (lf 61029808365607) (lf 3391829)) (node (lf 12684992677) (lf 5167996997) (lf 1135037413930598572) (lf 3473789))) (node (node (node (lf 954862087519248530) (lf 125358553464916) (lf 954862087519248530) (lf 954862087519248530)) (lf 1414163272302936090) (lf 122610110881991) (lf 3227907)) (node (lf 10478020867438799962132) (lf 175926021685296) (lf 105785658223678075989245982) (lf 3375413)) (node (lf 125906229502117) (lf 127007486173379) (lf 128108608659657) (lf 3440993)) (node (lf 11879702695) (lf 5436465227) (lf 110621361574202983892762670) (lf 117657945423896)))) (node (node (node (node (lf 1417373) (lf 2080894) (lf 1417373) (lf 1417373)) (lf 1499299) (lf 5436465229) (lf 202317387923504)) (node (node (lf 963870386017198226) (lf 128658162139236) (lf 963870386017198226) (lf 963870386017198226)) (lf 4094074909) (lf 1117012018962432152) (lf 3211535)) (node (lf 4228112407) (lf 42336097181763) (lf 6778806339) (lf 3522881)) (node (lf 58827831894059) (lf 128107668906121) (lf 130307900137643) (lf 3285391))) (node (node (node (lf 5570224147) (lf 117659958689846) (lf 5570224147) (lf 5570224147)) (lf 846777897163456660) (lf 5839151123) (lf 208915598770236)) (node (lf 7969822190145161576584) (lf 1564735) (lf 120960977551514) (lf 3375385)) (node (lf 270367) (lf 125908377182403) (lf 1603340847750348836) (lf 3490121)) (node (lf 1417261) (lf 120410282221763) (lf 7315693645) (lf 3408249))) (node (node (node (lf 10182836931263069331474) (lf 139650460008506) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 136901614297269) (lf 120960776315028) (lf 140203773386943)) (node (lf 120409073868947) (lf 140200551866527) (lf 6376087631) (lf 3162407)) (node (lf 11476967587) (lf 56630151012419) (lf 1612345298024710182) (lf 3359063)) (node (lf 1433647) (lf 14027432139) (lf 1957999) (lf 3383707))) (node (node (node (lf 47832447000599) (lf 138552693194836) (lf 47832447000599) (lf 47832447000599)) (lf 12685107355) (lf 118761685827734) (lf 3350935)) (node (lf 14832345243) (lf 175925887369248) (lf 140202699612367) (lf 3506485)) (node (lf 1368103) (lf 1035941177416278210) (lf 136355080093924) (lf 3539297)) (node (lf 12819226795) (lf 7449731147) (lf 140203773485263) (lf 128653061865496))))) (node (node (node (node (node (lf 1335443) (lf 1490998) (lf 1335443) (lf 1335443)) (lf 8781505959783715651750) (lf 14027448519) (lf 1144045712696983726)) (node (node (lf 10256777031044749778962) (lf 128657222615126) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 855787295844155546) (lf 119311441764505) (lf 3547567)) (node (lf 14832345237) (lf 6644342851) (lf 1004422578034032798) (lf 3506487)) (node (lf 1324087980348203042) (lf 1477224663142154308) (lf 61030211084387) (lf 3457381))) (node (node (node (lf 647215) (lf 117659824472116) (lf 647215) (lf 647215)) (lf 1482805) (lf 663629) (lf 3080313)) (node (node (lf 1261025489527685128) (lf 136354877866086) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 95509714816837451367415836) (lf 1558297154224275482) (lf 3522835)) (node (lf 12819112095) (lf 46734412161093) (lf 7181459523) (lf 3195205)) (node (lf 102816082665643) (lf 8560262142083443769480) (lf 129758144315562) (lf 3457393))) (node (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 170428463505430) (lf 46734814781461) (lf 16980353213)) (node (lf 50031738724379) (lf 4228309039) (lf 139103053766861) (lf 3195163)) (node (lf 10805821592) (lf 954875284611965122) (lf 129757943210180) (lf 3260747)) (node (lf 4094009381) (lf 129207314800843) (lf 130307900350669) (lf 3539321))) (node (node (node (lf 99516339658901) (lf 126457259802696) (lf 99516339658901) (lf 99516339658901)) (lf 136351858475160) (lf 52232641372183) (lf 2081020)) (node (lf 1286173) (lf 1144019321196298398) (lf 6376054815) (lf 3195179)) (node (lf 1351717) (lf 113812943986883) (lf 128108608413863) (lf 3359067)) (node (lf 3154468903) (lf 14832771277) (lf 8523735143) (lf 3539327)))) (node (node (node (node (lf 1122313) (lf 1753174) (lf 1122313) (lf 1122313)) (lf 1450158) (lf 14966972619) (lf 7449976913)) (node (node (lf 118208171548823) (lf 125358956118106) (lf 118208171548823) (lf 118208171548823)) (lf 4094124061) (lf 136903762026697) (lf 3178765)) (node (lf 2214846491) (lf 6644392003) (lf 6376005665) (lf 3522875)) (node (lf 127005875364007) (lf 128106595147973) (lf 13355938164705535475786) (lf 3424615))) (node (node (node (lf 1695919) (lf 128654940913716) (lf 1695919) (lf 1695919)) (lf 1387141674136010772) (lf 14027423944) (lf 16712016089)) (node (node (lf 119309428007063) (lf 138554169589866) (lf 119309428007063) (lf 119309428007063)) (lf 139100905971885) (lf 122610379350219) (lf 3277077)) (node (lf 14966579355) (lf 11953868503918762827842) (lf 59930162520133) (lf 3211591)) (node (lf 129204361715875) (lf 50033081294923) (lf 8389501035) (lf 3391859))) (node (node (node (lf 29138736029715) (lf 116560715481146) (lf 29138736029715) (lf 29138736029715)) (lf 12416639127) (lf 186922681532436) (lf 210015244632126)) (node (lf 10404368998033204142098) (lf 8523341855) (lf 1135028616763703500) (lf 3490077)) (node (lf 2885984291) (lf 1026937276964864197) (lf 1062977070777794724) (lf 3162451)) (node (lf 12684992683) (lf 1053962173398221003) (lf 139104127590605) (lf 3391869))) (node (node (node (lf 810733705035423890) (lf 139651399532616) (lf 810733705035423890) (lf 810733705035423890)) (lf 11584834534455803985946) (lf 1540278906820018198) (lf 3187075)) (node (lf 2214830101) (lf 4228358193) (lf 69825364451415) (lf 3326251)) (node (lf 1315106069726666786) (lf 127007486189767) (lf 1071984270166769830) (lf 3342687)) (node (lf 7449468967) (lf 15906611405) (lf 61030076833871) (lf 102264782405656)))) (node (node (node (node (lf 1638537) (lf 1917034) (lf 1638537) (lf 1638537)) (lf 1482915) (lf 16040845519) (lf 202317522370608)) (node (node (lf 118209782210711) (lf 138553095848026) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860077) (lf 1117012018962530504) (lf 3293453)) (node (lf 2080595991) (lf 13624729795) (lf 23622975520) (lf 3375425)) (node (lf 58827026571307) (lf 128107132035269) (lf 13355929156955920744490) (lf 3391851))) (node (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (lf 12685058197) (lf 5704933395) (lf 136904768684216)) (node (node (lf 7969714099905612644488) (lf 139654889193596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1135011022429913244) (lf 122060556427466) (lf 3227927)) (node (lf 8191210140627843104918) (lf 125907571876035) (lf 1603340847750594628) (lf 3408201)) (node (lf 1053937981860438178) (lf 12175256455500821782594) (lf 59930565189709) (lf 3539315))) (node (node (node (lf 46731190542357) (lf 128655343566906) (lf 46731190542357) (lf 46731190542357)) (lf 12282290327) (lf 121510330671253) (lf 17114718431)) (node (lf 120409073885339) (lf 96114251522628260181950494) (lf 1135028616360984732) (lf 3227941)) (node (lf 6644129827) (lf 56630151028807) (lf 61029808136231) (lf 3424597)) (node (lf 15906218149) (lf 5436448837) (lf 1067481769849749676) (lf 3506557))) (node (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (lf 1414164371814563866) (lf 122609976533143) (lf 3260675)) (node (lf 10805813403) (lf 175926021685280) (lf 122610245099727) (lf 3391797)) (node (lf 98967590576290) (lf 127008023044291) (lf 136904835915977) (lf 3473761)) (node (lf 12819243183) (lf 5436465223) (lf 140203773485287) (lf 119856968712216)))) (node (node (node (node (lf 1679517) (lf 100067638165556) (lf 1679517) (lf 1679517)) (lf 1499283) (lf 5436465225) (lf 811091)) (node (node (lf 963870386419851410) (lf 136354743648356) (lf 963870386419851410) (lf 963870386419851410)) (lf 8389107765) (lf 1117012018828214424) (lf 3244303)) (node (lf 6375596055) (lf 46734143692867) (lf 6778806307) (lf 3547567)) (node (lf 58827831861283) (lf 8560262142083443769540) (lf 131407411765419) (lf 3342703))) (node (node (node (lf 10109185061857406386195) (lf 119858981978166) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1499191) (lf 6107586627) (lf 25502392380)) (node (lf 7969822190145161560200) (lf 4228341815) (lf 122060489179290) (lf 3408153)) (node (lf 2214830105) (lf 117111747322053) (lf 130307766132933) (lf 3539273)) (node (lf 3288703019) (lf 129206375243971) (lf 7315693613) (lf 3424633))) (node (node (node (lf 10182981046451145187346) (lf 116561655005256) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 136901614297241) (lf 118761551593620) (lf 140203706269886)) (node (lf 837756402579759250) (lf 140200551833775) (lf 8523604059) (lf 3211559)) (node (lf 1351843) (lf 56630687883331) (lf 1612349146650951718) (lf 3408215)) (node (lf 3288719403) (lf 13758980293) (lf 7449960551) (lf 3408255))) (node (node (node (lf 47830836371475) (lf 139652204838996) (lf 47830836371475) (lf 47830836371475)) (lf 12819325099) (lf 999917878962077846) (lf 3416479)) (node (lf 10805813397) (lf 1597507) (lf 140202699612319) (lf 3359031)) (node (lf 30239724199971) (lf 1035945575865450695) (lf 128108541542600) (lf 3309923)) (node (lf 16040452267) (lf 6375989319) (lf 140203773485231) (lf 136349643374616))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a7618d8a9b8c4a27142244a9986b2295c53b8468929f16042a3475b8eb6253c1154a97858a193a54ac5e706b226cc3264a9380fa29141658a4d048d2a46123890b04891a7e34f8028951f0d642374a8d89b61a02545c77514ad260e4c385128f7f18b43df84290286260a544c5170ef31dec3bc4a87950211ea542c5af0c75245e00480dd14611f3e48b85908cff19fc3e7496792ce1902541c2f1150301dc1234a7f879223b414284be8f9f1f3c31d4a7d8a8e158c18c499d933a08a253dc143148a29dc2894a79852a18fa53bc75d0ee129d649887cc8fb718543ed8a738fba1e82538c06b017d29be4df863e94db26fc3264a6b8a2629a631f8a6792ca1dca532c25f0179298e2ef85210ab129860268a6093ab02444ea4a618636117a52fc5ab0a6d1a0652b86810c4929761b8857709120e9a52dc4890c6d29660a1851294af10a42884a55859626d4529c24514a31f84381c7c10e0527ae3f0878f8f821e3a315c9eb0c55293e1458272949b1d943bd870694971d7c3e887ae91fb10c41ac832b08d223f42244a49828618a428986818d021efa523c75d0f75291603e846c948710c42244a418bc2193251fc351074528f6218844a947723143c24a39831a15c251bc143135128d64c386529467146c29c4a31879a12fa517c2c5145b050c17b4a2b921a08ba38ec9430a711a1e343871c94530f3425e4a278bda1562512c5e11447139432647ad8ea61a2634487ad0c41230e4618784944310a430a4a1f8852187250ec3290a6d286e21d866e9433050c0524a1780fa285615f8246942716d431e4a118b6a18ea507c435086e23a22dbc51b0b6e0cb429b46ff8dfe1f7435e4a0d8a36282e2d685369413001436f86718f9619c2503c055027e0292348c691005128160e38a0383860bd2472c01b11ca1b72500c1c703860bf24ffc07d049127f64d3838691bb0d6421486150f421f7446e496f80b225ba4fdc28b05ed27e603b848093ef0a2c114468f8d1e006a4fac67f0f9e26da4f9c43113e3016422549ef865614da477c67f0f9e2342337c66f11dd27b61ac846893d71f14342844a93d3016411549e7865614dc3ac844893cb06640cf84a7094a031c06583b1876a0ec44744653858a194a3a0c7c90e810ade18a83df06990ad615b801d0569278e024809893c3062c2b549df87d60d1a4eec3eb0699276e446848510fd276625f84b70902011c26480de91ef132447b49d786de15a24eac48708f9274e4be86248e771ea439d49d18b56151a4e7c17d0ae1273626d851293970d442b849c982fa09124e3c2d5131d27164a587bc93870d0c22f49c18c7626fe4a487cc937b123431b49bb8a8e190c22c49b989ca26d24dbc29f0c7d26d61658650936724dc23447618f821d823aec7dd0eb926c64988780935f04e405e47138d421e7438949ad8a421a961ac85588cfb00a433e86a493570a5413949a9885214524d3c78b0fba1cd23aac7550fa21dca4d2c31306f917c62f8864c9347097431b49a1828602a24cfc9490f0126764cc863e93370d0c2a3499991861be24cbc8c30ead26562f389938a3215624c8c5190bce156a4c7c4e50ca126361b885689317144c4c4c64d130f25243b84985840200c24c1c5170d031a043ba48fb91f61f6a4c0c7190def1f4437b47838fa21e0a361c77b0d8525fe37f87dd0e2d25f634087be8d8b1f24362497b8ca2100c327469d8052033c34e86c78f961b1a4bcc5bb125925de1e484bc92eb11a4200864c92e708ec2a649718f861e442ad496f886211324b6c2910c7d25ae27b83c7097d25a62e8802292cf1ef44b2c7d10f9d258e33f87cf0c7d2586242863692bf238437a495d89be19424adc4d908f5256627d848092af17742b549558eaa19fc4a9c7bd0c511e1e31587bd0fa21bdc11646858d0a1d6a3acc7870f521d624a8c75b129f1dec37e494d8e6e252e3e8875492931f743ed494792621eea4a2c53b1287243c315494189f2120249fc3570ab11b863dc86e08e171a24385493d86e224d249dc35112691cf6342873c92730d8423484030ab124de3b087c10fc11cc63dc873089db10e4276836108d124d6241847c921b18ac48686f68dd71b2c3ce86ea92670a5411449318fba1e2a497c32b0a7524b628c85389257042426a83e107de169a494c48508f5249e0ef81a0924b1d043e487249247152c2a483ed068d248620a8914923f1054018491d836616a248dc51b0b5a164248cc51b0b6a163a48bc7cd0f2b1f743ca4915840a00c2489c27d097124460d38286921f1e0c486c7d10f79242e041808111952426122855b0e0b1c143c8c7a90f21241e11481670a99241616e85030cbd240e06e84b88d071a0c3c3490180fa091a47fc32b089123f63ae88fb8d121d4a47cc1770a99239e002816b11cd23de263802291eb0ab446d48f387c6008a348c69d0ce7006c339869091e3177c2ad48ef8cda0012476c3c90b4d23ae02d88e9800a239e00d866d11cb1f2434748e38c5609143dd88e18fba1bfa46fc7bb0c4923763c5855891b717342e5802291b30f1c46bc4fd096d235616a864e91a716ec468c29f0c79233e1b8847886cf0d9c466c3c30631232e0c181851193001401486710f961a72463c69d0051231631d88c38d021f4a460c3150b4122fe048847c917b0cf422f48bb80d6117a45cc0f90045) (ReplayFast.packedGroup 6 0x2eee2188a94977324dc3264bb78d0e1f9a5dac5730af2219a5d9c22b04e628b417b80e9006e043c5d8c0cf00be1ab43644baf85aa091a5d6c5210bda2eae3a587df0c992ea620a837a974f15cc2b44ba5867a0c625d1c5b30ce52e8628d874a973f017c33b86ae973b032c4744b9b8d5a1a4a5ccc5190a3621542fb8856972f1de42348b870a212e561988b93800a1caa5c3c30d07ee112c2248053070a0f5c5c34b918a32146c43b85f710f12e3e38f879513ca16425c6c6750d912e2e088803b01d203325c4c5190a3e2dfa5c3c3310e4a1cb4337852506c91ade35b869e970b08740c94b83968e2e063a587de96fb147c28e8519089228f4195805316f92dfe1fd8b7d86ca00143994b7b865a11225bcc3b90e8b19d43a24b7790e6136c4384b758d8e231a5b9c43908d9226644c84df09ca220244cc88d09b622625b8c1a90b492dbe22f831308f92db62808503006110262048413074d2dae15f829105e92da621384210d212d9e42b82bf04e52d9603e847096c721142da884096c3062c2b84b5f805e103c5aec5a903a206d25adc413081e0c625acc7fb15e21fc2216c40908592d5e209838096972d2c5aac2c50ca12d3e5a788b10b6a228a5a9c5df0b1d2d4609780de969f22c45a488a2969b2b8c2da8536969726d441b4b498a3614da3e8c79d0fa12d1e16a8650968b141420b850b005604cc306856308f91426015850c8a0b14240168504968704cc04d4b41866a0e8259fc133013d05e611e821702f12cf62d785bb11391f7606f84bc8fa30cf41e484610b42074425e85c711711f2e3fb807d107d1f260058165079616a23e0c7b909aa11623dcc45f020e11623cec4c10f391ede18a83390f5d1ed653c863b0b7620aa3d9c9990c791ec600f80de8f5f16840e885da8e2b057438a47a98fd6097c40f479d895e13140e880228eff0f241e084af069211623bdc48f0edb15dc31b476b892218dc0488af5126a02ec1c8845e8ed308743b3c21f00191d9619e875187920c623a7c48f0e9b15e431b41d18b4207442d44715839a05da00dc7150035001638a80048ddf1c5437746db8e2a1b6a35dc7150d751ac638a86b080531db401446798eda19e234ac79d0d2919ee3ce867a8cef1e7433b47478f3a1d1a33ac7b90ce91b5e3dc86d68d6f1ee435b46ad8f721ab2346c7b90d191d0e3e587428dcf1f2c37346ab8f961aaa221c7c908851b963e486e48dbb1f2436e46b38f921aca369c7c10da50c463e083108e971f443d746cd8fa21b3207ac7d101e91c8e3e887688e1b1f4438646a18fba1a8238fc7dd0ecd056638f8158807f1c7c01f470f8e3e1c3a353c77b0d4d1a663bd86988e431dec3b546f38ef61d921edc7a907b507ce3d481f28c431edc31046f18f6a1882369c7b10c411b463d986208a571dfc29544438e9e110a367c75108850f6e3a683da8d9b1d2c1ed43118e420c42353c723062107ce37981f28d471bc40f941598da60562350c6d102b103d636680f48d331b3c07a403f8d4e00fa014c6a300511a56350802880371a6400d46938d26006a33dc6950035001633d80048cf319e400246778cee001233ac675000926c628c89b095df14645774b3b8bbe26b259cc57914b5249e0df892695c30f7c5704b378a32148c292866d800a05bc33687c90da92cd608484d700420aea599c3c70b4d2cc61bc8570965f29443274b2d878e17e42d0479b8f521e6a595c2290df31f0437c4b2989de21ca3cbc7d10f2d2c9e2e385a107be151a4b3c9670c511a6e34d8028854b0a9431f41ef83e207bc122469780361db434b4b2589de10e42344b238c3e14da590c9d30f492c7e2d7863c963b146443a47138e2600a2338c67100091ca63dc87289637078c0f082448e4f1f2c3934b198b5a21e258bc04301f201d258ac07d0fe52c4e49b8a449623177432f4b0f830614942ad4b0d8bda1932585c36908f12c2627c865e928f251c3124b0196021562583c31b08360e82539c6150f1729cc3c54b05878a0c62581c43910e52c0630f846e95ff25943d145d580521a6c34545d38ba600842ea472d8f921cb257ec2d504e52bee00f801d0bad0b9e098813512510b96173802b05c91f6e3ed88d495f31334265802295ef007c01082b295eb097c0488af5017a0e5423e4af581fe2bce0a2812908f52bc621485df0b5e1852577c627128e1572576c29110ad2bae15f82448f5f1ebc31049098a42242247fc43311fd2ba6242845c95cf0024572c00b04492b8e28c851b1149292e3108a4b14891a6e3e4869a95c30c541e649b18ab226c429b4adf8c42292c2344add853608a256dc029010a1a843ce86b895b30af432f475988921d6429d4ad786560e1c4a68448947728ec29b4ac58a322b142ac4ad58b762b523abc7c10ead2b561958ad388922316462875695a31854567c67f0f451e163e087848d831f043604acd84c618da560cac1136d2b2e14f8059159326dc563c7d30f821be41154ac594ea18ea39cc7c10e712b0e24188ce95831f4c55fc703048d1c2638f8708957b00240238a3095771dd45554ab98096037a55bc5df0ab12ad610f80de956700241bb809909012ac628c85bb13dd2abe2dd863a955b10a4555c1430a2d2aa623485590ec71e443b14aa7932a27ac3284aa58ae615aa551c37708f11e9e3d487a695430d6454fc429070d)) (q (ReplayFast.packedGroup 6 0x16ec5674cdb8bce14642dd8615070a28ea0f1c5e70b7607b40f189910f16185a4a8c295045625442254cd98a02180432f4cd782560262124c24703da0922027c04f0455335614f8b2a91e314844784cd3867e25ea668c43b0ce1333e23e84131349333620a89a4999713bc4414cc98866129a663c059121933160a781c10345330e0298674998316ec30a4cbf8f9a1c7c2524cbd8e1e1f6265dc0cb018e017a65cc20b05e932de28d86d2996b10c44064cb3871e0c4c1a44cb1862e10341bd4ca58f1e1d846524caf8c9a29042f388a4995b28344cf8a4099571a0c36849698b9e25a2654c327070d329e290874a994b0d64651c5590c3e11a25f6cbed118d328614b8c9f8b8618f264ec7610eae2fdc0518a3c99371d5c3b08779147a30f45fb4c9994ce18ea08dc11b1009325e0a182fa992b16fc30b4c938b8a15d4632cc650b45324618a83df0691323e25c8c8d98961182645c6390ccd32266198a788237046c40e4c8786b20e1a642c0771429320e34686929903130c22c4c7f8286017a63ec6870ef913a6274838698df144408a851698af109c1ec8614986f149c33a4c23809a24321a9c353135d2ece0a0851297630d0c4bdc48308b11b1e01a8086854b121c22e41eb898611720c9c4950e99046e0c98295054a203453c87d30f9a1be43858949058a30dc13982710ca225ec327811b03d6231c3638c2296f310a440549998a9215342bc834689d7266453c42a583260a542228b7909be13ac1628bb3054a29e43e987cd0df21c2c1158bb104e52ece53c87d90d0e30fa5bcc445058a30dc5d98650935f10ec234495b94ae299c53c469d94f2299c28844e98eba1cd21d6c5730c6d064e334881b058a0a2c0c9880d075a136426f84e909ca203c4c087e9091a309423d880700ee256c12386f70e1a1c245f8869d0fce193a1d6c28b058a19443ef870d0e4609c40ca83ad102210cc25289e50756205c2d385c516f2204a1d6c4a107591dae05d80bd01fe05121d6c28b058a19443ef870d04e21f9c34387e10df208a45fa81c10759064e334881b04d6064c26c84df09ca204440784c3090a24a425c845d0256011c625806901bd064e2228669058a19443f087df0fca1f9c37c87610ef21a1c62d87e9092631f44088c6f100e097c3b58017101610a44d7880f17aa064c048847d05ce315a637c28b058a1c3413980cb018e09c452a82290456079c0a981c118dd1dae249825f0eda1d343b588151026203c28c84390e9531f622284a1176531ee1a88c79886211a263bc577131931d639783628edb12543b64a65812212345324c738b4231c632184b6919f122446749af887211b428a8077135d31be02f86a90dca19bc5e881a298db005c05f4c6b891e30aa627cc4f096d1ab6356805e98d31534633c7150b4d319638a854898c7016c51e4c6186ee003262fc4270a2131763f3868718b70b1462cc28b1459315e209850a98ab10942d8861498a7031c2534c51989612f2627c12f097931360c78570989703e4021806e989303e42304c478e1a1c62622c57513191a76115827304e2014c08d869c9887171432446b798421ada620c5c50a9930fe1488a2c987b028c28941938122096c10e821f0326003261bc4df186d26fe4df86509877045c01d80ce9873048427188c6921b24341154beb8df61cec1c342a5852a0a943e987cd0df21c2c5f54c378ca21f7c61ac96514f12e6e5cd805e98671f5c618c7790a2530be01a843d08d930b641d87f3184a21c2615c34308b130a621e803b08d9309e19e8458984b12345e94c2397e208ac02980ce984310dc029844a92eb1e4436844f189e225d260fc40108d117c627889b30be130762f3882c9837147c28e8670983313945fb4c17886a10dc3384c15974e0ddc49143238d361a7c33a83230d1d304e0b081b492b71c043ef82470ca201dc4ad498185162602608c4311119303e15f884a981b1d6c51e4c0b86f200c2602c6290f7a252c6024c09860e1d2a603c69b0d1e0cb42274c058d361a7c34783230cea300e21b80530c550c8e21a832308911ade12381ef0d6e021a600c05308991bae06786eb03452ffe28d888697fb12241d44bfb886a149c369498180b228b44c0822a97f306ac2d143ad858a0eb43284bf7886211b25fac28b17db04f417b46cd80fa1fa21d6c7e10df22fc43ef870d058a0a2c5f6827304e208a41158037029e033c36486cb0dae19d433d816f064a0eb42de84270d992fce21886d297e30a4c5f7c05b04552fb63f386870fbe1c343f086f9058a0a2c139827104560bd401b80cf03be2dd25f5c22b01d609ca5f4c56b1793152c2a3815b17912f9e2e4854c97cb16f4213861497671f9c34387df0e1a1f8437c82c505162eca34ec1eb0d392ec601b8bb097c7103c5704b7988661f843ef87e50eae1b4c39187790892147428f851b094e1294288832d01960fd45bc4be18a4a23225efc70f0fcd064e23e847b06ee0dcc285802b03252f7621a84370cdd2f6e26c807712512f66220867497af10a42f0861497ab121c5e9c09108f52f462938bcf887e1d2a5e6c16713ed108e21185109797152c2a38bc983ae05da5e3c72d0e492f162148868978710a45da4b9788621f843f287570ec22e5c3694bc18ef214424c4c5e71312295a35cc6770d712efe0c8800b02b6248a5deca7714ad) (ReplayFast.packedGroup 6 0x10141ee842a9c7b0adc25f84b71c7703f41f584d692eb25d45314d0b8286342c4f84e3988622b7c310836106be1c245484e3780fa01640a189010dfe029271ac5ab0b422cf260ac20300612e1e56587f496fb2b2c3fd4b4d8c3e2e1a519c43116f9181e2b98c148c0b16145a645b98b7228ca269c605005e181a267c4cf003e134a719c64b02353816113811a982b311460a4dd18a3637425bfc30916fd2e261878b8896bf105c5af4a278a42289a4f7c51b13dd33761818cdc982707ec6094d9b881a38120aec15d1b35335e0238cd69c632b5441c49d793ae00c2717cde10ad538b612f819285ab0b54122473589ca0d641c38ca30e6938ae2148ce49c531234713c2610c6d29ce21485df14e62cea5f4c57517d1326e3e98c9b0fad389614a87b29c4727d43af4e2189b6129270fc2950c7923be47787a29bcf14646f34e1d88622b5233dc2a90c910a9e33d82a686bb0d742ac45d58baa004270dc49108b9386603b89409647252c3c18b229c2f14d41174b239646112270ac32b14751e7e28f814d0a7117d63cf85f49c27002c1bd4a099412061a708c5ad0c2d184628d86109c1f00240374e0d93d61952705c5190ab538262df868e9c0f137c4da4e05862e0df23dbc33d0f6d2c061ac8b009c0710c454d4e01864e11226d8c20b1b61307e2e1820d0c2d2e165c2825a8807100c60f44f18eba25242784dff8fc21f7c3ab89651bae11226b5c31b13a1265e02c89b7132e35aa1fcc3f9080618526fec2cb120137ee1e484b69bf3160c2b446118b5a1c7217cc61105f137de2d586110c920a2417a4947928e2cea6fac9470ab137ce4aa8d6a947716ec51d4ad38b5e2b4a5e0cbc10fc937c66ba82f69bdf050c4c14ded81ba12f26f5caf10f4625945424de988520cac30a8ce10a6d379e1958a3a9bcb1d2c38089009bc710e45c08d849bc3058c0c84ddf918e0a843394ddd86f615a26edc31b0a8d376605f80bd0082027a6ebc31b13a218ea6eac06b08b9374e1d38ce7075137462d6858e9b9f041c4ef800900e11e7e33e879e9b9b08846e5c2230019328e498875d1945372613080149b8f035c0854dc58e421f924f7c5ad13dd370e27d80d90971370624284589b7f0fbc084802297b310fc5ec41198e461294664865107fa046401b81f1118e306c3a54dbd82660262298c531045133e667c84b89b77016c5d9875514791d1e1dc87470d9536e62138d989b6f04140374db58bbe20ba6d9c39913bd36c61068690935f0c044d74daf821203f41434d039a0628f26d6c3ed0691250e4a18a0c956f14841ac89fd156d36ae3178bca9b5313bc3264da78a3635026d2c49100dd368e24880b69b430f7c1e54d9f81f6037a6cec1bb03b5366e0e681b489e717dc2b842cf89e60b3c32a4d9989ca1442473c32d064a239a6cbc46f07fe11b24e2c07d014924ce4e2844c89d713ac4994d298bf634a26cac7d311a1364e1ac8d918872136c2344713853e08a216bc71305ad363e02c8d6a9b1310e46c44d8d8bda193a190c3210a3a14ea6c5c41b07453626277846c9b0f082c5b44d8589de19426c1c29f1a39360621c84db08d935fe218874a9afb12dc6bdc4170b4135e62fe84fd0cbd35de0a18059014935d64b287189ae307b46b84d73829a08a2472c8e5030d35c60f082f4886f10dc3a54d6f80fa2fda6b6c9630e3135ae219844a9ad310a430d4d678c6602d26b2c35b1ac728240c44a038536280c1144d61853a05044e94af395e602da6afc48708bd357664180109ab7099405a4d59836216a26abc20505d5355614f82f49aa70b24041824697df0a745f749fb857e27ea6a8c5e10c9d353e092809e9a9b136c522475b80b21d6c4f94d4b8fa626da6a4c8e10ee1351e2f0891a948f06442b847118c52291c237467b8cf61c424afc24712be08aa6a2c303076d254621989509a87020c236495180b225426a0c6270d121eea4b8c9710c4d2fd61618bf481e30bec07882f49a7f0f5c5214d3d9a7a0bdc0778a3c9a7b03cc51e4d3b891611ea69cc7c50ef21f0c3d3861b05e2145a69bc169045934d609e85129a67082c0f786169a630a4431e4d2f89b6295a4b3c29512cd34b621485169a57014c1154add82d62b72694c1b10b45349e26184609a4b0b2c1224d2392961d2c2978448827f04fc28b4d21826a04bc1434d1f80ee04e405a4d1d8286274e17b89d30e35346e5ee8d198daa05b268bc0bf0176023c0a24d158a3a147c3374d13853e08aa3d9c7b30455344605f80bb024a051254cc4311531343e4c38a569a1b050c4f98d0b8eaa144a684c57706f5341e0a1829f0a2e299c3204d059932295a681cc2102d605a402d8d01865a0c944744cff8d121f3267ec145024633d425c4cfb8272144a67cc40f097933de09682e298fb31f417b4cf582520512519c16b146533ce2e485c7004533c64d3838899df0d7c1b088c8855f0abc158802299db1c243104ceb81ae12f2674c43100b21d6c2264ce786260e02672cb210c29338e0f38153034133863c187a299bf091c12482c90d3533761ea832e995732ac29b4acf8a3e1b4a473c16911cd078e28f874a824316ec28c85e719ba193c09085590f1a1e3c4b287a50c7a0bbc30b41218bce337432683ff159e193c0f181210a3216ec33e873314760ffc18084e506c533762dd89c099b7121423c4acf99b6))) (q (q (ReplayFast.packedGroup 6 0x1f7611087dc9cfb136479a881d102619443f087850a6e2cf448ac5ad115d1f767ae8f7507360e6418d87dd0aea15e448a8ae11e5200c409a8f291cfa00c27bcc6510c9e179c7a04f7390b2213c66387ee9e5308140fe85a2922b0af47b984b709b224542d08217043a12f406080fb01ee19247948f77903a19443f0897d0c4e38cc42c4f29826a0af427c82651bb2206c4028f291e4a3d4c38689aa8fbb002c1a682b71ee2007c3ee4f7580160d1c00f83df1ee71f747b8c135025a12ea3eec0070fb93dbe08d885d10a6048442a4f6d81f2037a7b5c11b109a217442888551e72215a7b4c82d104e20d47468f609ecf0e6422e4f65914228344574ab788522ada7b1cb3b0f162bc27b0c82d104e20bc59d88229ebf058c2b84f5d844200bc0168f5c926724cc3124f5d843a0b8a7adc0bb017a03fc03a4f598a42156a7abc855105a31643fd4f299e6618943de874b1e523d5643c852110ed3d4e4288431109d3d461cc8f4f871e11e27a6c8b5116e18944878b4e9e97193c44e85ed11353cee79d886c9e933cd459e8ce1195e1f843c2878f1e8f14dc44e888311362cec4324ce190de22c44558b4f19c22bc27a2cf4102423d0e27288829e8313944424f3f841e076a79ec359110d3cee45b888b115e22a479cce8d16753cde5ac87fc9e6b2b8c44e852111353cce4568ad310f53cc627288889e5f1e0434189490f8618944568d5111693cb656587f89e5722dc4578cad11413ca654d8ad311593c9e4418a0d110d3c9638087bd0c4a211c3ff890111113c8e10a8c4a9e43232c1224f1f8256011c04f42d38b5a146c65542d185a20b4c46349758a4225d2202c92f1842113c20284489e3b33e457084bc9847308c2304f1b9486112421988809e3317dc32f4f178432003235ec7950d793c5610c821718c135ae3d3873b0c2a35ac1c34f13890e3752788c47908f60de404780309abb05040a18d5c9e1f01ac6af4e639cc60bea590cb21143d2e760638b9c9e1b08040c84f0b8aea3a3a784c18d04b3140c28086570062087c0c7821d18c215c20c6c21f031a197c77e821d18c212020c6c2df05c219640c68c0b001a3c0412c85709e0f0a5470f8f05997a09ca73dc4831cf53c0e17080309df7117c3dc806e9de33bc42818efa9e0300c41b98ee69d73180475c4eff85c2023412d4efd812e3baa77dcef10a0200c277cc29f05ed3bde39886929deb0ddc2b84ef386322d6c1e74915882e04d448a4ef1812a12022fdc5fb0bf200c2777c6d70d252cc61e48e94831b06340188601166135b61488d6d187d3bb62fe865e9dd7180430180309dd3005c05e4ee796da1202772c017092e02ea771c0b501ee051273bc2d90cbd079e0a681e7038239da770c2191dbf085c0064ca99a7e32a2388c4310e213b765748dc1020a0fb40114edb897212dc06b83c1004539de0c48e7702dd27d6165855513e93b6612f801493eb193c4fa87de9daf0b7c7434ed58b8e15cc5d3856b018a05842d44ba98ad62ea42b64ed3802a0e82768c1af00613b3e31387bd0dee27da766c5710ad615d41bd4ecb8a4235024ebc57513ad3b263248ec7855a3b1615580229d870b2c41e49458a36284c2da87ce8f53124422c833f08ba22e40de8ebf066a0034615882b00d20c6c05080c11042038c06f8b51005a00ac25b8ae111b606ac32485a3051217744a288310cc2183441a877b152e1ea43ef870d15f925162ee814b1c6620d42fb882d043a146440f8625128a0afc3e1816d13a61e9c36c814117ca1a5a760c2831d213afe0308e1a9d7b10c46a04ebb82d624b40e582289d730dbc2b74eb7898a13040114eb580d63ace081845c81871a4c061869e9cd313f47344eb18b6a379a382ca630e0a091a757c1d903ae08f2756cd751a613aae09e84e718653aa62bb83a3073e125400a4ea791b6168a752c4790902122c04c4ea395fe1852750c4111d3f12fc4a084b71d3b03f47264e9b8082026274cc56d0ad2080c0c844e989d211ba706c5e71c1a264274bc2cb0ca93a562d385a103fe06d264ac20d19293a4e15f8a909d2307f40da4e8f868630ac2a3854b0f720fbc0eb80229d1b1e443f185e714453a2e2728a948ec70d6459d876308e103162068317079500fe339867100a2031401f4e8984420032743c6030cbd39360958e4c9d0b16bc4174e83826a39f2740c291104139fe2ba856a9cfb04b425c4e7b86da11e273cc4210c2939de36e86d49ceb0b8416f80309ce714842c742a18542083417a4425884a0ca41c34e71865628ec30f8ad4811302240064e6f863628ea736c0d91cd708740064a6d94da18ea734c4ff0061399e2188433104e13e44144e6594ae2c8c3b94e63827a2da260bc4891b351a660c7856a853328443ea879b123624643e6871f0f4e1f4c3c287d70b6a146c51d85b70a72185430b8325029e070421081df16d2231c3738743182e19c449383b70196014462982990a1e1a624d8c359136139861f083cc9cbf136c2884e5d8a32396e2dd8e598862395e67f863a9cab04c41714e53897e12dc07e80de9ca3007426b4e4f8b76214a726c04701bd392e40f87eb1042392615f8c3e9c8f26dc4154e4590ce2a7e1958a9e9c8720944168ab1104538fe71f88769c83146429b4e3f96fa20b26dacdb51059101621a816911d50f9e1ee84bf096e03f41f384d687bb) (ReplayFast.packedGroup 6 0x400c8028f2b1e9a3cbc2728f269f9b0c542d38f2911820a0c25f81351f990e5e1cb8ff906260c541728fd70cd20b6c01884fd0fb93f267e28fc910ea283443c4fc99f8a3c9c7e48e03141a22b2802cfd508f1400e16d803109fa180420c50018a6e1e0c3d186169fff0b6c27e80309ffb0a0425f4ffb835a169a7ebc1351fad2ffe5ff88829ff337341724fe9842a08840bd4fa185b6083c6d94f7f89f211e27a7c5af10893cce4db8fee9b6709fc13c81da85db13e47a742e990363ccc31287bd12ca2a1440b42e58f620bb479482e91b661da41724db380163e7c5af81350061360e25785a1082e1832599c4511b651976511885085d30bb41748f290a861ec41f5865d1f3e2ccc4cc84c31d6e3b8415e82b5041e3fa40ed465d895e19742d04b338f620bb47cf8b3305d23dfc1a1845708a2130c7d0876905da3ca415e80171b06099472a80ba9fe337842b84fa18f620bb47cf8ee09eff2ccc18d880d1efe3f8a599c2ed1e521ec47cf8f4f08a23adc23d813100922ccc0064f9f80120f247d04f4f93be36cc7a742ed85d23e7c17683371fe2136415e82e504263e9c3288ff58fca1de47fa4ff794ae217a7fac11b14ae21327f9cff3116a21ac68786509fe718943dd89490ca21a044374fd5826a13dc4c28031040a15c27cac861110e37ac4424f7f8f7a252c7b5ca43101d0bb67cf81350f620ba47ca834308a23fc47bf85731faa14347b5821305d93f5627b837d1fa93dfe7f887b11efe3e527f8c65b1f3d3ec67f88fb10c753e567cf87b105d2150c1f589991f293f6e43e8a4311153e7e3d88fdb1f3d3fc653c8fef950a20ba3d6c87b115a22244538431148614843d642ed805a0bb27f6c07d0fdd3fae457886d11162cec4544f9f8f620ba47cf87690a863adc26184c51fae0b8c01781fd03ee2b840ed84bf056a086406f4f9f85d2150c3d889df1b660e6c1c78f9e9f4b213c7a98a9a9f3f0fac4cc84791f4a23dc26487691f3e3f5c15e814505c600bc0fe81f715c2076c25f8289055e03047268805016e3dcc7e3c2731f5f1c347924fa587d626643354f9f9fae3db47d284be8fbb196420c42e985d21ec43ee84af1f3e3f1a3eec7b11f5e130c3ee8666966706ac59980308fbb1ec417487dd1f5e0cd432c8eb709860af45fc800d0432168c7f4c195103620144048cbd852a29e465e82709fcf130c3354d839b06216c459883310020a2c68e4d839fce1fbc42c8d8310413f9e148863f12ca3c927f2c96d10a53f8e31388188fbb0fac1a78c910692131425f80090fb93cae48a8f2b0c761f4c3e68785129219445a74f7f89861992174c7b105d23dfc7f0c4c30ccd0bb601782ec9eff196c7bf4fdf922a18ec3e987850a6e204a7eec5711e693dfe3d88f7f1fb7002418a8fa09eff3f5c7bf8fd98ed20b8a505c91514153f5e016812d15c212fa7bfc7b105d21314017802b15c22ae425f42e98f620fac15b8f7f13ba0d3c0048399156a12fc32d813505d204d4017850d1fab0b9412a847c9fa70abc1124fc990ea380c44f4fc58f121a0c34287c30c4a21ec52188889f5f0adc4ee80091f432ad425f4f4b9e6a18ec3e987cd0f0a25245a785371e95282e3c189650c76282a55ac0fd0fbb04b406f47b18fba2ad47d787b11e523e8419e8e831f923f140064fc9850212e27d0cab50f623ca47d787dd1f4204d47e28fc91f9f0cdc0064fc99f4204d47d78ab51e523ee47e48fcd882e00c23d8c7b11d063ebc7d08fcd1f8a2ad43ee8fcf1fa30cd40064fcf992212f414185a69f9b3ca455a4fcb8aee18327e4c5a5050612f27d7ce83156a3ca47d782e89f8f04d432d82e89ecf12dc25c8c911eda3d9a7cfc2050b412ad67cf8ab49b1b086c17549eb93d636327e2c031081e37b27e1c9031f3a12da7e0cfbf0ca21f7c4b2863f10353efe45888b710de37ac4554fbd890211e42468cd69f7708f47b684bc9f730f7c18a83469f6b179c42a4f718f5a290a55acf711f5e0b94174802f15c23ed432484bd01f62ad27dbc27310b13ed67d786669f6722c4437888d11560d6421885210bbe2aa27d8c5af10ad3ebe32d8fa09f5b21e4438883b10be21dc3b187f29f573d4c4288a450fdd3dc60168ae11ee13ea641688231bd620ba7d3c11b10b93e965708fa3805e0b8a7d0c7dd097212dc0258f9c9f3f0a0478e4f9d862a0032670cce1116d2f5e4328bd711393e6e1c78f9986260dea7cbc85710a6250c42c4f958cb619a27c9c17b03b53e4625e80dd00191ec63d882b7050212f23d8c2b71ee21ec417482b71ee2235c0184f8f8236213a7c6c8a310fe22c443788b70a3638527c5cd9f0c911ec601582b7097a3e2c25b865b0f620e640178f7f0a1a11f472680fb0c913db60218f6c9f170adc25b865b0ccd3e2629b8cab0d063e047a94f3390f622cc44484311e65026e023809b1eda02fa505c8a1141622ba7c3cb3d0c792d3e5a788b68f630d2c1a780090f610e5e1cb83e5069d0ae600f802105713dfe1c7831306951f7611087dc9eef1e1429b4f5d853e20aa3eecf5d0fba3a0c01881fd040a168c7bf8ae1096e18bc7bb4f8590da22bc454888b10021d8c4244f77842e0af432d8f768ec701f43b14f7789b23dda7c1c47506f53dfe0038f7e9f031f546984f7f88ba3db478e4915967a24544504f7d8c7a214c14a882a9ef70b6c7bac2dd0061)) (q (ReplayFast.packedGroup 6 0x35f66278d7d204200c282ec5ad1089416e45288b110d2221c7958e8d0d4941661108fc2a0af37b47444fcb8c1a3f2c2b98c90a0a30a142d3504f9b9a258a814c2cb10893fae155864899a3231c21e8cd09e93104c20b85709d1703747444aa19d1621a23e7c5af0f9e2c7a4d3caa1134e3faa7a2cf550a422b4c4544c37986e1a7a79dc2cb1085284e14f8b1e91873cd448a88130a6e1a0c3ea8f871035181630288c3142539f62d090210c1933f6814884692c70d2c79f896305da39f432482b1055e0f7c1cb4509805e1422670cd4f08b92fe66708f3b1e8a3d22176c34b05da15e400b896320a2130c32483450c5e18c4157845d13ba0414022802319fa003403780bd043a2fe403b881d0bba413c4044a538596294a827ca970fc2403e3818a15100d3cf639c878f1e7a289c4058359101d3ece7d9887e9e7f046c4044b3392ca40fa4eecd4f1e3a2b840168f6c92c70d2c333476388623e521a5c2ed13ba1d8c2b9857719220d244b1834a93bb1984176496387d6353c317845c8ec7206c3b18ee10636202440a8805102614642dd900e8ec70bb44ee85790a8607dc18d8ee1056a413c59984c508ae3adc8228f3f0ec6213442d8855104221441ac8429053e0e1c4b187368ec7206c82282b50ed2201453c87d30fae1c0c3bc801720ae08940258049097e136427f84fd19ea00c405b90190ec6201a82bc017000e05947fc81db100e083c01581f9013e051432f80b709b21d8e3b1880f14ae24043f84f3f895e197c80485ff0b3e3cfa827c2ed13ba07dc7708579063618bc8274763a0a6213442a88510fde20dc3b18856a0ab0afc4215053857e201a827d04508ba0134827884d10b62154410885106b210a414f8beaa09f206c40a8291009a2014407880b06b210a45f5cbeb0455277682889dd069a0adc827475988621d62828c2ed0af2277c7dc85431332413e00f8397897a313c55c42ed8cd20e5c33584c306360bb440c84c3101e4136701880ca097259482350498bce2a5a823c63f052226dc41050459efe2c2420a837c954322a44458aa110d9410e148829f104141067f5903f8c7e18ec2d78aec872f0e5c334503d80fa2eba81dc2c5109940e64438a4310f140de3288f2f0bda3d2a81ac41306f93cc6023800c981f303c42e48b59e6222d2819c12b09013046608887ea03f407c326465d952e1972818c10b004540be07b8ab8a05b01a422e4d7d878e35f26bdc3c71af5408e2728850872f19ac3248397205a3dcc7d7c0fb15713cf64528869178a3cf41c34f73897212f427e8ae0872f0e5c3358649051207dc46c8f7309fe13e432b8f9b200616842d1901307be06540e782af004600340828101043e01247d785809f8f3f1c4134faf87320e6c1a180b7100a408c8178faf04e13dce46c83970cd6192414481f709723c6425b80fb07be393401182af203200c409187691ee616027e3c823154220b27b9c0c107320e6c1a18f51162e201405b8f731f8e40be8088819198e1fa20f4c885148a1fea0e2c61b038a18520d1c27504e607a40d1494d88520d64521894d070d27f643588a7111210a41ac89fd0abd40b627f802d15c212da815c03101aa406401150299072210c42289471079321e41c883d0852321a813c83913da210a643c839190e210a812c87710e227b442f50239ee62082777ceef02d9404615f883a8a7b14f44094fab80622d8400643978cd219ac73e8397189e00b457083c1196607dc809857c9e9b02046774ed19f5620da1cbc57d072e19ac73e81f7165a3b442c18f6707320e3c80890130a190e5e334866b1cfa3d3427e8ae1097a353c1cb81eb0732160a1cbc397069940862d081ff0b4d407e2f38855168e210a5b8c5ff16e14076801800ca03700ac30650198bfe06a42d1501781b2003280ac5bb1c3d404e78c8b2d09fe195c27985a303f600c2808cb2d08f213ec01885fb0b4615c40d48c129da32cb44ee834d056e00842d38c4f1da23a52807c5371efb230c70f4f65922a18943de878312ca3d9429b8f7ca01b197c80484b6a0170c6c7e4500988222b823eec7dd1e3a117427f8f6ca00f0b2c41b5005852a09d2801ced10b453fe60d585a69a9f12dc6a784bc9fe7221c797898e9fcb3c740f58d4f825e3db25a7c0bf0432353c05d48b7914622c445b8b4f1f9b230c5084b63908221145b18b489e9b12dc3ee82b69e970b1442a4f3399220d241f584b69e5f0b1442b4e7d898627723eec4b71ece1ec60168ae0872f007c55c42e59fca18fc5088aec83ef1ec41f582e5072e3fe418a8fcd1fae1f742a183370ae6086c7978e7d03ee0baa795c5e70bc222926d9cf6114ea3fba0fbc1f71b6539f615e88f70046035c25f82151f7e136432887df12ca3ccc40d47dd85ca3fe47e68fd7062a1ec43ee84c31e5e199a3eec2e51ff23f347eb8315072e1ec41f5831b069e15dc7978e7d057a3cac48a87dc9e57086c15582eb1fd23d3273ec2bd11ee008c06b8e7d097d1f767a5881a872f0b943d883eb1ff20c541898fcd1fae0e5c2a183371e5623dc1558f4d006210bc3348fff0fb93cae7fc8397067a0cdc1728fcd1fae0c543d883eb1e553d360fe81f703b53cbe7ff8ffc9e570af426b80d7097e13647ff8ff28af712fc07e84d6872f0b947fc8fcd1fae0c4c18a87b107d60af418d839708a2130c19a842f0af6) (q (ReplayFast.packedGroup 6 0xfac00480df0056083c005802d11ee150c0fb831b1cfa06ec0ed8289055e3da47e98b8504be046c7c7885119d21fba274c57b05da0cdc189831505fe00241a582e901ee07dc18d87dd099212fc06080df005a00ac3348e9f0cbe177430488ed032a25341098bf9114e21ec4358889108e27f41ac842908622a6427484e312152fe67d286250f7a1f0c386873b190e0afc13b494d97f2229c43d886b129a22225fccfa50c4a1ef43e1870d0e763f1c55dc28b04e926c61628c0e9333005c6ad47dd8af60bb418a82e901ee0d2c71d84be8af70d2c17480f707d61f744cc85791f7219842bd499981ee0ba446184b30b020cdc1748e8b097d258e214885e8f171e2c44347dd8a860d2c17480f707d60c6c33485791332005c7dc8313043612fc07e80db00463fec0a2862f0c623ef46ec88150fba207479e84e50fc229023eec815111a21843fa8f3d08522aea3c5c8ad1c0621e21a5c9631f121e2c1a583350afd1e2e3ee82e901ee0fac7c48cb319b6258c0fb865f0bba130c75b82151f760c6c64884bf20a209f414289150f1608240ed816717f2222c43688a9136222825fccdb3122a18ec66a87d28f17245479a900110ca220c44d86a50f16287a4b1c7dd05d203dc1f58f891966336c26184c506363d144b18009062a0cd425f80df005a39f45fc4f458fba0ba407b83eb1f1232cc66d84c306363d145fc88c3066a3a2a7a2ceb71b0737340d688ec9417146435248c3897e08841118f9c8ec715cc2bb834e839f073c2d342e985d203dc25884af09b207dc18d876309f213dc27d8a0b0af215dc0188e7d11863cfc109881d1e6a204c52087e10f0a14dc569c5ad102d230e461866311ed282e505876309f613dc27c82e901ee12c425784d907d607dc1a78573006239f456988f70cc6360c1098fa71fea32ba6c1c81d14822d663f28b3f8ef2295c4054ad38ae641ec7df4a0b81ee130c3b184f90ccd1d8e1748d830cc21d8a4d3c84d109e2a6442a47639b0613fc27e82e901ee12bc1f5831b14161d8c1a78577006240844098f35122a14dc3c486830d0a1f54461903f1fb5230e40989151e6a14dc34187d5042a230c40d829f1fdd1d8e07b83eb05d2360c50584d70212040c08384ff09fa12bc26c831b0a8615cc2bc89990012002c01890210ec62d644d38225047a09847d68f95207e205c2188f448ec7269c00b8103020e136410d8b3f0c5e02dc40b8fad0ec62b4a505cd8309fa3e6c0fb82e909b20c6c7c48a0b0aee404c48a881320de1e2434187790faa18ec4884a0b9b063e2407b8eb709fe13f4257831b1f820d2c19a803116e2245479a84d914161dcc3c690410fa61e1429b8a5710c93f062bf8fbb866a37327c4c33d209d360e17480f707d6199c26185091f120d3c2bb8d831f751d660dd820f1e7e0abc0ed81671e6a204c4068759101d3eee26c8815103a203440784311f172eb440b4f8981ee199c26182e90ae613642bc85091b063ecc18d88151e7a1f84657491194ae21b2174c2e909f219a2332c1ff20d10ba63ee866506363f2407b82e911ee1f74332904f0626136418d8543066e19a427e84ff0062244430185710c8e07ec82f4911922221ec44488a7153221aa488c9111c0635ee3408860922321e442f8871156e21da331c2ab12210ba63ee866506360ba427c86628fbb413c19e906c8ccb03dc2578d7b204200c427f866881ef413c0048315066603dc7c543338c9212f4627827d1b3d03de82783151afa1994004831b0666199c27c80f70fba0cd42bb8f35122a204c7c4881a8fbb3dcc5a8801f069e18bc3ee40f789fe3dcc0048b5101ee367c18a8d4f09f2002c18d8543066e0cf47dd8b59842615cc5ac825f0c5e31b25acc9a71f52205c81f87d50f4e20345658b589f7708943188fba9f7f3efc40d8809058a0a447e04f8d89ee13ec0184399882e182a199d04f062a12f406b8c4f09b235f43328cf51f1a13f427c803120e641d448a831300120c6c83b839907360ccc2bb80231e6a204c46181a70a6e0a243c48783043608547f486850f463c7c03a881b03b602dc71f82090c2e177c81c5077922a15fc00b86030ae218bc318818f1bb20854402881b11a21f4c3c2906f1e5a21d283ac31b066e15cc10d8017042a269c7d4862f0c6237647d688171f2a16bc21888d11e8b3d1467f4f8da09e0c5425e80d709b235f4332907920e641f426c8f8d0aee41d27c6c31b1f1a086c10a9077148141f619b857320f7086c7df821514821f7c4b2881b136e3ea283cc4d9062a313c018841709ee086c189800b148e207465787e10fbe1f944b28779103641e448a863aa0f30c6c19b8f3d14ae2ed283bc9150fc21f7c3c2896520de228444e8a13105541d640e88151026048440d507386260cf419a8339004641c60d3857f04fa3fa40ed81f903ea15c2837cb49102d3e2e18a84b68ccb413c18a84b7209e0c5400486650cd612f46278f8a93ff20ec4ff87f2a0d70afc4295037a06e1932332c665209e0c5425e827d0c913b1632483391d8941968328868a01720bc43c8d770ff9199682783151afa12f406b8c4f0cca13f427c803120d6402c836c3350b0541ae1898543066e0cec01181a70b02180c13e857120bf07d40ed4a419482417a834c1fb0ae1419e4da8840a0cb21e4452888720c710c44f6506183223d2282fc9b51089) (ReplayFast.packedGroup 6 0x43d24b9c461190e25a44b98648a1eb12dc1d584b90cbe3a0c7d786490b5618b43de8797102e2d4c40a509d92d219242a681d505653b8e29e87689463050c3fe40af8cd615f474588f70ba202bc1cec1750a9902be334866b21ca15f40578a310986132426382650b023a2c334865f1f4610ac1ce8ab5097e126e57283cc873b19a432f800920820f341c084bf09362c5c0968ee3028a0e7405c4a31899243a4876803107861da23eed05f1ec102be3348b09213a28c425c84b71eda1f7487e8e4d008e3e8c66b801f01f643d41e686491b36002c2a08f7f044a02bc11e4a318cd2427458484c7099216047b890fd1f4628c287ec255161143ee2619092a1f33a845184cd19ae2334287bcd770ff143d67b88e4d008e007c7528369079943ce2ef8884a1df20dc42890990fdd43ae43b887121d643ba878cafb0c9143be43b8871152220ea7d1c02d1f452af64128ebd104d28c67b88a3109162af404c50ed85be197a875c36114c5427684e8b08a1d30b8432f43c3805a00241e180df097d38464158db51c21439e62184b903aa03ec01150e58cd615f42e28e8b0a9a059c7e3862910121ef437b89f710091bae01b81df85ea0bdc0ef810f0dd527c641d881f13e21fb2871ca5f07821682870c82b0a3220b286fc85310aa213c42885191d79437600e8176a1b71054208831900194366016802b0c11435e42a884d10a2251c42b4ff9897e3fe480b50d592ca3ec2750c4151d4141060238abd097e0f8425c4ed38f7a1f0c4b287912081126e24d8ed2a1a73b840af800d02ee036417484b8a1a31da47d6cdfb05d23eb2867cfad0b922f9c0e688ec9f5b0f246fd8fad166130e629185250ce233bc61c8468a057400c815800ca19b00bc1e390cb0b5205940da4b538a422d4a865c3c703a143261e387aea18f0d84862c35f1215430e0938131017943062dd8d30a17f18ec31f82911c9d42f6557889a94633dc47bf8e4d06d228c27b3cf67212542ee1f784b6a173048c01850b782ea3adc3ac50b587c212fa859c4b908c204b47b65093a12612e2858cf29215f168c0ae854ca0ef0f1c83b50ad82820bda853d0a710c942ae00483cca153220c42090990ff1426e84d8886a14f226c43a90631105429642f8861214710c434450a190ee21c4505885e99a31bdc1458bf50e9635cc668509f9a62214a84ec4f9026204b43ee84bea1371ff442290998286271284bc28b18451f767b887dca12b234441050939eda11826bec3c91af942460b285a2990f0074643508f911625b4428508d81160032760c65b1d8212fa845c0691c3531be3c887a70bd6382c0f086168dbb17ac3078c6f118d061e36e869b1aa6061a844c05311cd1d163a283b6a10f353c23050858a3224b44738536975710c45d5508398961172840c3dd0856102c2d0507f8792003283ec4e51d2d41ee46d8648a0f3190c0ed507783a23b6a83aceaf1d6d2c2e5858ee0a09341243f750738fde25b440050718242222a837c03900bd41b62488dd4a0d310c441d506791ee12bc7fd505f85160bd2828c4e510c1413e1ac8b64a0730af42d58f06880b0cac3c1894b0809404e227844900b6283a598c00b16614006008838a9feb25b442640a580ae029276dceb71db52fb61fb855894bf0abc324446591ee3b6a15bc31b14be0ada153c673054e2fb21ffc1410a2d0c2e1ff846506160d8a7f0c45908c212446254a1192ca28427efc09506d200327edc06508c13f1e7e3817511ee310a7e3c1d50b8a05cc15783c11d293f0647b86489f7f2f1430a4fbb8f361f8a7d6c4bf01fa33ca7d2c49111753e6e033823c9f13148c2ac46cf800a1b3a7b8c481072611ea646cda51d6e3232643c06d190d3d4606a84b89e8b0a541384f3d82362152745c53f056d3946328864d0bce3cea71dcf2b0c9d369675b84b89b3b15ec46b4d5b8e2a168a674c67b02ea23da66ac3c90632168420a8e7c990f3adc2304bf9897212dc06b83bd00452f5e1d584b696c73adc547c4611b4a11621b3c367001907de38a81f702ed27f62188a8e929b2cd414347dd9b361202151c2a30c7d1d6622c846100d612722bdc3c3001914f61e1803085d3008472841f783aa0a1a07bc0f707d60adc2bd85730aee0d24005800905d21d8c2618eb7098a32440fb831b097e03043ac8e4d01be00ac3ee8f190cbe06ec318856504b6083c40d8915207e3f7c3e987cd0f0a1c2c5b1853d02ce076c1448b67116f146c40947dd856e15ec07b83eb1fc21d8a3acc2b70af603dc1f587630ae615dc64882e9097e0d2400584c31d6e32cc18d9051043641c47f4827d050a245452384e903b617743008209116e1d6431d88af1142146c80047598fa61f543c287a720de2f5a2bdc2b705d203dc1f581f7063619a478c866b098615ec1a78f511f9115ee33482e903ee0adc33580f70c8e130c47b8f190cbe40243008e870a8615d44ef820f00163674274c03101b612fa1a6cd6910dd0d2e3c2877485db3d0c83342b789d215ec33084e905d20d2c07b83eb05da0d3c1a68f51056e12fc26488f70016002418d87dd01be00b40158e7d0eb11f76174834b01ee0fac176834f1ea213a415b88f706363fec79a880d101e10c47b8457b85da15f2274c34b05da0ba471e42ed89d21f7433080f70fba0d2c2bd82ed066e0ba418984e909920c5425f8e4d0902))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac640690bf0fb21a1c3e9851907421b4c21887f51c9225e6109883c8d9f404461f43a1874220544068095222638f41f389791562205488986cf101925e6612848d08f601dc89e46cf92f212241d48ed90d9e20847258d750f691b3e7ca8519052229e43e985bb0da61ecc2238a3a874302541d08a5b0cba123471f83a1012a296c32e848d0d9e25e64bc8ab19e5a20aa4bcc9790fa6445c7fa49798f0a390c5658ab10fe11b3e1d084630942213c43a8825052216ec28c88d321421f4c3f987850df21b4c02789790a6e0c1436743a1812a431c43b889b105a221456583a10ff6414443350c7a18e433628c8812a18f025440690470fa61b4c2188883104e446482880aea14302544de5051892a18da811c48919ae11ea7b1c6d31a953abe5c08b54958f067c68d40afa08e1f4c3698431170d02560578095158e130c317845d0972116407c80f711b62772746c85110e226043fa4ac7815e02543308ac69ceb26043fc4d1f901a26043f44cd5905616b44174c5d801243d425f4ac7812a02bc5638579224630b679f85791d16084c616881d102a2a867958aa10a420cb43f08a41152e408a616c5c519a92eae7a5898091fb213c4128c2d18ba2a5a39ac7570e721d843bc844d1a3e0e2a202c5190bce39d447e8e8d175616fc2de832b08521cd44288a97080a1f7a47ec82711fa208a746ce750a3237a45d5c86120a22eaa73ac8711d1a4282563cac71e7d347e60c8515009a003c68f4ac7958e20525f3c22717ce21944518f4310ea2eec4414be797ce22344378c1115ae21fa5f3c5e71cea21445f3884c9ceb179c28c8a970fc21d843c790a10ab2156c73a905110c220e48638bf69ceb1e14195892f0a6e07240a68d1b0da537ae4378de910fd2f9e7468a0a80e301c47574ac7a23e202440e8813196a179c54b8519170101c60228070874321dc70e88a8812b025440a429588b2117c75b804517ce05c41124095903602547458deb074220240578805052a18bc22f804d158e411a6f5c81b015e02542bc8deb0742201440491350942203453c87d70ef2202c52b84290a2e045453c87d30e061d5c65a880f100e1b4c2258e01226628526f5c81b015e433c1d080950af220147b1884f109a37ac42b8e751f2b2b2c3f74f63874202bc04a8579226a201486682951ec644a48958f9504be1d6c3fe50cda1a2025273ac0af04be39d42ff86590bfa2e1404680309ceb197c8668e74a19f0e8479f4f71a19e1da204ac81b10260e84057857f012a123c28c85bb1012201469882910fa61e1415b845f009a1eca367c1690d9d025604a911d226a3dc403b881b227b204c40485bb201f34c480787d2812b447405791351ee2122404a847906d239aa89dc2c1187144ce29190f8a24b12e425b8d9b1f79406e25f81d10096037c016901a9c87390c4154ab587de176a1d0c0af224a0e847459133015e18c48928eb707423a2c057817517ce15e48868217190e2ad4032800d078615341bf85ab174a0eac40b852116a6177c3cc832d865a203a89cc7df0f2e2d4a55ac1751d5e153253ac75107860dfa1d0d125015e15fc247866714ea174c07b8c871f4a116422f80150982019476f83c308560e8418b84bf156a2ae486c865e94eb085c53a83351e2d29d610b848f08b2117c032800d1f3e1d4432f83510bba206c409899314ea42fa89bcf2b0bbe22c2899c62f08b14496892881aa26303f455c5125815e44942bc9131226644d689180aea26702bc2bc863122513d8e43c8f6310bd44c6892912f9f5a3b82896c7511dc144a600b9129225737ac4054f639ec621c2894c86910f2221c576843106b218fc5e287d30fae1d5c3b08779147a11bc28b804d00ee04e405a8a30a24f18bc23c4cf199e2156282dc42915a12a8682d88870c3e2a8266ac54d19aa05cc78b5125a23e4472891c62f0cb94486195886ea23f15fc057848916152b5e1ac842915ad4476889881aa23737ac44e511990c221c488bc5bb1bcd444e8898851109e214c88ace4f0a323962889c813101a16ec69891118fa6203c28c8bf2a21f1f4c4b64b4f80d609842498b4ea21b121432e510982b6003265accb5101d1976884847a8bdb3fcc2f6865c91fb139447e510b80120262884c4791b363a72883c8790bda21fa196c78f0d4a202a01fc51908621b443108cab0f220cb419285590ab62c3c1b08185121600fc4634e9d896e3a7425f40af815e206287cc03508620a4431f87d30eae1f344f9805b0d12149433a86710d921a4c35a80cf0b863c1404250179bf6405c25c50eb857e2602872c05b21111b6e36d816c9f8b185c3ca87a092bf0204029895e9f5f3f148424f05852234c415f8f04957b2fcc444439d91ee190c1ce40af8cd6439405785dd21b22af425c84b707563ebc32485ab0c5a1ef43cb8817220a163a55ec5810cd219ac872857d1d1602bc86c90fb098e132487c8abd1012189c3e187bb0f22203c40b90eb220b148440a50eb91c21a2475e843b202243aa55ec2130cd219ac872857d1d1602bc86c90fb0b02131c26488f70ba243e431487bd0dee15340b38809157a440e4fb882e957b27dc41685211579440640a88170a42428e40690a3101d43e686c8f7121f201dc04882130c521f1436190ff901a20146bb87e8a1fb213c4108d770fdd43d620883cc815f19ac33490e5015e) (ReplayFast.packedGroup 6 0x2a563fd87fd2272412235ec87f1156200c458883516a61af46bb4a2588f6305c24040a9812a2c8c5d682131e6e215442788511ea61fbc42b882109ca28940a18059152a1f843f2884d0eae1b043b0877912de02a423485150636003c1a88d8a9e6f197408d4bad964619741098f3696471974591904b10b92c8e407865d13622c8c7bc87e10e062fcc2188807142e2eb43fd4b23911a22ac40188b11822212c2908b22a047408c892504b90a23d4c3f7883710ae13945898a2499db07a44214a2f945e1fd25f9c8710fe6285c41d4b2399da285a563c85510a23d4c8694a4b9496192407d82b294970f8c2eb403f80aa197404a88f70c862c5401f8261042626f403c880914963cac79a8a970fc220345638bf311092b1e1308a4b154341445504a4b84c2414456b403f962a015432188f7012a00fc03cc1750a9100fe58a805511ee197401f8809103a3cac4068815152e1f943bc87df0f2e1f843c78f35044e06f403c81430a2e10a4409899506a211e4244880a80f31e143fe87f90b5a246c3698ac70a7100fe01f821310123cac52589b1152e1f843ef87030f1e1e5c7ef8885110e20f43fa88831c1626542d68dd10306091c03d8079030a2c8c1fd830311913f7e54b87e50ef21f843c787610862139460c8d990a2611a421081430ff61fb43fc90c51c15292e43887f310f213946f78a24807f3cd447b81bd1146223443f88ab10ba200c4588c11226e16b401f8213109500fe01f84e714953eb6244847b1fbe11e279bc87f1e6e21727cac885080a220a56bcad710fd3cde44688030eb620d258ac65d1e7d2b5e451888d1156304456b886e8d9f16b46f4465d8cc201521d0cc5912fe240202bcb1510e1015602a8057074218cc32e43a180aa015c1d08095091211ec23c807706d2093c024800d02be15242d5881b015f403c40440558cce02bc333881b00ae0e8404a80550c6e123459c86cf1f2a43543d18f369f2b43441d04f379f522b2c79b46cf80ae0e8404a80550c6e123459c8fad0d9e3e547d446cf8522411c3e987d50fb21be43d386870d9e392a7d6c0951f5a248c0af8225009601244b5837d12811b3e11580591e6d015643e884f00ae0e8404a8637091a1fcc43b80550d9e412c38c4a1b887a286a87cc3eb0a8d2eb65d687fca1a7215c5d6c4e517592dd65278c0d05ea014c5ba475b85161d6a02bc0571035433e3ab870314860c7c5484b75819e082c5ba405780ae2052700d06308de047c87c46b9810a149435c40579012203402b83a1012a203c218896d0fa61f543eb87570e721e9c3bc8a430636151c2d5880b06b210a470083890c3a145c863c20d1ab940e63698521102d3dae0b989229e5b151c72dcfb91bff40840ae85a68bdb0d64823869d0fa61f5427184e70e7235ac1c485eb0ba9015e1d0809500ae396c79685ed10ba084c42884e51ea637fc5a545ed8742015c72d912f0bda25b2796cf2d1c4f12547134f2d90fe21c442782c5131e1f943bc84e514b21fca72dc0570742396c427885110ba208482384e50f9a34344a487ef1c5a2d2a72dc057023517b63e987cd129217b460888b10703148436941df84c2064a057c3a1042e3cb472d83a080af20241d081df04260e0471690d10522435431f87730fa61d5c37c80af0fd6209c4178db5028628f429087cf033a066428b851300ae139c5b440af852227a43fe8521015d0e060ef83a11ed61d3412f83809ed7077c1d0849507031fcc02ad0d1104a050c14888791eaa43542d785df0f9e06740cc87190ee638945fa805516d2145a0efc3a1012a20340ef874d07ce42846e4880507ce431c7d68291012a433c1c080c11572035407e822511b200c40af85ff0a9240e432f4381812a12fc1e3904707021f4c1cf875706363daa867cfad012a434c2a4854b0b560c6c31e87d30eae3daa863c817101e14842d78e58a1430e9c1d48ce7082a3f5e7d1865e83bf0e84406849503be085c72d8f2d9f5a3c5a72dc217012a396c7eb82191572007c00e80fd0bb23cb425b4fd7897212fc17483e10bb20864796cf9d0a8d396e86c865f025a3f5c25c84bf05d20f842ec854683bf0a440ef82bd0cbe396c7968ff5214235e485ec5ff0061428631f90d50fa61c6437c89e91c953fd615f87ec9e5b025486c80d301b23eb4679800d1d1b057c2a44e5b857a197c25c84bf07c2135c208810315ca17fc0188e43826e3176024809c83bf317414882730182077a62ec70f0fb2411a0efc291094212e425f83e109ae411c07387d30f9a1f643ab870b0d0e09c41398e4b1d1a308421886d30a42149415081de987f404461f4ae5897212fc1f083cd18ba2b9261fc87110761fcc61f8e1d92fe285a5fec35108360e7a1d0c3a11035296e38087070e06252c361871b16f6029c17b8d3d00260a3464143a18742296c12e82611c3a2ff44094e1d90aa42f43fd8843184b1f643438e4897fb14641d08a5b101a372404a8c251c7a0f9c5fe8e1d109a393c6f34e1d84c2097485f87d90d0e38543f88e49107130964069111217d296e40980950c6e296c2468495101a30944428e1d10cd309628c8e5b2231296e1d08a5b10aa42f43fd87d90d0e3924558c2131085296e40680951562393c6f3884d14b644544284ab18a3220341d08095217e1f643438ab114b6309470a8e49042620e2612ce150fe1)) (q (ReplayFast.packedGroup 6 0x203c5c3c4310d121f344b640a9815220624fac8a30b8a22c24f4c0d5021521764fa8d248dfb27a43fc40a98152136425086fd0c3e217443b888510aa2e1c145866111563d2c5aa8dbb0fc21f7c3b0870d183211a41398271061a30a461d815717192e1e42e888510ee136445488550c3e26dc3e9869d182e1d5c3b0846907ee28ca42ecb870a3213641138f8f1872214442e85e7172e1932636c5c5080a05742d14c399c0a2e1e330880d09fe13f426c88090a4a148c29084a1170e3224847828b0fa61f343ec8da10df21c0c3858687107a08a450a89fb057e28140a08c6d1871322640d8519182f187c11390470d3a1f4c3ab8761169a11a25c3c03119e207745c385250a461464644869d027a050460b8b689b9f3abc4554dbf8cc222a26d0d08f0fae1de452b88611c5a447237ec2270dfa368479f866110b53686113811b0dfa35126c5c5df0d9d3516330881a99e3222c3ad8800973f08a41158169173d1bf6404880d0dfa203a1f4c3e90855334628a8a671a611bf621886fc98db34ac33a4c398d921ba461d81a2982f32843e987610eae0064218844b18421124337872506620d6470042c38586293a605cb7b17be19cc5f3c05b08952f7e2df816b125902a601f8859044e02a208cc43302312f5e30f8c3892e70e744b94b1389862c4a5ddc3771fa9296e39a8a5a975b05046964bab9d8e3f4a57ac49515e92dd64768ff88f5341b43d445f186c217c2591c4c31fc12c562088fca813704ac04d4b139fca320256bc19318d90606292818093bb115c4ee4ac780163a6255ec4f91d3d2a86262908a952f154489b4a959f3e37ea53cc1351ffd296e0ec8edc945f063c60549b184d626c2512c4131f05283e1ea8d449303115c6e747ad824640ba3ccc3151b411cd60ec8dbe8e2f19cc34788c7030219ba37eccff14f11bee62b83308387070c0e48a010a1e187221ac2c3027a274a185c6250f7a1bdc4fb81670f8e1a1c5fa87c50ef21f0c3c887830516243402d80530f760eec1ae8883080a221c3448a6311e210d46b986710e5e231c18586a7884214421aecebb210a05a42de8c050d1e17a41ae866e880b17142a443118c521f1c34387c30f221ef4145887710f23d5453188f106c23342054c0a9007e025425088a710f6222441884310516101432e83110a32148c292889f0b8a15242a38167063608a437a86fd0dee1c2c3ae86850e3211345fa80530cee1b2c067913b1f6d197602d8c0c8a6b139c69a41818bd606042ad43118b0a0a2c43d888909420c442e285490a8e059c18d82290dfa1a145214311851621ec4448431114e227c188805304561bec37a86fd0dee1a0c3c8875d0d0a1c6449c844d17ea14d449685bf0776301a29ac16b0a6a31bc6034311851610c418886fb0dea1bf437b86830f221d743428719210a24e45bd8bf50b7e1a3c34d83bb8bd635c42ad4311851610c4115822902d605a484483110b7a3eba188c28b0d1e19cc3a0866f06be0c4438d8bf507761e4c2ae85591ae217ce2f488c687771bcc353846909c60eea188c35f0ec21e3c18889390775101601f887b111210c441888ad114e148434486f50f022af43cc828b04562fc4114805302ce0b3420285ab12d22d4c2648bd6880b00fc04a854f06361eb2166c8a7113e16b484240a9807e19aa02ac2cd0be61952023ccff208d00fe02a803f162a02a410b865d080a37ec25b84b9001a011c51244058c863b846fd83c91662132480d434da076208c4c087f08153015401f809501521c5c47e8405141e215443b88851e963d04433889b069a10a42188f79065609843f087350fc9283e02a803f0cba02a438b809511fa10141098be6869b015401f865d01521c5c04a88fd080a084c1a64405880a38cc42a44059f2a101443a8f431776219247ec5c50a8e396c2a44717812a2c54713809500aa00fc58a870f01521974109834d10aa21447a987ef106e179c2728b131d2d0d364d8834d1ef221dc4428f4110861f84218876103d10d362f38a970fc21f8c3f387030f1e1e9c3438bf3069a20f44418a2f161e2f9428c828d051e283c369434d8bce3f7a054c65d007e015404a80a90e1e2b5c04a8055007e02a438783831c4e0d32387c5c51f8e15221a6c65d100602a4608887f111a228c109814310ba303c4258a1700fa296a054c65d1f4d00fe32e8095015200fc4de82611e7d00fe01f82130699175644d8877114a1b3c433434d8cba3cf4054803f04be025431b84950cba02841a6811b10a2215c79c884c89a70b1454b8bdf149d0d3644688ab116221bc2ef852106b22cec2148fb319e21e3c27184e70f4a0d3410585d4807f197401f881d1e56134c42a8877110a3d2c7a088a510862a5c21887e10fbe1f943b0870d0ef230642348db91766020c04084b9018209cc13b828d033a067c349869106b619d235ecf350e95134e04a865d0152134c40e82611541134e32e84a109a62b1c250865d1c66134e446887f115621744588c11181e212c41a8521051638e4344862109c6139c3a987170e1e34f45ba40a9807e015432e84d30152118c25c84b720460eac11f8a2500ee393404b801d01f6192410985ab043a095412b8769037214f410382090d7a3cac47e8a951646215254acf2b152a2c8c5d5882c96472c8c32787e10fbe1b043cb8b5320152c8e7978fc516a5) (q (ReplayFast.packedGroup 6 0x86c1118221042a247454b84d91f1a303447b84b10cc62eac15e82630e9a306640e8b590ca92eae02a891d042a086c1108223152e136460684c912d200345d58579066e151a606c2230442003410d833312d2035c25e831708fa01dc40e8f2b100e3a5c55fc2cb157e1f825d5c01700aa088c110821504362a5c7c684d9123a131c26488f7175612c403a8cf5034e0a1c05b82bd00ee303432a881c981b1f843f287030ef2091c52b883886670ccc3248bfb877a3b1a54bc00d08f211ec54b8313062e023c5e584b7097e132458b81450c622b5a5e1c5470c920cec7634b0192d219143218dc6952f11e423d83171447335c25f49f588f2366c25b491d991624724c7c3ed069d247640d8221044600341e4891d11b6190c675491d9afa419c53f411f823e3fea477c7790a691ca644d88a12236219232acf2b0ca9188e00f801d0bb1015602a86230d170854054465d8b8a33a417cc54d01ee152202ac055101d047e259828680ab015431180a9101a10c408f882d05f21984454829f09e2229431f87d30fae1d5c37c8779184214d432e85e50bc6231c11486d317f60544338465d823e188c0548055101a20b417c866111520a7c27888a50c7e1f4c3ab8a4306361f543d386f90b5e08a40b3854b17861852278ce0107b20b7401885fd12390f667008d791b9d0be62188623015222ac17c83d9115226dc3e6894909e2263c0f889f487b3177479585c50b42168c1e081ad11dd0be645582f909ca36ec218907d05961f843f287e70eae1be438187610ef21a1c6a98245048e11a46dc8a0301021a4c1ec817f0cea0c0452143d996d2144217cc21b108506ce2188d530d1208ac34f85230a4a330a08fc6230152015408f81b3101a288c40d86230152177429685df05f20f644178e011cd2380432f82dd123a00c21ecc5e90bd617746a587570e061d846a98a43053e3034029865d0d3e1ca41ec84d90cbe0af412281830646170c1508d7511a10f6654c89af06620f6434542f98c4602a472d84311a961d5c5218acb18420c6c6a587610bd217ac2ee82f908da11bc26c84e706b239dc6778839029615e45e542f9853e2b6c09e8535023a1dcc3be89650d0e0be44684a238c4602a402a811f0366199a4fac4e5136e34343e987cd0fae1d5c3b089490ef2308460c89b50a6a2b6a0d9c6610bba14b42ef85e7152e27d451185a10b463ee40d681b311f1247686583c7123a3b042d44a238b8a15e42a38991866e3732477cec71f81047e40288ef0cc2047c3e989b7103523be08f87e1144620723d5c2c704160bea18fc429063d1ae64248e2d10d90c7e6d8861a823f20143c78561101a047c3b080550c4602a418f835920c62c042af84e309ca242c10d884a8ac30d7c7c4431f863e1fa421887570f1e112461085610d72109c62b87ab103a1de46cc431f8eae27ca08fc8050cc2206c02a880d0eae30845218acb0c4602a43c782990ac21fa435c838306b2047c10d831e8d7314b45ca8b0f101638b4403456186be0c1c2ac431f88621d843c790271072139c3528b01063e1ae208fc761086211a4271846f023e1d5c610878f1196433c6d0856090bb21747b1468b884e144453388d08533170421388ef0c29015631180a905321a2c4168827104a20ac8708835086230742728aa913221dd45d9805493230d7c1b087610f1e30644c8890b1cb7086c40f468b8d16204a4b7c21b108111363f087a50eea113428a468b8d16203a497c21b10791a2e72d8814889b1954178861a80230cac21887850eae1ce43b0896f089a0e2c1a9805300221a2c68a866f02d224ba72dc80d0532188c054881d09ca179c6dd80550e06146421884e50bce2aa41af83611cb6086c40343ff87fe19ca72dc2cb15210a6633082989b2b082c30b42998c4602a46ca882d104e20944158833024220d472d882f1fde36d475582989b2b199c6ca881a9b9f38cc0184d958c4602a44068d95110610c472d8b3d11a2373c3e94e5b992a38e671980311c03088c7004e338442389a6e7cf350da5365640688150b76373c6ca4e27805613fc7028dca9b9f203c3ab878508622f9c6108dce9c0b0f242744e018bfe06c47448dd7879216a264ac4fd1af20f1c2fe88d7097e0ba455a8283850616920c3c5190ab2156c1678361030e1c92167c5190d4a15645f2835f065d015628c843115520d843ba87a50fc236e402a82cf0d3632543474dcf8b7642126d0c2c717ad34961748ab499e31be45cf49bf937e2342644d071110530ee0418f4c985b252c4b28dd714852bf62e28fc70e1e3a2c2a649c591ee12e237fc143142e1bfc4e249a7895e23dc3218b708153206405488148be3147c68a86750d1e1b241468c3b15f902a62f8861f0152146461688511042214c01f84d90426269c41b4c2d8be2148428c861f007e1364644811b0cce204c616870f116240dc81c87e09913198401f84d9101e203440d8b8d8a4a148c28c82910c7e1f4c3eb87570ec21de45218a3d20c62fdc28880351a7e2e522f8c03f09b217c443b888510aa10c46e7887710aa22145c38dbe8be317c440449a7934e29ec0ef87ee8be320342f88b8d0426046a2f8c80f007e20345c684311362136440e8e510be21f84381876108d20d7c5488806971b19845c64a4d948a293450b4c398426209a5c6cb8d1035305e5338a56971b) (ReplayFast.packedGroup 6 0x178453f42058822103451c401180220814017802d1b19245e85a8916840b08143334921982a2614490856a840b004401f8221040929fe2c78fbb0c9d0816111821b050212e425f84c914fe003418b8de7040a2a4e100857094ff29fc0064913829204da461c4b70972036c60a831700191756702889c89d30dd44664011807e2f0c0088a9309d2088c6928e3d0baa2cb446145d5807e00442748223178638f45498d250baa230e11082e9001a318418c83e109ae36bc33281b68bab1754694803089d300fc0088a93178613a41bc84790912244a274c4c7023e086c48b82211b9a13a463088c31c192a4e48184b909d3086c1108c611f79004601f8011005e13a42bb8c9519110bb643a88831e8620ac5cb82ec89d3004401f84e915260dd46e64a939786244c017802d1b9a14f471e8318922700fc017802d098e0d3c11082231b9a436c1ba853d198513a60088dcd005e00b429e84b68023004433342038ada15a4101860a802300fc10d8dcd002215dc0d3c36b158d0046489811f007e373411084c9098e245c5e1821500ea086c00b834f034e383418b84e9097e00ac78f81450c5e02dc40b8a93196e0042706c8f7023e0c6425986631bcf182c52341a79226047c01f88f71b9a2f0c7f4821b098e3b1c10a8e5b158e13a41a881a71c1a15ac2ee81f903b616ac6f34e0d834e07d483c4deb8bc221e26f3c80d101e37a42188e331c1a22c428d8dea922700fc48985771bcd244e7308bc3002e240c01f821b0972379c10a89130c5e035c78f863100ea192405d85ab15272a4c745c817196f178440e4a93901a205c40e880f1bd210c44dc8a93196e1f8208fc4c71d8e23dc26488db035a047a719c4e51c652a4e44188a31e86210454987f89bcf12dc25c8de71b99398623289130b9a192272dc8f7062e12cc2b486630c153836706882a9bd320ec41c88451082146c6f4401180222eaa719c9b320f9004666a8e0d0b5a21e444388b110d22f14272907d00221f82706c8751106228c7a18b9720f9381654f886894ff236c53f4de7862e036c60ac56d182a15a25e1c03f0ae62f0c10d82210446373e0068c61158d2f0e333803f0ae62f0c644802f19293686208840d0ad1325610d8de0991315ac20a856c978700fc5e18573191223dc4c881d6991312e406b89690a8e19241a08ec6978700fc2b98bc3007e15cc26388f70436075c606c3471f322b1a5e1c9030972035c4b485490a8e2f0c7cc91090ad92df6290859087e30ef41f84a239f9e2f2a4cac221179524760058bca91e7075c47985468e5341a441e4705991222120ebc54b03ae151a2eacdcd00ab00ac0168e04807f01540cc84f9007e17542448f7f0ddf0da46e645d580aa066427c803f042a01540cc84f9007e368433085d5181a325479a86ef0e52245440d87051f52123448e8b7d10ed24764068acb12391c1627c8f7f08f60d441b98077208a0af44ca8705105a2b04454499590fa2b044124705932a379c3828868932b21b46c588ae8bab01540cc84f9007e19846e38da1224a303401882db1c022c2448a8f350e5217740ff85d51b5e135c1f0899506a215643c6878f0f4a3efc5088a2310f9371e01689051c6643626d0c055033213e410d803e981b01540cc84f9007e1984110821b224a0ba46d08c0d12d6389c0184c0d80aa066427c803f0cc244941748c0c92d735e4140896a9b4319847008c0d954e303241ac82d106a20cc090882a9b33441c43b4c0d844208540bb85491d1623e2553c3ef0bb1288e450886d0a3237a24f5ca51169526567de84be923b1fc43fe8eb10ff10f9623c847b1b36288a0ccc81d181a0f940cc8055123a00fc27d84d9203e1f843f187e50e721e9c3bc88150bce203440482c510262a9c1a88995101612244f1847c932b2f94214832b038a0e2c6ae851487cb20740cc801500aa247401f84f71e7e20546cc84890af2199c3878809058a205c15b835113d50ade1d383a507ca10aa0ccc81d00aa1234606891d007e13646d08f3f04c218dc113901f0fbe1e5c3f0878f0f0a20542f38809101a0b144098e0d0a320adc40b85ad1236201c496879f0332346c5c142b7842e204c4ca8519056d368648e8da103be3cfa6d0c81d1b33303448e803f09b22d6480f434d869a213215bc35108fa022c00682b70ea135de2bf86369aeb087c7ad4c0d923a084c79f491d923a199a586c1b7050d2a5e25f8e610971247648e8055152e3cd46068489161a3cac2ea880d1a97204c40b8d8b1015175679a85d49a1b28c45e28514930f22743fc8865028610a44c34b0d961a21fa377c6ef107533a65188bc50a2d330e25b8419098e10ba60ecf2b0caa1f843c78a27932620524f5c9eb144d3036406891d152e015410d8c0d103a136410d821510263cd432a87df102e10dc3f086f90f0a16b4402853916922fbc4734c0d903a201c165847b00ee2cbe1238f2b165d1bbe79a8c0d10890ede30b8615041a0fd41db87490dde338c1254c198c920fc47634c0d9082210c6c58838975741744204b0d9e6a22ac451886f1b1622c24c3c515130e2c32580c81f1aee1fb232ac6551e7619545869028952f015411182210436085448e8a97091a12240398bab09f6051c6e68f8d1602136419988f70962198c15e8c189757122489284c70c5e2f2c7ce8347097e0c4c7de4a9780aa)))) (q (q (ReplayFast.packedGroup 6 0x20ac411882f14221e8c57842ef86263cca057c0af16ca02ac278832c815f02bc05586610e6e123c13584a1122a0edc45d8813102a201c40b880505de0a7c38343b78446174c24782151df603dc56642ef9c821e0c3d186830faa1e0447087951262177c509860514c623c45a9861717ca246c41382ef06be0d8448583b6815f198405580af0e361cde110873711a7380401884fd0bfa41da39fc14501fe3aca39bc02d1c4d1c6e45d8493122a36cc14f8737114a1c6c44d4737922a34a238dc6050e0f29843d9429588521dcc28b40af815602bc14a88070e0e1fec442882d07b2050c03e82bd12fd1c1e2f687e9101e204c4058805028601f428c85bb12fe237415e8b108bdb13f471c4295815e31ac6d940af842a02ae33084450e0e025405780a1092622ec31b880510360a54494910d0156357c1a188d2852b20240578707012a124c33088bb100a206c22280a111a630c42508c6b0b0a0a5418d8815053e202c21485ed057e203c1ac83870e6e1cfc4b286f70e1a1a1c650871a8bdb10a42f6883c98d7205c50987d50f4e202c57888148e3708a4375822a815f1c1c04a80af221a121438d46eb853e3be47a289ab0282053c3754c659cb61ed4727471b8c6e2c2c13140af8cc2206c057871b18631c1c04a8ec08e371c6c0574beb9b4a3adc841471b891e1c1c04a8661002a3aac85083dd096e13042158fa31af102be76e871b0e0e0254402832d04c618dc05785ff0bfa00c43b284b91b4a11440eb476581a603646798e8d044902be32f82bd18ca16ac2e480af1b4a030478388511fda20da38dc217065a1c6c6bc837f0eca3c5a38dcfa306fe1d94770432d902a205c29085df06591c1e33084f909fa13fc32b8707103622ec05084450e3620144698b658af23b02469c809100e205440985190b76234c782900f0fa600ec3c286d317d60c1429b471b9176124c5b2871b0f3a11740308069044a33cc801471b89b21c6c4268e4f1a091c6e249877f0e3638d43bf8f0501821e7425e4beb8522387c3d98f050fa603ac678471b906e0a4438d4b65917613646d9881714262cfe59f87d69177124c6ea806b04c241d42498261117603dc31b471b8926210c41c883d08520d6438d879d1baa116422e881f063601345f5471b9e9e29cc42247078cc2136427c86571b1a1c1c3ce8c6b0e36216c4248801111621b40a18a170852352428a471b89f2198426c86571b1a1c1c3ce8c6b16ca13e433084d909fa13fc32b8d8d0e0e1e7463587d1028e1c6c2d590030b420f0425a84ff09fa00c478b800d20320ad402290308e371fa46688e490e361c0c50b880e8e0f3cdc42d88491002222c0a18a1718621c1a79bcf2f10121fa40a18c331a613cbe72785bb0ff2220c70e884096cb214442a8837109a2d943f74cd1828620e42148cd09dbb204c2dd88091a621f4c3818ebb901e1fa450b88069b1b13f427c84d90cc2363475d4ec1891e3a3a75dc6611d55374e42d8849057e3a5a6c6c0151ba63634758c8171d5f177c40a4dd3891e15e46358dd3098210aa70ece1d1c913aae48a881b100e20243f48c251a612d960a1835908522d9453b85149d3f1f4c3ec86f90d0e1c4c7254d559aaa392a74bc85b1092200441983a11115398672d8d138fa61f6437c86871a26392a72dcd31212938ce64885a892ff091c4bf8ef89c1b1fe442088530dfe220a31ac33d179618d477d4e059b6e0a1a6c6cd8d220a205a6f3cf7308c136367c2832d902a205c19687a515e2202a6b3c5af102d351e2e980f69a53205c4058a73101d330e2fc90c896c30dec60a434792462f2c0bb8021068d2c7e6d0831718291d8e01f876301ed2c361e48e5294ff16ac2a389148bab00fc00885d509fe0b7478c866104421ca606d82dd09fe00ac10a84b914fe0ba458645d58436088c2ea46fd801600c41bd860316c1175600885d509f2027c01f87290aee005c2b984fd00623804330862f0c6208547ad881b102e203437e8f5d1f9a32da37ecb1f0fa61e1437c8cb70dfa20aa65bc9ef10151ca611082230e512f0e130876c929b0c4c5e547298022198400885d509f22f0c04f84fd007e00c430182db001a15a418b81ff042a005c4a68cb70e5125364a684bc996f035c58b897719ea359a5e1c0110baa13f401f80311777180c006836b0ad1175611185d5044200fc2b98223007e00445378bbb00611b3e28d86ce9777004401f800d09d2198471e4a6f85b63a1a2eac2210ba925de06b8b17028a02da394c49915991756008803f001a13ec4908e87006113ee30083750ad10d3e537864c86670fac1a742ed907a1ca423441358826105c2b44011844200fc33382231786004426c821504360ccc01584fb01b604d400689770c16175452385730aee0d4418b8c4f098e3b1c690819505da20724bbc11f12ed1756333821b17860ccc01f802b0c1606442b542ed94820bb43f087df0e721e5c6a385d510f10cce01f80110446325400680310a1a31845dd86650666198c14388f7196e3b1a199c03f044612c425a833306321d8e1f68762996f0ef425e4c958a1a318460a41f983f207d42b541ff83f607fc2b54bc3802200fc0178c951e912406441884112021fe2401c88d1096240440149ff93fe21c237ec6fd10e91ebe00683c90f5d245e06e891712052cd61ad866e94ff2cd425c4a398a36) (ReplayFast.packedGroup 6 0x1e7437e84611a9e011483f417b837602ac0bd81f50ae60bbc1cd833d0bb226ac7cc8b610ada00ac6f045d989fa13fc5b0439b83ae152c75b823102be1184196c04504490bbe055857304420854107c22312fd07d60fa817b037602ac318820f05de2b1c799420f82f607d431880ab09fa13fc1cd41f5865a06ec05585d91902116422f85d31d6e07d445d8061056a08940b2815f03b6083c017802b0df907d62ec845f065a05ec0dd80ab03ea26ac1198efb1896002454b41f58bb2320419684d903e90cb6055822102f606ec1968a6f0bb2320448a871b11760644318881b12ae18d238dc17b0376085413145d98c6605ea196c17b037618cc640845908be01342ec88bb0962245427f84fd09b205ec05586310cb600c40ff828705120cb4320881a865b1f4c3eb86f90ef208ac19645d988be07e6119826282f702ac0bd81f90ae60eb419e84511e3a012c006816319123e642b641f982f602ac648871b0c6e19846a3417b815607e40bd857303ae151c75b866108c217641f18d4e8e0f0b943ea87d90f4e1a1c51087069043050c3fc470790721fc4724884c8d7f197c0968a97097e081618b856882f705ec10281f903761afc640845f122a013450882e50faa1f643d38687015606ec4d587071c9608644108a09152700ac32f812d14c32a5c25f800b062e291a410c6fd0062394c00686031d0e0c5c54946bf82f608140fc81bb1042118425b90b3009a0eac32f86610bba245435f8a119092222c42d86ff10011afe70686bf108a221c42b86ff0ff91afe5088dd10d7e1e6c7c090ee904307e4055817b104200ac0dd84c30c5e298253ac2e50faa1e9c3cd8fbf1232204a530c81b122a0b943ea87a71bc215ac504c5dd07b1208605581bb104226ae3008fd6904300c474387b38c5e24820bdc4d903f205ec64081f590362cfc172417b8156081427e84ff0dfa13640fc817b190e08645a88e69001a198405581dd0c5e2c7c25e8eb7037a206c17287d70ef2144c288813d02822da20bdc0ab09fa13fc37e81bb02f60894004803106f602ac30181bb0cc218bc15a85d30ade07ec0fa81db1d6e118402689151036205c6898d31142620820fcc0ab044207e42b98215179507e610287b31356085411180ab044205ec27f84d91cd20034330862f163e07fc0fc8a0918a21182504c5d3122a3adc0ed828910362cfc32047b3840a085411087b3191908160dd8493040a1ee427f801719ea37623d9c6610ba605ec7d089150f6526ae10a82231df508160dd84931176320448a8017040a430c3d9c65f0bba1dfe40d863587b21e8c4b288d11fdd081639f8dd8837702ac10e81bb0bee087c10d800d0792074475b86610f6e421a0ddc21d0376097c12e8205043e18d2102c1bb015608143bf84fd1f3239a43018c4c8eff0bbc12686310ad9081612e825f0c6629d20ddc0ab043a06ec2b9821314c106ee055821b037632444ee82050e37114462788d70c5e0e6e7cc8c14840b18dc0f58d46837702ac102821b073606ec27e84ff0c5e195c34c8030837702ac10e8ed70cc2174c1078213056a06ec64642058156124c1d68204837706ec7c943d996f218521cdc21f04263bea102c0ab092622ec31b8661122a174c07b845f009a018410d820509b2206c7d887d70ef21c1c196ca571045081676b80af0cbe0b8472980310a7a081400640af9dae18042b28eff006102ae05580af09f20cb410e8fac865b02bc27c80ab04364432057c0ab0cc20cb42478b650e360f64109839b04be18c476c80af06361b5c6bc83c7057a206c27e84bf01822c4414f863f0f9a1f64385868713560bdc0a187ee8daf339c15b40af81560e6c12f80ae873702ac1968b650e36084c10e848f0c6e1b5c27f86570e7e0e6c53a83350ecd0e6e3bf83350736003403080be8eff1e7422c471b8156198438d825f0efe0c6c40d8f351476204a38dc6610ba602ac196848f0c6e03dc22c86d709fa13fc257803104361dfc38d881a8eff02ac057c21f065a123c0578efa8e37245424786370ba603dc17287d30f1e1e1410e81dd08be3cd411f88bb00c2204c40a800d101e0bfc18c804706a210f42ae879f14111b5e10d8094865b1984196881a8c6b18d4006432d8dae02ac196821f043a1c6c32b87d100191c6e055821f043a0f6438d8f708daf02ac19683d90f6618cc36b86570efe1e7467047079c4a202236bc0ab04ba18cc38383d917d62bc418d8f331922002425f8b0d01821b5c588d0e1147620aa36bc1bd0b0a0a7c31f87d30f9a1e1437c870b0452202440a8a4f200a0b040ca814f198a2dd437485ab0dae39040b74af1815629d610f8efa8f670cb4055821d0cc21ecc27e865706fe29d43db876694eb1d443b347b381560cb41ec87070afe18dc10e87b30426323400e8a750ecd1ece79984511bf51c1e38380aa87b30b641ec432d8156084c055832d043a1ecc566c62f14c3087c4bfc71b17951ece6d9829f043a1ecc48dc33d0ecd234e19e87688f67117c0268ac88e370cf400647078926097c6bb432d8cc202bc6d9891511a21f543d3880b102a2bc440b40af842602ae330881b015602bc27c8cdb0dde02ac05784f90cc2371c469848507ca22ec111832d0442003419e8d5f009a18162788804865b336c1778d5f009a2454196882d09e30a7c564432d865a0ede14f87b2865b)) (q (ReplayFast.packedGroup 6 0x13e402180ab09820c6c78e853d1e6a074a29ec04b1b3e43c45a844c1815e13e402180ab01671d64059862521ae1f0c3c890971ec102be05584d9142202ba059c8ad113e16b425940af94f2195c05580431e6a13e4057831b0166074e48a84b30c4a1ef43e187830f223d1a059c0af1e3a035c5f18ded063602ac02184f91d123b141428e69067216ac2eb81d3040e05f405984b390d622244568a73114d02ce79a86250f7a1f0c3c187910a6e226c478889c815f02ac335804309f213f41bf80ab1a4e3204111849d1d1201a47348319096a0ef433180228087010c05780b309f212cc2b28f1911b212e4859812d16222482259c0af008613e478c8957016717dc27c8a6f20ee241401840af815e010c27c853d098218d475b84c3016624440eb8e9d08a211ea059c043015e14f430084c109f218d426180ab1d6e17745888563157a12042598efd15ca05d42a685ab016518d625b84b920122dd4025909318c240ca29ec0af008613042b28b0909f212dc25c8aed216604b40188b111b411306055866b09861302057c565015e14f402184f9096e12e464890931b8604ac4ac847b06ee003424390f50042085c64640af8a7a010c05784f90d7e18d427d8f3321f6095231ac4f90d7e02ac018866b09862bb229ec043015e13e4055853d0c02245c7f38221118514f627c8a6f015624143358031098618d2057c0ab1fce010c27c84b70972324426080af0ac640cc7b340af89f202ba260c4f9097212dc537839b9206036c29e8e8880871ebc2b2804309820e6c78c8a950bee2364859837b162215a21cdc0430bee13f427f879d07361f441bd8fab1622011423047af808613043d78f1912af2a547998f190aca42ca3d7c4fd09fe1bf402185f70f3a13040558af106f6255c00483c90f5e12f400f8b5095e3160c60a495786f60c4c4ab8c808087010c12a49119b422b842a3862311e5010e5fd80431222130405584c3096e2bc46d08ae097f715945fd46bf805a1afa5fdc4c11222010c05584b719221d6433584b7192202ac69390fb009a00b435f85dd16f216ac66a86490512243445685ad113d2de67f187c314971e9c1ec40438086159626182548167292c312886b20b622ca021c0431622244426080ab096e12e402590b32126118422c865f0aca2dd4059800c92ff40fc839888b142e2122059c49d12fe02cc77f4b758016057c87a83e30a992c4629f80f695e312e43ac909301a64272576c4b7005e00ac570909294c300b409682e114c1292e3de87c312ca1e9c31d8a2110d9010e0558fe70085261648a89650f2e126c7c38aed1232427a24dc8af1ba22282057d0b30cbd010e055866b0156244425b8c910eb212e42608c811a4e3d9c859849d008602cc525802d0cbe0084057849a922302ac26c891107362614508c4c315e10e6e27e84ff0dfa0e6c19e85d8930b244405584ff09fa13042ec8c15163e0c4c6a78d270cd5244605584d9130a130c26084fd09fe1bf4508800d0432244443588b310b2256c41849118c4e1ef43e289650ef23ec44884a1195e20cf4508886b115a22cc52b85af193128465788a110c4a1ef44b2863b1f6216ac85b854c95e32454578886b1a0a22ca578c6250f7a259431d8a118d0221b24c2c9851cd128262d68ce4930b095430184fd09fe1bf426080ab1626255c626858312fe0034022804b1bcd25fe004833d0eb208924abca2506260c5c6a78d26917713a401844c1815613041108fe7044629bc25c8d9d01b600c2260c4c1044602ac27f84fd0dfa10b40068fe7067a118422c849d00d219ac39bc9690c922fec60c44c1898202ac2c146eb867a373231acda1096d13060ed8a6f04aa130c25c84b701b63684018439b8156075c2a590b702ed0956055866a83b702ac26c81da84a3227c126c68110c9076e40c817b8d02202a055c0ab02f6076c27c8ac283b705ec24780ab0aee1984785877b094209540ed85850bee15a42b5836b06de09340b1800d008a0864024845f08ba0e4475b879d037a3c6415e8985024e02dc74b8f2f1cc231943e687d91d3e1c2c3438e4b053e28b437587ee83b70954055817b0ef615dc31a81db0c0226ac75c82510cbd076e31a817b0156123c78585770cc2245412a877b09820cd454b804b091e15dc3bd8f0b122a13044ee845d1d6e0cd454b81f515c2174c1cd8e5302ca08740af81630246085c2b682b50722076c05b82091ba63ec43ec86871c96355414f82fd02861c6e7fa87ee8c6b05ec055848f1e1615dc330891504aa1dec27e84ff0cae130419a8635001a058c2b54635891e15dc3bd8f0b122a13044ee873f043e15dc3bd8c15043201241c88da304c51306247845908be1304026842b0752372476c80b11cc2374a12ac17b091e02ac2bb82210e6e095453786350c023ae4332ce77032118d648b839b9fa21164260800d08560dac1cf4255815608840bd857709fa13fc01881bb84462eea0bdc0ab02f613e4242892919b60de41bb8661037607d42fb8f191dc2012400682e704aa2484801873f013218c42d58017017e013440d83b7100907d674e83cd152e007c72641bb815613e466d837706f2088439b8917001905ee05581bb02f617dc39b82ef09fa13fc0fa80311f3219945d38e3285df17dc78c89ab152a0dec2798f5f0402291a0fac17b0e6e02ac2fb84fd09fe) (q (ReplayFast.packedGroup 6 0x16ac22dcf250f0639021c9c6250f76238400690030b561e740e98814871f010c01e833509fe13f455088db0cae4072134c4ff09fa17dc7d58e69001a0e3c4f042098b762b120b8c56502e200f46fd82091fb63b7a104c04304d205c612a84ff09fa13e401e80430156130c6408d27092217b46a783c9078205c41048c8711b6297a104c90f213a041462141db808a00320b8c5f7008a00340188fab0726278201ec03d03b605c43d880ab03b6116c456803d00860e0c22284a10dfe229c2ef894f0cf6227c26185ad116608242108ad08dff05c41098171007a116c0ed80ab10b2010c7d287ff15862224423866b1a4e013437f445b88b600f40ed81710f6302ac0218343067e19ac26184b9096e1ec4492494f812a19ec0eb8eb68cf712e433d909288b709540b881db007a130c25b83ab1a4e0134021897b21663e9432f89730bba084c11b86490b5618a43de87c50f2e1b0c854909b0a36163a0b8c0ab0cd602ac0ed894f10b220c422d89dd007a010c26184b9096e386c06090090ffe0a2c56c8170929f02ac335845b007a130c02181db097203041a1831b0156403415e86291f2e1ef43868a4f100923ce2ba81d68f0f103418b8a9688b7159422d467ba1b223ca22dc043007a09a625c80ab164619aa0edc21503b5096e2a681670f0d082628d8a8514761f543cd867b1231076e2b2803d0086240c25c80d720b22a3a057c84111362a442ef8560807b00f40558818807b02ac7f3803d015e0954021834312e502be12a803d00860d0c27c84fd0156196c32b80af17d2082412d81db0bbe14840be897084b720bc84b885683b70d0c2308c2b0922312c25e804508b62d0c1e6800b044a09a412d40af808600f41a18461009a30ac24884f9015e18a43e286c30436426a057c223007a13e40218c2b09220d0c2308c4b097a0eac110894f0cb602bc0ca804d1b6e192410d85ab0c5a1ef43e287970d861fa42ca90f30bbe076a057c223015d253e2ba8bca924b297c57d8ab8827704ec5b4490f87ba243a01ec0ab1032195c01e467b99ba2494507444387f6283a057c45908c212446258e04807b159433d8219015619ac05784ff007a14f478e403d808619ec05784f9094211846a7821320da0eac02684d90c5a1ef43e286c30ef242a484d90ef0a3600f4221490f8ba60c5c5ab44438a361e5c3c18383046e19242d585370b2e067c2228217001a1d2c17f88c3065e1c9450d844291870f5c288403d8e9610f401e8a190fe91e4e4a788a88d7f0dac18c467b815e19ec35f87928f3b210483589008f2702ac00484fd08c2353c1e683e30cd61cf657b86488cf702bc27f80430cf60c6c19a89dd1e3a003422e8b511b3e0e3457d8f5f0c923cd47b2467b808602ac2308a8f020a2bec324866a8ba715f4275c0150745116e00f833f151d02be27f84fd015e00c2156c49108b502be055866b015e010c33d86491d8e0aac156833f04462d8a057c5d315f60854057439b93421fb20edd099108502be16d84fd008602bc0ed83cd20ad076e19f83e3164612f2057c009066a2d8c5918662808702ac1cd88c310b2010c0ed8095015e1e7439e8793098a3adc2618cf3116615240b3817509d620c23c9cdfb096e12e41e080d301b2008c67980b300191cf60558fe7008602ac1cd88a7113e14643ce802d10d610a40ed80af1bf612dc4878f3311121d641ac883112ae17742cc88dd141616ec3c6879311661bdc39e8d270c920e1c02682891c2d255e05781db1bf602ac25c80d9001a12dc1e080d3004606ac753866a8f3b02bc3ce88d90bfa432c75b479d8f3a00c24a7c82d10aa405444d48f3825a197a1cdc8f3118602bc0ed8043012a085c12a84c3202e0e6a487cdfb09720df4095894091e7230c12a804303b6025405784c3097212dc1cd83c101a6405c01188db0c9202cc1448c9118462012461c0af03b63b6c12a87dd898617347f5479d8156010c0ed80af1c020254015866b0737130c87d8dfb1e660d148738404841320b484b885482f713640bd41e18592232a0b8cfb7188e28b208ac4290bbe1a0462a8d6914c623c428b867303c20d5c08a88c6815f02ac7f380ae816705c42a440af8f3a010c05784b71b3612e405989f50902121c0958ee319ad02ce055879d015e12dc021839b012a02cc104900915c20c540168fd90cbd1f464b480230c9207542a440b3992202ca1cdc0af0f3a12e41cd84b68f5f0b6c32f479d815619ac01780af096e2b8401584b9008602ac693909301f21e744b4894e8f3b0b6c32f85dd16f21cde56988128c6b1a0443344c1827a36c2104c46108b2353c24e806911e5074e312890f1c8102be05584f90086074c26180af09823b4c31240af8442010c27c84fd06fe02bc0e984af174a372a0e9c25503a602bc05584f900862c4c24e8635063608244358889115a2adc4534209815613e405781d31626127431a8f1d068a0cf4104821714be003406a8968841302ac27c80af03a62c4c24e8635067a195c32d84ff09fa010c39b800d006208740b18165040e082486b8cfd0c520afc3e187c70f221a1c3ee4737815613e405781d31626127431a86bf80963c7231ac75908c201a484e44c1915a22cc2d784b283a70954057842d09f202ac11081d317c60cf47c841d388c2116424e806900c21cdc74440af89b202ac50880af09fe) (ReplayFast.packedGroup 6 0x1d7426c860318f20d443de894b0f8a1de427f84fd0696305458882191f5619ac18c839d096a0ef452f82af074225a2216c42906aa287c2608514869718943dd875d042631e41a8843111c2180c6d3884120d63af4122817d1fb905ee01e84d909f213fc27e8871109e05ec43a82cd04fa217a166c575182a0dac770427d89b21a020bdc6250f8a1de43dd875d11c21ef43c185510b5a283446189af0d020cbc392872b02f61cb43dd875d0f7a1e5c236847114360d940cf85e307f616520bdc17b04d3084c41d417b857e0204122879f000903de01e84f901ee05ec1a588ad106202a416d826b114e177c290803d10f6136427c88891b7610c40ee84a115520d4416689650f2e09a4509827d11650fc61af83610862337c0c18d530e4a33bc37d8c00859b177c218852115520d7c1b0875f0f1a2fdc478890b0436211a134c89f0b5a229c2ef87830f2e0b342dc85b70002006c34b87490dda0684134437b8ce634fc288434b807a13e40bd862522021eea188c871104a0c44427427d84fa373419b8319075612d41de8ec71d920a1c2d581950b25081e0ee807f8c4a1f143bc87bb0eba1f0c3c887a70f7a1e0c79a8207104a20bc6da8cd5105a20ac4138e110ab62f942b08ca317660d845fb820d1b621e7c347807f0cdd081e31287bb0eba1ef44a58783040e21e4443889d114a318c2188c7917ee2f7c1b08b7b06be1a3c348807f03c619ba103c6250f761d7447087c30f221e9c103834b1106226c63c8bf711e20d841af890b12dd0d2e31287c50ef21f0c3c887bd0f0628342dc85b7064a094444290f314c628245d984210d1e1cb41b142518c2205a431287bd0f0616b42db85b9141a09ac3dd875d0f2e252c63c8bf721ca318c473868f00fe1b943a08c070342178c134420790e221d443b86111286177c0b4818682f705ec40c41b980ee11aa0bdc17b0c0603dc01e84f909fe13f426c81b90aea39fc0be818f03163054132862917760d443dd88e10eba2fa41768391071a0114024824501760afc76841b989b218943de880d037220bc4158e67174106e631287c70d0e1eec3ae87bd0dee252c0ee81b9110e227442b91030862318c63c828b02d205ac5bd868f0ce62fd448688c700a62cd20dcc62510261eec28d90a282f703dc0dc817a837705f421889cb08d106e62ba8221037505ee07b860305b619ac27c803d1f920c6c1118221001a0dac35f8571096a0ef40fd8ec7050d03de01e84f909b203dc0bd80a90c4a1eec3ae90650d02219c29090a482f703dc01e84f909b206e4103866b09fa13e427f86fd09b200f447b84c70ba20944588817b0a9a21ac418885902ce295c1458b2b0ee90946301856b1796063c6064207840e08463128fc90f8a1de42888bc512c609441a5851b04210d2e2d6825084231a0441186250f7a252c12886810e3a340c430420790d622b444f887b14ae0d2c4f741b98cd6081c32d81b8840f180c27e84f909fe1bf410385691f322f2a103c0f709fa13e427f86fd0c060dec2ec818f001208920dcc4fd09f213fc37e860301ee160c588909d003e00740dc8211040e063c1128009009628a21bdc57106f60c5c00484bd072e367c87840f78cae03da134c59508862d2207bc22305b619ac13e83f101ee09a213ec8f70962198a134c66b04fa12f47b982db0cc613e426c8221001a0ef476380231d92175c2d5854b0966059c31487bd0f861f1437b87910ef23d84134822c84fb13e427e837f0cd600f425a80d7044209f40068649063225a44c743f1844613f427c84ff0dfa03dc00b803d092e00342b4856b163e3e640be818f097a027c4bb8995102e206431287bd0f761e0c47089ff02e332dc40940f78cd613fc27e84f901ee1bf42c040f7885a05c407b8ec907e2372a12ac87110be2cec43b41718446191400681710b560b6c01e84f909b2035c25e828707560c5c0ca81fb0ae212cc31287bd0f761f144a587970eba1de4832859521e609541d0ca3d04d3013467d810a84ab217c539887682e325a42c140df805600bc4908f1881571e1c25f404385ba197a01ec04302e20cfc06f8269007a02ac12a80070986405c1d040ab81be010c0b8833f007a02ac27f82690cd60e8603280430986297c1578ebf028e27a446d4269808605c419a8edf01bf095413480df0986012c25c438f8b76206a134c0ab0cd600f427e80df09fe00c470084f9008602ac2618ebf04d2087c06f426984d220c442c88890ffe211c15f83a084d3116c40440df84aa02ac021817104d20cd401e84c30972037c06d80d3001a236c10e864905120e3c625845d0906202440c845b8c4a1eec4708eba871f130c25c8e1b0f520134486881881bf09a426184b7097205c41c78043067e0cd41a1831b007a02ac06f801d01ae2a8407d8beb0c9216ac2cc84831cd617b444f88a715b2116a2f6c6250f7a1eec3c188e10f3a39042b2c88507271fec4218a1710a9037e01187dd01bd0e3e021833f066a0d0c01e85651e3217dc46c8e83124232cc7d54269815600f40b8831b00860d0c19a8269071e17b427f84fd1cd217fc00690030b560e4c31287bd0f0625943c98e411056214c4b388a0872720c442c889f1166229c7be8e40871f02ac27c8043007a05c419a826909fe13f42f6838f1cd6195c19a834306360e4c42c889f114e00344239003057e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9541c18206859f18b43e187bb0f2223842b08e92830f21dc43c85df10f621d431282cf0c2216b43e187bb02d2074c3d3879111c2061a0f0c35f06c20784485846c886b180c07b8e87040200ac53782e504d210d440c84e309ce00bc231860304023b3421882df057a0774250843d0066006441b8841118e18943de87c712961a1c5bd83239a7a13e200cc4e309ce10c431487bd0f761f1c4a5870d11c21a1c69e8695118e1a6c36580cf096a09141378a1700321a3a137c28d05ea06fc13740198d2a1abc31487bd0dee252c00c862b064601740a689f689f336c4339828d05e912d631487c70d0e1f0c3d387bd1296214c5bd8c1b0ce6070c2df871c887b0b7c15e855103ba00340a5843d100d116e1468672887b18943dd88e100521b8c0c4824485cb00241728570886b09a407b84311d0e0804301857106a211a437987c51fc510b62d1837b9d4e190c7a842e5862e394a0ddcdbb0c520a2c3de87bb0f8a1f1c21a8cc712961bdc3ae87790d0e08ac5fb8c7900a60d8456d808505821ad4501837a81ef39a427c880f085a00f426c84f909fa13fc0ee80f71c0217fc172803f0cc209a40dd803d007e25b43e987d70eae1d843bc8a4314ae144418d880b083631ec75441bb90a210f41a88c790ebe1d844a589650eea1a9c0dd443d974e30544298e4f0aee21341958e64885b351417244018c5e3ba21aec4310f7a1eec3a5875d0a4a31e461d8bf685cb0b9433541bb90b62ecc52185350a22230c5b481bb193d0b9613482e5085a03dc2008213007a136470084f9015218943e287790f8e1a1c3e187910f7a1bdc3c181dd087a0d741a886250f8e1a1c3dd875d17ee087440a836108b608fc0ee84b517ea201225aca4915b5116e21886250f761d740198c2f001a24cc18d8750887b18943e287790f8e1a1c3dd875d0f861e443de86f70f0631e41aec885104e2ecc14589f717ea24340b3805306ba220c2e28405162215321aec51906b910b607b803d09f20b941348401134e380405486250f7a2154428821d085a214c28c8d7e885b17146be87668803116c27c880f06a200f426c84f903ba03dc70080a90c4a1eec3ae83ad0f8e1a1c47087bd0dee1e0c2ff840106c20d7c749842d15fa269c42090e30a3216ac29b831b225910b65fb881f0516331c1158bf5185e2b6a200c6250f8a1de426c8bb30f761d745fb87bd129610c43e3868711c21f0c3d386f70bfe38040ee8843057e09140408083096620b457e89a71136438c5bd85ab085a10f4210840119c912ce1458a031ae63594602445b807a136427c81dd01ee380405486250f761d743e28779075a1f1c34388e10f861e443de86f70f0631e41768885057e09141238bb30306110c4138afd110614642ac845b134e37da22dc92d1c8228144618eee88870afc145822904562fd45018035180a2cdc2f48558875b3d4c42a8851106e11a42368081010633bc2928ebc874320ec808862d0f7623843ae8245048e060c040808319de328c23485e908763a4a172c8190c4a09a427c880f01ee1eec3ae85ff1c02136463c835109e631340be87bb11c220245758806859b2e345c341bb976614d46ef418f8a422e1a0c5c84f187e21f20bdc7e9149a201a07bc0f7037600f401f860309fa13e42b98ba702f615ac0c7818b0cc22f2c7cc8391071a2eec1a083ad0092012c02282631ee602dc08184d68377205c07b803d007e13e42ea82690742084c26c81bb17860b3440784430fda050c330884918660b92221c431149a1fa2166cf5310a220dc53d87ee8377084c3018809101e0b344328841057e2a2c381876103760912166c51b059a202a1d0c60309b20e842bb88090d32201c4078431116e0afc56f862106a21c244e4856e87431984405891510120e844f7882b12b622821d0c6830faa34c440d42cd886216b44f34269807a20320bdc03d007e180c2ea84ff09fa13e42b982cd174e17647cc8b1f0a8e075c3308623154e0e5a07bc17b04d203dc01e84f90d1509a627c880f01ee0e84296817b044e00f40ee84d904d221e431288a508621eec3e2875d0ef211b463c89ed17660d841af84430c4a1f143bc87bb0eba29140418081118e1aac393805d1266230c198426982f6441475e8268887b10c431287bb0eba11b40408083148a31e4463869f0d561cc402e8365135e24ca134c17b01ee00f426c88770bbe116c1b0835f0c4a1f0c3dd879111c21d74478843d08da242c134443d84d2078621e81e11521116e65188de874313e40bd803d09b23cd431287bd0f861f143c187a70f221de41d0888510e2221c87988831e4e362c5d98a6314122f942d683250842185c1b1820d1ded110e1098844874305ec01e862501ee089c16787bd069710c435e42cf8c4a1f0c3c887a70f7a1e0c43c887710ea16b43088a0d0bbe23c416786170f3e1cac10686da84ab18943e287790f761d743e187910f4e1ef43c18f35214e18d48328255086231e45fb8bb30b6e24e41af85ad0bbe23c430b879f12160834472417b903203dc10a8603007a13e426c86250f7623843ae817b10f2221c42b8c7906a2084c42282bf139e09120bdc0f7042a13e427f84fd09b205ec1a5885107420b346bd43a18c4a1f1c34387bb11c21ef4113888317fe16b430889790f060afc3a58245140a1e7c68d434b81ee08540bd86250f76) (ReplayFast.packedGroup 6 0x10a45b4886118c6208a0d9c87b10f2258c5048874818703dc01e80c3007e1754743860303fa19840d9820101be3ca42d485730c5e34941f185db08f612e400e8e4c8403030c07b81b3007a00fc01586030baa3a1c10082e5005e07d43d9847a836703dc015803d018600fc30185d51d0e0804172802f0366037c68484f2836700bc01e80c3007e180c07b8e87040200ac2ea82e5152e06cc2bb8920836700ac01786fd0096003207ac0090b7d030e40c866b05be03dc16d80c301ea188413481b301ee17fc58481fd057a02542dc90ed005600bc0a590031d4e16ac0738217102a189c3de86f70f8e1a1c3dd88e10f861e443c1837b103e21041458d2b21090dee0ee824700ee25041a8844310090b7e16d8808836706cc2ff865f03fa0dec79441b380562c3400640f581ee030c2ff90ed05b606cc0ee803d1d0e0af410081fd152a15c475385a3085a00341a880e7099216ac2e2814b101e0dc410b84b9018218943de87c70d0e1f143bc87c30e761e9c38680f505be09bc2128bf5180a2da41fc8510884b208c54f882a85bf20ec43a885f12c6209450f84250712431c4fd40f5909e214c54f884c818700bc01580f705b61884061821f1ca62b841ee82df012a18943de87c301ea1bdc3c88857088e152c10981672205111e45290ed0bba00f479a855906a2250423c80910ba6127a07ac02f005603dc16d8621018643b410f8e5315c20f741d585dd05be025401e87bd0f861e4407a85210ab20d444a08479012213ac24f40f58f2e1bdc42a8dd11136084c2a58bcd1059030e40b862905b6188416f87c30f221ef43cb80f7005e025401580c3102a298c1a889d907562b844e88b5281871f0c3c887bd0f2e03dc2f681dd0056128479a85530c462c2415e80c30bbe19ea061c7c70d0e1eec47087bd0f06210c44d8663086e18444a185b70bc61d2c1228a05029a0c942238bdd0cea1a3c0618141051e03d2311c0f70bda154c79a87c30f221ef43cb802b0942177431186630cf7298c1a889d90756374440946638f7623843de87970f06210c44d84370c2228244a185b71ba209140a68421064a1d12311c7c30f221ef43cb905514c60d444ec83ab16a637448358baa8aa71f0c3c887bd0f0600ac01788550aa6298c1a8894120823a922f6c03d10ee213c808883b0c5a1f0c3dd879111c2298c12383511c310b7e31082db005600bc07b803d1d0e180c16f820105ca07d454b894108f63db41b8849f1dc21eb44cc4553909a27bc429430b987218943e1879114c61f1c34387a70f7a1bdc290830b17ea2fbc1ab84fc85b719ac10d85ed0aa603dc10a8a6f1c0200ac01786290f7a1f0c3e2894b0f4e1e443bc8621122e0b6c110800d0b7e17640de8581132a0c6c2278115900a016c40b811510150b6e16d8b090bba00bc07b8e01122e29bc0158f350ab20d447528d4a8c4306cc40745ed81ee29bc40a45d991ee2fe22dfc3691d49154e01e80f714de38040d9802f10e221dc43c8f550c52177c48b87c30f2215641a8894100ee086c2ef86290f861e442ac83510f8a1de43dd88e10f4e00ac41d8ea5048e217c1648357175a13f221ac4e30a461494338808113fa1c442a984fe864713fc0f0425589ce350a0d9c1b30cd5081e31287bd12961e0c452889b105a095412841b3886a03dc0d98095040e0c8c2dcc02b005e17fc2e28b2720322cc481589c4864700f4231843504d206cc054820701ee0c8c2b788168b270c6c701456f8a423af22adc21d043e288a191c09510aa229421881dd0c4a1ef43e187bb0f8e1bdc3d3868706462ac41d6c7bb11c21ef415f8aeb048e1d2c04085270a52358a191c82d05162fd434489f7121a149c294816700a619c42a488c70b5610842f18614840f12840ee803d08c610d413481b301ee02a410385ff21da205421886250f761ef44a587c70d0e23841d684e709c612d4001884116f6197c15e83228007138c15f8e930006006225ac46321bd0eb60ee803d08c610d413480a901ee17fc87684310c4a1eec3ae88e108d20eb41af83611d26201a191c323118d12ce2188855108620b415f8aeb1aa60a2c5f8895f003212cc234420784d200f42318435036602a421886250d7a1ef20d9c819040e03dc3d785dd04d210d425a88150c4a1eec3de894b0f861e4437b82151c0207742ad882f09ce138c631821b105e21140d98b0f053630122adc6250f861e9c3c8856108621eec3ae852d03ba14844d6893909ff139c33e872b0df6380a27ecc55063d12d621a8269086218943dd875d11c21f0c3c880f70f5e177470081dd08da11a410d8815096a21146a98b0f1e9912d61348625086a10c43e187910f761d7423480f70f5e177410d881511c23d640f08806840f09a47008431086a00f40ee84a11e6a18943de87c30f761e0c4a587910eba12d42ee8215040e095449c81c3043605b20e1c431113a20bc2738c0b118d05b679a86250f861e443de8783129610c43dd875d04aa156c35285591272139c21886250f7a252c3c18029118e1b640b688411816207a0b6c6250f861e9c233879108621eec3de894b11c22c3c0b683f1105505b631287c70d0e1f0c3d387bd12961e0c3088c0b038605b212ac8a5113616dc12a44b585b610f607b865e8367238442281b3105d0956452889b105a139c27185b918c61a42103c46303ba)) (q (ReplayFast.packedGroup 6 0x17dc2ee884f107621dc43a8b910ab20d8416740198086009c06180f7087a09a400c809518da201c250803d0086009c07b86250f7a1f1c34387bb0eba238454a82bd1012091400180c305c6043437b84a1019e052c0bf8f17096500660218027018600642e28c6d162242ba00cc269008610f415e88070c521f1c34387bb0eba23843e187a709422024575824702fa02042b8835118f2006458d81ef05f6143c30d40038c4a1eec3ae811d11c2047c12282cf030a155c0018c78823f0afc25a40cf90aa210c82a889b129634f4386843116f6033c1928a42819f091c040867700fe1b2c067826e808719ac01380c301ee010c2fe8f7b00620154110800d023e240a021c0f70186010c32f8031078e235c25f8643050502a643686cf114101fe349868f0cea0fe4040824880b71ca406d800b152d009e335807f007a009c02d821b015101fe013805b007a03dc03f8095037621c444390f3110a0c2c42841c381e2398a0ddc027007a03dc02d823f00fe025440a80c303da0fcc0f8856f10ae084c31287bd12961f1c34387c30f221bdc3c1882f22060a2c0dd81670386152c18d878a83873cd41dd81c283e300f402d802700fe084c18841ed8c12061e874803080ff086c013c81900b600f40138879110e211445286290f761d7403f811d86c20d9a03fc03d10f218a43dd88e10f861e44452807f161e158408e816d830a0b1c122411d88621eec3ae82550f861e9c3de88a5118e19c41a5843706ba14b421a407f807a21e421886290f7a229407b85dd0cbe0af447185550e95009e02d803d00fe203c01384310c4a1ef46538814804f21dc427883b0bbe0b3c01384e3074101fe03f880e815f08342d9861680ff085402d80f70c521f0c3c887bb11c201fc134875d0f7a252c29687a704d6030c325840307e602bc08e816d105a207c4a38a630ac223c40c2832282db18a43de894b0f8e1a1c69e87c30f4e0fcc3dd875d11c21e4437b8187108614842b081ed02da16c42d98c030e2d07b631488ef0f89061e69e843104aa091427e816d140616c43398db10036231c30d82fb0e5605fc2879013135e1bea08ec431023a09540c38be7147a20b40288561119623c208ec843128e158447881ed09fe2fdc08e82d6830f10c412a82c7118e05b42d88ba282db185c30a8d3f1b6102be07b80c300b618a43de894b0f861e9c3dd88e104d2100c1f987c70d0e1f143bc86f70bba177c2f28db51086354c631869f0dc202bc32f82bd048a280c0c48b691ae6145c179861c815f161c75e407f807a18a43e1879100b6061c01e86290f76128447087c30f221e9c3de894b0c72030c07b840307e602bc0f8807f11362104415894714c6158447882c712160fc203fc6290f861e9c3de87830b5a27bc30b820b02da01fa0f8c1f10bbe081a057c6290f7623843e18791015e18a43e386870f7a252c69e878304d618442db82e5140a00942738251054d100e30480430061061e43b883b10ea061c2ef83ad830a382a02dc81900b6084c1d6405b902e00f41d6823f00b603dc0618403021a0b844068425100a18a43de870d10120a2c5278d1f13a603040468139026d109640286290f761ef437b875d1012203c65a828b0eb60b04212440380620fcc300865f057a201431487bb0f8e1a1c3de870d101232d420144258d1208ac293852900a619d4338869f0d6a02146cb440385162fd4527905f0d12243401b820b0a4e14a446443ad875a20621fcc69b0cde02046cb43ad900e016c07b80c3135600c4134842520a615441fc8659101e18a43dd88e1048e01dc3e386870f7a1c342188817075a067420187aa884b016c404440384ee04e4060813687f3030c07b8a610cbd0dee0f3827086cf138c63c42e58c521f1c3438611140a1ef43c185b70f761d743e187a7129610c469e82db0ce6179420188c685b716b45048d870c2d080642b82bf1089027e835884080b7086c07b80c3007a016c15e82dd0402196401889d707e60854132809f05b60b9443d409f802e125c6ec8145099203fc481809f1dc90b6e24b8265101a205c40286290f8e1a1c3e187a7002e0b6c2f2820b0c360bec09c8dd9064f10a40a187f085b718a43e386870f7623843de86f71296203c403880b1a7a354c4638a030ce60c9c701420180b60b7406182111032016c10080c310263dd440b89430636088c1b78f5f06cd080610a8583007a030c02d82bd05ba08041bd82db1f910dee01e80c301ee016c15e82dd040200c41fc8145092e18943de87bb0f06238400b82651bb20dea1fcc0d70992368425d437b902e32dc48042e59112211c4188e370ffd080643d8871006221e441d887510be209431283f30b5a250c6b087bb16420ca44708d531b61016e07b865f0c02245c100805b044215d410a800d066e265202dc20101ee197c30085dd007a030c10880db0972085454b88f705fe06f41c18fc9101e203440c84310c4a18ac3de87c312961e9c62b88051842016c00d868f0e5619bc0f1833084231804018420181ee197c30085dd01860804110803101b6372c25c84bf0bb20c5432186470a9a0734143420181ee030c01e803101b612e410a88f7037a3f2408681b305b6189410887bb05be238410081390a1e04dc69c8a8085bf2eac6f442db90d60cac44f42018c4a1ef43e287c712961de434385170f56) (ReplayFast.packedGroup 6 0x2560018045007a00fc2b9805b0bee15ac0618de0808b000c07b803d007e016c2fb8f19008a175406180a519ee395404a84b908f602a4317856a812b00f400185d5018603dc01f805b1e3217dc02280a519ee02542bb856b097202a61748d251826168a052c019078e2cb485d8cc2812b00f400180f7007e016c2ea82ee80b703dc001803d007e01142ea805b0ae6244425b84bf012a44c2049c03d007e15cc27d8c890126248c10f9108812b00f4001803f008a016c2b9891101ee12dc25f82e9154e034c87c8022812700f42ea89ab007d016e01e8003007e03dc02d8093012a029401e8003007e03dc02d8093012a011448a88cf0bba37a42ea811f029602a415f80c1015612fc4a08479075601dc31789850ada1c040be824a8127024c022800300b600f401f80f71c7a0f9c06c802d022a39b454b411586d63aa206cc00301ee00f402283e71c7a0364049805b005a175401f8115152e030448a881b10123c1440341158bba15dc48a836b06320e7c1d58495130a062c3808719022a25fc3ea879b0936058472487fd12321fe208ac85110a6216c5cc8e588127036404985dd008a2454109877e812700f40018045122a03642ee8de90cb2016c01685d5007e03dc08a811f012602a406080ab097e12e41d589850e022a5c1de82bf09ae15b4081817d026e01dc125412d857e090a054c91505be3c1405488ae823f21f44b18ad0822b00f402280f701b21774001891500b617543178631002e04541d584bf1d3a048c05e87071035045648a8a7510350366001805b01ee025632f82e1005a00f4549803e80b700f400185d5008a00fc06180f71c7a22ec7ec805a81273d4c429885b15aa213202dc003007a00fc06180f70422197a022c6610005010e612896c8007206433580f70006010c022821b043a00b4061805b13b23bc42bd405b8006010c02283730ed10116021800301ee016c4b5804480b73a847d18b08808b010c00180f7005a024c4a08479008a122c4f14045800603dc02180931282030c110805b007a0114045800d042a176446681bd063618a43de894b101a113c31487c50ef21f0c3c887a7022a2052049c415081a3ff4584405b86f218045234045807a127c1f240438cd6016c07b80c3000600c408f8045012a010c54a81311d06250423d88f706fa0e340eb800301ee030c01880430262016c08f8a95008a25041be81ed05c23a0c47b81bd06a20af408684630c9612841348ee10c4e1f143e386870ef23d5c0dd85e90bd619f43b784f50a22184c0e1404381ee030c001805b023e011404a8031007a2c240c28043080a2bf447e854703da0cdc1a0815f0ed2439c00687650992024c48940438006030c0188043012e250406c83690ed1036607b80c30006016c08f8045161217740188043012e25041a8803d0c4a1f0c3c880d9030e1cec3de870d030a366c25f85a7042603040ca812d1bea2aec870412d9c8a226a021c05b01ee00f400180c3023e00c40968abd12b20f2403b808f1dc2189c3dd87c50f8e2384361868721fa010c50a8b0080874044021412d808a016c07b803d00062c242ee80c3023e00c41a8812d06d207b477086270f861f1c3c88687037603620f6c08f1a7506ee0c381b31bea1464870809f1ce906ce82a8f56830f214c42a85191be904b6022812d0c4906162cc8c70825b00f40018b090bba0d443e1879101b21cec4058a9f1025036643b899310e9011607b80c30006016c08f8031007a3c642fb8019152a04c40938e83128211ec321909106e23b84006849f008a266202dc00301ee030c01880d900b619aa06cc131025a02ac4a0405b8186000c584860900b6029677e894100eb087410f8c6080b7030c0018b0901ee182402d8031007a02940fa8a97128211ec85c80d901a60dc4630849f042e01d44cc414b90ae214c367884c814b052c0618003161203dc30485dd00b600c4086803d06ee2af44ac84790756402403b808f025612e424f862711ee23cc3de87c30f761f140de87970f4e238436180a5142a05864228dd11081029642b87ef10a6050c05282da8297030c0018b0901ee18242ee805b006200f4427883b2022052c0fa894106a2158c1b8896310be18b40d98d6b0f85052e01e88790bba0ddc55e895908f20eac8048077011e04ac25c8247093e23dc38088f30f2e374443a411f88ca17346c1405b818603dc01e8f75023e016c018411f81ee030c0018b090062036c25c8643097e402454b85d90c8e0a1c0e6854d032a1e1c4ac808f00ee0eac01e82150bba189c13487bd0f8a1e5c361900b0b2a16b487b8cd48007000c40c40cf8bd60eb2001c0030cd5009e0b081908007009c00185fd01ee0f1c6394043904a31643f94003901e009c07b80430186000c067803d00322bf404a840502ce047c2e285930a8d047e4278ecf1049033e01380f70186000c1348043019e17740a587690c4a1eec3ae87c30f2210c43de86f7129600646fd811f11ee0d4451e81bd042611bc2ac80350a3243844298b3713ed052e07b80c300322052067c0f70186061a00ccf031e31000e01380f7008600f400c85f7012a000c2e2854706364132001c027003217dc01e8043019e17742508003100d047e54e87508007047c0018814823f18943dd875d11c21f0c3c88855023a158408f8a90819f00f431287c30f22))) (q (q (ReplayFast.packedGroup 6 0x27740f5848f09863c746488c4f0a7a12da06ac4c3067a0d145d487d102c60354006406f902e0854261800301ba121424980d71a4e323c625850919f21434741822300de36dc00e8287044206da06dc06f1b6e43c206bc0dd091e18bc24984850dfa130c001831b1e3a035c06d84e7192212dc26c850903ea0e642098569195e1f943bc8465195a261a06ec6fd0986116418d8f1d01ae139c06e821b102616b44038815059639044cf8e3a81bb130c22c8f1d01ae036c0a281eb042a312c06e86fd04423f0c00684d9066a0c4c10d84eb0c62005c05e807705be201a37ec003103911364588887114a21a45e28f2b09ca329422644e7868a25a476444bd801a000c69384e7062e12f224bc4970ff11bee62c87e88a0f141c4198e8114d11b8e4008aad10d91b864008849106621f4875885a8b7f16bc82d42318bfa42f2098cd8f0ff227bc3f840d38dc221e204cc5c5046215cc04c803f01a6198431781310b8a366c2168ccd0b4104c623c847d02662d14285840f0b41034e04c8231042a19843178131042611e423e82191b79026611885730b8a121433080991b8201043dc821501a502662b9833d059e0124006821d02ca02642d385a300562c52118c5c5080a1bec37184850c6e08c40af81db1b9a07ac2df46e38b8a151c20288fd1f721b8a37dc5c50a8e101419e831511fa1b8e10a8c668dc31ff44498d8f105d1b6e10982191b9d1b6640886cf88662032141c47908fa0a0c0998e9b08bd1af621c88108d4f202c40789ed10291a9644284ef11211a66665888e893f127c40a468b891215dc1b888cf082e0f9a33dc4890aee0dc433386570c6e11fc77e8eeb011e098a24bc4970fe5174e0a185d28bb3085c2ec413b8a2604ec28846639ff60fe420887988c472f045aa462180fa1092309c4db153110f621e8cf28817111c23c42b7891215e452e8371188a102c15b460980163daa19dc33b0a99181e26f89888bdf371425245ed8c5e2b5a2f3cdef16a901e62e880788bb3085410c8f9d1d29174e63e8aac8b7f151c2a48dff0e2a16e63cc84110b45083e110820e8b6f32242b68ba91f3224722c9c5e917da1852175c02d05d5163e2d185a907c60f2a2c3c40d0b5115ee5c089b488df11a423784db0f9515be1bc813519b5157e5de8d928ab3146421986d28aaf21b4432812110cd155643384431135154e68587f48a83179c6d443f58a6a144406683f50e8d149e42f887310e2070c6978a7713d9141e3f58aad104513fe4119063104d018e031800c83af1d843ab81c303ae409227dccbf0c7513de2918bce824b0494085439f866a0e7a1f3c47d07ce11e227ad061006113ae09a8c14896b17dc25a84f289cf15a486d820281e710e407944e3955e391a204c6371db2102225ecd4f1e4612f20adc15b0321135e6c289371b1103ce27789b31b0900060b480011a6e08a40798b9a896b304c2d444b3800612cc2d185a11d22008406244b38006171c2e480c51d2216a224fd0cd0da5126e072814702150bae01782ea892f0cac3f844778ffa224c422843914f50fb61f6845888cb1fec51b886688b7116422e83ed1171092e125847c889f12141b885771586111e20482b68887295c3aa88fe887b15047cd443b90ca16b44344437963221d221ac8c3089110b62e28c68884b36242778bb88807136c53d43f9803a06b475340a9887602a21f9c45f07d62ba21f8c0811216157c2ae85eb17c10d3641187f1069a000c3308863132e21b21f3c477026630521a6c86f104611143f8834d0022218c21984df1a15046608c864c87cb1214130818700d6345a1e6c37114ba31dc2058202878f3ab45b543b3876617bc2c741cf8e6a04241f58315039e008a1d6c33d08c21cd42a643a189ca136c4258003107d0e7610c8217042a003419e80d3184d0e365d38377188a15cc303815b068d0dbe00e84d486cf04543fc4361833a09c21aec28f08b50d6e6f8863e869708146d08ddc864726e43f087031bf90bee60880030385015e41d887110fe015c4398d89126e193a0e1c2fb038621c2188cc0f1362401a185c2cb107d0bee0e18b0285df29643fa42e993620912172c1430fe50b7e55f89b485b7137c52b428388fa11e4099828285af07ac2618c50859f12146678928854f00b409989a519b50a0e74d809908ba0024137c4cb0691010622f8efb00820024494903508f909a62de8e0884a3056c5d4422f82ce08ba125c395002d090e294874a842336841e64207826607d628380030a1907c66c0887283af112c0e1c433086222020ddc7d30eae3c6a0ccc7051119062e2ba8546830f01b413084931d6a02fa0c2c1990ae6152c1ce81730432084c7708ac7062e13a40b0c4b7189e32520a5cd5d0a2d00a60c486df0dc619c4014843b09c60d6c23441318b8a23f409884150ac618346cd9020826316842d183171f7215347708714823f05943e485a307c616a208ac4391a99044e32b8659026d03de23c847d0a02140c024800d006217fc3e440d98bfa17dc1be40d399e615340ba81731d2a0f8401140a580060292061c1130222091a054c5270e95029627b83710405025643f91211145024e001866880b734c43e988171026202c022c78513dd00f62ff90ec8033067c1384003807a03dc0618003007e016c2fb8045174e024c00c8094812700f401f836f0125) (ReplayFast.packedGroup 6 0x16ac04b822113222f2a04bc333078627c2039c10100e615e42ad4073812e1714158807d099e040467980bf091a18cc10d821f056a01ca05fc097047e01f408082b10b8a16ac10e880f093202fc10cc8110c960bec26d863b0fa61d5c3b090251e360c6c6d540bf915221f410c8896812f08fc2e282b100fa16ac04b80bf04be38b40db88a910fa225c44582198c261ae20dbc80f002e204426d863b0fa61d840eb8d81009a01dc05d40bf80fa025c2e282b1020216ac00a880f017e06d640d880511a21f4c3eb87570ef220344f987f71a5e1fc205fc097043a02fc2bc81010b922f2c36b802f0bfa2d7c0da865f0b5212cc1ee83a6817f15e404b810105b208845e586d708123bb204bc5c5056201f4267810119e6086c10e82b5043e003405f8bcb0af218c40db807380e6126c01582e1012e2e1205fc53f062618dc127847c80fb02fc03e8101043a2b3205fc07d19e6087448d87b880fb2d941588cf30b8e01f424287b9059e0cf4024800d01ee059406280d90b5101f640785c519e60ac4080807d092601a400b85ab0726086405f80770c62083c1cb87d31cb6206a1cbc7611b0220421c9c5c519e60ac4080807d092601a4759407d8b56203c40d807d09b6204203ec6bd00fa1d7c4b288d1100908660348493016d01f6676902708da27b403e87f083e31c0c3b0880f13da0e4a080c2170432003410a8213056233cc2e285ab020201b419e845f0926123c242881b101e1af41cb4101856233cc2e285ab082609840ef8017089a10f44078213002e019c267810103e204e440d82958c76259414a880a83e3042c78f80b482030ccc0338289020208d440d863d016a152c3e9807706361d8478d81f0887b09846798067087a04042f6444d84c233cc033848d137a02fc080843c8827171410a821307cb201c1e1c809077b206c1d0c2bf1ada1fa21ccc8610fe229ec41c43978c761f4c38187611016203c1c9835908dd0d2e43e884f1ada1fca199c7570fa618ec40d42d389de3b0a15bc4df10210ace26f87f685631714022423787923732117c6490a9e0a24117421183a212d20dbc09104be06da103c069098a1172102c01707ca2d3a0c2cc910f6e36b42d04179809a13c20b8c2b102f105862bb898d0cc219ea03ac48d00ea22fa037c57700dd03ee392872b0dca1a6c337801b124e13842208c5281ab050428a40ab859626fa04ac7eb0646209a038c3a1107901be345898c80970044022c0030ccd0046037804b01f6025401f8003002203542bb8213008a01c4317847b08f2335c05540d580de012c07d803f0006004406a8160808b000c02241618006085c77082131d320dac02240d581f601bc01f80a5842e1b6a038c0a500de012c07d80950006004426c8213103a29043f2877902e23432025c09500e2131c26488f700de00fc00180110ae617442a380b3002a012c09a80d504060adc18989de8097000c02583130786080a025c211001a012c25f40d58a1204d41cc82030ad60c4c3b48190812b01c447b80fb00de00fc10b823704323b8406a8333012a12346308479095e0c6204ac06f007e01c447b80fb01aa084c001823700220116022809481ab15cc03c40458006011204dc4290c4501c60388237002e0614109818500de00fc10e80030022087c04d80d5096e04d40b040d5840a035204dc18500de00fc10e821f001a01c411b823b04be000c008876309d218bc7ad820709721eb404d423b84be123404881b78426005c6ba418580e208dc037803f000600440c281b70ae638a4573892302be0d1a0dbc00300de00440388237102e05c611d8171086e06dc427423b86221e044a48d511039025645882fb012906160018071046e01bc01f8011030a01142b988090236182474c82191dc20c5c1ba8160808b204c40683110446202c3f08045102d06160018071046e01bc45882fb030a0256451809505a5061600180111f4e00fc2b981850c123ee474c84b708263e6211bc06f007e000c0088bc31e7d0296037803f0aee029446742239aa23fca038c07101f60024770420587c61cf20dbc87f12c620ec6f587da80e301bc038800300220e5c037803f036e15cc0388205026a12da102c06f007e01c40db82050016005400f85730856088c52e815f1245088e03884b700e2313c0fa42058ae6003462784b709d604d41bb81f4836f000c03780111e7e06dc00f8afb14bd06de038806f000600441cb407180e203ec52f83bd1dc101c6037803f00060f8c06a85730bae2bec318807101f701bc00180dd80223cfa06ac0d5040a084206dc3770ad10356208860b21ea00ac58f406f80061114261806f01aa32046e08d27092618bc2478d4f075603ec32485ab01b625a42e8806d191a136428483990696037445889db10de29cc45540dd9e5632bc3ef87e50f2e1de46868e7308c9036e261806f01aa349c6a780fb0c920f8c6408493036e312c06e80da836f0354640848f092601bc31784c301f619246938d4f0b560eac6e080031fb6085c10984bd0622204c40e8a39089903ee06a8c81092601bc693862f0c8a035c2a782370986353c62580db15ee037667c90aa81af04140ea823b0565035603784c313ba3c740f58ae90c5e18cc24780d7068a035407d87d081ab000c2618f1d01aa03044ee86490a8a08f47b4881d10123cac26940d780de)) (q (ReplayFast.packedGroup 6 0x125406e88990af2207452087e10fca1d5c3b08779101a203c1edca43063614445fe8c7885cb22640e180150c9a23ec17243a38aa6209a172c64d0fc21f943b0877905de144c288846908360d441d1831b08920b92111c17b1e7d037606e817b8af208540bd870f002105ee77082130af208541e681df002a088c40e817b1011088e2448369081505ee18881c304461f943bc889902f60bba1e6c4050b8a05766ff85470f320d0419b802f02ba06d21e3c36b1b99069e10981a71dc10e9e22e845900d2236c762437180d6104a101c48519b611f409983e8836b168c2d38411079502b61b883cd040602b409a81b4816315e41a189610162357a15ac2151011067e02c880f056a11b440b881d0006067c408438d805e00ac0fa8a6e856b0f1c40d41af90c2222c4388ad51105067e2d784db074d05e654284768263097c15a405988da0c7440d8eb1089a177406d817900b2373440489bd188a40fc3eb877919d2122c3f44059889a05e431b8eb1089a17742468c7702f2258406d84af00963a2c33089150ed2373425983db0dc2141c06983b7033e04c402c4179835e3ac422685dd095e05e41c6856a87b7252c3ab87730fa618ec371419f90fa1fcc4b18d0682f3067c1e383db000612bc48a88171d62113400a8179088f0dc42448447119d12ce3c486830d0a1f5431d8897106620046c7887c895f3ac422682538bba036c77041af889a0f6c0cf8eb10bba036c2b4856b035e24a42818a2f1dc2098a0d7ceb1089a177406d8dcd101215ac63b83c7033e094c3f4881b1016201c14881ae8917206c2d78d310fae1de4556880a87b7199c1e3c6611d15067e236819f063b198440e419f8cce206c40b85af00060984758806f00ea178c24588092086126c408880b100e20142148a13197a3c1c1ad83c70faa1f342c5819f021e032c0638db10e16087c18e83da89171774758844d0915126e82988088917036c6e6447f819a12aa237c433194d1136226846d8bc2205a226c81d0cc21132233c89b0bbe2272226c04b102e3ac42b98915089a119c0bcc81b1022202c40988050c76146c70a8a3b0fae203418d8779155a34bc3f4880f02f2357a233ceb10ae6113400b881b1016204c28d8e15155e20343eb81870ef22ab43f4418784c2061a232c8670bbe21a2226c8170aee3aba21ec5730a8d107677080a507920ddc3b183188827117c204c33d1dc10eb61d6823c85d30d0c2bc848f05d10eb61d68ee0880f133457c896902ea3b84201c33d0a990ffe26d8c3d1b010fc626e841d0a210fa674d910b0692117a1f2c105050d0f762f585f2878710e46f243b3900a204440689510fd10ea65df85b680b31fdc02c8872874f10e427d85891cad0e9603b893a873f4234579439786d20e7a1bcc37913f10e4e21c8e2308d10e4652889c6830f01ac24981871a21001e1c8812b000d0e46798812b01c10e162f4860f07fe1b7201cc03918fd0db612f876c86c3089c79f4205871a2a920a2cbc30409023612e877b092601ac00b80bb030e29c40468144868f085c006433388c21164178c4931c1d0ba61d483a5080e0fa44cd42e3955a2132170c5410ab21f8216cc4db19362aba168cdff05f10ad62498636856721346c98850852b122400a857706e2102a127c5950b2e17942f18c36844b14a42c8421f8cea19c434f82d106c1087609985fa84230e14224408381060fc207bc00301ed06ce0d9885483fb14642c941ed847e0ba20ddc5f7042106de025809281c714841d940658bee1682006c06500190186030800c80930124006403380660032004c00901c5038600480e081cb0024072409d80120272003c00701c106d61b6848b08fd00f6017802b03ea00f20d7c2bf0ba5025e21c8402811719345aa8fb480fb1fc41598a5680e7171433381010b8a01f403981b7036a201440d9043133a059c0458ae71245022e03981b7012e06d4080863704c61714402881b208616ac158807d1cb62034199899d02ce152c18d8a43101e1f5c3bc83b7009a0ad42678cf30b8e0cdc0dd802f0bfe0f2c2d481af03fa03dc112865f0722022c26c8cfb016d06ee5b681bb0cbe0b8c67b8127021506ee2fe81ed006106d604b80730b8a0ac403e81010b56206c0da821d08c6087a0dbc0730b8a0ac403e81010b5606ec0db8463043a206c10fc579102a028431d87d30faa1f5c3ab87030f4e1de4403880b0852288450f85110a2e17a417888051022203427086b6843b206c406880504332b2c3f441b78376025c03e8101056217142d581b58af218c440781b5036e087443e41bb820201cc04b85c5056201f42d582211b9a2f2c189831b066e086405f81bb043e2ddc10e88c51e3506ee454882d10ee06ec468421f8a4e087478d87530eae1d743e988d109fd02fe5b68478812f01cc2e2807d0202025c05f848d0c5e08641f28dcd043e278c780421f84322db42e28cf30b5608846e6890505ba03445e583130b36120440d828700ee0a2432087d30d8243fa10cc2b10b8e00bc2ff87c9068e2f2c57383151ab102fe04b807d02020ac42e285ab017e087c43e821910e1087e10e880f0433088410c421d9152225c445861310d902fe199880d101e206c72d87d30faa1f5c39c83970f4e1de44058a5708ce10a46548a1f0712431c14a40978c9601f424482fb092a15e403985c50202) (q (ReplayFast.packedGroup 6 0x472069c213047618bc645811100062044219811d0fa6034c3ab86c0823b086c82340d3886611143e987571c7e0e04069411184761254125811104260a7c4114111817608ec24a824b10c2219c050867b047e322c00188110866111431f8a6b0fa61f543e687570ec2075c38f844917ee047461784a507aa0c0c088808515b61ad439384e718de0cc2125c0bb0cf6092c12fcc170c7d066e219863f14d61f4c3e687d70eae1c7c3bc844b0892129425384211186295c01b8303021e0cc45ca87250d8a1d0434d82d1077217940cd87ce847708ec125c21b0426410a11dcc8b00062044219863f0f9a1a2411d852d191602ec00188110c7e1f5c3bc867b14ae1f4c3b087570496097c6c783b30fea38b443043b398f22d3472f425f904e208c2bc83da8497322c0018811017619ec219863f0f9a1c7c252830f0fae1de452b84a70fa61d5c222825d13461d345da81d710c214845358449118600dc0778b8d07e908ee11d824b04264382125cc8b000620442198cff0c7d08ee6458003102202ec33d84330c7e1f3438f84a7094a1f5c3bc87d30ec21d5c52b8689095e31e472f8c2917122d3205dc3b3088a08ec12f89bd091a024457a824b01751b460398f2d0d091b0622480731bb50ece109821b1916000c22283b310111af621987d30f9a1f5c3ab871f0ef2112c2538a59176600dc02e42b1807e175415842d1806e03ac06640dd800615e406e42b185620b447dc843c8d73137c4c18b468d6f0afc3f48d6d1036202c55687711292381c18e46a581fe052208cc75f0ec2252c3f0811908951a8e2ee856887230e445d74633892a3a3a0fec78d0f46264c58781fd0ce231d20fdc5190e961b444ba86f119561e343d1879b18de0c043908b0f03fa02bc07d402783f6009a310c19f0bba000c319836f156a188434cc3e10b4118860cf85dd0006061431042a78d32061415382308d33000c3108dc100420f8455a85a1204217f45b68031011e24a2309c3e10c251a5e5e5815f0a951a2e4028c350f460f62332c00b06ea291a0fac1f50cbd0b4615882d0818b15cc2fb8f1901be2e9c5528b27018a16840e885a91daa199474845538aa62182342c0730a911a0e02988ea8cf7139440741eb856207aa272c4e509b6197640e864f80062042320cea31a610df63de87bb09ee23845484237898641ec11b8cea86e710a443341b5818a0df420a85a083570dcc582412b89962be426181ab0369048e4458aaf110502f6091812b017903ee2ef8b5316fa2f9430b80fb19b918f65518dcc8c6706146e04621890a3704309c7b909a9183e7168017025208ea305c3191b9907d6017802b03e9094612885488c1320e43f88e1d10c112ee26c84bb11310b3e5a38bdb175d0a9e15382ce87d70fac659820286e3124c1b845fb896a12da27ec141027a13f2280c5011cf50dbe010836e8be717dc5ae45ed801a11722f0c02f00562d822ebc643205a236a2e9d03d0fd10d9e4478367108117261318960812b025440f45c79012316c3f440b181620ba2191c323012e2074001888e8b831fec4488097108516e65298e068b6b37fc2a640d781ae1532216c3430859165e3d287751352130450f459380d2042a2c7c13313c506de52c87f880ab06dc6e680550792313c75b81ad1ff60764690458b967a18ea2c4c5eb1b29134e44488b509b6000c44a40dd80e603721fdc72312ca2a1431d863f094e12942e185c101da0c241fd801b09a5156e3f0875714662e5a2acc5191029154e55687f48a131424430454f853a42b22a2c827087220a22a0cb1d10ed12be25788848a7f1fa440985190e961d7c827880a8a7b221444886210ff502ae05588348a1b141c3f0450986461fc2283c78f0ec2413c50587f88a07084c7f844ff8b52103c2c74007800e11f225acee1092201ac25a44eb8906270a273c3030e4e1d0c19885b50771132626481ae89a71d241dc44c7898e2122176c07105d9133e2a5831312451326234875f0ec225943ba8a57155e2192263ce311081131626c84bf857a3c6225ecb6d1e21004e64180128973177c6724409880e102423044b7802e061a094c49317aa2994094873e87bf0cd422c43cd8cc202b203cc405096e01e42e285471bfe0f341ef8fb915f2297a25bc65d1f8d12d619a845e843b0ddc2b88479043a11f2259c94d158d12be28c88828917384c0c84305860a302223bc331178e0d92236c6250f7a252c6108a9b17ce3402226c3351c1e117a210c42109ba1442149c2930345104e18183b88817313c0fa84b6831716ac0c543e986ca2f1c19743c189c234d21d7c51f0d110d0621085e31411073e22e845f039e0d2219bc7c70d0e25f41058d71058217940ce86a28343146c34b86930dda19d41818dd10b2e17940d0430b80c2117a0dac00b03690be60ea8105004507ae17c80030616199c26181eb01ae1922185c2f91bfe0f0400186670c5e130c7e387d102be4372172c51d01962e7460d83af118d088e32682230c9d0b4e0cc86990d4a13bc090889681bb152406e854684470b4c185417b965221c2056c0ad0ccd037638a8341066e06d2056c579103a05ec06e822308160b941f480ad102a0adc36c8f8a815b2ce42bc80ac87d32ce410d826285cb20742bc817b01ba102c23682e50af205ec06e83e9081710142e287150a8e16e42d343e99c5a) (ReplayFast.packedGroup 6 0x1f1c34387bb11c2280c1238a2d0d2600d4356410f8bfe2db206fc877003636fa062c5790c6502ee2138aaa816b1184026822e8143296402f4089868a0cf41a1800300e606d407b405b917a373202cc035048d006e05a8c8b018a016400d84d90142016c05d8003102210cc222863901be15fc7148089098e010c15a40df80e608543688ee1224e366c18985b4818b205c0cf805900b616bc062905b10cd03168958059814202d4244801b09b22c2a00dc0a1042a202405a80a1044e322c00188110866031452b85110842109c06f87d30faa1f343ab879b0e3e112425284a718a60c0c06580c9003616ec08880590b0a0ee40878748822310cc3e6871f094e032c25287d30eae11241818c5302223404347851f0e822e3c1dc411188661f3438f84a50fa61d5c2248303052e043c3a483b913ca2512087c6b10d79006e1818331172a1c9439587410d36006c1dc85e5032e170c11240df92da2022062c4330eea1dcc3ab89650e46112431d903f217e129418d85ab075616d205ac67b018a202406f80b505de299c4b640b581be04446458003102202ec02d80c51012043c05a857900e6057434240df8222322c0018811014219ec062843304c212540c990bf101e1f4c3eb87570ec21de406f411180b619ec0628809101e0b34433829104bd043e08787fb05b2226a087ce5d1025037e6c0844b0a2601dc02681390171031610a80a0816f1444177841b147e31e205ad10f0e06205c2b2818f101d0286402810f016a322c0018811016e086405080c508c626dc21987d30e061b4c2918525053e13c4029867101be044205bc10f016e016c6458003102210cc06ec0dd136e40e43e9410f80b62052062c0bb100d02de02d88151916000c40880bb00b602d423180c5016e10cc44d884109c613c456587d30f9a1f6402987030da61c7c34385230a4a19c433a86b50d92037c253810f01860b2477c410f810e285416840df8d6a137427080d3918e021c12440b79916000c40884330a3202da062c05b1916000c40890e1105610cc05bc5bb1cad02d602d8c8b0006204421986390cf602d405b80c5105a397441540c5886626dc3e987cd0fae1d5c3b0871f0ef2129452b86d318f230845c483b2816f048c2578cfe816b02d4413805b110a19ec6458003102210cc4db829f0fa6097c36988610a42037444340b5900a19ec2968c8b000620442198393136e0a7c1fd87d303361d7c3b98757076502263f88e710ff1016e05b805b088a022433d80bb1916000c40884330c7202d42bb8807073206bc73883230ff102d605b805b011219ec05d8c8b016a162c3eb877914b21fa205ac5f702c602d205bc0890176322c0018573016e17dc062865b016902de6458573016e016c044867b0176000c408843301a60c6c224894b0eae1dcc3e9817905dd034e31c854b14fe05cc31d8e990fae0d443bc825905dd02de29680890cf6322c0018811100a26dc14f87d30fae203c3ab87610ef20ecc0cd408980b6005404480b7033e08ec2b980d2816f322c05d805b002a02242a880031022192c05b85730b0a18e42228433098e06343e987d50fae1f643ab87a70ef21a1c224811d08420f042fa87ab0286125a05bcc8b0bee02ec02d8015011202dc06d8569144a037a069c0b71916000c06985f7018a11d42b440d3991602ec02d80150112067c001881101a620e41a686b70569034e2df8816816f02ec02d8637014a098a044c577088d016e645805b1786058402d867b191615dc05d8bc303ae000c4088433016a1804301803101a63a641b58dcb0112410c82387cd0e3e29ac2538139016d034e64580bb03ae016c2bb80b50c02180c018867b1786000c40884330442410c8238de1101e1f4c3e6856d0ec21c7c1a88a6b08d6129c09c8077016f030408940b583ea38ba02dc1d71916016c2b9810f1e32063426c8b3e80b7322c0eb80bb0006016c2fb8f190ad215ac09a80b501b62db40ff84fe816b07d4245405b833e075c22280b500b638a4102823a80b702ec645844503ea016c5d38aa502b6133a05acc8b0176111430180b5027202dc33d805b0a261dcc1d48215166502de645848d097902d664586030c0200c400b8445016a1234714808f016e2c5c08940b59916180c30080170176000c4088433088a18e433d805b0752098410b8e9906a23e642678a7f0c7608e43e980b5101e1d840dc405b888a19ec6458003102210cc31c8b3d049606bc02d80d283af02ec645865903ae15dc0b1c1630ad50966616875f18f1092e22286390991075e0eb8c8b0cb215ac05d816382c63c3211dcb3d20b6202a06fc0df1c5d075e6458003102215cc0c687d30eae202c47f8812831b42fc10a84e2823b0f642dd8812821f15cc0cf858b15fe15cc08740d39916000c40884330c7613ec3e987d50f9a1f5c18487570f4e1c7c3bc844b08920f642538bb3006e0f540cf858507e902ee05d80d300ea19ec109821b06da410c088c25f1015043e59e83d881a702ec64580d304b2322c05d818d01a7084c08e87d70ef219ec17785110836144c64587d3017610a4001881108661d5c224831b0ec2327463c87f106a23aa205dc23f1916000c4088433017619ec08880d303ae1f4c3ea87cd0fae1d5c3b0871f0ef2112c253851305de108401b810f193a2fdc56d87fb0ff216ec63741d78426))))) (q (q (q (ReplayFast.packedGroup 6 0x3734010821b00b60414083806901fe0a1c0b9864918ba06c42cf808f066a0cf408980318cf61774403881d0a0a04dc01885f90c9a14f40cc850d0aad023e04a80ab0042182c3dc8415091e0dfc01885f70319016e04a80ab1b9a016c18a859f1b5e118202dc0ab1b9a008410d88070b4e0154408805b091e124c04780650bfa0dfc33d8ba5024d023e010821b012a02ac02d849318ba169c02a827b2042177440e85051132023c08581858272262a047c4510206182c09b891e80b702540558dcd0b4e0154810801d004217743dc845d00b60c6c19a8af9020619ec0478113103a141409b80310bf2193468785568227044c118408f842a206c40880210156177403b808f00ca138c3e9878509c61f543eb87a70ef204cc66085bb1c820dca099c8831a5e2192047c5dd103a109440740218156086c09980211b9a12143dc801f066a0cf418a83130406408423e8479040e02fc04784170a1500866e682210266008401182cd0156177419c83bf042a182c0d588f92042383c1a883770062023c49484d9021e207432687e10f1e289c4094021826612140108459026b373418a8ffa804302542428133000e0aac0d680211b9a23b426a4007835a0a1c6e68ffb11da0c5c0034133890a02ac04a81850b36166452d82151b9a0a1c074802311b633cc40d8133026a182c22f836906ee013462582a709e220d209ac485062611e4258836e8267121422c831308f2043c33340e9803a36bc22d40ab8436088407481ad036237340558485026a16ac0c280230f720cd419e831308fa11e4101813300d20a9457c831b103618ec27a88150fa6204c28c8f76830b0fbc1f641358b4223041df87b9004502ae0748dcd042a088402a81ad0156168446088f9077e0c5c01187b9091e124c33d88110436201c3178569024f203c21c853f0b8102ae07482851b9a025402a81b1043602ac01881350626061433081f511b61414230812701fe390a0c2cdcd026a0c4c07480ab042a08840d6821b038e118422c848f09260dfc707801f030a176a0e3cdcd026a0c4c07480ab042a088402a81ad04360434247837f156a061631784b2826b03a42ce8dcd174a0c6419a8135030906362828136826b3734074859d174a06b418c833900460c6c0d880ab006216ac142809500aa086c403866103ea12ec40e8505024e317409b80ff08ba18bc56388131ca21f843c287610a6e390430f81e8824f124c1d340ab81d216741428dcd00aa204410d80ab0cc207d42e584bb0a0a2074093831908320cd4217412786a20dd472887e10ec22c9440740ab81d216742d58dcd042a025402a821b100e206c3db8b5b0c16197c1ba881d00e60b4c055410d88b21f041f7869880ab06c40d680551d6e00c41428cf881d303a46eb8dcc81d304340748095042a37342d4831508b2124c7078c4b07c9043604a8daf024e168c46d84d481d30434074812787de0f842d240e9812a04346d780e8821b1174230848f0dd638ca074cdcd1d4e1edc26a8460812b0a0409a821b1b9a09fc04a82e7057616a418b83c519b63dec28540959b9a09fc13c8215026a204415e821b100e09ac0c686611132207417586510fbe1f8c3f387230f4e1a1c09380950c862be479485a30b4e198c01885dd0c1a0eac18b810d087a129425484390882151444185b90a9e05f4066856d0d8a15dc13483d8812b198440e821b0ca21f943bc87df0e461f8437c826b20f6042c2c9804d012a08ac11681c7044616a42ee80e905dd088e1d582b50949049e093873f0926051a0c6c27f026a086c40d818d0b52169c2ee82bb0b560b7440e89c10445063640d8dcd04fe085409a8811057a0c541e28f7b103a063422f804d0756204427888270a8a13bc2f78d84831b086c40e881b04d6124c33d8651031a1f9431d87790b56168c04a85dd05de0a8c07442cd890a0fca15dc2311aad04d600181350ccd042608482ba81d3137c21c8da90fca1c8425284a70ef21094289851101d22e2c1e986c50d1d0ad621c82ee816f02dc17742978eea1dc43b08949164a1934148c3510d45098e44188710886218205bcda90fc21f943ab87610ef2290c18d80b684bf292c3f141899b620bf43d5829b0d2100963de87bb0f8e2f443a588e10d0e10e42208245142a19c435a86df0312009458d8c97010d018e57c806280c3018422e42598bca3652125c29d045508ee21484b8847317a473c423782fa13ca11acee1046a0cea117c61f0a6624ca112c66f1a310866461832e840b19241448c2283eb190c0fa41ff8c9207d62d181ad15f1075e214862516421f141798a88823f17dc7af81650b0e047a0dcc51d0be1018e1ef8062836b0f7c2f640838eba0d4c1ac8ca308e217a40414061874e01820d7c31b1285069e16488c683371e7c122415d976605720cbc5250ce9063e2998688831b1f4c3e687031292194440141798aea069c2ba83430d2d018e22c845d067e018c01141739afa373209ac1351b99058e2f288c682c3197c2d1827f0b46168485881651b360cf4024848082bb2da428a415b80e2292209ac4c3046e19146be40fb88ba116403483450fa1038e5a980e3076a03ea091c7c70d0e1eec47082c901860bda049c09b114e048c31487bb1292257404988908137077c1b8803f10ce224426f821501362152091c2151e9504463de86f70456) (ReplayFast.packedGroup 6 0x198440e8213100e0c445aa80f309ae1f843f2835100ee1c0c3bc8513027210042b6817d05a903b610980030cce1394001881d004220245aa87e50ef21f843b080d101da118c5e182171dc203e474c835118f23fda07cc01107921d8c3a884e90ac6102c0e888f681db000c40e84e5004220241098b550fca1de43ef870d0fc21d84381846301a2000c40e84a109ca0084404880717e6006c2188bf71ade36e45d9881b170602040dc80110ff215cc03c40eb903a0084404826104ba201c366839081d31d8404a40d181a2198440e8213100e008440489c70fc21c0c04685d281a3084c403802110120ef4046c08d02890316242821d1dc102b60108f3e812f118c02d8041100d022661a8d448083005c06081290cc220140108809103612140208c350f46025c04486210239025e0108809033e359c3454073804220244038baf0d9a203a02dc23f00b600ec407405b9016198440d819f0042202440b84290b5e190201dc021090a00ec03980890f72117c2a6815f073a0cb201dc57f0cc2258415381f9011d00c624780ac8043008402d4023863a206a010c02100462b4c010819f012e1114010803b00462b8c10d8031100e203c40b88dd01a2206c09080c50cb90346010803b00462b8c04b80310436201c40788dd102e11140088811018b10e40fd409780762052011c03b102a00c44078023103a000c408805b102600c433d821b100e025c2af880b018a1fa2060c80d00af006c6a240238062203c10d880700ae206c0688031004200443258899102209ac011405781d21f7c4b280eb00ae26dc0108e8480af086c40380e90fc21c0c3b080eb00ae008459e837100620304407405780422cf400d821b100e0b2c32580310076175443b81c302f621744129025004200ec6cc85d50062086c0ef805681d72704074c03b043600c4010867b0ca903063818dfd0fd100c60188021033e03a440d8011102200ec060821b100e03ac40e84df102e381c60e82df0b5a0e9412f40eb81d23512018c031102503a60188813004200ec0188f3501822cf4242863b0fa61e1429b831b08be013427880d1842a2012060c80d0036206c33085d5102210cc01d803100423cd410d8807103a137c2bd40bd961e038a018c0bd0062206a022c3cd00a900c60228030817b006c4068045804212146e6800b067a1ee422f804d008a0dc45e58579002e030400889690cc218c42a6881d01a202f417381f681a300ec10d80210016201c070876b03ee01dc15e8b2e81830dc4302881a808b12146e6833d08be1ee410a8e0e807700ec2d5804500b61bac21e40ab84a216dc2f08190808b00ec10a80210436201c1358b3d1036004466a88110cc2207426f80450046203a022c05b004200ec59e881b008a16ac32484cb099a086c24282210156117c06085770c620fac00b8d108183121422f806f06920c4c74c40ab80b61214022803b0b56192426580210022115c6e683771de611e2022c02100761cdc01d85ab042a016c0bc8573087a15241a2833d05f207540bb8ec704a20424574403b80761984010803b0022204405582150436201c135881d1132203c40280238872008a01dc0451022016c055881b0cf60854222821b100e09ac407863b0cfe10e43e987cd0e3213ec37c871f100a129c369829f076e00ec38940ab804202ac0258810815700840cf80ab0cc2206c31d87d50f4e01bc1ec40ab80de2074010819f09be097c32640958fd20454407408f890a0b3422f83490626080a02fc511064e144a02dc80d0036206c018c661101a086c403881d042a1754408843304d6137c01188048043008401880559036006c406403b81d600dc0a8830f0cea19bc36486a905a2017c1648a2c8063008433080310baa085440e821b100e09ac40288110d9e008a018c31d0042175415b4023936a0b7c2bd8a550fc21f7c0aa86f90e46129c252803b022e0c3c33a86c905a2092c06640219b9a008c04a82850062169c18a80211b5e3122010c023050a00c42d38315077e0eac02a821501820ccc40880210156177426a8661103a22642548dc50c9900c604a8023050a00c46d788db07de16ac01080ab0bba206c33d84d514da1bf2018c215004600c4230845901f20bc2018c5ab066a0cf4189803111b6016c22e804d042a008c0608021103619ec3338003102218ec3e6871f094e13c42a2405b804202ac2ee821b092619ec40d88070c5e2b1c407863b1016205428387d2806302ac2cc85ab00460a1401085dd012a086c4038ceb01d203442498231103a226432687e30f4e28842844023815602546e682150046166c14381d90e6a23d40188339067a176a018c46108b204141784023812a3734110805b01da008c22f8461011e124c0184023867204d40114031891e0154010867b0436317410a80ab0bba025422884d506de23e41df90210c1610541bf85f7103a061401840ed844202540558dcd00aa204402d821505fe00842ee821b009a383c24980ff103619ec0838127035a167c01183d10672182c47c835101da17dc278882b041220b2076c3510bba20744038439103619343f087df14da0d3c3b086d30e46072c7ae8473094e147c04080ed11d1049e14385a712560c5422c405580aa23b2083c021042a209c04a849301fe13c440d40ff874e023e3238af9035a0a1a02dc0950156)) (q (ReplayFast.packedGroup 6 0x11f2008c01d0042004416b8c8103d6324201ec80d003a012c2a8803d0042206c00d84851ede00fc02088130a3228ec18d87b9089a1da2020c01b026204a41ca89d4807f006c00e8040807b006c00e80211012183c00a82e9012e046a00dc03d101a00f402a801d0042202400d80df0235006e407801b103600f402a803f10220084404808d09ca0c745aa82e1172d015601e805510e213940398963011a01f4046802106c101ce0398811000600ea039c03d101a0db401e8073103612840e18021101215dc046801d0cc2207444c83a3058a0a5c32880f31bc610842ad408d807a007441280558036015203ec0211012198434e881a807b00f401d80031022198440a881b0cf6203c010880912da1f3438f87d50f4e1f4c21c8c53094e032406580670da6148c29286750ce20f7414c8c1f0d25019e00e880480ab206c025c661007500f601d801d004220240018811007a0db40bc8661103619ec3da880f0f9a10e438f8c53003a201400e8021208620243da87d90d0e204c3eb8779133a1fa437d816b058204ea01ec04b0ae6000c0108055007a17dc08f85f30cc218bc648810c80ab19840cf80211012007440d89150d15012e0988661003a0084404881b0cf6017c3b98c351009011600e811a8077007405640318872203a00ec03b008a12d401d8031008a09840c9801d1e6a0084404803f1022203400d84331036198440e84df17060292022c031008a00fc00e819f00760084404804b1c5202340e1801b1036198440e80671132193404986230fbe329c5e2404b808a015440580310afe011401f881100961984303881c809700ec01880df01362072022c4b7007701143338031102a011440d8031003600ec40682131036000c40880211012201c02d846309ca157c30440458cc20074008803b033e01f440e403b8076012c12e874f0089012e00a803b01d60ba41e6403b807600c440a403b8426012c408803b0866007440380311e6a1bc437986890f021b4c3d2819f002a205c4098975012a16b430a853706a21224583404b803a012a01dc213004220244038031003a3cd41c188130fd2205c15f819f0b5a24240c183c303f610fc220800503fa1cac3c187970a6e33746e8401d80762034018803b007e204400e821301a210cc0108809100e198440e831109be2e0c35c86510fc21f943ab87030ef2112c22481ed175e030c210805901460c1c46587fa80e7006c010880912da1f5c3bc87f3028619ec289403b842600ec00e809916ca02dc00e809900620084330881d062201cc7bc40b78042206c05b8003102203a43e990be81d303a440340998426007401d848f011f3b8458583690b1e24d201dc01d006200ec07680990afe084c047823312c103b601d8661003a084c05bc67b016d00ee01d8666816f207401080b680e7294403940b793d601ca01dc81b003a00c401088090006204405b825d00761824407867b1a5e10e40f88774816f00c405b80f9090a03b207cc6370afe000c01081010a8637fc309845881db0074018862f01da04040ba85d90a8d03b640d867b004203b205bc81b0042007401880b7090a18bc33d868501db42fc3eb80b98ef2017a05bc003003a00c401080b70d4a01b4109803b1dc2317400481130f6e043205bc3ad016e08f200ec5fb003902de15c81ce803b030400e408d90ee2ddc293408b8282130200ec0210062207400e81df06e20ac440884df16b2022a033c8110386207426f80210116098c3f08761204a429c1708554803b084c0108311100e00c400e8809103a09842fd8f79007e1f843f28811038622643ab8779170620342578a5709ae28f4289880b00ee013409c849501710076010881d04c200c4714848d0426199c2bf85fb007e204426f8b4b0fbe1c8c00e88db101a10cc25283ab1cfa168420b8b0a806302dc018808d0bba067c12980ed0ae6098403a80f91d4e007600e806702e103e60138ef51dc103b605b8661016e00c404685dd033e31dc04c80f901da20440108809103a137c02f877112922d1c052c213100d0236018808d0ae6029203ec81109be0084404864d0fca1de42f3807c81f3121414a82170426023c1418377001903b620e8010811b00c405b8021101202340768bc300ea1984403881d11aa1f7c3f187e50e461e9c3bc83d901f21074408880d09be10cc52b8cc91706314c43280cb1a2a09a207cc01108760b6c40840ed806202dc14a80f90022204401088090cc203b440e40f9806202dc14a808d0042202420e88110cc2207426f8a3500bd031623c858f08f9023601880b7090a023414a80f9018a084c1418567014903e60108809016e198440e8031011a0a54008881101db137c07687a11292194a076c73707b100c6018880e816f084c05b80171036006c0758187101903ae40d880700420e8440440d19036006c010880920220d2a05bcbc3052a2f0c40d801b0062008440488710fea1dec12e8043100d00c6068805508c6034407c80b70ae603ac24c8661006102de068880d01fe15dc07c80ed002a02da076c0ed102203e427287f914b20a5c18e40b781da204423180d101f2070c18e857709ca118c08c8297016e0a4423440eb8c6e198407540ff88c6034407c80ed09ca203402f87750eae1d8478d80ff0656202a07fc21306cd03e65e1826101da204427280211012) (q (ReplayFast.packedGroup 6 0x203c697880a805b084c016408d8ff22ab4432402d811a002c2038099007a089c10a8ee1017200b44038f350c5a1eec47080f10f7e1fbc3fc80d10ff503c6432884d10ce034657580d1142900b62658099005a0ddc2288282817318b43e2877900ae117c67481af0265023611380f100fe002c2298981007a101c31687c50ef21f0c3c884cb01320a0c1a8808d101633a453180a588522aac3fd408d805a3b8203fc03d001618b43e287790132017c26d855280fb03ec289402d820a028c016840f156501d64658aee8017002c008807d042601d203ecf1300fe002c62186490b5600f40088f130c5a1ef43c187bb0eba193c18d807d011a39044338a8d1109023643288831b26226a03ecc430c9236b41898c91042a06ea03ac64f20f601b4621812d042a04742308313024a3b9c0158147014a042a005c2130022192408f864f007a08540058f130c5a1eec47080b9063636b403e83130506201c22a808d00ea195c6428480817316ac789862d0f7a1e0c3dd88e10f861e9c3278461100e04c479a80b909b2138426e880b07b210a42ee84670c3a197c0f282bd1a821a7c0cd8bd8817318b405c87c48263193c10b800d020a0f8c0518fa319b1002e0088649023e193c01e807f0c5a1eec3ae87bd0f060c6c6d68f2700160c4c26d8439008a3a64353412f863601fa08ec05708b901ae035811c825b192483d8dad00da118206bc2af0552173c1a280d708c104a6787848719220d241898b71017d049666b812513c501d62308dad062601d206dc04501b5049e5b68ee71caa197a090c483042e06d208fc40708120854036896914be19241a280d6823b0cfc156411b8a3217a449f41198a9a059c515411789c2231a088c2c7034d043e3e386870a9e0442086c75d11c2136c0f0410990ce219421d8e40811b18b43e187c50f4e1cec3bc808d1136119c0618864811b3cd431687bd0f061f143bc853701f234b421d40438a0202242158043011a0d1c0ed8805009a088401e880905162432083c3350d7d024e461809281c7189430881d30f7a1f0c0b4816b0e461e5c3d38c6f01c504161bb8318820303ec28b40ab8c9e133426586471b9a00bc201833d1ef6028c38a828714fa02ac097865e81ff16cc2d8868e803737341b4801a81f7050409e869081f316b451840f3910e16b444140f184262012076c0270322168c2d4800b0b96103c04d408587ee10e41b287330d76021461484a681ab10a406a85970bc62882075c5b30b62050427e867302c503a631687c30f4e2c84510820b0be901761b2805d0d621cca05bc429016e2c8206fc3d7027a143c46384a50e86104a06ec0f101b902ce21489a90166035409e80de81cb02242418ec708f2043c0ff40e186c61cbc3998671030219f2031c0890906088476380630b9a07fa06fc69b01bb09a450f40d1848200ee31387bd0e96110421984f70f8e1a1c3e287790f7623843c18245030619bc392803b125a14ec2de8269175a0cba01dc2450306281401d40c38852186c10580c306ae02cc270869f0d1a145c045814318ae4002061c429038a0e241c38c57029503066cd85a0816f022c28b40b388521454211808a8047187c01140b189b60eca047c483011d00be300802e815b1284268400989420022055c4a101c1029625080e4814712841e7409b89420f2a04cc4c31021025e00583771d31023e25a808e805f00bc332409386020fa2046c483072d02262658cd28007000c269407f80061d6203ec0031f2d01d60018df880e7000c133406f80060992033c003108d016e001886a80af000c24e405580062222025c0030b01011e001889e808b000c2c14043800615f2020c43918521bc439084a6807f208428b403d8006206201dc74b09ee110411240238a3a147c03f40218dca19bc6628320803b1ef42a8837d095e1d2a00dc3350631005e001866a802b013403489690c92115c12d40118cd2000e01d8015002e004400e80031022006c01180210a5a05e42b985b70cc22f2440d833d015616ac33f8773101634bc01f882680430074402801d002e008440480110006201c15f8811051600f45fa82f5101e19ec409820d041610e4330881b071e011c78284fb0a3e0b9201ec0211012022438c4023902a006e00e80170042202400880031022005422288070aa2198440d8805101e19ec21c8e1d0abe00f406e880a802f007401088090236030401088090022201c00b801b08c6154402d8044802f205403380230a5a121400d8463002200742b9856f07ce0ddc01f881b0b9226ec07d801708ae2be4266864301660e7a01fc02110120044403828b057e30d4021835b0e021c64278899d197a04f4150814f03ce05bc09686d50d661b1a011c067004220241458813004608ac026803e80470044403802110121bd437c894911c21f4c16790c1004500fe242801b0022007401082cd08be2b9c1a4403d8022201c00e802110120afc821863f100a2b041ad84f10fa600d40a088130df2127c21f8b9e80370074008803b002a01bc01084890cc2206c075880520862b24058804d102a204c22f85191cdd0056060803a8023007401088090236015c406801b00223c2401e8814802300f440a8667003601d400a844f090a0074008803f033e201440e881109be207401088090b8e2edc329403f890a1da41bb821d04ae) (ReplayFast.packedGroup 6 0x221c79380f30682230c12c807c808f0f1c0234067888205a45c9401d8022193c31487bb0eba360403380751136086c3dd875d09da10e447087bd108205b46a98081003a2f5c3a540758022019c31487bd0006015432787bb0eba360421c84690436193c21c872307061d2c28c884301022e2425240678c521eec3ae80110c9e10e402a846906a2000c6c087c50ef223843de838304d615440238067113a022c10d84390e4621046a9808104862f445bf8675095a1b2406640678c9e10e46d38816808f0e343278047043617dc07684f280ab00240018011100a193c26c84db09c2137444183830c9e015444284af125e016e31487c30f221ef427b8d410882038403a40558c9e011c02a892e808f3c640238dcc80ab220c31487bb11c21f0c3d387bd17fe221c0798d410c222f44699844102d22322023c107078a3dea001c01100fe016c001821b0c9e015421c804700ce023c3ba87770efa1c0c3b086d3159e1e9c3438d5316e611a41a9808106aa306c33788c902222c6c06e408f9a5e193a041c5bd143901fe03f824d0012004403f88050106086c31387c50ef21eec47087c30f221ef437b808f10c220f4442842313522b7408d816d01f5023e32784391a82146431a4083843600441c6807f1af6189c3dd875d0c9e36441a88082811705044e64083810613cc11081908107193c21c86811b4e21a203fc0090022189c3e287790f861cec3d387bd0dee1f1c13588050c9e136426d84e109ba21844418add00fe12bc44280c30bba0f7487985eb1cee1b9c34f8071034a13dc3a5844117b2232c0b4815880ff193c26d88610852220c26c821b00e201fc15e8f190106197a03fc6270f8e1a1c2a7807e8107221c2ee8a0880ff189c3de86f711062b743dd88e104d6193c122817d010601fc78c40839106189c3dd88e10f7a1e5c3c188871e4e03cc6d38329033611040d0407f9b9a13cc1ba8f7a80d71a7c0b48bd880870ff425440299c1e3732010c8d308c1002e64885a68013084c01e8009055e132c005806b00223c4c1548021005220f415f88508053193c26d8073057e1a0441c4021807a002414482a9055e132c06b800b002201ac02185851e2618b43e386870f7623843de870d0f06193c1e882f505ee00a44308883107a21440a082451636083413982710d1e032c010402980120a2401e82af0996035c005806b002218b43e3868705ee0bd43dd875d0c9e0f440a0813d1b22082c10680290d220d5443240298c9e18b43dd875d1b02136c21c88e10f861e441d78807101609140408083005101ce32784db0d022132021c06b1e2618b43de87830086027c100812f1419010e789862d0f8e1a1c1e882f505ee010c44388830682022a021c06b0c5a1f1c34382f705ea1f143bc87bb0eba1f0c3d3897d0c9e0f4426d8d91028204f403f804310ca22741aa80728087193c21c862d0f761d7447087bd0e1a0f444038d41008609c203fc13d10ae214c426834100e703ac06a4043837e008a005c213001500b64d78084801b107c26e85148017002415784cb01ae0f441548289007a0044327800b011200b438d86270f761d74006815a805b189c3dd87c711c21d7434382f505ee08340a1813d028220843f687f5004610e46a0400b80120aa4008803d05120abc26580d7001600b438d862d0f8a1de440382bf05c500b61e888070c5a1f1c34387bb11c21f0c3c8873b05ea0bdc105820d028604f40a0808b104235743f88b6902360e2412287fb06a208da010c1530041002e00482af0996035c154800b0079003615f807e80170f44144849b0c5a1f1c34382f505ee08341058a3110420d0407d4009801612d4109802d008613340a48af90132002c00682151dc2023c0048011013a044c75381cd00e608f203fc7ef022a2142036c51900fd003601680430c8604ac2668149080e132c04c800b007a089c0268453001a0044840806d042a002404788df013a18b447087c50d8642a42b290ef022614642d083171682003c1cd807f857e00ea036c5f706d63a9c0138570808700b483d806d0086002a016c00b096a084c01680110c9e002c01e8043099608547708335007e0c6435f8351011e18b43e187bb0f2223843ae80450ac900fe01f864e808b364453188868087118419a8ee0805b004408f800b008a132c109807f008600440228af9037a132c026811f0c9e002c1c1803d088a237c498879511c21c7c403807f1e6a18b43de87c30f8a1e0c3d386c3215200b42d68537042a15942c485df017901fe3278217001a085401f8106808b002c09086490426004408f864f007a18b43de80451e6a00c43a540458022193c00582151dc2041c1f1803f8146103c2088fd6805b1ff484c8886801700f4005809915f2132c203802d0b9a004401f8129017100fe109803f001600f4008862d0f8a1de43e1873b0f4e13340a4802d15f2173404c82151dc20024022807f00e608f40e688150b461774061880a80ff3b842fb83771d4e06a4281404580ae027422f8113118100fe01e800b080e18b43e287790f861e440168af90b9a04ac229800d042601fc1418351062e0ddc2d085dd101610a440a8993007d00b60058407099600f40168213008a0344787848706360d24189809708f2136431387bd0f8a1e0c3bc8a57021103460058099007a02e631687c50ef2)))) (q (q (ReplayFast.packedGroup 6 0x221c2d883850185013e3248ec7068a012c05a403984d6013c2d5886710d218a4232852109721ef43e184270f2e1e9c3c880af007223c2027c6430b561bac40281d7184500ce442823b110d00be0088009000600cc00880030c8625a42e7802e8093012c10740438b8a19241448ec7068a11840268118807316ac4b4859101ce338c372868e8067201410d8dcd067a02ac102402f8c9e086c6e6833d005e309c23080a300d2041402b400d81920b0a003c2c11971000e01e800300120044402864f088a001c006885311360a2c313890d0f7a1f0c3dd87c50f8e1bdc38684f70f4e1e44470875d0ef21a1c4fb8bf5006600e40218a05140207240e082c1028608e413a86950d5e32ea021c9f7009a0a2c32780430ed22cdc02787f9090e02445b740439106136c6178b3680732fd41458d410776110401c8bd90cda1a7c0e48238807310e4441814d029e157413a8351094627540db403390a61bdc4fb809f108200c45018059166d00c614586f70e1a13dc3a589f70456293c13884410946031c0a78a490cee1abc837401f97b22e7437482930d25003600380090022189c3de801f0ab2003200fc0031011006e28c80c30bd6006a006c8050516193c22286f70e962b744fb822b088210fc0b48bd90cee1abc006862705161f143e387790d0e2fd417b82c10d3e13740ae401b8852020c08d8100801b050401c40078012000c00888050c9e154400d8585000e214c145800d1e12220c314843909b61ef43dd86f70e961d744fb822b02a23644617830d003b19e4295400d8012004440280070006214c145801b0c9e1114573809f1082007400f804903b624f40068d1d0ff10076441862909b61f14087877918bd001e008801b0012000c0038f090c9e00c47848585100a193c22286290f7a1eec3e286f70e1a1d743bc8add10120a2c1d7874b0456007401a8d81101d007628e8d150cf21aa437680630345001e00d8009000600445738033003e01240ed864f087e10e4220861f0b0a154440284450c4e1ef43dd87c50f8e1e0c37b870d11c21de43438add003a24f40068007051627dc486816917b219bc37486a90346128c5248cba803b214441e828b13ee2bac0b4801c8067006c004800300222b9c2c28551100a193c325844500c2007c0198049127a010a003c837109a1fbc0418006801b357c13782a4800f10a40a187ab001a001a021c6270f7a1bdc56e87c50ef21c340f1874b0a3a345433c86770d521bb436580670f7a1bdc3918837109a01ac091822b0a6203a41688e2b09ba010a035c29d04d2075a030c01b0012000c0088ae7100a007c0198060803f17dc32781651ebe3a9c2d4801f081a026a030c6290f7a1d2c28e81e30dee2b743e287790e1a161432784451a2a19e435486ed00c2019e14581a30456018e5ce80bb1975018631487bd0e9614740f186770d961f143bc87bb0eba2384391864f10a220dc0398d910116354c1c18b8908fd00766b88d6280370024001801100363c2400e8812808f0a2c31487bd0f761f14091810f0dee1c341218bd111c21de41f8822b048e00d410f401d900a193c2228629003a10fc22087bd0dee1f1c34387c50ef21f0c3d3805510ae0804145804680ab10fc22086110682250c2d6816904b22f64337869f0e4a13840598218808f153c5168b9e803b18a43de86f70f8e1a1c386874b1b4e147442b82010516153c5168a4f01962e7a00dc00300120044402864f088a006c31487bd0dee1f143bc87bb0eba220c429889d09b6022c21c89f705161a24054822b02a230bc33786a90141006e004800300222014327801b0c521ef437b87c70d0e21445ff888713ee2fd4145874b066e0d04035401b802218a43dd875d0c9e364426d87c50ef215442228681102e250c1a0809280172a343274003800600f2003c13f0a2a19cc08b40038022000c00384830016018c32b86ef08f1002e04485010c9e028c00d40078016004431380470f8a1de43e1873b0f4e000c32788651136030c23380070119002e023800900060044402864f003a001c222806700a9001e24382210bae018457c84cd0c8e06b4003800b1ef606ac18540678c4e1ef43c187c50ef21f0c3c8873b0f4e1bdc79a8add010610a403380c3023617ac0804067914a16b41a080b6803b086c00880090c4e1ef402387c50ef21f0c3c886f70006118c402864f003a20e44338add0a32033c03e805b89c2137402d401d8c4e1f143bc801d0c4e1ef437b878315ba1f143bc87c30f22019c28c811b019e020c07d8d2c80cf189c3e2877901490156434843b01c6219a023c6270f8a1de4001804710ca0234243827d0c79011e10d80030022011c2fb80db1b99011e0048011100a189c3e287790f7a1bdc001864f088a011c243863d097a13640ee8add00f9011e31387c50ef21ef4327804710d21fc44a186111b4e2f4405d8067065d011e31387c50ef21eec47080550a363434023884480ab189c3e287790f7623843e187a70f7a1e0c4be808300aa011c00e40559a1a16b406a404788521364023865f0bba38ac07c8516808f0af47bd8379048d007655687ec800700f400180110012201431487bd0f861f143d3877900aa00744418075008e2214327892f00ff18a43de86f715ba1f143bc87bb11c205b403ec5130a22108421380fa80eb220c37b878315ba) (ReplayFast.packedGroup 6 0x10cc0128ca710aa41545758015000d006600c800d0016255410a80110c9e10cc224831b1dc2041401f85cf07c208d43244019842a0074008864f001a002c29682270c5210cc3de8019108a0096653884280331f143bc87bd0f8e1a1c3dd875d11c21f0c3c88019004a221c42b8045021a2baa012c46f0f790076008800b001a0854327800312a61544219852d044e252c39184490c521eec3e287c711c21d743bc86870782006403882ed107a292452b8511005a2dca00cc4331296112c2248019057e2bac00a80590e960c140aa80070039006642884db084234bc4d7802e801b000c406400797a21e5c391870d04861d2c003828d001a032c0648b9d04da0ec42d8824e801b12ac2c682768017084c008800b0b0a193c0018215001a21d4420809f0c4a10cc3de87bb0f8a37cc3a5894b11c21de402c8449048a0f042108025060a055400e400d842a004400580030052201c008864f086618943de894b08921f143bc844b0f8e1a1c3dd88e10f861e9c386800d003214640194019864a2384219885515d6285415f8015075e001c01a828d1a010036008864f078210cc4a5844b089200243c185850c96154421080330a5e14cc69980190d3617d4028800c806710cc3a5402f822a36446c0808b01020172014c2270c9e20ec42786250f7601b4470875d10ee2bac0be84f306a2364478a8870804b0c1c79040198a72306c017400b842600443278003001621d444e88410c4a10cc3de87bb0f8a1f1c315870d0f2e090c47087790d0e0f042108215013e214c00a824500b2329c5e880070ce219bc14688c701fe0ec42f2819d0b29002e008864f0c4a1f143bc87bb11c21f0c3d387bd003210cc012826b084200a442282010782002c691802f9a66231a014c4331b4d0096012821510ad0096008864f0c4a1ef400c84330f061eec308818f1419008612c83c10d3d006600180110c9e089c31287bb11c21ef43c18879086e20ec28d8215109e0afc01d819b0049001e00382730196358a00ac141051e0bda009c43312961c8c22582d11991003e2198be6801b36c41348616801710cc31387c70d0e1ef44a5800906ba13e417b80ef0c5500262198b7a800700f400488050006004c0058343001a31040b386270f7a1bdc4fb8808801b000c00480110c9e2014009800b02f214b431487bd0f861bdc3d3879110120a2c4fb881717a220542ef88f11d9602bc6b984410cd9002e009800900222014001800b0b8a003431387bd0f761f1c37b88e10d0e003c00a828b121a241c19e83450ed2006407b80d90181006640286f713ee193c2228807090e0afc02c81b30062280c59b40158c4e1f143bc87c30e761e9c2e2864f10aa213406185dd04fa0582007c6270f7a1bdc3dd875d0c9e003c4fb816700961012007c2b310a90036001800b0b8a00440098009100a00a4145800f1e122b9c4a986f70e1a241c1a2800c801f17dc2d18065196213cc38a8019004d003632785f700ca168c04d8195081e12fc138400b8026002400888050c9e000c222800b0c4e1ef43e187c50dee1e9c39d8779001e0a2c4fb890d02ce013400a800d10ce21a441c8521057e00c200ac0150033100c3b440158ba22be4010400d8516243431387bd0e1a00343e287790f861cec3d380150186177c1ee8aad108a2d9c3558cba802b229400c8842801f215442688570bbe030a005c0150006004c0048011100a193c222800b1e12003c42688691072006615f828b0c52011c3de87c50246043c220843f0e1a1de41f88019043d003e0088f0900060024402862508521ef43e187c70dee1cec3438029051608ac483804d06360e1c1c58351001e01bc01784cd08a23444062402f854a201c15f86fa8053004c404400b8aa214b431487bd0dee00a43b4833d120e0a2c426800b10a100a631487bd0dee1eec470870d0c9e11140178439001621344348029107100be428802f1079005600180130012004440280151e12154429686250f7a1eec37b870d11c22024403802f851627dc15f837b048900562e88af912d20054010876900d2015c61340158c9e111400a884d10d2218441c843900530afc02340158016203a009c0090022000c00980150b8a0d0c6208167100a189c10d87bb0eba1ef437b842d0c9e373418b822d01ca01344e18491005d005601980030022004c0bc80090c9e00e457c84cd0c8e06f400a8815101e205c31487c50ef2136c28884270f761d746c8835f09da14d404587c30f2214840208716802b20142758015005100e60018343001208144024033800600440098643176218a43dd875d0c9e30ac248821b005f02544034013800600240088805002600bc2fb8048805f0fe457c804280270024008802f100a193c019886710d218a423285210f861eec3e287a70f221d743618779015e00e44308a6306a2193c009807d00be077424380be8027298c1a884d908f2120424380770fe2050c50380a70a2e109c009403989b6022c27685610a6a144402084270e2d00ce00180090022201401780390c521ef437b804f15f206f43e187a70f761f143bc800b11c21cec327803300c2030c34085dd0bbe136473b865f108a33a415e8487150d018631487c50ef21eec47087c30f4e193c45284290d022ab4210851709b213843fd80eb090e2f4c590847b1506210a019c033110a)) (q (ReplayFast.packedGroup 5 0x193c3de894b001e226c3e287790782300c21984490842006c002c5230a4a19c400283dd0e56315c18f8330803700cc32740198002001c00888050046193a000c003001218a43e287790f861e9c3de8001002221d42a088770032006c1e0864e8037000c008864f000e201402a86f715ba10fc386821b109e27dc01882c102d22f6400f83f10d3d006600180090c521ef42a0874a8013000411f80110c9e000c2a88019001a002431487bd0f761f144a587230eba1de41e0800b1e12220a004c00d0006004400080070032201432780091a8100663258f0905f50006003801100060064402864f0c521ef43dd87c511c21de4000801b08660074420889b078210840b68c030d3e13dc0cb874a803b008c00dc6290f8a1de43e187910e761e9c3de86f70f0620ec43a854110ee2b7400d874b00fe10e402d40018c521f1c34387c50ef21f0c3d387bd0dee1e0c3dd88050c9e192c2a885f7003a10cc41d8875000205042a784c50a25000621f84410866187c4708585084200042138be50a221384012400195ba238434786730cde337c088800102d201ec013819a803b2014327864b003a2032014c4210892136c6c88d2f135e10d423b40278b56168c21081950d3605fc350401d8aa218a43de894b001e1f1c34387c50ef21eec47087230f86161400e884107821d2c60184490842009418387a718ae36c418f81890c362e5406f815502ae0b1c0f9402583de17d200ec6290f7a1bdc0f18add08d9002631487bd0dee252c0048add03c61474341822f04590066008864f003a00642318007100a18a43e287790f7623843de894b0866008c44e88411be6363c1e08bd10486108460186750ce21a7c35a86c70491008e31487bd08661d2c37b894b0a3e14740048add0d0637ca00cc00700222014327800310f221d400c86290f861f143d3877900a900760038011100a193c325800305f600646a08bff0c521ef43dd87c512961bdc470875d0ef2003c058851b0012211412a8add0045006643c8da710e9005626e8116800f00f410980068017112422584db1b22360472f83ff135e084404240078022002c296864f000e171400a800d0866006410a80790c4a1ef43e187bb0e461e9c4708df315360c6c2da83ab00963b841c182ff062e202425284ab0e96136401b80f50056049c2ee8c57172a14940aa8aeb10850066008864f001a10cc00580070b8a085431287bd0e462a6c18d85b50756388440740158bee01942d1802709e60c5c77040078c52085400c80110c9e00343de87bb0f8a1f1c47087790d0e10cc4a5844b0892001c4228857040222941e0842115d6016418288ca800f) (q (ReplayFast.packedGroup 4 0x252c327800d0866112418d8df300a61f143bc83c10dee2fbc3e187a700160004296864b00121614620816704520a6c21080050c521f143bc84210f7a252c21984491be6014c6c787bb0eba23843e187a7108600a4012801918ae19ca004c6290f7a252c21984491be6014c3e2877907821bdc5f787bb0eba23843e187a708420024002c0050e95002645280091085002e009801500223c2411f864f000e201431487bd1296003400784330f8a1de43dd875d0f861e9c39185511be60f040058053110e108400dc74b17a214a433a866f01fe008200ac001000e004400185c50bee00540328c931f71006635a80d2802700443278007100a18a43de894b001a003c21987c50ef21f0c3d380010a5a192c6f983c100a6112418d8015002621142108bd10e9614a4338866f118e03fc10585e5164218642138b94802737cc02986290f7a252c00787c50ef21eec3ae88e10a5a002400940158002001c00885c50bee356c62040138c521ef44a5843308921f143bc83c10f7623843e187a70aa21084012831b18ae36c418f8617031621a2004c3c11296363c2198bd104861d2c338867501621ad43648087142a092400a8012800300f40088007001200044028019003618a200ec4210866112426d8d8113da26bc21a8adb03022e5200dc7c30f4e) (ReplayFast.packedGroup 3 0x17007a000c0038011100a18a43e287790f761d743e187910f7a1bdc4a580010a5a193c00684331be6363c1e0805308920c6c004823f000a1714620816713ee08a41448c430016007410d88510b6a1fbc04883e1015a03f408181131ab5002e0088007100a18a43de86f70002252c327800d0866112418d80051882059c4fb80090016086c42a40058022001c40286290f7a252c327800d086611246f980530f8a1de41e086f717de1f0c3d380010a5a108400280070022201431487c50ef2193c006800b0f7a10cc2108df300a61bdc5f787c30f4e006c4524009800e004440286290f7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  intro h20 h28 h32 h44 h46 h48 h52 h56 h58 h59 h61 h84 h105 h113 h120 h122 h123 h125 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4030,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1153 71),(R u7 Z1977 7),Z2849⟩,⟨⟨Z490,Z4123,Z490,Z490⟩,(R u89 Z1466 89),(R (R Z2222 u105 105) u123 123),Z3333⟩,⟨(R u70 Z673 70),(R u1 Z1644 1),Z2425,Z3574⟩,⟨Z911,(R Z1798 u67 67),(R (R Z2698 u84 84) u120 120),Z3775⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4049,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 (R u89 Z1260 89) 121),(R u56 (R u48 Z2019 48) 56),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z527,Z4151,Z527,Z527⟩,(R u32 Z1496 32),Z2276,Z3386⟩,⟨(R u7 Z706 7),Z1696,(R u57 Z2499 57),Z3625⟩,⟨(R Z1025 u5 5),Z1847,(R (R Z2747 u113 113) u125 125),Z3826⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4070,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1339,(R u57 Z2083 57),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z580,(R u32 Z1536 32),Z2360,Z3434⟩,⟨(R u48 (R u32 Z755 32) 48),Z1731,Z2580,Z3661⟩,⟨(R u6 Z1063 6),Z1886,(R u56 Z2767 56),Z3861⟩⟩,⟨⟨⟨Z451,Z4103,Z451,Z451⟩,Z1417,(R (R Z2168 u105 105) u122 122),(R u128 Z3291 128)⟩,⟨(R Z628 u69 69),Z1579,(R u48 Z2386 48),Z3501⟩,⟨(R u65 Z830 65),Z1763,(R Z2620 u59 59),Z3719⟩,⟨(R u7 Z1116 7),(R u70 Z1940 70),(R u56 Z2808 56),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4034 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1163,(R u71 Z1993 71),(R Z2855 u120 120)⟩,⟨⟨Z501,Z4129,Z501,Z501⟩,Z1481,Z2257,Z3341⟩,⟨(R u70 Z679 70),(R u1 Z1653 1),(R Z2431 u112 112),Z3579⟩,⟨(R (R Z921 u3 3) u20 20),(R (R Z1824 u44 44) u52 52),Z2712,Z3782⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4054,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R u56 (R u48 Z2028 48) 56),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4156,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1514,(R (R Z2300 u46 46) u61 61),Z3412⟩,⟨(R u71 Z721 71),Z1705,(R u57 Z2506 57),Z3635⟩,⟨Z1034,Z1851,(R (R Z2752 u113 113) u125 125),Z3830⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z4075,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨Z596,(R u32 Z1540 32),Z2365,Z3445⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z1742 u66 66),(R (R Z2589 u113 113) u122 122),Z3670⟩,⟨(R u6 Z1076 6),Z1895,Z2786,Z3866⟩⟩,⟨⟨⟨Z460,Z4108,Z460,Z460⟩,(R (R Z1427 u84 84) u96 96),(R (R Z2191 u44 44) u59 59),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨(R u6 Z635 6),(R Z1584 u96 96),(R u48 Z2390 48),Z3521⟩,⟨Z854,Z1774,(R (R Z2641 u113 113) u123 123),Z3735⟩,⟨(R u7 Z1124 7),(R u70 Z1947 70),(R u56 Z2812 56),(R (R Z4015 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R Z4039 u20 20) u84 84),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,(R (R (R (R Z1215 u72 72) u84 84) u96 96) u120 120),(R u71 Z2000 71),(R u56 Z2863 56)⟩,⟨⟨Z510,Z4134,Z510,Z510⟩,(R u32 Z1485 32),Z2264,Z3373⟩,⟨(R u7 Z691 7),Z1661,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3602⟩,⟨(R (R Z945 u67 67) u84 84),Z1829,(R Z2722 u61 61),Z3789⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4060,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u89 Z1297 89),(R u57 Z2067 57),(R u128 Z3096 128)⟩,⟨⟨Z567,Z4161,Z567,Z567⟩,Z1526,Z2306,Z3420⟩,⟨(R u71 Z729 71),(R Z1716 u2 2),Z2548,Z3645⟩,⟨Z1045,Z1860,(R u56 Z2756 56),Z3837⟩⟩,⟨⟨⟨Z428,Z4080,Z428,Z428⟩,Z1353,Z2154,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z609,Z1545,(R Z2377 u112 112),Z3477⟩,⟨(R u1 Z802 1),Z1746,Z2594,Z3706⟩,⟨(R u70 Z1093 70),Z1905,Z2797,Z3875⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4113,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2195 u44 44) u59 59),Z3319⟩,⟨(R u6 Z647 6),(R u32 Z1595 32),Z2399,Z3539⟩,⟨Z878,Z1780,(R (R Z2646 u113 113) u123 123),Z3758⟩,⟨(R u7 Z1130 7),Z1952,Z2823,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R Z4045 u20 20) u84 84),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u121 (R u89 Z1252 89) 121),Z2005,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z521 u67 67),Z4139,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1491,(R Z2271 u112 112),Z3380⟩,⟨(R u7 Z700 7),(R (R Z1687 u105 105) u113 113),(R u57 Z2490 57),Z3615⟩,⟨Z1013,Z1839,Z2729,Z3805⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4065,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u89 Z1303 89),(R u57 Z2076 57),Z3158⟩,⟨Z576,(R Z1531 u96 96),(R (R Z2325 u105 105) u125 125),Z3427⟩,⟨Z739,Z1724,(R (R Z2563 u52 52) u58 58),Z3654⟩,⟨(R Z1055 u69 69),(R Z1875 u5 5),Z2760,Z3854⟩⟩,⟨⟨⟨Z437,Z4087,Z437,Z437⟩,Z1365,(R (R Z2164 u105 105) u122 122),(R u128 Z3246 128)⟩,⟨Z619,Z1573,Z2382,Z3495⟩,⟨(R Z814 u25 25),Z1754,(R (R Z2615 u52 52) u59 59),Z3712⟩,⟨(R u70 Z1103 70),(R u6 Z1924 6),(R Z2803 u120 120),Z3879⟩⟩,⟨⟨⟨Z477,Z4118,Z477,Z477⟩,(R u89 Z1455 89),(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨(R u70 Z664 70),(R (R u32 Z1611 32) u64 64),Z2420,Z3566⟩,⟨(R (R Z894 u66 66) u84 84),Z1789,Z2687,Z3762⟩,⟨(R u71 Z1146 71),(R u7 Z1967 7),Z2844,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4031,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1155 71),(R u7 Z1978 7),Z2850⟩,⟨⟨Z493,Z4125,Z493,Z493⟩,Z1468,Z2251,Z3335⟩,⟨(R u70 Z674 70),(R u1 Z1647 1),Z2427,Z3575⟩,⟨Z913,Z1799,(R (R Z2699 u84 84) u120 120),Z3776⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4051,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 (R u89 Z1261 89) 121),(R u48 Z2022 48),Z3052⟩,⟨⟨Z528,Z4152,Z528,Z528⟩,Z1499,Z2289,Z3388⟩,⟨(R u71 Z714 71),Z1698,(R u57 Z2502 57),Z3629⟩,⟨(R Z1027 u5 5),Z1848,(R (R Z2748 u113 113) u125 125),Z3827⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4071,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1343 u25 25) u28 28),Z2086,(R u128 Z3198 128)⟩,⟨Z583,(R u32 Z1537 32),Z2361,Z3437⟩,⟨(R u48 (R u32 Z758 32) 48),Z1733,Z2583,Z3663⟩,⟨(R u6 Z1069 6),Z1889,(R u56 Z2768 56),Z3862⟩⟩,⟨⟨⟨Z454,Z4104,Z454,Z454⟩,(R (R Z1422 u84 84) u96 96),Z2170,(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨(R Z631 u69 69),(R Z1581 u96 96),(R u48 Z2387 48),Z3505⟩,⟨(R u89 (R u65 Z832 65) 89),(R Z1768 u3 3),Z2626,Z3721⟩,⟨(R u7 Z1118 7),(R u70 Z1941 70),(R u56 Z2809 56),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4036 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u56 (R u32 Z1172 32) 56),(R u71 Z1994 71),(R Z2856 u120 120)⟩,⟨⟨Z504,Z4130,Z504,Z504⟩,(R u32 Z1482 32),Z2258,Z3351⟩,⟨Z682,(R u1 Z1655 1),(R Z2432 u112 112),Z3589⟩,⟨Z937,(R (R Z1825 u44 44) u52 52),Z2716,Z3784⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4056,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z2061 u72 72) u112 112) u120 120),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z556,Z4157,Z556,Z556⟩,Z1516,(R (R Z2301 u46 46) u61 61),Z3413⟩,⟨(R u71 Z723 71),Z1707,Z2511,Z3641⟩,⟨Z1037,Z1852,Z2753,Z3831⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z4076,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R (R Z1348 u25 25) u59 59),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3211⟩,⟨Z599,(R u32 Z1541 32),Z2372,Z3446⟩,⟨Z792,(R Z1743 u66 66),(R (R Z2591 u113 113) u122 122),Z3672⟩,⟨(R u6 Z1077 6),(R Z1900 u69 69),Z2787,Z3868⟩⟩,⟨⟨⟨Z463,Z4110,Z463,Z463⟩,Z1428,(R Z2192 u44 44),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨(R u6 Z638 6),(R Z1585 u96 96),(R u48 Z2392 48),Z3522⟩,⟨Z863,Z1775,(R (R Z2642 u113 113) u123 123),Z3739⟩,⟨(R u7 Z1126 7),(R u70 Z1949 70),(R u56 Z2813 56),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R Z4041 u20 20) u84 84),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,(R u121 (R u89 Z1246 89) 121),(R u71 Z2002 71),(R u56 Z2869 56)⟩,⟨⟨Z513,Z4135,Z513,Z513⟩,Z1487,Z2265,Z3375⟩,⟨(R u7 Z694 7),(R u65 Z1670 65),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3610⟩,⟨(R (R Z947 u67 67) u84 84),Z1833,Z2723,Z3791⟩⟩,⟨⟨⟨Z368,Z4061,Z368,Z368⟩,(R u89 Z1298 89),(R u57 Z2070 57),(R u128 Z3097 128)⟩,⟨⟨Z569,Z4165,Z569,Z569⟩,(R Z1528 u96 96),Z2311,Z3422⟩,⟨(R u71 Z730 71),Z1720,Z2551,Z3651⟩,⟨Z1048,Z1866,(R u56 Z2757 56),Z3839⟩⟩,⟨⟨⟨Z431,Z4083,Z431,Z431⟩,Z1356,Z2156,(R (R Z3235 u61 61) u64 64)⟩,⟨Z610,Z1546,(R Z2378 u112 112),Z3486⟩,⟨(R u1 Z804 1),Z1748,Z2606,Z3707⟩,⟨(R u70 Z1099 70),(R u6 Z1909 6),(R Z2800 u120 120),Z3876⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4114,(R Z471 u66 66),(R Z471 u66 66)⟩,(R (R Z1451 u25 25) u61 61),(R Z2196 u59 59),Z3320⟩,⟨(R u6 Z650 6),(R u32 Z1601 32),Z2401,Z3540⟩,⟨Z880,Z1783,Z2675,Z3759⟩,⟨Z1132,Z1958,Z2824,Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4046 u20 20) u84 84),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u121 (R u89 Z1255 89) 121),Z2011,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R Z522 u67 67),Z4147,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u32 Z1492 32),(R Z2272 u112 112),Z3382⟩,⟨(R u7 Z701 7),Z1693,(R u57 Z2493 57),Z3616⟩,⟨Z1015,Z1841,Z2730,Z3806⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4066,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1312,(R u57 Z2078 57),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z577,(R Z1533 u96 96),(R Z2326 u125 125),Z3430⟩,⟨(R u48 Z746 48),Z1725,(R (R Z2565 u52 52) u58 58),Z3656⟩,⟨(R Z1056 u69 69),(R Z1876 u5 5),(R u56 Z2764 56),Z3858⟩⟩,⟨⟨⟨Z440,Z4088,Z440,Z440⟩,(R Z1373 u123 123),(R Z2165 u105 105),(R u128 Z3247 128)⟩,⟨Z622,Z1575,(R u48 Z2383 48),Z3496⟩,⟨(R u65 Z821 65),Z1757,(R (R Z2616 u52 52) u59 59),Z3713⟩,⟨Z1105,(R Z1926 u46 46),(R Z2805 u120 120),Z3880⟩⟩,⟨⟨⟨Z480,Z4120,Z480,Z480⟩,(R u89 Z1459 89),(R (R Z2219 u105 105) u123 123),Z3327⟩,⟨(R u70 Z667 70),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2421,Z3568⟩,⟨(R (R Z895 u66 66) u84 84),(R Z1794 u67 67),(R Z2694 u120 120),Z3763⟩,⟨(R u71 Z1148 71),(R u7 Z1971 7),Z2845,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4032 u20 20) u84 84),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1156 71),(R u71 Z1988 71),(R Z2853 u120 120)⟩,⟨⟨(R Z495 u3 3),Z4126,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u89 Z1471 89),Z2252,Z3337⟩,⟨(R u70 Z676 70),(R u1 Z1649 1),(R Z2429 u112 112),Z3577⟩,⟨Z916,Z1800,Z2700,Z3778⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4052,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u89 Z1263 89),(R u56 Z2023 56),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4153,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1500,(R (R Z2297 u46 46) u61 61),Z3390⟩,⟨(R u71 Z717 71),Z1701,(R u57 Z2503 57),Z3632⟩,⟨(R Z1028 u5 5),Z1849,(R Z2750 u125 125),Z3828⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z4072,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2117,(R u128 Z3199 128)⟩,⟨Z586,(R u32 Z1538 32),Z2362,Z3441⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1736,Z2586,Z3665⟩,⟨(R u6 Z1073 6),Z1890,Z2784,Z3863⟩⟩,⟨⟨⟨Z457,Z4106,Z457,Z457⟩,(R (R Z1423 u84 84) u96 96),Z2181,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨(R Z632 u69 69),(R Z1582 u96 96),(R u48 Z2388 48),Z3517⟩,⟨(R u89 (R u65 Z835 65) 89),(R Z1769 u3 3),Z2627,Z3722⟩,⟨(R u7 Z1120 7),(R u70 Z1944 70),(R u56 Z2810 56),Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4037 u20 20) u84 84),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u56 (R u32 Z1178 32) 56),(R u71 Z1997 71),(R Z2857 u120 120)⟩,⟨⟨Z506,Z4131,Z506,Z506⟩,(R u32 Z1483 32),Z2259,Z3353⟩,⟨Z686,(R u1 Z1656 1),(R Z2433 u112 112),Z3591⟩,⟨Z939,Z1827,Z2719,Z3786⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4057,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R (R Z2062 u72 72) u112 112) u120 120),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z561,Z4159,Z561,Z561⟩,Z1517,(R Z2302 u61 61),Z3415⟩,⟨(R u71 Z726 71),Z1710,Z2541,Z3642⟩,⟨Z1039,Z1853,(R u56 Z2754 56),Z3833⟩⟩,⟨⟨⟨Z421,Z4078,Z421,Z421⟩,(R u89 Z1350 89),(R (R Z2141 u44 44) u58 58),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z601 u5 5),(R u32 Z1543 32),Z2374,Z3452⟩,⟨(R u1 Z795 1),(R Z1744 u66 66),(R (R Z2592 u113 113) u122 122),Z3675⟩,⟨(R u70 Z1089 70),(R Z1901 u69 69),Z2788,Z3873⟩⟩,⟨⟨⟨Z466,Z4111,Z466,Z466⟩,Z1436,(R (R Z2193 u44 44) u59 59),Z3317⟩,⟨(R u6 Z641 6),Z1586,Z2393,Z3524⟩,⟨(R (R Z866 u2 2) u20 20),Z1777,(R (R Z2644 u113 113) u123 123),Z3756⟩,⟨(R u7 Z1127 7),(R u70 Z1950 70),Z2817,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R Z4042 u20 20) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u121 (R u89 Z1249 89) 121),(R u71 Z2003 71),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z516,Z4137,Z516,Z516⟩,Z1488,Z2269,Z3376⟩,⟨(R u7 Z695 7),(R u65 Z1673 65),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3613⟩,⟨Z1004,Z1835,(R Z2724 u61 61),Z3801⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4062,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u89 Z1300 89),(R u57 Z2072 57),Z3098⟩,⟨⟨Z574,Z4166,Z574,Z574⟩,(R Z1529 u96 96),Z2317,Z3424⟩,⟨(R u71 Z732 71),Z1721,Z2560,Z3652⟩,⟨(R Z1051 u69 69),Z1869,Z2758,Z3840⟩⟩,⟨⟨⟨Z433,Z4084,Z433,Z433⟩,(R u89 Z1360 89),Z2158,(R (R Z3236 u59 59) u64 64)⟩,⟨Z613,Z1547,(R Z2379 u112 112),Z3488⟩,⟨(R u1 Z808 1),Z1751,Z2607,Z3708⟩,⟨(R u70 Z1100 70),(R u6 Z1912 6),(R Z2801 u120 120),Z3877⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4116,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1453 u25 25) u61 61),Z2201,Z3321⟩,⟨(R Z656 u46 46),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2408,Z3563⟩,⟨Z889,Z1784,Z2676,Z3760⟩,⟨(R u71 Z1142 71),(R u7 Z1962 7),Z2832,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4047 u20 20) u84 84),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 (R u89 Z1257 89) 121),(R u48 Z2013 48),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R Z524 u67 67),Z4148,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u32 Z1493 32),(R Z2274 u112 112),Z3384⟩,⟨(R u7 Z703 7),Z1694,(R u57 Z2496 57),Z3619⟩,⟨Z1019,Z1845,Z2736,Z3823⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4067,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1321 u122 122),(R u57 Z2080 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z578,Z1534,(R (R Z2327 u105 105) u125 125),Z3432⟩,⟨(R u48 (R u32 Z749 32) 48),Z1727,(R (R Z2567 u52 52) u58 58),Z3658⟩,⟨Z1057,Z1883,(R u56 Z2765 56),Z3859⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4089,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1405,(R (R Z2166 u105 105) u122 122),Z3257⟩,⟨Z625,Z1576,(R u48 Z2384 48),Z3498⟩,⟨(R u65 Z824 65),Z1758,(R (R Z2618 u52 52) u59 59),Z3716⟩,⟨Z1110,(R u70 Z1935 70),Z2806,Z3881⟩⟩,⟨⟨⟨Z484,Z4121,Z484,Z484⟩,(R u89 Z1460 89),(R (R Z2220 u105 105) u123 123),Z3328⟩,⟨(R u70 Z668 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2422,Z3569⟩,⟨Z898,(R Z1795 u67 67),(R (R Z2695 u84 84) u120 120),Z3764⟩,⟨(R u71 Z1150 71),(R u7 Z1974 7),Z2846,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4033 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1158,(R u71 Z1991 71),(R Z2854 u120 120)⟩,⟨⟨(R Z496 u3 3),Z4127,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1478 u125 125),Z2253,Z3339⟩,⟨(R u70 Z677 70),(R u1 Z1650 1),(R Z2430 u112 112),Z3578⟩,⟨(R (R Z919 u3 3) u20 20),(R (R Z1820 u44 44) u52 52),Z2701,Z3780⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4053,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1269,(R u56 (R u48 Z2025 48) 56),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4155,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1506,(R (R Z2299 u46 46) u61 61),Z3410⟩,⟨(R u71 Z720 71),Z1704,(R u57 Z2505 57),Z3633⟩,⟨Z1032,Z1850,(R (R Z2751 u113 113) u125 125),Z3829⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4074,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2126,(R u128 Z3200 128)⟩,⟨Z590,(R u32 Z1539 32),Z2363,Z3443⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1741 u66 66),(R (R Z2588 u113 113) u122 122),Z3666⟩,⟨(R u6 Z1074 6),Z1892,Z2785,Z3864⟩⟩,⟨⟨⟨Z459,Z4107,Z459,Z459⟩,(R (R Z1426 u84 84) u96 96),Z2188,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨Z633,(R Z1583 u96 96),(R u48 Z2389 48),Z3519⟩,⟨Z845,Z1773,Z2630,Z3733⟩,⟨(R u7 Z1122 7),(R u70 Z1946 70),(R u56 Z2811 56),Z3886⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4038 u20 20) u84 84),Z141,Z141⟩,(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120),(R u71 Z1999 71),(R u56 Z2862 56)⟩,⟨⟨Z507,Z4133,Z507,Z507⟩,(R u32 Z1484 32),Z2263,Z3372⟩,⟨(R u7 Z688 7),(R u1 Z1659 1),(R u48 Z2444 48),Z3596⟩,⟨Z942,Z1828,(R Z2721 u61 61),Z3787⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4058,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1295 u28 28) u58 58),(R (R (R Z2063 u72 72) u112 112) u120 120),(R u128 Z3095 128)⟩,⟨⟨Z563,Z4160,Z563,Z563⟩,Z1525,Z2304,Z3417⟩,⟨(R u71 Z727 71),(R Z1715 u2 2),Z2547,Z3644⟩,⟨Z1043,Z1854,(R u56 Z2755 56),Z3835⟩⟩,⟨⟨⟨Z424,Z4079,Z424,Z424⟩,(R u89 Z1351 89),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z602 u5 5),(R u32 Z1544 32),(R Z2376 u112 112),Z3456⟩,⟨(R u1 Z798 1),(R Z1745 u66 66),(R Z2593 u122 122),Z3697⟩,⟨(R u70 Z1091 70),(R Z1902 u69 69),Z2796,Z3874⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4112,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1449 u25 25),(R (R Z2194 u44 44) u59 59),Z3318⟩,⟨(R u6 Z644 6),(R u32 Z1589 32),Z2394,Z3525⟩,⟨(R (R Z868 u2 2) u20 20),Z1778,(R Z2645 u123 123),Z3757⟩,⟨(R u7 Z1129 7),(R u70 Z1951 70),Z2818,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R Z4043 u20 20) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u121 (R u89 Z1251 89) 121),(R u71 Z2004 71),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z519,Z4138,Z519,Z519⟩,Z1490,(R Z2270 u112 112),Z3378⟩,⟨(R u7 Z697 7),(R u65 Z1679 65),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3614⟩,⟨Z1008,Z1837,(R Z2725 u61 61),Z3803⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4063,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u89 Z1301 89),(R u57 Z2074 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z575,Z4167,Z575,Z575⟩,(R Z1530 u96 96),(R (R Z2323 u105 105) u125 125),Z3425⟩,⟨Z735,Z1722,(R (R Z2562 u52 52) u58 58),Z3653⟩,⟨(R Z1053 u69 69),(R Z1874 u5 5),Z2759,Z3841⟩⟩,⟨⟨⟨Z434,Z4085,Z434,Z434⟩,(R u89 Z1362 89),Z2161,(R u128 Z3245 128)⟩,⟨Z616,Z1560,(R Z2381 u112 112),Z3491⟩,⟨(R u1 Z811 1),Z1752,Z2613,Z3710⟩,⟨(R u70 Z1102 70),(R u6 Z1918 6),(R Z2802 u120 120),Z3878⟩⟩,⟨⟨⟨Z474,Z4117,Z474,Z474⟩,(R (R Z1454 u25 25) u61 61),Z2214,Z3323⟩,⟨(R u70 Z661 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2419,Z3564⟩,⟨(R (R Z892 u66 66) u84 84),Z1786,Z2681,Z3761⟩,⟨(R u71 Z1144 71),(R u7 Z1965 7),Z2843,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4048,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 (R u89 Z1258 89) 121),(R u48 Z2016 48),(R u57 Z2926 57)⟩,⟨⟨(R Z526 u67 67),Z4150,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u32 Z1494 32),(R Z2275 u112 112),Z3385⟩,⟨(R u7 Z704 7),Z1695,(R u57 Z2497 57),Z3620⟩,⟨Z1022,Z1846,Z2742,Z3825⟩⟩,⟨⟨⟨(R Z391 u25 25),Z4068,(R Z391 u25 25),(R Z391 u25 25)⟩,Z1322,(R u57 Z2081 57),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z579,(R u32 Z1535 32),(R (R Z2328 u105 105) u125 125),Z3433⟩,⟨(R u48 Z752 48),Z1730,Z2579,Z3660⟩,⟨(R u6 Z1060 6),Z1884,(R u56 Z2766 56),Z3860⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4102,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1411,(R (R Z2167 u105 105) u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z627 u69 69),Z1578,(R u48 Z2385 48),Z3500⟩,⟨(R u89 (R u65 Z826 65) 89),Z1760,(R (R Z2619 u52 52) u59 59),Z3718⟩,⟨(R u7 Z1113 7),(R u70 Z1938 70),(R u56 Z2807 56),Z3882⟩⟩,⟨⟨⟨Z487,Z4122,Z487,Z487⟩,(R u89 Z1465 89),(R Z2221 u123 123),Z3331⟩,⟨(R u70 Z670 70),Z1640,Z2424,Z3572⟩,⟨Z909,(R Z1797 u67 67),(R (R Z2696 u84 84) u120 120),Z3773⟩,⟨(R u71 Z1152 71),(R u7 Z1976 7),Z2847,Z4029⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
