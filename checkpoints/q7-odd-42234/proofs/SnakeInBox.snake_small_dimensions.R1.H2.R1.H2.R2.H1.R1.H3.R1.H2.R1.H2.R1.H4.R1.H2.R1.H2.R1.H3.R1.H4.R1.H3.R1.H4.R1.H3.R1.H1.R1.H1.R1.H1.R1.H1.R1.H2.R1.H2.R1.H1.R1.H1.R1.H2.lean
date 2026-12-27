import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2441008 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153061708850118878) (lf 286739) (lf 286739)) (node (lf 128105521160329) (lf 102266661453876) (lf 128105521160329) (lf 128105521160329)) (lf 14295867589) (lf 123710025179345)) (node (node (lf 117108525703317) (lf 3162395) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 136354743648356) (lf 12819243183) (lf 12819243183)) (lf 6241787981) (lf 136905372803241)) (node (node (lf 837756402579759250) (lf 3227973) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 1531270608053633044) (lf 9298240007368016167084)) (node (node (lf 3422871587) (lf 3375473) (lf 3422871587) (lf 3422871587)) (lf 1135011022429913260) (lf 53332555817037) (lf 9445818463007429755056))) (node (node (node (lf 147339658756124) (lf 1157564759124410592) (lf 147339658756124) (lf 147339658756124)) (node (lf 129204361732267) (lf 1867876) (lf 129204361732267) (lf 129204361732267)) (lf 14564253893) (lf 876643)) (node (node (lf 118208171532435) (lf 3211559) (lf 118208171532435) (lf 118208171532435)) (lf 7583703085) (lf 7449747535) (lf 130307900334283)) (node (node (lf 10537361557) (lf 3277139) (lf 10537361557) (lf 10537361557)) (lf 33539064487963) (lf 1540282755446259734) (lf 7449960527)) (node (node (lf 55528088969251) (lf 3449251) (lf 55528088969251) (lf 55528088969251)) (lf 139650796044462) (lf 105181121531399715726917660) (lf 25233924152))) (node (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 117661971955796) (lf 7315234859) (lf 7315234859)) (lf 1044953874766020804) (lf 1603340847750594596)) (node (node (lf 119309428007063) (lf 3522861) (lf 119309428007063) (lf 119309428007063)) (lf 3959840787) (lf 16040845519) (lf 68726792478821)) (node (node (lf 86441664369572614550798358) (lf 3195229) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911211163) (lf 123709622509721) (lf 1080995317913600174)) (node (node (lf 125905692598437) (lf 3441023) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969377509408) (lf 69825364451359) (lf 1153058409375531192))) (node (node (node (lf 46730922074131) (lf 3244303) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 139652339056726) (lf 15906218149) (lf 15906218149)) (lf 120410282221763) (lf 1062975421309026468)) (node (node (lf 50031738724379) (lf 3391803) (lf 50031738724379) (lf 50031738724379)) (lf 11363464594523139899412) (lf 6107603027) (lf 139104396091627)) (node (node (lf 53328528777241) (lf 3506533) (lf 53328528777241) (lf 53328528777241)) (lf 4094074925) (lf 52233044189211) (lf 132507192107185)) (node (node (lf 1384489) (lf 138548666662936) (lf 1384489) (lf 1384489)) (lf 15235342531) (lf 140202699612319) (lf 210015244632158)))) (node (node (node (node (lf 1335443) (lf 1148553160883421374) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 123157382692916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1026937276964839618) (lf 141302345375905)) (node (node (lf 954848893111279762) (lf 3490077) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452267) (lf 136355146301546) (lf 16040452267) (lf 16040452267)) (lf 7315628109) (lf 1925227)) (node (node (lf 2214830107) (lf 3227975) (lf 2214830107) (lf 2214830107)) (lf 66524279021593) (lf 14497259716) (lf 9298240007367613317292)) (node (node (lf 11208532131) (lf 3482023) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 68725718605909) (lf 203416228479026))) (node (node (node (lf 13691617436) (lf 3162371) (lf 13691617436) (lf 13691617436)) (node (lf 102816082649251) (lf 2064508) (lf 102816082649251) (lf 102816082649251)) (lf 15638077639) (lf 7181459491)) (node (node (lf 117658348609682) (lf 3408169) (lf 117658348609682) (lf 117658348609682)) (lf 132503030849709) (lf 6375989319) (lf 131407411765419)) (node (node (lf 12684861589) (lf 3473749) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 1108007568621101254) (lf 8523735119)) (node (node (lf 55528894308389) (lf 3187075) (lf 55528894308389) (lf 55528894308389)) (lf 4228358201) (lf 53332690034767) (lf 141303956299993))) (node (node (node (lf 3422773267) (lf 3211529) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 128657088397396) (lf 4094009381) (lf 4094009381)) (lf 1044953874766020744) (lf 130307766132963)) (node (node (lf 101715094446217) (lf 3309873) (lf 101715094446217) (lf 101715094446217)) (lf 12148170899) (lf 62128917192781) (lf 68726792478765)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 15101272277) (lf 62129856946225)) (node (node (lf 1026915284316102818) (lf 92369177608216) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 5033730115) (lf 105785658228184424664121374) (lf 208915598770236))) (node (node (node (lf 46731190542357) (lf 3522835) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 131956025983066) (lf 3288719403) (lf 3288719403)) (lf 129206509461699) (lf 196819964149830)) (node (node (lf 10404224882845128286226) (lf 3277119) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 5839151171) (lf 130307900350669)) (node (node (lf 123705863954585) (lf 3424615) (lf 123705863954585) (lf 123705863954585)) (lf 8389107741) (lf 12765570287955625001034) (lf 132507057856721)) (node (node (lf 10920724719606218145828) (lf 102265856147496) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 46734412128323) (lf 9371954918371161129118) (lf 1720444884026638398)))) (node (node (node (node (lf 1122313) (lf 141304358969585) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 136351522422836) (lf 58827026571307) (lf 58827026571307)) (lf 5839118407) (lf 1153045214564843680)) (node (node (lf 1237015) (lf 3277089) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 138554572243056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432133) (lf 13355938164705535475786)) (node (node (lf 2214830101) (lf 3244363) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 14295793812) (lf 62129856929871)) (node (node (lf 11476983971) (lf 3424627) (lf 11476983971) (lf 11476983971)) (lf 8523341871) (lf 53332555767885) (lf 16510632114))) (node (node (node (lf 148439304618014) (lf 3227907) (lf 148439304618014) (lf 148439304618014)) (node (lf 837765199746654370) (lf 119859250413626) (lf 837765199746654370) (lf 837765199746654370)) (lf 14564335813) (lf 15772442819)) (node (node (lf 18143619751945) (lf 3522857) (lf 18143619751945) (lf 18143619751945)) (lf 131953275027628) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 2214846487) (lf 3408215) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 9076798002144061472918) (lf 132507192090831)) (node (node (lf 10773348927599370608674) (lf 3416479) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 4228325409) (lf 69825498701911) (lf 141303956185305))) (node (node (node (lf 10403094675) (lf 3178765) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 139652204838996) (lf 11879686315) (lf 11879686315)) (lf 58829979639883) (lf 125909316706469)) (node (node (lf 119309428007049) (lf 3309875) (lf 119309428007049) (lf 119309428007049)) (lf 1482805) (lf 16174948559) (lf 68727060930637)) (node (node (lf 12819095703) (lf 3440993) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 14564368537) (lf 1657386792662171696)) (node (node (lf 2751782947) (lf 116558433779736) (lf 2751782947) (lf 2751782947)) (lf 5570617411) (lf 123710025195679) (lf 141304224653501))) (node (node (node (lf 10182981046451145187346) (lf 3277077) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3154468903) (lf 125359358771296) (lf 3154468903) (lf 3154468903)) (lf 1053955576194228418) (lf 1612349146315407398)) (node (node (lf 120407194837147) (lf 3440961) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 102157552558725185994768402) (lf 139104396091621)) (node (node (lf 123156108132504) (lf 3441003) (lf 123156108132504) (lf 123156108132504)) (lf 103916399665325) (lf 12765570287405265141786) (lf 141303419314385)) (node (node (lf 101716705222823) (lf 123156577386536) (lf 101716705222823) (lf 101716705222823)) (lf 1459212463857246274) (lf 53332690051105) (lf 141304358953151)))) (node (node (node (node (lf 11275534473) (lf 141304224751841) (lf 11275534473) (lf 11275534473)) (node (lf 10994520702001000833058) (lf 1736788) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14430101703) (lf 827491)) (node (node (lf 1252017190694215698) (lf 3227941) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 62125695688745) (lf 139654889193596) (lf 62125695688745) (lf 62125695688745)) (lf 1695823) (lf 13355929156955920744490)) (node (node (lf 6241361941) (lf 3178833) (lf 6241361941) (lf 6241361941)) (lf 136351858360472) (lf 52232641372183) (lf 7584210991)) (node (node (lf 15235113123) (lf 3252619) (lf 15235113123) (lf 15235113123)) (lf 11732696719070832476190) (lf 68725987057693) (lf 139654621749462))) (node (node (node (lf 13825851550) (lf 3350935) (lf 13825851550) (lf 13825851550)) (node (lf 1417261) (lf 131953878499386) (lf 1417261) (lf 1417261)) (lf 14564237449) (lf 59930162520133)) (node (node (lf 88520954929301) (lf 3260715) (lf 88520954929301) (lf 88520954929301)) (lf 3959857203) (lf 14966972619) (lf 62129722712165)) (node (node (lf 4228112411) (lf 3359067) (lf 4228112411) (lf 4228112411)) (lf 103916399648923) (lf 136903762043093) (lf 140203773485263)) (node (node (lf 99517413499043) (lf 3539325) (lf 99517413499043) (lf 99517413499043)) (lf 4094042145) (lf 52232909938767) (lf 1153058410315186392))) (node (node (node (lf 12013756563) (lf 3293453) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 128657222615126) (lf 11879686309) (lf 11879686309)) (lf 12175328519692063703115) (lf 130307497435301)) (node (node (lf 7969822186296669536392) (lf 3473717) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 29140480991253) (lf 132506252353741) (lf 110016382146554406048989228)) (node (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 136904298930329) (lf 1657386792527724592)) (node (node (lf 96218610196643) (lf 125354526933016) (lf 96218610196643) (lf 96218610196643)) (lf 13356277955) (lf 122610245099727) (lf 16980476092))) (node (node (node (lf 99516339626131) (lf 3277079) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 138553498501216) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 16712016101)) (node (node (lf 102815008776339) (lf 3457347) (lf 102815008776339) (lf 102815008776339)) (lf 3825639449) (lf 46734814781461) (lf 139104396091565)) (node (node (lf 2885984291) (lf 3309933) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 122060489179290) (lf 9445818464107210014896)) (node (node (lf 101716705222821) (lf 136350717116456) (lf 101716705222821) (lf 101716705222821)) (lf 15369543875) (lf 1585320401457348640) (lf 140204310388959))))) (node (node (node (node (node (lf 548883) (lf 1153061708850118846) (lf 548883) (lf 548883)) (node (lf 6789194545579406164104) (lf 116560312827956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15369609413) (lf 141302345490649)) (node (node (lf 117110136316053) (lf 3195163) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 138553766936676) (lf 16040468655) (lf 16040468655)) (lf 7315529805) (lf 16175145129)) (node (node (lf 981871590655615122) (lf 3342661) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 12544200348022960848916) (lf 8855504637150434525356)) (node (node (lf 3422904355) (lf 3408241) (lf 3422904355) (lf 3422904355)) (lf 1135011022429913244) (lf 68725987057755) (lf 811091))) (node (node (node (lf 1417373) (lf 1157564759124345056) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 1917034) (lf 102815948431523) (lf 102815948431523)) (lf 15637995717) (lf 811075)) (node (node (lf 86871620378770) (lf 3227943) (lf 86871620378770) (lf 86871620378770)) (lf 7583703081) (lf 5302214727) (lf 130307900334251)) (node (node (lf 12684861595) (lf 3375445) (lf 12684861595) (lf 12684861595)) (lf 34638576115755) (lf 122610110881943) (lf 7449960495)) (node (node (lf 55528894275619) (lf 3473785) (lf 55528894275619) (lf 55528894275619)) (lf 139650796044446) (lf 105181121531399715324264476) (lf 25233924152))) (node (node (node (lf 5570207763) (lf 3547567) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 119860995244116) (lf 3288703013) (lf 3288703013)) (lf 972891882010476680) (lf 1603336999258325028)) (node (node (lf 88520954912905) (lf 3178801) (lf 88520954912905) (lf 88520954912905)) (lf 11289668610479358230546) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 10805829787) (lf 3277149) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 16711885015) (lf 1144046262788145326)) (node (node (lf 125906229469349) (lf 3473791) (lf 125906229469349) (lf 125906229469349)) (lf 1441184869865881632) (lf 69825364418639) (lf 2072701))) (node (node (node (lf 46731190509587) (lf 3260687) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906349229) (lf 123159932829786) (lf 15906349229) (lf 15906349229)) (lf 129206375243971) (lf 1062977070777794724)) (node (node (lf 32437673615379) (lf 3440955) (lf 32437673615379) (lf 32437673615379)) (lf 11363464596172608667668) (lf 5704933443) (lf 132507057873101)) (node (node (lf 6509830173) (lf 3539301) (lf 6509830173) (lf 6509830173)) (lf 4094074909) (lf 51133398278219) (lf 141303419363561)) (node (node (lf 26940786663461) (lf 139648178307096) (lf 26940786663461) (lf 26940786663461)) (lf 15235375299) (lf 140202699579599) (lf 210015244632126)))) (node (node (node (node (lf 1597587) (lf 141304359002361) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123400) (lf 125356405981236) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630279) (lf 1153045214564909264)) (node (node (lf 954862087250813074) (lf 3522847) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819226791) (lf 138554169589866) (lf 12819226791) (lf 12819226791)) (lf 14027432139) (lf 59930565173323)) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 118761551593620) (lf 1957999)) (node (node (lf 11476967587) (lf 3506545) (lf 11476967587) (lf 11476967587)) (lf 4228341807) (lf 51133398294557) (lf 2023651))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 2080894) (lf 129204361715875) (lf 129204361715875)) (lf 14027382921) (lf 15772459235)) (node (node (lf 1253401) (lf 3424553) (lf 1253401) (lf 1253401)) (lf 132503030849705) (lf 7449731143) (lf 129207851638955)) (node (node (lf 846764701413228692) (lf 3490133) (lf 846764701413228692) (lf 846764701413228692)) (lf 11584834534455804051482) (lf 999917878962077846) (lf 8523735087)) (node (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (lf 4228358193) (lf 69825498701915) (lf 141303956299961))) (node (node (node (lf 5570256915) (lf 3227913) (lf 5570256915) (lf 5570256915)) (node (lf 7315234853) (lf 131955623329876) (lf 7315234853) (lf 7315234853)) (lf 1044953874766004360) (lf 128108474425541)) (node (node (lf 119307280490633) (lf 3162419) (lf 119307280490633) (lf 119307280490633)) (lf 12550824099) (lf 1513262256791076940) (lf 68727060930661)) (node (node (lf 10671579287) (lf 3342687) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 136904298930389) (lf 62129856716849)) (node (node (lf 1026919682362613922) (lf 98966247473176) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 5570601027) (lf 123710025195735) (lf 208915598639164))) (node (node (node (lf 46732801155093) (lf 3178773) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (lf 129207314800843) (lf 196819964149798)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571364) (lf 5839151123) (lf 130307900350637)) (node (node (lf 123705863938201) (lf 3457383) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 12765570287955625000986) (lf 132507057856689)) (node (node (lf 10920724715757726105608) (lf 116559507521576) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55530505150531) (lf 9371954918370892693662) (lf 1720444884026638398)))) (node (node (node (node (lf 17716936713) (lf 141304358969569) (lf 17716936713) (lf 17716936713)) (node (lf 58827831877675) (lf 138550545711156) (lf 58827831877675) (lf 58827831877675)) (lf 1468220762757849154) (lf 9445746397715736690848)) (node (node (lf 47830433718291) (lf 3457315) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 139654083887216) (lf 1450033) (lf 1450033)) (lf 15906513101) (lf 13355938164705535475754)) (node (node (lf 4093911069) (lf 3260747) (lf 4093911069) (lf 4093911069)) (lf 101716906541208) (lf 118761551593620) (lf 62129856929839)) (node (node (lf 12013854883) (lf 3473779) (lf 12013854883) (lf 12013854883)) (lf 8523341855) (lf 68725987057749) (lf 17114800375))) (node (node (node (lf 1433759) (lf 3260675) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 123157785346106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15638077637) (lf 15772442787)) (node (node (lf 10330428900450345598996) (lf 3162411) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 131953275027624) (lf 14966989007) (lf 1062978719843958954)) (node (node (lf 4228128799) (lf 3424599) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 1108007568553853078) (lf 132507192090799)) (node (node (lf 95119098552483) (lf 3441021) (lf 95119098552483) (lf 95119098552483)) (lf 4228259873) (lf 53332690001951) (lf 141303956185273))) (node (node (node (lf 12013707411) (lf 3195149) (lf 12013707411) (lf 12013707411)) (node (lf 11611234469) (lf 119861129461846) (lf 11611234469) (lf 11611234469)) (lf 58829979607107) (lf 130307766132933)) (node (node (lf 6789122479188201341064) (lf 3375413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638579237) (lf 132506252353743) (lf 68727060930605)) (node (node (lf 14966579351) (lf 3490145) (lf 14966579351) (lf 14966579351)) (lf 4094124061) (lf 136903762026649) (lf 13577312605488510795824)) (node (node (lf 3154452519) (lf 117657945423896) (lf 3154452519) (lf 3154452519)) (lf 6644359235) (lf 140202833862871) (lf 17181941996))) (node (node (node (lf 86321931657363) (lf 3293461) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 128657893703776) (lf 4228243499) (lf 4228243499)) (lf 1053962173398221003) (lf 136905372803301)) (node (node (lf 102814874558611) (lf 3522881) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 1744981) (lf 132507057823949)) (node (node (lf 123156108116120) (lf 3457387) (lf 123156108116120) (lf 123156108116120)) (lf 103916399665309) (lf 122610245001371) (lf 141303419314353)) (node (node (lf 128104984289447) (lf 125355600674856) (lf 128104984289447) (lf 128104984289447)) (lf 1459221259950268482) (lf 53332689952801) (lf 141304358887647)))) (node (node (node (node (lf 368669) (lf 141304224686305) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 1753174) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393151171) (lf 7181475939)) (node (node (lf 87421443301523) (lf 3309861) (lf 87421443301523) (lf 87421443301523)) (lf 7583703087) (lf 5436465227) (lf 13355938164155175485482)) (node (node (lf 6241624093) (lf 3211601) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 1540282755446358086) (lf 69826572574799)) (node (node (lf 8338730055520019054755) (lf 3375481) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 68725718556749) (lf 2039929))) (node (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 136351925076026) (lf 3288703019) (lf 3288703019)) (lf 15637979273) (lf 59930162520101)) (node (node (lf 84122774184073) (lf 3309867) (lf 84122774184073) (lf 84122774184073)) (lf 3557187619) (lf 16040714443) (lf 68727060930667)) (node (node (lf 6375596059) (lf 3391835) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 119311441764505) (lf 140203773485231)) (node (node (lf 125905692565667) (lf 3359103) (lf 125905692565667) (lf 125905692565667)) (lf 1441185969646010416) (lf 69825364451415) (lf 1153058410315186360))) (node (node (node (lf 801725406134829203) (lf 3326221) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12685025453) (lf 131955757547606) (lf 12685025453) (lf 12685025453)) (lf 113813212455107) (lf 1062977070778040516)) (node (node (lf 7969822190145161576584) (lf 3506485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608782372) (lf 16175079633) (lf 110016824881924623630434348)) (node (node (lf 2214846489) (lf 3391845) (lf 2214846489) (lf 2214846489)) (lf 68723570860085) (lf 16711884953) (lf 132507192107241)) (node (node (lf 11275657378) (lf 128653061865496) (lf 11275657378) (lf 11275657378)) (lf 13624713411) (lf 140202699612375) (lf 140754468831420))) (node (node (node (lf 117108525670547) (lf 3375385) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 139653010145376) (lf 7449600047) (lf 7449600047)) (lf 6241755211) (lf 136904835899561)) (node (node (lf 120407194820755) (lf 3490115) (lf 120407194820755) (lf 120407194820755)) (lf 8120639541) (lf 51132995510293) (lf 139104127590605)) (node (node (lf 3422855203) (lf 3342701) (lf 3422855203) (lf 3422855203)) (lf 139100905971885) (lf 14698496154) (lf 8892402629997261095088)) (node (node (lf 128105521160357) (lf 138549740404776) (lf 128105521160357) (lf 128105521160357)) (lf 117111747289283) (lf 12986944728738600452128) (lf 140204310388927))))) (node (node (node (node (node (lf 548899) (lf 1153061708849987774) (lf 548899) (lf 548899)) (node (lf 8560118009301034123428) (lf 117659824472116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15369674949) (lf 141302345490641)) (node (node (lf 117110136348821) (lf 3244315) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 139653278580836) (lf 11745452199) (lf 11745452199)) (lf 6241755205) (lf 16712016041)) (node (node (lf 981886983818403986) (lf 3162439) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639529) (lf 1531274456545656852) (lf 9298240007368015970476)) (node (node (lf 6644129827) (lf 3441009) (lf 6644129827) (lf 6644129827)) (lf 1135011022429847708) (lf 53332555816989) (lf 811059))) (node (node (node (lf 1679517) (lf 1157564758855909600) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 1966192) (lf 129204227498147) (lf 129204227498147)) (lf 13356277897) (lf 811043)) (node (node (lf 117657945956498) (lf 3309863) (lf 117657945956498) (lf 117657945956498)) (lf 11216124826914795126824) (lf 6375989323) (lf 130307900137643)) (node (node (lf 10805813397) (lf 3391829) (lf 10805813397) (lf 10805813397)) (lf 34638576115739) (lf 122609976533143) (lf 69826438324303)) (node (node (lf 29140078370853) (lf 3506553) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 1826911) (lf 25233924152))) (node (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 123159530176596) (lf 4094042157) (lf 4094042157)) (lf 1044949476048404616) (lf 13134568224772871192612)) (node (node (lf 101715631349909) (lf 3211569) (lf 101715631349909) (lf 101715631349909)) (lf 12550840499) (lf 1712209) (lf 59930565189677)) (node (node (lf 10805829783) (lf 3342685) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 14564384921) (lf 1974385)) (node (node (lf 125906229502117) (lf 3506559) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 69825364418591) (lf 68726792364093))) (node (node (node (lf 46732801122323) (lf 3293455) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 125358956118106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314784459) (lf 7449894983)) (node (node (lf 50031738740763) (lf 3522875) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447589) (lf 5704933395) (lf 132507057873069)) (node (node (lf 6509830169) (lf 3359079) (lf 6509830169) (lf 6509830169)) (lf 8389107765) (lf 51133398278171) (lf 132507192074449)) (node (node (lf 31338833174565) (lf 98967321215016) (lf 31338833174565) (lf 31338833174565)) (lf 1017924579749298371) (lf 140202699579551) (lf 210015244501054)))) (node (node (node (node (lf 1597603) (lf 141304359002353) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034107016) (lf 128654940913716) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5302181955) (lf 1013431976446263456)) (node (node (lf 954862087519248530) (lf 3178785) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040452263) (lf 139653681234026) (lf 16040452263) (lf 16040452263)) (lf 13758980293) (lf 59930565173291)) (node (node (lf 4093878299) (lf 3162443) (lf 4093878299) (lf 4093878299)) (lf 136901614280873) (lf 14497259668) (lf 7584211051)) (node (node (lf 12013838499) (lf 3359091) (lf 12013838499) (lf 12013838499)) (lf 4228341791) (lf 68725718605901) (lf 2023603))) (node (node (node (lf 647199) (lf 3195139) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 116560715481146) (lf 129205167055019) (lf 129205167055019)) (lf 15638143175) (lf 15369789635)) (node (node (lf 18143619768341) (lf 3457321) (lf 18143619768341) (lf 18143619768341)) (lf 132503030833321) (lf 7449862223) (lf 1071986469458690250)) (node (node (lf 1302559) (lf 3539285) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 1108007568621101206) (lf 110621361578709332567638062)) (node (node (lf 10773132750418941878306) (lf 3375485) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 4228358177) (lf 53332690034719) (lf 136905775456441))) (node (node (node (lf 82814444134824463330082835) (lf 3293449) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315365933) (lf 136353669906516) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 128108474425509)) (node (node (lf 119309428007061) (lf 3195187) (lf 119309428007061) (lf 119309428007061)) (lf 12550824083) (lf 1513271052884099148) (lf 62129722662989)) (node (node (lf 12819095707) (lf 3375457) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 123709622493337) (lf 62129722499121)) (node (node (lf 1026919682631049378) (lf 1245208) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6644342851) (lf 123710025195727) (lf 1711436585126035516))) (node (node (node (lf 46732801187861) (lf 3195157) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 138553095848026) (lf 4228259887) (lf 4228259887)) (lf 129207314768067) (lf 1612349146315407398)) (node (node (lf 10404369013426501156891) (lf 3375425) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 846777897163571348) (lf 6107586627) (lf 139104127639757)) (node (node (lf 88521290514584) (lf 3359083) (lf 88521290514584) (lf 88521290514584)) (lf 68723570810909) (lf 12765570287955624935450) (lf 141303419347153)) (node (node (lf 10920724719606218145800) (lf 117659019165736) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 55531042021443) (lf 1843297) (lf 141304358953199)))) (node (node (node (node (lf 17717067785) (lf 141304358904033) (lf 17717067785) (lf 17717067785)) (node (lf 58827831894059) (lf 139650057355316) (lf 58827831894059) (lf 58827831894059)) (lf 13893165251) (lf 1153045214162190496)) (node (node (lf 47830836387863) (lf 3178789) (lf 47830836387863) (lf 47830836387863)) (node (lf 26941189365801) (lf 138555109113976) (lf 26941189365801) (lf 26941189365801)) (lf 15906480325) (lf 109411845445267746617638954)) (node (node (lf 6241394717) (lf 3293515) (lf 6241394717) (lf 6241394717)) (lf 136351858458792) (lf 1761367) (lf 8523751535)) (node (node (lf 15235080355) (lf 3506547) (lf 15235080355) (lf 15235080355)) (lf 69823216705583) (lf 53332555767837) (lf 16712130775))) (node (node (node (lf 1695903) (lf 3293443) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 125356808634426) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14027366537) (lf 1053967672365564066)) (node (node (lf 10330428900450345598984) (lf 3195179) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 131953275011240) (lf 16040730831) (lf 1071985919098699946)) (node (node (lf 6375612447) (lf 3473751) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 123709622509781) (lf 140203907735759)) (node (node (lf 99517145063587) (lf 3473789) (lf 99517145063587) (lf 99517145063587)) (lf 4094107697) (lf 69825498701903) (lf 141303956054201))) (node (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 123159664394326) (lf 12684992683) (lf 12684992683)) (lf 12175256455500821782594) (lf 130307766132901)) (node (node (lf 7969714099905612644488) (lf 3391797) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834789) (lf 15101206733) (lf 68726792429645)) (node (node (lf 14966841503) (lf 3514795) (lf 14966841503) (lf 14966841503)) (lf 8389107771) (lf 16711950553) (lf 13577312605488510795824)) (node (node (lf 3154436131) (lf 119856968712216) (lf 3154436131) (lf 3154436131)) (lf 6644392003) (lf 140202833862863) (lf 140754468831420))) (node (node (node (lf 99516071190675) (lf 3326229) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 131956428636256) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 16175145189)) (node (node (lf 120407060603027) (lf 3547567) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 51132995625029) (lf 132507057823917)) (node (node (lf 1335331) (lf 3178861) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 14899962058) (lf 141303419117745)) (node (node (lf 101716168335497) (lf 128654135607336) (lf 101716168335497) (lf 101716168335497)) (lf 13758931139) (lf 53332555735073) (lf 141304358887615)))) (node (node (node (node (lf 630813) (lf 141303956250849) (lf 630813) (lf 630813)) (node (lf 96218878664867) (lf 1785946) (lf 96218878664867) (lf 96218878664867)) (lf 117661570228418) (lf 6778806339)) (node (node (lf 118207768879251) (lf 3326245) (lf 118207768879251) (lf 118207768879251)) (lf 3288703017) (lf 5436465223) (lf 131407546245323)) (node (node (lf 85837127663781805736280084) (lf 3244369) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638710399019) (lf 1540282755446358038) (lf 69826572574767)) (node (node (lf 1351717) (lf 3408249) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 68725718556701) (lf 3080313))) (node (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 15638143185) (lf 59930162274341)) (node (node (lf 101715094462613) (lf 3326251) (lf 101715094462613) (lf 101715094462613)) (lf 3557187603) (lf 14966972615) (lf 62129722712141)) (node (node (lf 4228112407) (lf 3440987) (lf 4228112407) (lf 4228112407)) (lf 105015911276715) (lf 15101272279) (lf 1144046262788374734)) (node (node (lf 125906229436579) (lf 3383707) (lf 125906229436579) (lf 125906229436579)) (lf 1441185969646010400) (lf 52232909938719) (lf 1153058410315055288))) (node (node (node (lf 1220629) (lf 3162383) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 136353804124246) (lf 15906250925) (lf 15906250925)) (lf 120410416455883) (lf 1062977070778040484)) (node (node (lf 7969822190145161560200) (lf 3522869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608782356) (lf 1080987069898670284) (lf 110016824868412175078228012)) (node (node (lf 6509830175) (lf 3424613) (lf 6509830175) (lf 6509830175)) (lf 68723570860077) (lf 9150593986187843240088) (lf 141303419363565)) (node (node (lf 11678318759) (lf 131951596797976) (lf 11678318759) (lf 11678318759)) (lf 15235326147) (lf 122610245099679) (lf 2089087))) (node (node (node (lf 117110136283283) (lf 3424537) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 128658162139236) (lf 11879702699) (lf 11879702699)) (lf 7315497035) (lf 15638241449)) (node (node (lf 120409073901723) (lf 3178821) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 1531274456545771588) (lf 139104127590573)) (node (node (lf 6644080675) (lf 3162479) (lf 6644080675) (lf 6644080675)) (lf 139100905971869) (lf 122060489179290) (lf 9445818464107209818288)) (node (node (lf 101716705222793) (lf 139649252048936) (lf 101716705222793) (lf 101716705222793)) (lf 125907840311491) (lf 1585320401457250336) (lf 140204310257855))))) (node (node (node (node (node (lf 141841429446674) (lf 1153061708313116862) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560081976655523119240) (lf 119858847760436) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377247941) (lf 141302345490593)) (node (node (lf 810733705035423890) (lf 3277083) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226795) (lf 131957099724906) (lf 12819226795) (lf 12819226795)) (lf 7315497029) (lf 1117024664621449384)) (node (node (lf 1286173) (lf 3211591) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 119311307415701) (lf 9298226494919463764140)) (node (node (lf 87650737709102135901454371) (lf 3457393) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022027194524) (lf 51133398294605) (lf 679987))) (node (node (node (lf 1679533) (lf 1157563659344281824) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 2031736) (lf 129205167038635) (lf 129205167038635)) (lf 14564335815) (lf 7181459523)) (node (node (lf 117658348617879) (lf 3326247) (lf 117658348617879) (lf 117658348617879)) (lf 97318524526761) (lf 7449731147) (lf 131407411962059)) (node (node (lf 12684894365) (lf 3424597) (lf 12684894365) (lf 12684894365)) (lf 32439015923739) (lf 135804653068439) (lf 69826438324271)) (node (node (lf 55528357437477) (lf 3539321) (lf 55528357437477) (lf 55528357437477)) (lf 139650795946142) (lf 53332690034775) (lf 141303956300009))) (node (node (node (lf 3422740499) (lf 3178761) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 125358553464916) (lf 7315267629) (lf 7315267629)) (lf 1044953874094915720) (lf 1603340847750348836)) (node (node (lf 119307817394325) (lf 3244337) (lf 119307817394325) (lf 119307817394325)) (lf 12148170915) (lf 62128917192783) (lf 68726792478797)) (node (node (lf 12819112095) (lf 3162463) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 136903762043033) (lf 62129856946257)) (node (node (lf 810742502202319010) (lf 3539327) (lf 810742502202319010) (lf 810742502202319010)) (lf 4765294659) (lf 105784551419033653416149022) (lf 208915598770268))) (node (node (node (lf 29139004497941) (lf 3326223) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 128657491050586) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 7449665575)) (node (node (lf 50031738707987) (lf 3277117) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447573) (lf 6107619411) (lf 139104127639781)) (node (node (lf 10625756950164884652056) (lf 3408231) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 8389107757) (lf 52232909905947) (lf 141303419347177)) (node (node (lf 31339370061863) (lf 1376296) (lf 31339370061863) (lf 31339370061863)) (lf 1613893) (lf 8265145767599913156766) (lf 1720444884026638398)))) (node (node (node (node (lf 13020446866) (lf 141304359002337) (lf 13020446866) (lf 13020446866)) (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (lf 5839052867) (lf 1153045214564909216)) (node (node (lf 954862087519273109) (lf 3211553) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040583343) (lf 136355548954736) (lf 16040583343) (lf 16040583343)) (lf 15906480331) (lf 61030076801067)) (node (node (lf 6241361947) (lf 3195211) (lf 6241361947) (lf 6241361947)) (lf 136901614280857) (lf 118761551593620) (lf 69826572574827)) (node (node (lf 15235063971) (lf 3391859) (lf 15235063971) (lf 15235063971)) (lf 8523341883) (lf 68725718605853) (lf 1859763))) (node (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 117660227125306) (lf 129205167022243) (lf 129205167022243)) (lf 14564253833) (lf 15369789603)) (node (node (lf 18143619768329) (lf 3506473) (lf 18143619768329) (lf 18143619768329)) (lf 97318457409704) (lf 14027448523) (lf 1071986469458690218)) (node (node (lf 2214846491) (lf 3359063) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 1108004270018969750) (lf 140203907735787)) (node (node (lf 10773348923201055662114) (lf 3391869) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 4228325425) (lf 53332690001999) (lf 136905775325369))) (node (node (node (lf 10134659219) (lf 3326217) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 138552693194836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 58829979623499) (lf 130307497681061)) (node (node (lf 101715631349897) (lf 3227955) (lf 101715631349897) (lf 101715631349897)) (lf 837768498751226002) (lf 15101206735) (lf 62129722662957)) (node (node (lf 14966579355) (lf 3408225) (lf 14966579355) (lf 14966579355)) (lf 4094124085) (lf 16711885013) (lf 1657386792662171728)) (node (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 140202833862875) (lf 1711436585126035516))) (node (node (node (lf 10182836931263069331474) (lf 3227925) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7449485359) (lf 139652607492186) (lf 7449485359) (lf 7449485359)) (lf 981897982156300482) (lf 196819158614054)) (node (node (lf 102815008792731) (lf 3408193) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 6107586579) (lf 139104127639725)) (node (node (lf 123156108132508) (lf 3391851) (lf 123156108132508) (lf 123156108132508)) (lf 95509714816837451367415836) (lf 12765561280206010400794) (lf 141303419347121)) (node (node (lf 10920724719606218129416) (lf 119858042454056) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55531042086981) (lf 53332690051153) (lf 141304358953183)))) (node (node (node (node (lf 11342651529) (lf 141304224751857) (lf 11342651529) (lf 11342651529)) (node (lf 58827831861283) (lf 1523770) (lf 58827831861283) (lf 58827831861283)) (lf 14430036163) (lf 1859683)) (node (node (lf 47830836371475) (lf 3195173) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719401) (lf 139654620758136) (lf 3288719401) (lf 3288719401)) (lf 1062963875027697860) (lf 13355938164705535279146)) (node (node (lf 4093878293) (lf 3342667) (lf 4093878293) (lf 4093878293)) (lf 136351858458776) (lf 52232641470535) (lf 7584211023)) (node (node (lf 12013887651) (lf 3539315) (lf 12013887651) (lf 12013887651)) (lf 69823216705567) (lf 68725987057741) (lf 17114783959))) (node (node (node (lf 1695919) (lf 3326211) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 128655343566906) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15638143173) (lf 1876069)) (node (node (lf 10330428900450345582600) (lf 3244331) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1466419) (lf 13893198023) (lf 1941613)) (node (node (lf 2080595991) (lf 3539287) (lf 2080595991) (lf 2080595991)) (lf 103916399648939) (lf 14564384981) (lf 140203907735727)) (node (node (lf 125905424130211) (lf 3506557) (lf 125905424130211) (lf 125905424130211)) (lf 4094107681) (lf 69825498701855) (lf 136904835801273))) (node (node (node (lf 12013723795) (lf 3260685) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 125358687682646) (lf 15906218155) (lf 15906218155)) (lf 12175328513094859710530) (lf 128108474179749)) (node (node (lf 7969822190145161576596) (lf 3424565) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661834773) (lf 16174948557) (lf 68726792429613)) (node (node (lf 8191210140627843104918) (lf 3539297) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 15101272217) (lf 1657386792661942320)) (node (node (lf 1324083581899038754) (lf 123155503644696) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 97322144410151951708749891) (lf 140202833862815) (lf 17181941948))) (node (node (node (lf 117108257235091) (lf 3211543) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 136354475212896) (lf 4228243495) (lf 4228243495)) (lf 5436448843) (lf 132506789388457)) (node (node (lf 120409073885339) (lf 3391811) (lf 120409073885339) (lf 120409073885339)) (lf 3825639465) (lf 51132995624981) (lf 139104396091597)) (node (node (lf 2617548835) (lf 3195245) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 14899962010) (lf 9445818464107210014928)) (node (node (lf 128105521160359) (lf 131952670539816) (lf 128105521160359) (lf 128105521160359)) (lf 14295802051) (lf 1585320401457348688) (lf 141304358756543)))) (node (node (node (node (lf 630829) (lf 1157564759124410608) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 1835104) (lf 102816082665643) (lf 102816082665643)) (lf 14027382981) (lf 6778806307)) (node (node (lf 118208171548823) (lf 3162407) (lf 118208171548823) (lf 118208171548823)) (lf 62125695672361) (lf 6376005711) (lf 131407546245291)) (node (node (lf 10805813403) (lf 3342673) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 1540278906820018198) (lf 8523735147)) (node (node (lf 29139809902627) (lf 3424633) (lf 29139809902627) (lf 29139809902627)) (lf 105015844126878) (lf 105180088500219139439820828) (lf 25233924152))) (node (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 139650460008506) (lf 4094009387) (lf 4094009387)) (lf 15638077577) (lf 1603340847750594628)) (node (node (lf 101715094462601) (lf 3457325) (lf 101715094462601) (lf 101715094462601)) (lf 3959840803) (lf 16040714439) (lf 62129722712109)) (node (node (lf 6375858207) (lf 3490139) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 136904298930391) (lf 1144046262788374702)) (node (node (lf 99517413531813) (lf 3408255) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969645944864) (lf 69825364451407) (lf 1121531562716496056))) (node (node (node (lf 29138736029715) (lf 3211535) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 138552827412566) (lf 12684992677) (lf 12684992677)) (lf 129206509478091) (lf 1044961022799544484)) (node (node (lf 1269787) (lf 3359035) (lf 1269787) (lf 1269787)) (lf 11363446580124630417428) (lf 5839167571) (lf 132507057873125)) (node (node (lf 2214830105) (lf 3457381) (lf 2214830105) (lf 2214830105)) (lf 68723570860061) (lf 1794139) (lf 132507192107217)) (node (node (lf 11678310562) (lf 136349643374616) (lf 11678310562) (lf 11678310562)) (lf 13624729795) (lf 140202699612367) (lf 69826438225983))) (node (node (node (lf 99516339658901) (lf 3490073) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 131956697071716) (lf 11879702695) (lf 11879702695)) (lf 5436448837) (lf 16712081641)) (node (node (lf 120409073868947) (lf 3195205) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 1531274456545771540) (lf 9298240007368016167116)) (node (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (lf 851282596235411612) (lf 53332555817045) (lf 9445818464106941382832)) (node (node (lf 128105521225897) (lf 1474612) (lf 128105521225897) (lf 128105521225897)) (lf 125908377182403) (lf 1585320401323032608) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p2441008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d6e3cb8b5a994320343e94c9f967e0b8a64ec3070f4523ce31a87909087210c4794c9b937621144ac864099331c7c3344c978e1e32562d887e09927137c2c984ff17e21f32648caad18fd323e0f18750955b2ab44ae4c8d8e3e19aa645c4e9105132262d28574990f206c3e94c858b261f1a641c6b70fb1320630d86c307de18fa63fc6c10f9131f640b87d298f7186c63cc6b90c7d31de00388a1105b26ac4164ad782c62b1e56b8030917b0084563889e907322f422a8839122d31d61248243078531ce34d869308fa1152638c6c1156d31be03382dc973f01ac5cf40b582ca02d2636c2fb05720d3c16d4c6b90a20082634c00d08e1319e1b282fb172d319661887ca98c72e543d04aaf955e267a630c4df18bf01ac27f4c5d86021e8262dc2bd10512dd61c4834290572dd431f4829905620a262cc6c10f8d315e3ce806b18ab269442084fe98a70d943e54c5180d60b72627c63f189b2abc4ae4c4b8d7631263e38c31986226ba623c213042e15ac2b480e101ce3116229844f15951f9e1c787e6921b26a4486438387b6123420443818706008c1c04c4380ae028a620c5430aaa2952213c52d084e14ca61fc2fb0f4130f6583879c98771e041418776987320ec4a785f8986f07641044c358a0230ce4928c31907630be4ce879c985b2f143ce4c2b8d6e196a614c5a70bf1309e2028512984b2dc44ce4c23861e1ef2497c845125e146a610c7c7183f2d8c4d64b838e2a2e0a60ec72f16351d5635b8754983721144dd8be698332dac1714c1786ca2d625a5cb4b0a3524ce4d0893295e32bc428d4c15937a24ba609cb3712b123a6431897f11d12b660e186770cb9250656c89408def0df41bd86f6982318ac3c84c0f838619dc31586df0cb92f6624f8bd88def1bdc01449479352251a606c94b10cf00c441c886698170d6c1954c0989ce169c2b54c078f1e1aba602c9251362253a601c7870a0130062d287e497ff03fc1a54bfd8de600a2458c843116122ae4d088aa97f72d8c4ac4bf98e521f825fbcbf30f952fd6202865a97a31bdc5e84bf3955a235a5f8caad124d2fbe38a8bed8c3219a25f5c6190cdd2fa630c87150cd52f9e2d887e497cb1f8c562cac513752f8e5b1894c97c30a2c01c4bdf907a2542572cae513752f7646a88ee97b716d42fe8bd989421f8246ac9b111a92f5e5bc87e097ab172c2964bd39362256a5e8c6f9005121fe4aa887e979f1e545984bcd96921f8a5e5c67f0f712f2638f8670978f10042844bc5907a267a440c9a911012f0e4cf89a111e12f0641e899f0f3d2efe3428b6e977b05541d34bbb858a0d125dcc03101d6217c441c9ab11052ede3658b34976b2ea44694bb3908a26ec5d8c7150fc12ebe3d08b650fc92eb628d84ab0fc12eae38d87e0975321144dd87e4974f0dd41a24ba585d219825d1c9bb108a26043a84ba1880e00a25cfc4df0a0122b61aa87ca907f20fc4564b9d8bb22e6e235857c97331bf40144b898f2e2e225cbc7a30f962e564ce8b93936226ba5c8c583107626bc3e54b8f8a721ef25c3c7950a7e2e1a5c6c5430f712e2e2d587e4971314d45c3c5d30a592e162ee8532970721144dd87e29703217c395803091bb210c46e4b7f8e6e00e25bec92510762dee4ce87a096f32d943d04b778f4626744d888d505bd2106420892a96eb14044afc95f131224a25b9c95511b52dc64d8892496df0c343df4b6d8c862dae57988d896d31ca43f14b678e2a1e943f18b6593362d8e4de89ba96c319a45afcb3713352d764cf89a113092d6e2ed853296b3160c3e54b578c32190a5aac54b0f71228e4cc88a296a70ca446fc84511bd2d46422899b0f452d3e2a787b8969b104428d84ad0cd12d2e4998b4993422702484c99912112d1e31087888b73139c2dc8b458822146a5a1c40b0cd12d0629b852e967f1e8c582cb0511a92cf640e87b89677221c45cc97f11712ce615c835b05b52cde4de8964966b18643204b338f26204c2ac87bc966314e42964b2f84d20862596c3c908f211541f9890d135223f2595c65f0cba125437a8028965312fc58e4b27845e1ad2592c61b0d721a4a591c19d05e12c8630d86c10d212c7e4d6896d937a25b258ec28f00712c6e3c9881110012c6630d869a962f123c12b8028962b123c2bd4b13891e1f4a588c3390aed2c3e1ce8b0d873600e2585c62f0f212c2639a880d10012c1e4ad8b0593622672581c9d700d62822580c98912d52bfe02e84fe95fb06743304afb8f2e0e742f2880895f30d1457bc1550aed2bd607f857695e720fc4af4af195ca24ba577c7d50fda1e42576c34515d71e344014ae98bc22b9e2ef803895cb21144914ac9800e06ac5644ae386f22afa570c6af0d6a098c56fc48f00512b76145819a95b711940144ad99356223a56bc85f15ab0084417c82f10a52b4e386866a95a320ac03288299052001a567c63108da1aca566c06500da2b2e0038ac9804220a4563c9a910a12b06560885c958b21144cd879c95872434560c9a912312afe37786ed00512af62358abb8bbe15d255cc6cb156f0d943e44ab5882a119c1f24ab3800e00c441689ab10bd2ac642f8030955f1f1c556c83d13652aae3c4879f131a26f44cd4aa987ba0f6c3564aa78106143a552c1c30cbd2a8e54e8a9f03862a8618289e6953f0bd41758a9d85f627fa54dc1210051) (q (ReplayFast.packedGroup 6 0x23e41eb488b91ee0f5a444c8fb07ad0b0e46682c290d3232c1614865919e0b0a431c8d10585093e460824e90b722fc12741879126061a0a0c88b02810476444811c809b21a4026403190ca00c242bc8630061008642d802090ab2154010483790ae0082003c837000d20d641a8006906720cc00348319062001a671c05919c52d7e30c8b5e9c3b18ac70e4bc98c422f226f3c3111bcd37661888dd8974f0b145d34e378cf2370a6efc2531bbd0e8e3ca83a2965f08ec5974d67891a359a71ac67b0f7d38ce12882b09c63059417c83bc9c5f009c1c34e2d8b562eba715c46b0ae938a62ec8574968f26ec3f1498f9362263c5a34e2788d61ab2712c46b098525ce4c489729c37386c3d04e238b4a1832710c01701b93816352857a91af268446b496f936225ba42fc7931005214e70487250062217c4d588531c0a1b2436380209c3f100c3314e1d8dd21ab4246865a9c3726bc4ce4e19829e0d1270bc4e71481385637186e50051384e55f87d49c23089c1a14e0f82321f2a42ec85d0061383612b82329c171e5c2e988049c131664703c36d0f9538163e487c706da0dac2cb80209c0716dc3f24e0182320b7242cc021129221626ffc5bb09ce146a6fec7830c7d37ee35d87c89bf3160c5214da79b4e1d3a6fbc5970f8d37d638a8a4a9be7186452348e991d200c26f8c849105b20b4003482f804220bc4624c07980e0d0a6f7c02107e22154480c999120137b611683429bd7017416e4de9923623fe4d588fe9bcf1a142ad87c09bcb1a143dd4de38d7229226f0c051024202326efc18b0399034e00b80d29bbb131420584489bb7064c0c883429bb3005c2ad80da9baf160c3e34dd5983e1f226e9c34d135f26c44d787c89ba3156c3df4dcf8b5632a26e6c4cd15832b040184dcb845e0d0a6e4c5a519bd371e20b852e9b8b0b141a14dc38f2a335a6e0c7950f7d36fe1fc865a9b7b105c2944dbb8bb620226dcc293039e080a6dbc40b1b6b13142214db38cf61eea681c6cb1b51259668189649b631a143df4daf88d20f926d6c621149136ae2738a429b531d446d3c7c91b4b2e4c4c14da38806196a5fec34b0686048c57047018dea2ff237fc6ff004e1c02482c9a91209368632086470c3a0fc26cfc02500461c0a6cec7d71b3715dc2ba82631663048c5898028874705440aa8b3087430e8c01983a09a9726cc4a885991a961f2a5e6c5c50fc925ae3c2896b0fc525a65e689689b3327c453a8a7b14660a8c1c783ba9b2f0a241194d958b5e17f46c9c49d0a353646012802706fd2d7e3cf8b5f0cdd363e17782eb025202226c6c355146d362e3408cb49b1320445e54d8786fa1f5a6c2c98f0f11360e0db865c9b0300e46bfc14d0aed35f66b68d7b8e6e0e6c4014d7985561cdc3bf4d778bca178c01c4bcb8f2a150c5e54d758ce6198a6b9c123005135c615c8a169adf14e42864d6d80722c3c2f2880496d706a45b58ce09ad705442994d698f261e5c52e485d935221725b5cb6b05b5359e1ed84709acb04a45e84c398f1230e428d4d63904e20024bec9a912f93586018809910c625fc43c495b9362256a6afc2b905b5357627e895f0c85356e0ce8b349ab31b3c3204d578f2620443dc4d5585461d626a9c793100135463e38d4f97e213f2493c9a1124d25764d0895c90fb268443e496b92d6270a6a6c6ab0af9352e08985f89a931aac1a54d4780b204026a2c36505b9350e38586ae9a830e243f14b5196a2259269fc2cf0f212d263c487e11692264269ec5ab176134e63f28d39138134ee3658c489a7326844b48bee9a6f318c4564d35858a3042699c38f115a34c65c189ac9a5f0a8c3ab4d2d93861d5c4c3c989130d30963ce8c2509f934ae3cb85289a530b243c84d278cea2fd25b9c5ab19bd24ae4958b7305b934961c787e29a471e5c4004d2187122d9a68fc03110be26ac15088530041347635c8ca690c321840184b6196c21e7249ac51b126a25ae4c4896b0cd1346e3788ca29a3305942ff4d178bf22f9c1d8c3b10f492f8e5f185f89a2b17fc4a9c95512a5344e35d87c6963f2c7c3494d118d9618fa687c19d0c8134361ad87ca9a171fe43564d09933a20ee41d89af18a52e3e3ca8b8e955f1e7c3658aae9a0f1c543f08d058e9e26ee4dd8d03937a2602680cc1f0f9533fe60f87e099fb2abc3cf4cfb8b4a33e638a8cde99ef17e43e58cf59726253a4adc95b166933ce38686210cd12c9e3198b2699e30d3435b87d499df0e244014ced80ba3392675c3890ea21c2c4014ce980fa0bc21d6c3ad0bf1339e18a8083063133961f3850e99c733443c84ce183522cd266fcac50fc120f64b4883d19bb27043f04cdb8e861ab266cc6b70c7d335e2a187be99ab2704669c9a112d1315662a87a2931b0d3c19540c1819a030402d4845908a26343c44cd18012002c31a4c39926226c44c74925987224925efc307133f05943d085f917be267a667c34d0f952bc65788cb2999b06a41714ccb80d632cc492883b129e33260b285f8998f2df46594cc585461d42661c4df09f933062d385f6997f1c3c3f04cbd8816111265dc70b100132e60b280b6996f16c46544cb5861a1eea659c4df09fd21460108455121a2142658cc3d0c8132be3d28b070c8132b626f8aaa99571e844cd8845137632a638f87e0994f186c3204ca5871e2e2a651c80d0fa9) (ReplayFast.packedGroup 6 0x2a343108c3911ca21142058931129e248c28e85f70bf213fc27e84c5015a0f9c220855b13c53bf67448efb1482294c50284e105723bcc5a48a589df718dc7448ef31df628345018a09140e137c2bf8e61138226fc4e28927126623844a984ff09fa146c28e85690ad617e401e83c7089e038405683f300de21d44814efb9de63a2477d82b91486299c26f8b489df70ae47798e8909ce19965a48a2287a73aa433283d314513be65f38e311def210c4e343d387a627f45308a6f142a0ae4273834f05ee3bcc5468621108a234c16e854f1deb101402e850e9de71b9c3e943d393fe3a2418d82b907a627c45318a5509ce0e3c1a782f70fca27044e388d7117e210c6af86171b3206743788ef18ce61972777c2a305ee0eea1e9ce8914360ae427983d313de0e3c17b834f17ce3bb64e089bf138e235c46888431d630b741958e31077a042401f812f183703ac038887790de22121e9c2b909ce0e3c1a78be7138226fc4e38933117e2344421851b0a3a0ca41958e3107a6061407280e710ed2d26310871f169119967548e89183629b45098a9514be27ec54c84e705720bfc3d0899d133623945b1866498373ac450a8a09142228147458c1a9dc31c7c5b94eb185723ac454b89fd14c229bc17f84e70f42267446a88e50c2e31b40ce8621151a1b9c20286609d633a247588a5d1d2227b2758ce891d6227e45628e609d633a247708e6113822f147758eb11db229aa775ced914ed3ac64e388431d62234446a82b909e60e3c17b834f1c620b7419583291abe0eec07080e702f2069414b807110d622cc414862704353ba635f8c6a9dcf0ffc1f24ee58d7e2b52332c2ff0fc21e0c3d0899b182a199428d4ee185723b844fc89ef09ce3b8e4728c2e9dc30ae475888e509ce3a445354ea99d52288276fc62114f93b7638f8a7c9d233a4476c4edb872e0e545634ed985fe1e7a762c977160a30fa60dc79f071e306c4cd4ea99d123aa453089ed176a2812754cea91d8a29ba76bc83310e1216e0d38351053a084c42d4ea99d5227fa759c0e715953aa627382b91d523aca43bc82d10ee026276ac86f10a93af64708ebd0ad53b4e5388a570b4e2992768c2ff0572137c2bf87a1133a266c4d28b7111ca3054767c9530a363b242fb4ea793de29ac0d482ff0f423a9c4ce4ecd908a266c61f4ecb87e6001c4814ec987a613fc27e806508fe3ad2754c4e7057218647544ec785722392762c9ef176a281a761c79310093b06467896d188e1a4a75fce9501d13af628e8619026e23940748ebb857620c44424eb98262011408480e890b71b1442d4eb78d8a243a75ac3f311fa18944144eb393fa3a64758c9bf1cc13abe47289be9d5b1adc3e94eab8c3222fa754c78911ba25da753c2b916e2235447282df1abe187430f806d00ca0d5c4148c6b1d4b1644751c3ef09f93a7e15c8e9e9d4320c44884e9f8f423a644ce4e9d940e169c5024e9b948a290c2d38a409d3318644724e97924e24f25dac38f176a25da74ac88315613a4e3d08e9193363a3e5b18e609d1b1e7c745c9e705fe27fa4bbc34f12ed3a267448e8b14c616ec52a4e8b8b5616c45294e8994f629842d38a6e9d0f08843584e8594ee160c53544bd896612f42244e83845e2ff2740c4c9098e2b1a73fc431086e1dea73ec9e70612273273dc3db0af539e651186c1144139de53d858314dd39d63808029080e1982739c289051a066a738c22f1c2a1aba737ce150d5939b601b84b91cd71ad449c82309cd312f425c83e49ccf054c0534e65897a1072646c6211919398e50b8e61871e1f9272ace551cbf2a343608a849cbb289465f8a229cb72a345498e598e1a1a4272bc14f020139565468e511509394e30c86c10c7d394630d863e9c6738cc54386c114fd393e01987429c9b13043a18e4b806617aa724c6331c8f0b1c3c84e458ec61d9c3564e438c621e42720c3f7088538fe3868a729c7b0b1c3c8818f05d538ee17682f3058e072271cc9e706062732719c6bb0d9629f26c2ca710b0629924deca21132227fa4d8c00d032e11bc35a49ab8c6226a6319800e9227244c3e387c906b628242c18a069343094435743fb87b60fec4c9498980120b244c449999a1a1f1c3658a0a932f0d6c3658991132b2fcc3e449938d5a24e43844915831624524c8c1a91671262603e897f85de0bb412f81c89227244c3e3497785720bdc4aac1a905b5252623683e4927f153c49dc6790f7d24e635682570d6924860b283030785245612981c6922728cc2c18a30921f069c59a48eb84fa38ca010c8eb0041001e4758006913b23ac44e48a791d6229a427c8eb109d21d64758874806325240184835929220d247dc949122921364a4884c90e72524439485792fe215a41bc97f106d20ce4bf883291f325fc489486593322192418c999106122664cc889890df2664437484b9332212a161c9ab058523de4d5897691eb26ac48748b5935622d244bc9ab112d21b64d5886c90d326a443448b3935222ca44fc9a9113d22fe4d088be91cb26c46c2488b9362222a470c9b1127523464d888e0919f26f449c424f91ea093a0a0c8f50281013647a804c919b23d4472488992aa222208ec9550239232e4aa893e87af26241eb485b9312216a0c3c989030d1e264cb8788918326543c448bf93221e22449c9930f1113c649084f087af))) (q (q (ReplayFast.packedGroup 6 0x31ac441894b02ce03ac2e3806b09d632cc24285009f1b29d43878a72815b02b45144f8b9e52317c7c4c4e309ca20b279dc3e70cbd2f06315865c97032e0463640ad978202b479d8a2a9f0f0d3c7ad4f858ab63d927c1c4df14c13e064958cb29eff2b143f24eab89be3aaa7bec40b17d93dee1958f7981be15da7bbc26f04f207a27bac275158d0fa63d0899d16e20fa25c0c7a113362d8c3f285b50b6e1f8c4ce88d51e5e23445b8819f05723dd40d28f2917013dd67b88f7509c613f41e688e49eeb20cc418888710c203ac198c27506613dce42e8ab118d63ca41f7850487d321744308ab118d63ca41f488311ee313940328c5487d3138c1f484fc9edf2f144714f6d8f42289a7b5cbd90bed3cee4f382f71e753da615c834f16d53cee4f38f511e753d7e0758b3b04353d467af83971ea13d9e53f870f14f93d7e2af8f5e9ecb19e43dc4f5f938226fc46889c710863d7a7b1c54308953d863a8874f05323a027afc8d71e5e0ae41c7834f0776357c16e832b06520a5c14e819f00ca03ac45cc885110e22e410d883109c6189c45f4f5d85f227227adc06b1c622f7416e4f59957e3d5e3198f55844a1aba7a9c4df0a393d464e388431e9f0d3c7a6c15d07793c0e2ca8f029e97137c45f4f2f85720d64776c06d05b92f060568f2f17823bb454c4f4985ba042c1954f478d2611f434d4eed952a3bb44fd4f45910622d410d832f007e03aa796c62b0dd619825e0c31b178227f45288a9705fe1f5c3e98d9b069a098c79f8a850dce3cb41bf4f438d9a13243a74f418c361b0c3494eed85fe3bb42db85b50f3e3cd64ce89a711aa23444218f3185720e3c1a78f3097833cd45e04f3f83522cfc6af4f3d8352191a5e0c9f91e7627047458bc09e77366c79cc5a51cc13cbe0568f2f14510f561ea8a909e6f1c545484eb1938e210c4df88d11382235c15c838f069e3ac2797c31b1e5e36745284f2f9e5e27ac79aceed0b4a366a799c27517713cc616e832b077638c41de803f02120a5c038886f10c1366e3eb8d9b0fa53bb615c855f071e0d3c17b8eed0fc9306e01f8c1a9e5f0c6c6ce4f2d824604a42bd85111e5712e46b34295852a0caa6cec7d70fa6098c6ce8f25025200a4589857b00a2395a792c54f0a1902b605689fe9d4f17042df8f0b0c5220b455883951d3f1c9c3f14e9185fe138474f40ad815a287a1abc62110890a5646689c6830f1c5453a40ad94560ae40c380ad13ce0a5417f8e910b5616dc2da8a4314da3a9c53287a1133a266c5b888d516c60d5c55888611e4a23947938f2909fa13fc1e68065106205f46364f298b2a164456a4f2785fe3bee15c8efa9e4b290c27184e51062067c6364ea785fe1e844ce88d517a61e6c15c81a91d4e3c8e16f878309f2190a748ce9113cd0a5614a8a4f14da2a542d58e610f2a16ac2bf84e11382271c493884318be27842a38bb515061ee43de867305ea0e3c1a783bb05462a4214ac2951e433c3c7304ec58f2a151c3dc867314d20f5638a8d2486af0e543f187271de6299a14ac9bf11c2270415c8ec5149a29ac270857f0b5622fc2b5856901c2039c0728bb51502093c7798a88849f0f544df88e1138e311c314844f08a21a2c416882918d62ac41ab81a5052a093a789c49b08ad3b1676285ab1e26299478fc679171b1e545c64f139382235c4bb4ec59d8a2872780c4e309ca20a2762cec5138e210c4df88e111a2270446b82b9071e0d3c17b8e310656357c16e832907760384073819f034a0a5c10d88bb116e21cc42c80710b0213842b488bf07aa20c2762c9c71086270466988d7071e0d3c17b8f00830f02b40c38f1314f227c45318a7114123c7c7628a769e3f0ae44f88a7b063614e43ca87bd05ea3c7c539838f12ee0d3c5da88d311aa237c5b188ef06560ca43f18d990ace083c38586e1108a185c3574f1f85ea14e415c89f10352186c61c89bf14f63c761c78f1b8e3e1f8a789cf1313fd3c6627788309e2f0e3c1828bae9e2728ac0c38f1313cd3c5636d802112f53c4e5108f0f17693c4610d88b910e13c3629c87950f713aa63868cc498732f4c46a864319da0b7a0c3cea918723c3453d8a7913e2298c53b8a091de60bfc2df85c1030e29ca786cc391e1a3c3e2d58a1c9e1b30e47548a9713fa2a645378a151de60bfc2d485ad151a061e3cf899d030e268a785c627042f13b4472418796020ae431088e509de13b4784866b0e4621844188217033e061a784c1d303a22aca61ccea9015a30e454b89fd142a0bfc15c879f133a235420285370a1e0174783c34f05b93c1637887d29e07058c2fc4cab8a76142261ccea9187229e44f88a7714123bcc17f8cab14e530e67548c39142627ec7488a94987330e473089c1138e235c6698bc5108630fc1a7838f13f23bcc17b8a891e030eec6af81e319193bfe32f865b04c2071a77ec2a307753bee1ab8ee1834a0b6a754c0ad1d5228a2768c2a312413aa629c87950f72142432987d28fb7115c4868c6a87a70d343ed40ad9d123aa431b83d3015a293c5368a791426297c54c857f05723984767c4df1382271449389331d9e22fa056c6371d1202b47708a9714f627f45308a5114de3b4450a4ee1815a3a2477d8a5d13da3a44502492f925e266a61cca11140e3b847798a0c815b3a2477e8a7b14c229445378a150afe137c15c86791de6) (ReplayFast.packedGroup 6 0xcc44e08bc5049e3bac4f8424f86622b144fc82f7049d2e062ca806d1965093e78880ad06622b145268a9513f226fc47089c111ae0ae47978f31170229ac270857f11ca15a42b58617089a039c072824f176a2a2454086e70d661ab448a865d0ec62092798c3311e222b144fc8f5114993c461988ff11fe627e45358ff905ee13cc4e38843137e23444e08cd311ae0ae477d838f069e3d3c798832b06520eec6af82dd005e0384073819f03c601c46468f109fcb16147f24ff9938e210c7fbc38f1feb0d3c7184ff3958a0cc27f8c331158a13cc2af89f91d630bdc75843318662287a7f7c6330f213fb61a68c829fcb03842b54331866239827eec71f15153e96753857a9e6b053c2bd4f3390ae224276cc5fd090217e2753c12100a2021a198c331144d3a4615c834f1c620cac46888ee86633a441984e0185723802748c9e705fe3b642da85b709e63cd2198cfe514f229dc7308a4513e20ae47998a630b7e17047488a711fba3e9476c8ea7133a161c2b088d115aa3f6455883310fc53a9e27089f105fe0ae476c8f71133a2dc446a88e111ca13f430b8ea707ce29cc3738661033a24546af86b30d5e1134385856f063e1f8a799c9f105fe29142af8fdd1db2267446a88d1071e1f8c5b4834f05720b74195832900ca04ec7994fe59fca39845c0c5ab13de290c5c08a6a9fd71b9c3ec4e0186b238027f4c48915a93f9e45a821a9fcb279c50c855f144e2e061c782ff1db2267446a8b809fc70c0462e806b133a23547834c6f85720d646374fe185723e1a7efc20f0d5d3f7617f87a1160a3cba7d2c2ff1f493f6e1ae87c904820ca27ecc397072a2ac27ebc38f1fa502b605689fe9fab01ec095432d86520cb416080ea9fa70d540b283bc9f8f069c36b8b349f87164c69b4ec5933a2e3e5c988ac815b28ac5c780ad1d8a3f0a7e2cb931a193a3e74789ac9d8b0bdc7624df98b2637e2762cb8f015a3b147e1c9f113de0e3c7e74ec59d8a287a489ca6305720d6c18d89131a1a12242c788551ade3a2452a87e509ce27044df88bf11a20cac07386231061252e4a5865c9d8b2e3c056838f1e923f3c7e1879f14d63b1446988dd16c626e47e287e49d8b3f3c7a4899114ca3b144ea8fc70fca26fc5c98fca9d8b3f3c7e989ad16c62f9c7628a529fa73f2c7e7c5830b56343460f87e4826f11dc2fb4045826e01140754c6398c634325c7cb8f14553e8609f85af15612e3e7d0855f015a2e3c4f8838f05ee2ee615c835b16a626cc4d688d711be2d8c16e832b0fc61f945b4810b007e1cac09d8bb896a70ae41ad8d0d0f9212245a98f75021e04641958fcd85ba235c4714f758b3e3d7641b89429cf7046459fcb3f05b92e3e7d0855f057202b41ad838f1f9a27ac7ba82f5171e1f944e089bf11ae2f14468832b0652037c107879d13f23d742a987bd0a1a14243c5878d0f2a39ec02e80770aee15ec0078fcf05c12e3e17a85b113da3a2c5c789f89eeb0ae41ad8f491eea1f944e089bf11ae2e4c4688d5f05ba34341958329047a05e401f859710aa216441b88991176221c0d780eb18fe00ac10d4f759e920ae41ad85b70b6a3dd44d989ad11ae237c5b182dd06560ca43f1803f1e653dd62d889ed0b6a16dc2d28f4906b634343e485971eea1e844fc87950a723c342848fd1884614a27bac2b9133a266c46a88d116c6357c19487e304963dd27e6c2f71f993f3e25c819d0bd6066c01981dc9f9b3d247e64fcb9f963d2615c835b1e913f362af82b906b63f344d989ad11ae237c5b182dd06561f9401f85b701d622144378fc700e13f362af8fcb85720d6c68687c90b2e2d4c7e287e5138226fc4e288d711a2254c6af832b06522b54635819f1f52246c459802b005a04bc10d86bb1f9313342fe4f499c1226cc4d688d711be3d227e3c5b50b6e0ae41ad8fc5136626b446b88df16c60b7419583290fc6017c7994fc58b6a16dc15c835b1a1a1f242cb8b5315aa216455889791f8a1f8c4e089bf11ae23447d4832a9f8b0ae41ad872704ea1c7419486d911c6235c4c84b5385722d4a7e1c2b906b626744cd8b9311aa23445b18d0d1c120cac3f285970b6e3ea27e0c9b712a617e27dfc03d09d614727dec62b0cc13eee38f8a889f7314e42a989d29f6f1a3410d4fb5880a198a7d9c4050a113ec66af8efb1f5f067c5654fad89d6011428e4fab87fe14227d4c2b91df60b7441b803f110e03aa7d3cdeb0a1913c6000800509e13e9659f8f269f4328ac056838f1f42287a347c2b9136626b446b88bf11be0cac19481850d1e086c00d81a501d601941704fa385720d6c42b885d110e3e8c68687c90b3616746358b539df609045a988d29f470ae44d989ad11ae237c7ce832a9f43164c68689ad16c61f942da85b70fc60d6c15c88df065209d419589b311ae249c2af8f9b10ae2ac444380eb00da0b8427f81791f113e7e03682e09f3b0ae479782dd00ca03aa7cdc4e500ca13fa5d6c5c3175912ae255851a9697170c5a58bf89ed716d47b540ad815a27fa7ccca0d0e1e283a7cbc715141d3e5642e8ab11e523e2462a84fd07de0fb4635806310593e4e47a8ab09f23187c30e882c9f1f16c47a940ad815a287a4a5c62b0e3e29ca446c2f7069e0e3c15c88d311b6235446f8b63108223bc19583290fc61f941de83bb027609d42568109053a21745588867111a)) (q (ReplayFast.packedGroup 6 0x41c60e1865ca0df0d9417b81a920c141b630b906ba06a18fa834c61b0e1e18fc833ccc520cb2f4c4c148938c36224c68e415f86d2057c1e150638f921f1c1b483670902402a830c95d11ae417e320905d8f0a0b6a82dc7e71376331282cc60b0c2a05240b6505788f20fc282ac8930c7d414e0948028a0a3187c15d88be9593068c564504f86d6413636b87c8991f187c15d88e492cb1b2c30c8715191e1f8c4b2866912ce334c5c989850f920eac3a849658e2a323c3f189650fc21864365904d130a260c4ae8b93166a18fc3e387c9090a046c124904aa09b1c5464787e109521f8c4b2813f0c321b2c3a7885d10ce2464485904d0c7e2bcc4da87c7090217bc265504d89520f1c23f84130b62132a647c7150c321b2c4e089bf138625746698b93130e2cd431f8be9191e1f1c3e4824902ee121408d885911362adc0d6504b95aa411a4b2c7150d9609dc1368be912ca1d42824c14b0145411e2549045827e2ac2821c05f057a0b72820c017088d2b4e3108ad2a07f195432b84969cd71e3c735503d88021a3a81dc5bf17f13cfe17f8f3ea07313a441650378b862fe281ac3e70a1140ce2df87e0a063263c5bd502f89c215aa816c04f010d40ae02e8b3ea053206c3eb5027a0460ca2812c06b18ba2c1658282dca04705e411e821aa027404c4da502182fa06ba80fc10f1ee940764d688cf0ad124be3cf84df125d406e46689b8a033039c0708070a0072e0c4f34c5185f231425c1ca2505ee0e3c8018b8311d9303646c8af31a39171e60685c69a3b06a468e50179232132a80acc7b17f632fa449caf31125404e4c3874ea0230e54807c71d0fc52e6637d8b98a01b1c3c3f1500b89964026010891ea00f0fbc3668f3ca00b161c27e5003869e3bf2800c97714c93ffe2a48fb29ffb19a43c1851a9ff30c0c7eb4ff19f9e3f846358fe78b2e1b443e34fe18b320d7c3e54fcf86ba3f3636987c8991f2fa43658c8f16693f2e12587c89f731b243e44fb783a607b27d4c3031f4705941e04f9f8d9e1d427cec62503a219aa5d9cbb313353d563c58f549ec315dc799cea70a21244e48989fe9df70e3c5f34c278a9e309a77ac16500e10d5e15c83569d6317dc09a85fe97731324243874e96a7138427e4913815a28aa45cc163023217e2446c4050d1f14dc284424f8e1a3d82097c53b0a1902b615c80ad049e1a3c4f888b914f20d6c7cf838f05ee244c522812f0fca2da43f1872b1d6222344d989ad1372235c46f88431e5e0cac1de813b12973ccc0b3488d871e04bc3f182f706b634343e485890d6e22344bb8b3914e20674339894a825f0bdc1ad82b9138226fc4e388d7172623444218f2f1a1a0cac1de85890b3604bc7d4491385ee0e3c1ad82b909e6244c5dc855f1d1214e47ce8d0d1366235c4bb82dd1dea29c2489c4f305ee0e3c1ad82b90fca27044df88d717260b7459c8efb16a601740cf855f12253e7e34780ad049e22e44114eb186b60ae417e8eb111a6237446f89b90656343409d85891f4506160c28fb69f3b0ae42b08d6f065601747e64d9991ae0b7260dc55b127522e64f882b90636205c53a838f069e0bdc6cc88f111de23b446b88d116c63bec6af832b06521f945b487e3033e04ec13a8ab10e1e3f9a347c9e711720d6c15c8c1b071e3f3c50c85931a1a26b446f8b6306561f945b487e302760ae44d688df065209d419589b311ae00c442b8ab11176221c34784e51f1203ac0cf8f9e9e9319e432e4bf397e63432758c2fd18a1306e45c835b057213cc75885ab0b6e0e3c7ce82f71e923f2c4d989ad11ae237c16e8c1b06553e762d582fd1f960bf44dc88431fa53ac6279838f1f9e3ac43f24f5f89d2146a7acc29f0da61d4267acd0d19ea17da7a2c5831a193a4617c8fe09173279c12780ad1d2222e45144dc18a8e37025dac4df0a3522e615c881711722ed41c7834f05ee0a8c1dd88f111de23b446b88d116c60b746af8efb06561f943f18b690216067c09d85ab0e3a1c3c7a28ab0976b0ae45258a691f7216ac270857f071e0d3c4df8bb511ca23444708a7f0c2e0ca46238569041e2a1c22686e70d6522e62af8f59138226fc4e388d110863fec46b82b914960e3c1a782f71e9e0eec16e8d5f06560ca477d8297007e067c45c8f9c9eb3157c15c8a25176216dc1c7834f05ee0a8c3f183bb0e3a1c3c47888ef11ae234477d82dd1abe0cac194803f0216067c7af4e91857213cc7ac8e9114da16ac1c7834f05ee1f944e089bf138e235c46888431abe0b7477d832906563fdc1dd819f01c2039c14b8ff09e43233c4a64e9189e6093c05688171d223c844e089bf138e235c4218ff91ff70e3c777c34f1ddd3fe646882b914d20e3c1a782f7077a0eec16e8d5f06560ca477d8163052e00fc0cf8ff180e221ac45988291e16086a7dccca514d13a46056824f1ff20bf440b838f05721f943f18b690b5616dc534834f1fee3a4438e88f110ae235c4438c6f05ba017c0754f5994520e3c2af84f31eb23ac43f14f59849e157c279831b0e163fc475887e517ce16947dc85750aee1434284848d07b63a9c04080771536040401a800f1eb2359a7f9ce570af53fc62af84f31d623a443f28fd981be3d462d285769e6b153c7d94f319ade3a9c2bb4f119e6a15d2127c0ad049e1f0c4104eeb8dbe196a631c82d1fb10cc62c98c62849f) (ReplayFast.packedGroup 6 0xd6c16e4e0f91aa2e4c1b68e0f05c5402680484cca44f246c2664c4f8d96313a912c5931aa31aec6a85223972648862c487c6a43f0d34171521d95e626d455c521b8bd214b290cc16517c5485e2c98d12a42b0f74204521381fe15ea908c1df040d483e4c18b931a2548364da8ab6a417037406d804f01514826041850ca40f190c3c282dea40b1124841844aa40700c445281d6a4031ba41fe86ad097e0f928ffc355142d37161ba8dc4a3fb1ae434851fb938e210c1dd51f9845e1aca8f8c2ef05d604a48f851f7858a0bac8fac37106e600a28f9c2c70c5e0bbc175865d0cbe04a424a91f184c600a256ec6330d3a098456e8bfca3df0b2c8f6c2cd001d47ae1168343051e1aba8f4c1550071479e07e8038a01f09b480750b78f8e1f2c368835f18d5148659b8c151ffa146c29087290f0613a427590b69ffb2cdc60a8ffca3cb0c341878018a3c703dc09551e1857a2b2a8efc0190889477646589c4a3b70a8c3cf8b5d0ea147663178660a3af18ac4b28a20a3ab14e42844f1989da3c628e9c2c5212d474608f8100a39f23842b4902f0fca129c09c803f021609ec42b88611562221c4188f9101d20afc47251cd8b561e744ce899b134a2dcc61288e116c6254c1f7902f0fca3dac2fb813904f637322b8c5710ad204e40878ebea3971f5c3e9837917a147262708aaa9b0f361c55f51c78a22196417851c592ba235c82e8642a387136c2a4860aa38318b4317800ea37f0b1c164800ea37b1f8c5b4915104de2ac28ddc02112f61b628dcc63b20b946de3cf8b0718f542a68548576980b01b47818c05196523e622b88f9110d46d62648591232946ce0948086a3631c345064f5f878e3d7a7c5c06b02ca460c8bb80b71f16212400a50b3a16632ca8d7cb9311ca1f1c70483cb0b2e164c6f751ad8b761f828d5c48f08e146a630d8ee2a34f154404351a5933a2f4c89e51a3891a11ba8d0c25b0561432618390c8a33f048c080519d8b563dfa8cdc25304612bae57582f0a08b127c822519985da0bc418681c8a32f17141c987e8a32b16c42fb5193901e1f4a8c8c3650f9d2b261f783ed1591444e13b911291132d3420784591111463630c918b23123ddc8c6518f8a3e12a428e5189966a243c8c4518d9e122ac40f4824715a93dde0e98f770cd5462e0d3918983422b2a8c3c4df0a0206a48c183ed05be0b8c3c282bd21d21904418824d10a946162dd8bb0a307068c15d82dea30319fc8bc517f8d022cf25f9cbf3167145f64068802a2f716ec65f475f8ebe18428bcc5550f7145de1b081ab05c523a627385a70a350e664748398a2eb02548ba414181ca0e340a051758b7a3d4a8b9c5c10fc945c61b6806705c545be27385bb0a3902ce0b280b2a2d7164c8b5516d99a62fa28b5d1110f0e317a8b4c6190cd5459e1c8916587262b1a8b1c5bb0fc945864068804a2bf139c2d3851ca2bb164c661515b8aaa111a8acc6230c4a20c28abc57522ab130435651538e72177c4045151826604d43f2514f85020ac28a6c8090ec620128a5c70d22930a8c1b28da8a28f2e4c4775145857a23928a1cc2d130944fe13b913ea28306040bb82da917b22f40eb513f84d60eea89ec6190c7d1d363a683c2a2770dd417851398b121f2a89bc4e10b1213fa770c3611dc144d61cd8342a2670d8416d913184860eea026c065009944be2c98d0ca25b1cbc413512b8a76143a894c59318a5449e44c81aea24b12a43344d098b263422891c83b11dd448611686b4a23f0a3c1d3511d845a0e6c1a5511b8e561faa88cc36507753ebe0d28fae9ddb0d8c77651178f422f0c1de51158fca2da42e35113905a411a888c36500d6164c886510f8f7a1ee433d8312a21b0b7446b910b9366314a884c6cb0f9d1c96392885ca20f1b5479e9105890a1f1a881c03f01d13f361b58fcca20316ac3f2856b0712037c1a248e7906e239a87fc59b0f8d43f625390fb8792115287ccccf068943de2f08574a1eb16944044f4f871a3d3a701c3971c0543ce1809024a1e31c6c2e187e8a1df0f0408983baa1db11fc2408cc2a1d743a41de8115022232ca874c11b022e32ca873c5450a5943964d289531346261c3ab83b30bfd438e38d85b50fc1438638a87e8a1bf173c40250dd86aa1f2286dcc310f91436603282dca1af06ac1b082daa1ab08b435750d38b4a398a868cb930f8e2dc4472863909f9433e17f81a90c3632ba866c1a9195d432e0aa814f068d43260b283bd11e22f1464e50c78c3a187c41450c5930e1d42495c92b0a09430e18887bca1830a8c0f450bf8e2a36a24cac99505b942f606e80d9028a05ba85dc037073d42e64db8953199142de33780951e1142d64c18b930f9d42ce7cd81ab034642c603690af87de0fb456550ad908a26b2855c1590bf142a625c857aa14f05341cf50a5829205ba851c5b11cc5428636b83670f9d427e29a850ca13b06ac653509b8dd61ba40145099861e425e04182ec8e0f00940118706a12b19fc2255093881e1044559509186f60df4014508f9b3a1f5c846c7d306ee0de4845c495005141fe1a5834304be41fa844c0f70af5421e4d987c8a10b136c224508387b21072840c4db0c2941fe0918386a0fb095c1a4507b8f1a0d141a58255070d41e61a28255069541de3a78b5d0f3d41d60a1860c84e309c40bf8218a0e72eec1a482871c19)))) (q (q (q (ReplayFast.packedGroup 6 0xddc01453bf8fae1f4c1bc8b98a77b113c56353bb806a393a9dcc80d23954ede1758ce705e14ed63868a5aa767206c8e553b18c3631fc3608b1ea473093491c5131849244c29d7c22306854eb63cf93ab96ca34929d4c803100a0a249d3c4c100714e9617a82ef1d154e8e398873300714e8603b92a6a73f29dc2bf8a6aa73b06ac59a824d05b54e6e7308a2aa73306d40074ecd85723b32915c61b24554e5e12f81cca72b0be4821539384c20bc29c8c5e1007135a62d285a71ad220129c7c4950a214e360e190710cbe12548f845258a4a399a298c5d31c16348c147839f2616051c29884290c254e2e40e8bcaa71321b444753878bee22e480453858b2631627e0c15d0b663f029c1cabf0d5d4e0629485330a8a028a9bfc02926fb11842ba475f8eba1d7a9bdc1c305dd4de625d8574a6ef1e7451353758a5a4dce02780a2a6e30e6c1a18289101138660aa8e18a6df186491a536d8a9214329b5c7e919aa45a29b4c6b30d5a0a241184f9f85423e7a9b2c6ad26ca1ac23fdc78b0ff61ab29b3c72f1cde1ac440193658c664d8e14382309b0f361c3e9536184c200a29afc4b707be11ba9aec00d08d208ca9adc46526b300a40788576a39b0b2c0074b7396e615fc270871523994c1e0a59306a6af183c3b6860c817302e49aac12502d94d4e35d8a0ca6a305546bf534f81ee0d229a6c4190a514d269a48a0ea5bf1a0c96f534b802e482a9a4ca0b12ca284a9a3c35522714d160d681d7113e22529a1c6210d214d0615083baa67f09c44598c6aa67b1104222933b802e1572881c56f0ad204ec88153398e6a200299bc01708854cd60e79168a32b164c2d884df138226fc4e2892712662e4c4a98cc31966146c3e387cb232a0fbc08b84110dae4022999c1fd00314cc61888e20a65f026c00751d1829601548e8532d92262802995c251055d4ca602480e8a64f349460f90dca64b14fc294532399fe3162134c59318b226d44b98b25164226b44678987136625744db86c10c36313c64086410e9e1d441f68179047a131c1348e81156222d447a8f89105a2cbc22a80e700c63f941af85f302394c8612f8342a63f31ac4598218a63b4c6450a531b88da119407b80ff00522b7400753198e3e283298bca01262b3a3c86e531389be4c4685687c6a61f28d40d489e8937b26f44f3530d85ee279a985c151073d4c2651c86cb14694af603592bca60f015408052e3900a4b8c40053058d964c0e6298a0aa603292c97fc619189d46c68d88a0e9bf337e4522858914c54bf61148342a5f715d497cc4af0916137297bc3830ae94bd604f852c924b05944928c5e816701ac17c80b2a5e705bc0b88125002e0362978c129070d4bbe2f192ed8e722002975c28f0e814ba6223844909221022973ce9113c14b96140820aa5c7054459452e187ce111a96fc01704154b761468038a40344444e6509da222274a764c7831d9141a635c9068815b0b44056499f860a267a22dc63108b51cfe362909c8e7b1cf401b873e9d7b139c75e40ad8fba02b222dc45b2401433617f90cc87f70f741fd49b18f1e26c28fec61b23f93da617b8f68a2230be48884ee185ee3b82736c4c11cd932663108c98a3f318cc8fc50578792415a96dc7931455061612081849dcf18b4773519b8316466a824c0552091265e17b8996a5b3164c5cb52d7838e198296ac4050a214b4e4cd8b63192d4b46165879095af057456b52cf9fc23b6a966cb7119854b2e16d82e325930af403852c78d8e2b1a8a1d1430e9d4b160048086a5871e5c3c852c195aa411295fc59319f94af61ad8994a5771e844ce88d51a894ae604192b786160bba95ac5a70ad14ace1ad87c8a56335bc0278bcea55f2e4c55b52ad86ca2652955c18b0391239e1ba87d886df239c1b752a99686110a206c40d0cd14a9e2a8850ca54b08bc35752a3869a436a843c08305e141be1b2906f210d37f65b88bd31bf94a86004808ca1eb43d42fc529f877a0f0c13682a49bfb37f427e529d86ce1f2294dc61f02ee190294cc6b90ea14a5e30d86b919614a562da8bf8a5271cac3f1827722d141361ae904ca52306744ad528f833a32c24adc79d12b626728d2d1a50f394a360058086a51734043f1528987de3092943c247049a0f0a942c489090617fa941c24505494a062db927f87261f9293ec849002545ae17c916aa4f71b0430d8c7f0c8249e61a6819d05d549de0c481c8a4eb1b3c6354b478e1e2d1c66252738f2a1e42938c9b3156d49be37087d295fb1adc57e526d822a0ef21fdc3ff07f549ae3f29269827a1472933c36924cb16743e5526381be2eea68fc29b1a3d498636982a10ea1497e26f8c24a4bb0c143d150d1a1a20fca92dd1bd077949661b386d31c35495e03582e2a4ab02542e2851ca4a71b4c3e482450ea112ae25684aa975b30545b18baca4a306f4178524f87221cac3f14bb38f3a16ec5d9524d938226fc4938b9309fa492e3e383e7185549265f89136a447488c4ce5247893e12b43a7524588da15d2675cceb0775490e15183c2a4831d0c357523f841e48f63108692a04b1c545f24c8386ea320a3a6c74d0bf9300e180902500d6300a91dc749077d48e612383baa46f203c3eb52358f3a2c1c32152338dc2321a918c3891c6148be0ad83bc9d8b3b143ce522d81fe0d22619cc3309fd48ae3608640a453) (ReplayFast.packedGroup 6 0x3b7c2d28fbb0c8625645798b6313461f944fe925d152d3eee7dd8a84a983279c7d489cca97b52f4a5fc155029a15e2a5ec009020215eaa5dd4b3122652e651f8a3512ca28e2a5bc1b9005152d60908100a967244c51e54b196c63c6aa57c1b5033552b621b850ca9532a0ca548a90a9570ae460554a998f62a2a0f9c1f3294f00dc01a839ea94b27e45448a951b530a8c38686bb1b51528e06c80db024a0232a50c6210cd5527e51c8a0f14ea3a444ee549d89be286aa30ca4b09be296aa2fd22528c21e744ce8b7111ca526c6d6945f16061402a2fc59328bd526e5258a0f173e2772a4cca2f09be28b27e8c4371fa152563ce8a88846b08d4a3f54938c7e1f1ca34d469148d3e8e2d28bfa83e700dc16581f321520d047d1862f0cae19dca3f4fa383e619fc7d153e99dbe48363218e53141a06a44fa4fa3a41a42a419a87d903e60e241f394951f46169425c91f917f752647bf8bfa9f4707cc90690a9066a1f64a4a80f7068200241c483e70aea117423584bb095e00a421b86831f46182c9f4819d03723b7ca458bfb1d163b7ca494fa380520f9c3ec83890a1a20843be829304b252645fd8fa317f63a2c746899d13362f145e98b6329363c6c545549b8fc63b747298fe914193e8e04191f705ea3e8c3d24bfb95122a0454a8f1b17f6394a7d1c99b134e2d8c4218f1b14e63e8c4ed5499952e2a643ce8b071ca9524e3cf899d13362f4c5b186431dba1f8a7ddcedf29263b7491a8fbaa92b42a407b80350bbe2aec22e84b7095e10dc21d86831a565254a4bc8150c155256014816f0a1a339c9058ea7037247da906d495241a51d2a48d491142952561c18abb28e9524e3f189c112ba2f14321879d1501522ea458a98a9232a5c4fe8a85035248d2a47c7e5138225745e2879d1512394c540548d855e20843be548b952e27f45428e5f219a2852a44c67b28fd4f4e18693d2a90f0c3417554859532297c2d88a78a8db51b452b54839526296c2d88a74a9032a4454c8a5f15162a0c53c86b90c7e2fec64b4edf8c323b7aa3fc1dd033551f65d8947ba8f62982912d225151d4b4e969879ca8f729ec8ae8a50a44b2a24526922514ed51e60cd867d03b907ce0f99474a8ef29742d88a76a8eb00dc01a83a6a8e72fec31f5471904a1f4aa37d11113b151b62d88a70a8d71e643c854698b2629c2a33c2eb05e20c2c04454658c3648d2a31ca9115322a2c80a8a82a8bf30946a88a889617295c52d8c7b14b107ce16585df28be07cc3c98b0b0bbe517c0f98793059600248548341066a03dc2ba879108ba12ec0c788010d0a4fa2a30ca551482296c9128a58a8bf517422e93c2a8bb15e419a87d883e707cc906c6570c5e177c16580370cfa07740cd83410aed07ce0f98335215107ce2ef920d0d0e4bdc2ef82cb215210041a080f70aea00a425d81b3100209943c581f3033551664ce9376a41b177c2ba87f1104e177c165803507ce117423584af070642a42a4850d06821e4430693551536020c0c78265052651644ff920d28b72a445458a8305f646da906ce33241a2bcc8368a20a8b328445448a81151e2a541b2870d1a05515e1bc8028a8ab03dc0948348a8a7177401c545180521194737544f858a1abc3718e15269f47d49a7544d82960154054544b8c3641525a8cb5122d1512635d870d0c4219a4349896f12cd511e0e987230cd544ee162913aa88b42a46b3857aa88746fc1785441a0561442a1fc7d70fa61b9c5cc8123025250f6854857b1ace1442a1dc77d0eee09f41288677055d50e666184fd09c2294aa1bc033006a1d02a1ac677271950ce1608844a86346fc3c8542f8f1e0bba29dc53b241144ae041912a9d6703847594efd860a3bf2a16c6b70d5e39e2a15c383088950a640693d0a84f1aec8a454259a3a1ae4833501b86b64acc80d832aa84731aca10c88101d145f639b917ca83f0d6c6fd534d8a6e4d32a0ec8c9253d506e0b2836515724a7aa0cc1a31051505e30185089c1b0664706541588da1ab2a09c365077930e661c899ca823242442a540f85021df258ec4c102aa2c72a06c77f0eee0974157540b91322152a04c46d26d1501e1518da8a80b049c0b650c593461aec86254038b062f7a1a9c3531d015006413880497230d547e98b9111dd4ffe105820904b20ac29fec73910114fee01484070a114fe65c98dd6a7ef153428653f5838a47c4330535b8ba24d6a9f9c2ab0ef54fc60c9818d040d4fbe35886ad033208c2392c7270e494fb603f82ec9a2f0dd447382ed00fe2f421d6c5b10b26345c3e593ed0f42266c4d28b6312a60eb45f353ed8b620ea41db8be317cd345e2c985b1136626b44db8bc516c6254c68b53eb8b1215ba9f4c037006a00a4081846b27ce0acc37f8264a7cf1dcc3b38264a7cb13842bf8c54a11735bc8ea812921152b6e2bb857501ee2b6a7f4c36511e226cc4e09119077a2adc6298247237a04547f453e38ab6308a9f0c3bb17ba0b6a9efc7950a7214a2708c3771c214f764078e0aa7b70c1c4e653d98a9e19fc6ab53d7836e197a41ec71f107a32329eac71514b53ea61518fa8a7a706d417553d18fae1bdc3e953cf86aa0e3c45690dd077a0eec2c6858f24722b548de53cd845600e2766c6211d994f2e3b8860ea7930d240a68102a78f00dc1d353c58e822022448c89102cd4f0e3ec93c186f2)) (q (ReplayFast.packedGroup 6 0x55661478800aaaf28b4a4c8c24aaab066c0075553945a29448018a0296fb2df46615551aa0648d29b7c913146a28eca81936eaa9f34a4007554d9a52552e724800eaa93016c007554791aa26f2aa2c8ad14693db65e28f6ca81f0a3ca0755438f962a2aaa0d4d30f8e26cc4ae953f8c7e2882a9dd53b185e475ea6991d6aa772a0454a8c4f151d54e6523925f1501541e4b08af31082268c3ce8a4d19862972a48ca4f14be497c54a51d797a62e4c3e38c789cdb54f41d2d529001d07ce1d291d70c9652f473681f32a760554a94950ca42b47d417851d7aa724d44736953b23ae54a40f99506a3af54ec2d2953926a239b41d281f307120f9c01b828f07360a1ca5e92152a6e185c3c5878f01fe11941a48437084610cc9d091f50a1a4dcc03d8b41005217ac1bb9059292219fc5148a2b23ae2892a48c81f0d06289ca68899b16c61f94a48553d95ea003aa9dc1f3074a39b457a9458aa7339b41d281f3070652fc9098575242a4e9ca9bc6b1068215ea90ac28f1552003a736c3a5242a192ca5e81f32a6e05547368038aa6f0e9490a864b297a54d66bf95339c5600e2a2cd245001d48569a89215073d3eee7dd8576a42b07cc1d2921526a20f9c14794bd2a2e2aa430b8465001e10dc28694f30aee51641d0553194762a5c5088e61057254be6cc89c0975f2ebca8cca3f142a2c163cf82b9160951ce5408a9728e62a52a2cc07d05020a1c3fb87d32a3206740e586851fe62a043218bd328b148561c194bf2a2e00e42ba8e6d098248540139364aa2f0a3c7439364a9e3511485dc0ff001d335666a8f1a874b07cc1d286572176545ca78552d95ea54142ba54f1a9e254aea8583a6aa2f00dc14382811ace484c2bd800f066a03dc1fe9516aa5300e425c9212aa4f51ec54c54f187362ba41cd950b15ea5414a78541f94762a2454a8a8f283e2842a92c2c919d1544ea3084df2a25548e3e58593149237ec525552193fe547e8018a16aa3b3a34a64ca3b152e53244fc4f999f322852a8dc715147142ee85d83a0aa3301f403d83812a2f09940145515945e400c50255138d7629627e1ca51147e3f0c53d5511946e1aec51c550f951a1aec54950bba1761ff41d2864b0bbe359c0f987910af60164a86c3f9001d542e01a8d67297d263615c898caa1318847578f1aa8bb244c51f50bb8aee15d40a690bb1acd0e961d2945d03e6511407f950787ee003aa82c3db001d540e9878a00aa0301f400754ff8a1a53cca224ff99ff23982a7ecd670ae953ee51b8a35147646dc51c54f986160bb2a2ec3a5288a05347ddd4f329593e8e3b9868303960e0413243a5874a0e0c7d1945d0fa61fdc7dd94bf074d53565428a8d0c3652427d1cfbb071253e47d192f70b4a0f9ca6a4fa39f7619fca7c838907ce3e8c97b4fbb874a0e0c0f9838907360a1c140857b0aea03fc19a80f7001e1f647dd54d785f6289a7ddc3e707ea00a4132819d29ae19fc3418fbaa9d31e9c3c843a5a9d20e92a7cc383297e53c21d2c383297e0e941c194f1957600e2a74c3830aea53a4a7883a0a9ef467c3ec54f582464c1aa78c7f70fa553a61c181f30aea53a4a7854f380a252d2a78c3830af615d41d085db0ffa28a476f83e71c66338ca7883dd001d53c63c882b7144253be31f905515e65264a76c9b521b9539e76f92250f3a26745e994e6a44b293454a8a5d09be4892a74c281051e10cc3be87f70741539e5c98c791c66524a63cca83151631e454854dd9c661f22a47c52f0bd551ce4b28a8ea43b28f4509897713f53fce91a8a2097f70094013838483e707cc9a880391fe64874a6e8bfaa43b18bc32b94da97f73fcc0f98bfb26a200e41cd9445066a1f646b385750b4a03dc140828707120f9ca4794e71dbe53a4340921d15062a645458a910fca1ae4a39521d9c6648743f289c1137e25745c9863f0f9253ae1b28a0aa43b2a1450a8a93243a3952a74ca2914561f9451089c112ba4fa2a73c401005206e413254e58f661e9c71e548f9fe6511419a87d903e6359c2ba935100720e6c1c48a2907ce1694a478a2aa9c70d9470d4ff383e64d447f98038a9c328a45128da9942e288c4f383551b513fe677b8ff8a9a738cca698a82a9bf1f2451a835b14153fce7f994dd8c6652f27f9c03317f60024a2294b529592fee0f98ff317f618bc32b8b0f29b600e407e81550af2359c11786af0cea1d0aa6dc2cb05165366114819aa99f0e7401c4bfb9fe607cc1c483e7070647e42ba815500720e6c5fd867f299e535e2d294d59dbe28ac51087e51382257431f8e3329a72a2c35c8a9097f7055401c839b299e2feaa68d3db0f3d533e3ec83350af52fee8fc85a507122feaa63c2f505d552c676f8a210c86531c4ac94b11515531e321895916c6259478d8a86a8bf49744fe4ff3801a0024a2f864b08120e0c0128ff30ae9517e0f9843b086e0f9ca6386570cfa19e433a945f1ace52f401c8155297a3602a66c7e50fc61c54a4154cb947628b487989cea97b0a3c14386aea8bf0e24a5e85750b4a055458e803917c21ab4143819b056e0b1c2bd80df0246047c3ec945f14561f944e08bc51d1a27e451d94c997062842a2fc1550712173c2ed8315241628a44ff945f28b252644688c0aa98f00342048383004a52f2a62c3551bf5530e4fe8a99150a28fc5468a9305461c341aa8d029f77) (ReplayFast.packedGroup 6 0x1744af747738ee658042e88577086e10cc83a5601832e1dcc712960928e616941f39600ac1b291caedd5db149d582e35682890d6558262ba8fbb070538962e785750aee10dc21983830c1a050c7dd4773832e0f9c3b985a51c4a51ccb00c79d133a58045e98d112c0f1c545125603ab761e7ab00c99d13362f4c5b187e11a232a1430c8d10abfb0884b00800eabf310241c18025004e15ec78893071cae00249b4878b0a5e39342f586b1006e08c2712d5b9032e10dc2118773086638940f983e72bf257f4b015605a9da00e2b01c5e114762a045748a95151e1cec30c86cb2a8e18fc286800f15e601f44da92b3142157fe39d8e86abfb065cadc8437084610cc71287730bc207ccafc84010a1a57f401495ff185d58060ec819aabff2f4c01c94ed144a288451486cb20d957f603d80390e7657eeaa3800eabf317842048383004a009c2bd8e570072002439d93690d621e2c9d4c827275157de52f8a4f14262e7c4f04773832e56e43b992f7080210dc72755f58366066aaf9ca3d1a4a2a62af8c0330e863dba727c57508d614347dd8e4f2aa153b639d82210d5d500601c80fb001d1dceadc85770aea1dcc0cb843725ee100421d81f30a1a3eecaa88a9b00a2050c0a5870b0d521a9c00781b328021e340cd81cf03ee036caf88a3b15022a5454791690d962c04a7655f1a7b62d4451055ef8af218340a18100abdb18fcaf5caad256557a651b92b31419537ea69879d133a2f4c5c994a90c7e537aaf3c80927de15d2a9dd4d307ce0e0ca9d8574abcb06fc17555e3903e18440a1816cabc3259451255dfa56628220fdc2ed03f60bc2aeec5cb0f31576e4b28a4aab4b259453a553b9dbe173c912953b0f3a26745e98c790c7e51a2a47d5c52b494fbe25d8d668ee71a1c0cbc6830ee6108c21b8197194249bc3ec876310364fbc20090912ad94fbe2048383004a009c2ba857b1e221ab49f78e5700aa1e2c01b948eabaf0d6c19755d18a5e5736027800eaa8f18cc9e686aea6df18cc11286b2832f1a0c0cb4f6f81e203ec7b74197832e1dcc211843b086e551c9b7870b1e220e0c353850d19ce57342d285d10bba55a4aec55cd8aee04840289307028614ac06d87992a9a021a9b7d5470ee610cc21b81972b9a10049b7850cab9b00cc2048383004e15d42e8948caa8f1dcc9d18773032e108c21d843703e6551c200850d265611acaeb86330d56573401c81db00520aa41485547945210241c180250aea15ec99586ad0b4a351c98386170f1618cc29795d114560c54ae38e6301b227044df8e39117e551ca4c55d9922628ec51f95c99d162f5a9b7c3e72aa21744ae4936eabaf1abc9e695d5044200e2aead5cb00515726042807d1edf3dbc014532b8aea570c2bd41978d0610cc21b87730e5e065c3c586ad0d5e11941c1850d2aa21fbc3be827d265555462bb8a9b00a23dbe7ab800e832f10dc0f987730e5e200c7b7878f1c8a1abc1c18197292f14347d1c053001d3dbe0f98773229a178439788030d0610dc21994971452108cabe843b0f22185c31995cd214a575418a920b1ede1004286802929e63e8c355857a9edf0f9c1c186b10af6083c06f8f6f125729dc526859312553dbe71c87a1133a2344ae38f6f2b925542aead5d12ba7540428655d188120e0c0138bfb0af60724ae7d4f305e1573601284090a1a572e03d800eab930cbc1aa8a28ab8f35c44ff54ff94b229ccad48be6a8d706a44f34773ab72569c21b95c50812009c1c1857b004a395c004823719a20164a7f868303e6076ca35814f0bb200e43e987630ee55716a22850d2b87053ca7955c1881e146aadcc3e72b7156fe3ce899b16c656f63f287e10e3e56a2adcca272b721e72addd4d713fd56e64ce8bd32b6a28a2adbc4370866182aadaca21144639e472855b383b608dc14855b1946a28dca81861b0c8556be1c78a34ab5b285c1c78a1b17ce3c6c53955ab871e28f2ad4c38f146d56760d48a12a9ff328421b8433292e108cabe8683087653faa4bc5cf292d53fead385e10bbe359ca7f8a2907ce1024ace857b004a0bd4a7990a501ba38e2ad3d2f72b4b15d47dd95a3806a359aa4ac95d178a394ca4a55a18c6a066401c81950e6e200c3b9c77305213dbe51a8a8114160ae41aa879d1ede0cbaaced59d2b32567e5408a4714ae51a492f559d95123634acdca4925b229caaccc6c11ca62bcc4d194ed0f3a28eaacbc7ef19c55656aa287cb18b23632ac9ca3d14f2284c7fa89e0ab231c5438f8a86ab1f1734261558d9dbe26cc4da895d12e6562e31f8a7d1cb229faac1c2c52b055626143828104c9561ea4d8a5aa74f0f741ed86b3297a2aa41a0857d02aa4e9aac2c2270d6534465428a931a222a62ac1c2cb039538962ef87391c49560685d8348aaff1cbc35753e9944e1e744ce8bd327d22882abec5db1a5548561629214aaf752f411386af0d6655e62358742aae355c454a5577a3f2003aabac71f144555ce51186bb144955c654489f9151e28448a5c6bb229555be111800eaadb244c50b5515aa2a2982ab5cc95145d55a63cc954caacf22b4aab55619986286aa88d5612a221f1aab2ca4f09be297aab1ca491e362942ab0cd0d2abf283c6898a0c925728ec508835b149a28ec4fc89df142201ac17e82b9125555764d989ad178a2d8c3ce87e3152d556e527925f14bd))) (q (q (ReplayFast.packedGroup 6 0x65c49585270fa61f641a687c307ce157c21b84230866101433e84030cea424441294f5299217b4aa98e232c521c54b148e8b0f3e269c421899b16c6268c4c3899d16e234944f48a2f2932280492f8b9f175e0a8c8cb8d2f078643b40b389410b41388e745879f134e210c4cd8c15133a2354aa98a3f152627f45308f83142a3bbc61a8d5f05460e341c58065033e0f0c84981591c46146a293c92b0a4e289c515964794461c7cb22c79d2c87266c5b196419a4a285a78ecf1d146558fe09e8ab0ac7b1534904563b822a0f0ab1cc99d13362dc45b187e10e3e58de5458a5914e64574524559bab362a2ab1ac5a5158a3972b19c5cb0ae958c66fd8a24ac5f1aec3a8562da60e15dab15d59117ad58a651c9003141d589e51b90031419589602a800ea6a74d4c507561d8f3a266cb09cb632bb355d43f0556b947a28cc2c98a2ca8ef51dc54b4f839f062942ab4d6070fc1549e07a8576aa3755ac5194527832e19d429354cb86b627fa96cc0810a19455e04093f69c5311ac8ab4527832e101433e892b07ce4b6451394cb0a4e11ac71445279256065c20183e7080a19f496c8a27299655a429386570c96549c2d2961328ba244ca8d95d8ac2746fc17582f1063201fc03a80290072088496e5527880655a421184370cae192c2bb8fd10a561e3402a9526aa3b4f3496e52d99256065c33e881f0c9656dc2d285cb0f321e448df92d92a3945562359154abe328ccaaec5b1145d53f60918d46a9eb172ca7a52d9ac26266a293c38117f624ac40f81970cae192c1f384370846101433e8a292aba53f4ab494f5144e46fc2ec85a507020d343c895270a4e00e4b05857300b604a403a838525b209546a152d99cfa28645eb92d914f553d62bb94f50a5555a601a95f10bba15daaaec197070224ac32595b70b9655a2aaad52f0ba257c42bb552f88d617342ba5527a5ba4f3400752dd8d5e4b74aaa54fda99628ec54a8a77152e2934547838f0e2a164caae8ccea9971e744ce8b712a4e1e744cd8b6329965334182838f13d1532e3d2899b16c653341c78a3d146628b41d68a2e9257065c325892b0fa61f648c9952f29fa585c0918d470f221e5c3f78575091a424421b843b080a532ab0bc5770af6177c6b354cb869a27fcae3812329e651340b794caaa5f065c49587d9069a1f4c3258abd2c2e17843f787f30f22551c35686af056e123412a90910052003c094812700ae54bab0dc329027203aaa97c43708761014a975617957a065c49587d9069a1f4c32585770aea048c246930700524244a76825500724e0c0a187ed0f220adc21b843b080a3784a97c9ff2997035450c8a2721e62732a4dca3314123b3453950f78c463ec27f8c757048e1d3a76aca4514aa28245cf89d684370cbc1958273043524ae76a85e1032e53f401986570c9643dc2bb848d01f63dbc00786a912561e34a3c492b9daa17842bb80fb001e05d407890f7032e559ca7e814b02861a2432587912a9a0adc202848d005208e42bb80df07ce54bc0468437087610cc33e80d50c1a58744958e8d1d1626745b88b9311a23fc4a4d835b146628b48ae8a2ea9372814501915d14113fc6a65832f0656386c3e582730436586424488bb1166526c42c8ff10b3a2912a7ec5e1006a53f2ab3c5e1006a43dc2bb848d1ace1cbc7b74ed5832e101476a5551807203d4a768028aa27173c40a95510e5e201aa52c8052c36200a76ad5670b9e065c32b864b07ce54bc2ba8577091a53cc21b843b086619f433a860d023e05b40148101260e351c05580d9047200ec3c882f52c2e28a418a82d105e20d3476a94a5151d3b563ce8e1b143226745c987cb0b361674a898c351daa01bab11c593143d58865698a72aacf0f9ca979566ac2f192c55e84030aee585c3f69605aa8e587cb028028ac3f03d4007561d952a293c52f8a1313c2137c0358c34ac371cec57455679452289c3ce899d1726286450f85932acd586652a85931481585e55e81f3100e582639d80389a17342c2ba55a7ac1600e2aa8cd6727de177c4035531a93a2862a97c5db0f2e3f42a65d4cb1401546691a863f0d9e41d6a0581ac975f30d408c8c248ee70a8c4f941978ee6065c5d7843708661f4ca8c88250ba241d42bb55198ee62ebc7888383086e143402e87d3006a359c23287d9069a10ec84885e10aee55440a1814b1d4e1a9c3f689ff01b61e4417a82b71c4b2cfc5134baf8ee6065cad396091c4a585c3ec87d31f760d3430185a50b9a143402e932b0252119401490910876096c12f86872a62551cae38baf14762a5c5088e6129ae54ba5d7c00f27424f6cb0c8baf2a320e3ca8d55318e164b7410182f52a6258665eb9518ac2f5824712877308120e0c0128437087615d42bd932b260e16943e9860701aa5856513961313365342b09cb6327374e6c50b5609ab4e1dcc0cb83e7086e10ecb0987d90a1a1f4c7dd834d29e6169441290a90fe6551c513800f27425822b09c3e708120e0c01285750af64cac98385a50fb20d340b780d5144e58263ce89a5134e210c4a9899d17a64f6c5128a1f1442273489e95c582ca1d32ad3c7732b4e58242e785cd0b96359c2bd95c508120094080879919c55716ae286030fa5584618c897eac131dccad38197086e57142048383004a15eca3896090201583e52391b714915826acb87d2ac03) (ReplayFast.packedGroup 6 0x585c07b82cb15d21cdc1148343070e0aa4148877d032a59a26f0c197059607ccaf392250f16088c9908de0aa2b065cb0b80f701fa53c416580090cae2db40f983e70d0e10dc21d84232afa54542ef85cf007208a41a1834d2bba0ddc014816f08020234b07d44d13fe56ec06a8a270f3e26745b895872c1e300c4ed91b713b15776165961701fa54542ef803904520d0c1a681d901ee0f9ca9d8401005206cc153820305ea27fca2d958d95122a546488a80a8b7534c70d945aaa2b0b2c1f385752bce4894226878b044606ccb3c8343039e0d341bb94d313fe5454a2d9567ab1a537232bc6750cad39ce07b83869bc3065c16587912ace37842ef87ef086639ca6f0c2cb0aea48946b38223006e51fa32bc1970c9653c4165879116da07cc6f0865728e21f641bb95dd2449195e33e8656a44b15d42bb848d01ee00a232bc64b0596195c20192250b4a3cac2bd80f70052088c1a1834d2caa5644ae49570a44b0b2c2ba85771ace03dc01b802903ba59e26f0c1970c9653c416587910cae2db40f983e72c2e1e5c07e80f72d0e15d42ef85cf0fde536401c87d31bb607641a68437087610146f0922514521e744ce816f062a2dc45c980dd2a463b52b43d61701ee192c1658657091a359c0148037044651e2a8aca89151e545454a54f1a9e2065ab42cf2b2d07484c0075681acfa00a2b3fc0fd069559f61bb87d8a0732ac42759038acf7519472886c12b392e8e65f870f174559e6111819aacef289468e89e6963f1aec58f8dfa99bb06a417b871f238a3372aced59d13f559d61b28c90ace72f4cada56718fbe3fa2b36d64f149556e64b78692ab1f0d946fd5243950e490c4fa556f845e0d2a5b6c43716d92dfe203921496db2db40cb81f30a1a01f404282c5080247d4014956f06852db60cb81f316da484c47383e716fe10242198423004a009cadc867f0d0a563c00791f92cda0d34b37cedf29a6475c31f8af317a626d44c194dd13f62a447548a8aacdb0b141a1818b2c99595e2c98a48a3af3b7ca698a8314fe27cc53e94690e1a0a8c8eb9656ab1f484c47382c521be597400791f91dbe1cf4ac7803904520d0c1a69655056a564414881cf0cd628a44b3966b97265372adccb7f032e07cc5b695b899233244729559b951227d4182959aabdf2a044f98edd2bdd56e6909800f11ce47e4adc4e7380725364739827f0ef9541eacf8643246a541c5268a950b2629dab34c7ef0f21567eacf8a82accf4a4c563565d81fa17442bc5659858a5962b2aca99152627f4546950f280f1c34a0356278e1e2892a6cd4d9007157e69099576abdf0c145eb54518e5e51425bfc19703e62db49098b7eaa831ab4b058742aa2b37ec4d98cd315a52dfe32b82c5080647d490a8343177655bc54d4b6d858a12341c191f50cae0d0c5dd921501fe2a6c1119504832f065c5b68b7f0fa62064a8a86852ad954565bf9655032e1f641be9091091a592c3e987b30d0a53a4995965d285d52ee48996272c5228d44f48a010e1e50925bfc1970cfe2dfa725c0371c95393e995850c96ff065c3428b6d2a2a5954a5d843716fe1434af68b7f0802065c21b850d010a00a403e84232a2a2db472795410f2a3924ae85541801e39347ab5515832e19fc5b69655032e1a14a8a8997aa422a1451f8a99152627f44cb8a14aa2b065c5bf854b0a1a01f40429209086641643d3954b2bd92dfeb2a8b6d032e19fc3428b7f29762dfc0cb96550d0a19fc1c18b6d284e571c5158c192aa658cc30b95150aea137c2d288bf1382398a5bfc1972caa1a1433f843708120094211838316da57bc5bf878b0aea15ecafc8ce31cad2dfe1f3838316fd52c64d9895d2b692dfe013802517f62dfc0ce81c903161acc76f94c3145252c4aa09601871e55aaaf7c1972caa1a1433f84370812009c012838308662db40f98bfb2bde2dfc0c781c8abdf0e0c2048027004a2fec15a8b7f0392062c0c480090d665804af7873d0b9a59961488038acc7210cb2fca251dde279aa13ca2914564bfca1355eda65651146b3948f806a53caa13c9e9147e28e45008a370e2a509a97fd00313fd3066b058e2919b52dfeb25932b05e12db65b6819710161f4a5b6d655032e4bfca4783e70d0a2db4b2f8a3c96db065c0f992ff2caa1a1421b8b7f291e0f9c286805d16da28d44f49503147228045db836505ee30625b6d5ed14fe27dc5b68a0eabdb27fc51086190d9657b25bfc7931022453440185e10bbe2dfab2ec18f12fd523e21b8793291e596e28693019c92540297fc1f3032e0f9cb2a84090706108c21b867f0d0a55f4b2e965b25fe291c9808a4ea5ff4bfc54189fb14be284c30c81a92cc3137c6ae52ffa99226cc4938cc314ae4bfc52d565da1be55acb2d965d148e293c52589eb132e280ab2ed64f2cba164cb2fca8313f6284c5b6c61903522db44bb565d94f229c44f889971411596e5fd80252c96009cb2c932b05e2063c8cc56598f261e42b2bc9830ea1595633c8196ac33586452f565394525946b118a18ac9f2a442c98a74ac9b0bc4175830f0111592e2bd8f111a8d437e3c9881321bd59264218eee9d1f3a3c4565557915a307c69254f59d8a555aa64c7cb1c470d541b28a0092831f2c3e38d8d0d7622b451c492b8cee55b214ac2951a49149e74596290f3e269c4218a17200627941c78efc832f)) (q (ReplayFast.packedGroup 6 0x17842ed932b1cae467c01c8023023e08dc1fc843708760fdc34281c9056a3b7ca6991d70c7e2f4c4c1944d03b60354148870b1daa0bc415b944b29de522e66289fa9dab3b7ca6991d70c7e258442089ff2b8e3b54afb54538bb2514a9e5c5cd0ba200e21fad3cb011a0f6c2bd80f71e224b041ee80d9032e07cca3e85df0bb600e41fb868507e951be162879087eb0fe4a6983e707ea00a476f91d72cde087c31f834d068625845e995831082260c1328293144a1d4438696369dab2adc4d9895d124e3cf476a946f148d51f69e5808d07b64b041ee80d90b4a0fdca3e54898b262862a40d65714e551f651583e71cba27044df895d172628a41fc94d31dbe524aa25ca8728c2512c53f53cb811a07cc0cb92c121be0fe49d74f3d9e7a394450653af94564bf651095e114513cf67288f3d13e94b0633f8197811a0f6c0cb85749cab403c12292c09c532a2c53989db141a3634ad48e309623467cae749a9a79618320cbc08d07b6002c0cb89a90af63c44a7b49a9811a0f741ed80d91622176c71483f9135138a658885cf011a0f6c2ed83dd01b2065c005857b1cae041c1e283e707f20fdc3418edf2a0e567c7148a3d152a293c4fd8a7914be556c0d381a1060a16446358829058232b2714d5991b1a566a588c08d032e0f6c1ee80d916212db62c98e8e9623169451595bf144d065e04683f5032d1e9e50181a913d5065e04683db0af603dcb40808d07b60f7406c81970bb60fe43d389a987ee54ea3d3c08d07b615ec07b83dd01b2065c2ed85cf1e22177c01c84330f4d0e961d293e68f4f0fe41ee83e71dbe0fdca83819d07ea1cdc014821f05521df413287ef06721e4232bd1f506850e96ac18342832f065c04683db07ba03642d283a528e6192e61689c11cba28aa1d2c3f90119065e04683db07ba0364788857b074a03dc32583f9032e0fd48fa419787ce0d342d281968c9707cc32582c506860fd4014821f00721734410464b8d060fe476f85a5001a0f9c0e5948b07ea0fdc01493e7043e00e42ec85cd29290e9604683db0af63c4407b81f30c960b141fa802923ea0d0c10f8251074a00e2325c08d07b60f7406c83f907ce1a0ca6a85a529ce289a1d2c4b309821df20cbd5152b1a56ec0cad57517ad03667888e292b4d02361d2819707ce195c4d4834d011a15d42bb952d244a2c442268d6706760ddc12f867f006e0364a699567145103663259488811b26a432b83a5032e2db40f985a51e56484c2bd8f1101ee0ce419d8e5506ee1f4c40587a70f621ecc40b94e925fa185c00781950e7a02342ec803905221a1415a408d86ee00a41f380a90802023421d80d91456564451087e113822574493863f2b0e1ae45114e55832e26a432b8f2b0af60ce478883a51caa1e4c2ef803925fa47b41a683e7145252c4a6e52fd8c961e428f6c793102235ea72ac3a51352195c1a685a507ce395433c8edf2a2a56443f089c1137e25745c994dd18f1395633f83a49353195c1d2819716da07cc3ec89a92a5a489416593ae93533cac9098f111352177c00782cb25fa00e24d4cf2b0af603dc78885a507ce19fcb4282cb0686088c1148029007217642e6867929a63b7c3428401290239543e394692cda48344ac896116c62104a3e4657832e195c4d48af50aea15dc56d8b1101fa097c235800f0c6654724d4c657032e07ccb3489a906f20ddcb1c80289353195c0f981972cd25a0c4d481f3032e59a45b685731a920e0c21b850d23da04a483d8790935319e41d24657832e07cc6e5953d03e6065c6e5960f2d050e9632b819703e626a4b3496872caa0e92b43c1f3032e195c4d496692d06195c0f981971352583cb34d1f90ae653c2b2ad6831a931e3c2b98d48ac731234b414dcb8596372ab07c57323da0d12a31d56f0ae653c48f6834b044e08b40148129001e518ca9455efaa8215ccaeed1ef06890e96ab7848d0ae653c4ab7857323da0d2c1d2822702a6003c014812900b50e96ab78573069608b41d2556f8af60cec35954f1859655baa31c15300b54b762f082cd01fe4474a9449a98cae065c0f985750aee2b6c235822728b6089c07e8af51622097c4d492dca8b747bc1a14657a8b61a0c32b4de182c64a7a66ec1d90521195ea7894631bc2195c5b687d90b4a0f9c1a694d52bba284454489f919ba2a02aeece8d133a2f4c76f95c92bde4c6432181a90e3e27d2a78d45b0d0653c2a8aca85151a324454c54f19bc2195c5b6819728c63cac2bd80f71e221694a7882cb1dbe07cc1f3948b2a2a0d0c6ed891504460664a6c80290bb217342009495aa0e567cb1c959d292a1e744d98a8914ee4e1452655159dbe522c2d283e7069a57bca738a8919222a52a31c19729e20b2c32b81f307ce48941118343069a0ddca3154e79d1a26745e98edf2bde4834ace8642a8c728845148c911445516e32b8de1032e53c45b681f328b63cac2bd8f1101ee518c3ec819703e62db432b94f11bc2516c795857b01ee3c44a3183770052100419d834d087610dc39e868707ce51c4004808d0b9a172c01c81d9289a0a440ff94a302da583aa31c5a505960f9ca318e5529ba0d341a18223045200a401c84010bb21734a734e55936626b44ae8b631cba3952a2dc2cb07ce48941118343069a0ddca3989ff2b76516a6f0d5150d0654540cb94f116da07cc2198de11942) (ReplayFast.packedGroup 6 0x5a666928a2cad2f34945005693944e24ac23b96929cb70bd472d8e7cad2b289477e89e6ad271e744cd8b632bc6591e1c78a169eb333144fa4c878ba215da23bc3d508ee2e6407b892b0dce289c5628f511cb924ae1ea86530de211dc4958c870c5619840e281bd26d23fac2329090990f289c1ea86f108ee591a495c3d5190e1bc423b892a990f1bc464343d587aa28aa7a3cc2d12e13cde2ce859b18d52a9e2e5853d0a550f561ea8a26907b154455343d59e6e20f433a86530cfa285c1ea879c9cb701fc17943d59e8e266c5b183d52c0e266c5b189a31602261c4ce8b930fc61f844f38a25072a3d647ce8e5b0f921f1c3a7924706be120476d4e5b944a18ac35b86d11cb619840e281bd26d2003c232803b0052041c42a904b10625a0631186689e8f28a450b8f470f3958d692384a9130a334c64c4f47ab2226744d1899b172625bc4c38b631cba578c5118a252ae618846fd92471e8d58c654895ab204910b6299842d0a59532e3688ab695fb23545c992b315fa2ce279bc675299620f4b1895c70c561e741c7899b16c61f8c7cb8f37133a2e4c5e2835b25661adc4715631907a285aa65c83d0cea285c3ce899d172628a4a6596311445580e04285109a87587c2bb48e391c6270419487e3041e350aa94c35b05720ca27a3c35d06be0c747a38eda8ca7194c04653aba7561e72957cb791e3520f623b883d0dd2426c95780f7058a47d47028348a55f11dc41e86eb255e289c35b95bb0f3e26745c9952915322adc50a5529ab761e7c4cd8b632ad24fd62d28ada9ba754a42bc483d907a4abc23b86530c92289c16286b727ea1c142478a29145656442ba85a51cba2f5c4df8dd315454fd6162802727ea0dc412b82f506860e24afcca2b2bdf1e7c5b295e3ab221f8a58fc257068520f623b92af0d6e578c41e85a52bde56ec3cf899b16c6397454c8b1f142957be5478a951512539c6fd483dabc628a43e494e70aea1134add879f133a25bc41e959126874d0c51155e393662f14b018a26aa53207c30585572bc54abe23b86550dbe19dc37992af0e0153de4ce8b9326731f1c51452afa6724abc90a91f728c701fc18c52af8b4a1adc5138e8b0f3e4cfc4ce8a99255e285299cc0f70aed40fea718a149b9354a457a4abbad020d2a233c467157535062ef933888ef023423b8d410c56198447387d31b92396c81f8feb06f200a423295f8a07f097c7f54dc98c5619dc3b189150d5d35065158a270cfa350423b88e728c535065138477011a198433a95911a8206dc0e087d328e21f641bc8029207e003c6e48af4a07f5a2c2308605207d350623b808d0cc2239c33a95910e7a2454a7b81bb031251c43ec83791d160ad4014879f09aa266c24b8b6308ba350491654f78cc2239c0e3825f0fb1518eb4685a5267f3a2c0ca522d85960d2c14891e6a3d30b349164fbda3ea0d1223bc4770c5619d47de9155267e52f48f4533fa2aa5504236846528c657ba7dec08d0cea11dc7de862b15ea4cfc0dd8adaa67f02340078e5b88da0f9435684bf2a8111de33a8477152e2a6499f862d0c5e003c6178a8d0c42543c4b78e5b089a484a99fc31b152e2c7c50a808d0cc2070c4fe879d151a2a4c38686212a1e26744d18b9312de261c5808d131bf6396c3498f590cd63a8608d847b267d2c7e5468a93185e2e4cac7483d951a1884a87896f20fe396a23bc6750abe564458f86172d1a169472e89c1137e270c669896f130e58d45478a9515124704a7b883d0d7600ec34886930e9e126c23b83cf08aa05fc750569198421f8a58fcb1f0cea564418d808d0abe19840e196910b4a39744e089bf1386334c5e2896f130e1e744fc8a8f152a2a24a7b8f9d0d7618845d186910d261d3c597849b08ee0f3c41c5691963e023433081bd15ea07149be568f882e0f9258fc67d163d5a3657a91c0ad1715dc2ba80f708c200a2b44caf526fb15dc07b802926fa003aab8ca8b19e62a4283fc44d0ae92c7e33a95912ae241fc30b878f238203fc57a834b068a1694107834d1cba27045e28e8d151e2a5458f8a88ad0303dca8a507f8cea55c4046907f01fa198448a950705960d2aab8d6812ae141feb43808d0cea5a240e382cb122a41fa8d3c511234e1422b44c9150e7a096412f81bb2ae25a041a182cd03b60a4401c8ab5956a003ab43c08d0cc15a16308843d0c1d5a061c49566aa0f2454a8381c6acdf595401c56698072595e07e8576a1ab1ccc86a5321a642071ab2ac46b0e621ab27dcc36b1f7158e63648acaac1f1cac42e55bf838a4852233c467001d569e2338038ab37086401888baab33319c50a55679d163a344cd8bc516c6559aac6cbbb06920a1c1195587858a556aac1c1bd001d559e3f193191e363fa4545555ba3821e42a9dc461001d547629485410145545612f8386aa0f097c1a354f799322a22a7ac03901fa15f2a77c7951fa1539e1b28a10a9ab0e3c51554bba9ea5242a58d1f5058a5932a4ac7952649524e236800ea8fb314c506544d84b60a4232bd215058a094c32b4aa98e5e2aa2a25c1d92be94b06a5d945ca3af05745584ed597be27820f9c2fb17ad065e165822306950236046800b07b60f740cb833903e615d21fac55324110ce63ec87d30af63c44a748339233d07ce960808d07b60f7406c8197001a002c0f983e707ea51f486f96170bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x254c4f886190fc22fe439596d70b221654a4696bf122608e44f4802906f21f624bac6e1011a25d2b6dc49d0cd125d64ba8a18adb31b84b6556d78bf217dc8a8885d123213341f784830c7d25d630c86e10f861a243a289752d925b2e23284d7092d5b26a4689fea8af5b4c7089456a91b42443ec424787aa288412389e68efb01441784247848e069c1ea88390e8a49744ce89a3133626945c98b0116c6254cb68877d149e291494e910517f21f941c98ab110ba2464b5d477d90424974182874517ae5b2438580270dc6119426b948d0efa09f43584247860a091ab64c619133a2f4c4cd8b630d121f94b658fc72d91091e1ea8839034e091ab6ad1f5058a5b4e1a2834301ee21a2123ca190c321e7c4ce8bd309b65ad434487452da63f1cb648246ada71e7c26d96b50e8a5b2e4d18b012da218644ce899b16c61a245fc87e50f8a5b26b67897514251f165c991052d6d069e41c933f0f8a279c182879f034e2862b57c9a512a626745e98165250a17fc23f913c834f48cc37087452d5e26745e9890f0c32268c58089a7108620fc5b887c30d1225d491c81a72d922822b57d2332d5d5b261c788e714655abeb578a1ead6b1b8c04696ca8f8b1f144f341358f3e266c5b189a316024a4c4d38843133a44145c99267253a5b2442c8ad516d2232455882a5026a0f0294ec6d725391f163ce87c52d6a4cfab60c4cd0bfd25263188948ad5f268c58096d10c3226745b885b10b6a16dcb5796c110c15ad64d18b010c3226745e989a71086266c5b1883f16e25b4c52796b514f15b4e4ce8bd31f8e44144d18b012da22e4c50f91078b6a16dc5588ad50b320da43e547c58f3a4cfc41c910705a21f1451456d183a61cac8b456cf871256ac16291f50686372c1a2822703922a6c1784247934e210c4ce8bd3048d524652783ef292259c6244863e8f8b28644ce910513362d8c4d18b0125262f4c7e38b9316e217b42af96c916d25ac4b389151060a26744d18b01134e210c3e24869844e00a23e2cbd31f8e18645c98b7124ce0f041de8ad518d60d5448396ab1e02239443480410006104c33781e30c821f1427f56cd844e3d5c567800ead971b8cb62526d934e210c4ce8b9306d249b43e5510597262f4c36a91052279441e30c86890e8a441c5098975149d441e883855f0bda26745e98fc72d923a2c5e28fe913fd5b2630c899d17a65aa44cd8b6313462c049498b9316e21f7c09f8669095259c6b5885c6a20f266c5b189a316024a4c4ce8bd317262f1430c8a030f4e0bfc88386432ce223fab63c3910fc55b162328496aa732e4c5b88a472d62166ca9c96c3890e1f1a932c36d24c95b0648496aaad7f008456a891f156213348a885fcad7b15242844cd987ce336404656bb95aa13342cc81630bf53d3656a836f1e9a2ac2b5cc25325555ade9339164907320e451156b5860a16dc2da85b1034e1f8c395886112125aac7ca8247a472243a0d3c3050b6e16d43ef83911f3a5abc430890f034e091c126884b2d6707bc4908012ad63171455896ad15a95abe2db8f94ad5b167487487caad5700140e884130cdd5aa61f786d50c7d5a9e0b185fe9e83129487d483990720f5499f8f4113cd5a9638f879f16a226744d1899b16022d8c64c8f1b09520e4409f803110c2229448481d707a206044724f419dbe0c147a0569397a62e4c93d4f418e3e0b442af879f16a22f5c4ce89a313362c045b18c991e3604fc254896f03a2074c38f904710c222d44848d2507a22394b49801f04323d021e8c4a90a2e0f44209569391ea22d4b49533f87aa28828a2c495011920e61ea8edf0e8a20e43e1933f14fa28344fa90cd03520bfc35b879f011a267446a96a5149225d60d482ff0f3e26745e9864307da433424389a3160220fc7bb89a71086266c5b188d5228a1ca44ba83932d4d25d617f885d12ea1b6c00d939d057a4632b53d2390db625d44bc885d10b245441b183bca28b06a417f879f133a2f4c32183ed13462c0441f8f7705fe1e7c4d18b011f3a19a4335899b16c626745eb87e3095204fc8238f091f124512b52c5110fb2017490f56a382865a8608f816ca67f1c7c41c83d52b92169499f8d9b0aee1d9c046969f8a125a7628885511d4d4cfe74689a3160232344cd8b631e3609dc38f95c9193212a44ce896f11aa2f4c7458edf0abe288499f89e51406411c7ce838f190222d447a8f8911ca5a4e161800308aa1a4434d86c504e14cfe13b813f09521cfc99f89eb10ba00c46408c6b114a01b48c181d6a67f1cfc13b84a9071e43340d4933eaacf240c1f848ff8f3e266c5b189a316022f5c33487e3208e0f1c47f83f0a35f1b045e98b930e7e48349158c5918fe121408d82d5235e3dd299fd0470c861b0c45a88f5078e09c422a8b18a0ff25bc83f8b2090730f542af8e8d13362d8c4d18b01133a25bc5c98bd32ace3b7c510933f071e288c514920d252648ac3ef86c1191a326462c8c7f078e1214124817716421a4c2548839043159266468a86a6d31c7c51b492b958a578a293c07d0a210f561ea8a2a88ef4da47f543d587aa194c49584772d2618ac37386610a4e2a3c38a867d13f228ec54786e70fb234941c79369138e592450845278cfa194c1ea96930dce18ac330892b08ee1b9c3ec834d26d2149ab4dd0930cd14da612f86e70c5606f4848846526d1) (q (ReplayFast.packedGroup 6 0x2a0c38a953923a2295a6e9c1a72bb61864a2a85ed103e0f54a3986870abe57f4b9d84df0f3a26744d1899b2be62dc45c988e516022d8c5d682b72d0a5d04b588bfb09aa0bac6e9819d08ca534c65856b1ae82576cb5896eb00515d06092812705d95bae01181bf02da47c46c780350286002c2bc955508e15ac626f8557002e05ac0b4860b0052133c11c81bf05d60bbc12d805d040632cc28081cf007212145f4826715225ac473155fd834e515440f91d18a7a5a143058429154e47442bb4dbd8f1a36f48df55f393362d8c0f082f51cc604d454887152be504d64b28134aaf306fcb4791bf2dd647c4004863326de3d5cafe9578ae7f273c45689e0a8ab0f54a2a8a20aa73291c26f879d133a268c4cd898716c62eb493087e10fc60e44a9c54558c320f540d394730d0e1e744ce896f172651541a691f506e613546e9844d08ca534cac894dd0d222a2aa2acaf50f3a266c5b182c528aa534caf18cb1071206745dd80f728cd515657a82c5248a003c0da822f28ce5154178573d89aa182ab9dca5b12ca297ab9cc4e500dd37be7078deeae6f2f7c0b285970b3217f456a891b099a1284b6d52098aa24822b9ad43318d55cce30c88e5057e0b045e996a90b3a31ac48697331052394c44454339e0250cc41456e98dc65ba2b73c1c9031e062cb73573387da13d447282c1057e20a2b97d72f0fad5cc66358ad510ba246c0ae96c0ae5f1d9c3ec56ab857a20c2436c61918d62b548c689051052246c43685b32d5559e61659678834f069c515572d881e222ab95c72302f24c7ab94ce152de15c9e11691e8ae4b0b2c1a45723850e0d12b90c2b910895c7e10f8342a87b1f5c93787d317a23594091943cae3b06a417f8f2316f55c6e26d96850c16050c2ab816c9e472f4c46a8f2311c95c660048088ae2f33441668790ae2b22cc138558586ee089cac2878f06915c4e16c8c34ae233a0c007570f869e0bec1dd570d94660ae4504570b81be2632b84c115253d5c1e36b8cb104921f22a0ace83282a003c70a846d21115c167308a00ae07390c007541d86ca314c1c98f7500620454a0e52cfa09a4b3ab5ac4d92d695c0639f8aad209d5bfe1c486b720355bf63b496f51c295b8637296e0ac1f16d42db8fe1259e31acb0787e2834f1a0c0d356fb86e206fc16282eaadf3123c2ba56f7991a326478d8277095204fc2e356f58c22047c2bb56f3a09e31aab78c6332caa5bc401c5409801a18c4a0456f18e66551ab77c1b3044a0992b76c63108da24e2b75c00f237e01d495b477d85921df2b74c46523f147368f491ccadcf4d3c23286b2adcb18c4236965521aa53d29a7c2c5269e00a2b71d0d500715b861b882ad044e06fc13256dda1221f5ab66cf032d7717dc56a849d123621b2b5bc4fb270d20e61138f57159e20e2a97c90908255056741800f0c625052a71c0ff059a2bd45ce834b2593177478bc22d00713a0e31982cb1d0524861c896b691ff1ca4208866891ef3d7c1f841a7834e289a436cab1099a05742fd4839a3d2003a2f8cfc7155a4a720d3c3d51072069c47f89f30be21adc3708e15150652b450582ff29c517c647f83d51072069c61e85f124665234b6c96d68be30f5447f89f3034e13cc41c86890e8a2a0cb668a711e2e282c17f879f133a266c4d38b9311aa2d8c4218e090be22f5c5fc87e50e560e4c5588ab706ca314c43688f70b2e1b640d2829d1dc20b8c49092c88be30f5447f89f31e2e282c17f879f134e210c4cd8b63133a2e4c0d396cd122628d45388a832a5e2adc62983910be2165c9439106ad1f18c4236968e9e2f0f5447f8839034e5b34046883d0f3a269c421899b16c627cc4ec830914e22a0c61e8fd7146a5b541c4952f0fc923fe41c81a7187a23fc370926f011a1f64a468511103604a401483772ad923fe41c81a7187a1d1447f96bb0ece1da470a96dd07aa52b430c8f171d1a2c1c66c56df940243344f454adac060214a5656dd8a921854b67c1250a195aee1ea87451072069c61e88ff011a5b3478b55c9802607ba78bcf1713f627c4b5f89c9107a3a3474595c913ca26745e287290e563fa45c9910507264a747048ac69e2f3c5c7468e8b2b9226744cd89a50e521cac5b189530fca0e4c558885d123228a446a8b9317a644147e38ad52d760da450487cb035204641714f17907a1e744cd8b630fca0e24b6796d51e2e28cc4e796bf8f3a0c1c5ef899d133626945eb85990b2e2e4c5b189530e521cac94e96bead9b0234b5e48ff9072069c47f8c3d8dc6119426b89a98802125a47fc839034e169447f86e50aee2a6c61e861919b2144247fc839034e16944d488ff13f627c43ce9647933a268c4cd8b93220a2c045b1929d2526441a47fcac50f3a023441c81a70b4a26a447f9647060a2f143f1870b2d9a244ca598fe914015b362d294b58aee491429385111ede52d247fc30513462c04b688619133a2f4c5c9899b1072069c2d289a909e654bc1c487df027e19a4254886112120f4442282b72da647d45148fc7220a23fc8838b5703522822a97c8390b4a1f8c3858af52d9a2b6a4d4c5490aee470c4d4952f248a1d9c3b1811f028602340b6954712eb142c123c077001d069e0d383d51072091c4ba8a20adb34f0437087d8adaf244c51a49758dc20234b6c8745246625d44f5879d133a266c4d28bd316c6) (ReplayFast.packedGroup 6 0x266c5808b6317de10cc1808c571fb351545244c57860201ac62b91831f122ec448383d08867276c17d945488530f540d3868703c204d406e808d085210cca0e9470886751c430c96bd0f3a26744d1899b11a22c045b187d927823f6438a8be91a4a28bca4c919711fe10ca7eccfd9141d2a9e50789dd14ea292c51c8c5d060201ac15c899d15563c8c59f8b7109c613940d181ab06b220c456488550b221412214c1a7026a10f4a38808d2d1e50742e5853d2aaa15dcb50860d08522a9a702c22723d136e69ed8b5083230a140c881de991326744cd896f16c647f465f844d191110f651381a722da20946dc834d07aa1a1c0f080dd087a3b7c5919591002e04d494886b704c6367c1bf8029162612549098e0512b6469c0d181ab187e0bec4ce89a31336269c9548b5120ee2dc45808b631086151489f8bef28aa296424e8a731492465c7ca5291834e45b4a9c4e05941a1ae4702525b8aa214228b6c3d5034e155c6dc868703c2037421e8edf1646564400b813528ae1ae45068c3f133a268c4cd8bd316022d8c92d8d2509aa4f0451b4db9834e04d46dc94729c0b2824506879d13364aa45b18545192e28126dccdb90d6e0f540d3868703c2037421e8edf28ae2c8eac88a0f150e0bec591443d887a289a6dcc7d9026910f609a916d1c0a519caae86b715c60f540d3868725221e7438a801713464aa44c38b01087a1d445f4951b1b7155760d394672a7320943e98134aa371c5400b82f50f3e26744d1899b17a62c045b1925b1a4a1514a8d54679c0a519c702916d026a0234a0e93c11e731e7438a96429c0b45b406e8135034e283c30c82fb0f3e26744cd8bd311a22d8c66c8f39104a1f4c55f8ae3025214447024f398aae3f643e88abf15c605ac51c8f390c1d3f661a6941d278228e41c78fd8a2db04d40d3916d28e720943eb4e05941e38141a78a38a2db037409a81a722da1f64a33c6b728af0f540d385570d0e005c3ce92a98e2a26744d18bd3130e2c043a784c524b54a3e5b19568a4b7186438a8cd9255145b63e18a0f0c320bec3cf899d13362f4c5b888d116c645143ec86b70c8244f40d5916d14720e3c1a78fd9857239847ec832aa2db05ac01181070bda157c07b8adb0256172c02e808114b6292c1f787c51965451655f87d89e3b45b44e04e05941e292c51c861905f61e741c782b9133a266c4d38f2311ca2d8c42181a31f12496cb8748e3871e0d3c15c88e281bb037451341f781ee38149a740dd826a069c06e81f7104a361cac88d870fae0dd43ce899b16c653fcade8d252aba3c720fbc13507aa07dc2a4963d0a1a5af404294731dbe336457989a329a107de09a83d5034e1a1c3ce899b16c607dcac8914506ea59028a2d5911dbe1e744cd8b630fb21adc6cf8cb1033a59041629467001203fc83941f787aa03740d38687026a45143ce899d17a651cc012948d0d6e4a3c6ad96150b4a49148df9245004a52341be82eb05e207dc03c8121001e15e431986a503354a3e0128023058a515c9a78adb050e4f2a8a2c30b1c4251cc76f95392122451484884d506ea388400b8557088655e424b86b7251e592c99592b6aaf31174230841caa731f6435b928f2b220bac1629644a8e72afc04694730fb138862ab830b00fe05ac71054739b0e42443e8941d89aa5b12211c7d929f201fc55f40dd826a0f540d38687084604d40d3882501ba361cac88d9b0b4a4f6c5eb51d1ab222774543830716475a945eb40dd826a069c41283d50d0e0c2c00b85451b0e366c3e987d70bba367c1ba909102de2c4c99580dc884758cc2e5857708460e0c59194731dbd108eb1e96bd08462a9e8248aa6964714f42e58dbd0aee58cc0f0838323a22c8ca0e94738a7a172c6de85772c665a3c2329091291a1bbc55f8a9b01ea4e641784b2393ba3274183899b16c62c8c5439455ad4a32a2591c4652122523435b86ef19622a6c59151d18b9615dcb1991d1144a5076ac8844d144647f44b989c30fc659041c48dc511ce03dc58b51d1861614f42e58dbd0aee58cc23290912af22a6ca7c516592722b6a09ac1351455374e5c987c924ce23941b3885502f6337e44c81ac8f8b00842d0c9450b4110ce3f188e504ee060490141f3845e066a09ac1a707aa51cc09a81f3086629fc38a8cdf0e2a29c4541879d133a268c4cd8b93130e2d8c93087e307223f9c88344339452259453a8433141e0bec3cf899d1346266c5e29647172644145808b631fd22fe494e8e0925264592219c79d12ca18644ce964717a65afc66c883d13b907ce1ea81a728e604d40f98a7f150629c4a3487150f3a26744d1899b1726261c5b187c724c21f8c3f086d10722441a0f9d5db1452259453a879d133a266cb238b6317f21f1209ac1a7103e0f54a398687026a374c2d2843323a229fc0f98a0aa3a313cc2f681e10abe47445488a1303e71c540f951d192ca283c17d879f17ae26744d38bc50e521cac5c9910510863fa494e941c88671524b1e850d0a12021421990589ba756dcb5e4135834e0f54a3981350b4a172c6e98a7f1506295c38a95389ba71864aed973b0f3a26744d1899b16022d8c47f87c5972618643f087e50e2a1cac54897070f8904d61ea8a211ba6069caed83d5034e17b4a39868703c2157cadd879f13362d8cab481351451374e0d3881f07aa51cca2a8dd314fe))) (q (q (ReplayFast.packedGroup 6 0x3d5c0e5802727ce08845758ae92a6a4532575c72f0f161fbcb2a92450aee3dbc01c4aa780ce1dae39782270d5e1ac42358b0f0f1635248a647698ed21daca568e148ed71da461e876b107352b4014476b80ce1da40468c3d0e5e3d5c41c85110a4e1daa3fec78d05d91da634187688efb1ad4318800e8ed7524c995476980ce3ac4553872f0efa1d9c948879d133a2e4c37186e51c2a1da43b586b71eda2bac006840914521f241a687fd003215748b647fd858e01fc1788633058e067493b92ab0d6a11ac64481230f2215dc2f087fd2cc932263ce899d17a632227ecc5f918ad322671d8a2905ea3f6459a946895d74a443ce81c915d600642ae92a908da4cac2bd812319114aa6204916d88862af420e4aeb80fe45b4318846d0d6a15ec9b1812315d54a462ed8d22a2db01fc4ce899b1726305400782c901ea016c2bb8091013a169462e8a290a3a4374a4c4fd9a9ee1e7a7b6c6e30dca38541628373269e4aac8f8946305e1318ea288c630051363e2f088068efb1a0c3be4c5da522297a3bec0670e5e3db43578fd90efa008ca0492ab18ba45b400482c70632363a8b6c00f059245b262ec77d0046019c3978fd9281200945538eb118ba5bc42f08f6f0aed317603f961f001e15dc16485a50bb6016c048879d145226744cd8b93182a3174948d619115a28ba7b6cfd90efa008ca04878b0f1e18cc3418f6d001e45b603c96109edb008c0e4806700fe2b8c178800f02461e742bb805b133616940488c15143631767a98a188efb3f6404680670efa5144014878b08ca5b143b893668efb019c3be8f6d0d063172889d6510f953db63978f572521317600c80670e5e3d5c11c8eb1154e1e744ce8fd9011a1d1430b878b0f1e18c462e83890abe003c01d8e7d29a20c647b689a3133626944bf88f1107e2c0460a80510aee176c50d911314313176033914d100636ec732877118b91df67ec80671d6245b43be945100520e143c78465265653e23bec72f1eae06fc95496550d5e1ab4a7682550ef94aa61858631180650ba8b6ca1900ce1cbc04696cb00523d5c11c8fd922da4a46b2a86af0d5a53b412a82530efb11b4007877d23a300e42f0857686831ff41a0516d80ce2a9c758879d134e210c4d28953133630544d18b01107e26745c98b7117a61d142af86170f161e3c3188ae3001e00ec03a897f05ea286c26f911314520e248b6914d1966551462b85a5169a5aa49c3511396e2254c5c98bd3145245b4a5d954522265aa41f6863d115a43ac8c489e8a2db137ca3497332ad5444e26f954518ae2d34b5488ad21d65cc47bb89e89fb3019c39782c51fb2009401180f72daa4d3c88e839d2a6e08bc6e49492a0870234397945100521e2c23296c52a6e1dc44014fd9811a019c39796cb005220e68fa88389d6320346c34dfd9a82533a67dc09d001d322618c82f298c71e2c232936698bb15742214c57915a28ca601c075001d2c8e7e38b4d270d2b8e2ed800f013a10b2553c0670b9e2054b5a96fd102a1cbc2e787fb90021e2c40387fb297a1abc23683418aee3dbc1a0839e917b0204953489f9602261c38c916904d61d42444c889105110f638c87471d622ac2219c89f11f910a60328ac880cf019c51543d58fae1f4c1ba9091092a123c1e9d32b0a21019e99f8067144d069e3c38eec81bb186406e413595c61f5a06ecb35159218fa033c3d5034e1a1c06e843d07a61adc0f0855f026a564462b8b23154e10a4279879d133a268c4d288bd086632245e98b0110fe00744ed913d17de0c040b08067078e02dc1f880151763213c48144298f3a564430c81e11346266c45e8433130e2d8c3a784290b2a17bc6548a489647069c1ea80dd087a1a1c1e981352b22315c35b81e10bda2a9c3ce8433933a268c2198bd3130e2c0400e8b350ea21d3c5f78be9034609ac24e84cb1232227e44f81d6954f18648e845a19d4e511209ac3d5034e1a1c09a80dd087a0f4c35b81e1157e041c59185a10f3a22f638a899d134610cc5e9898716022cd489e875117722fa40d181ab04d622f22d0c5a1034e0f5434381e1026a037421e83d30d6e2afc0838b230c32277462e899d1346266c6588bd316022d8c60a81a319b244f455385110d1e3a9c094948314b615dc854857b1ebe23fc2f586a5219628e476394cd09d6318a553caa715c651ca2d0c1a707aa1a1c0f0813501ba10f41e986b7157e041c59185ed0b421e74219c715133a268c5e9898716022cd489e874f17de06ac23f84328b4317b430c87c30abe2774180879f133a2f4c5b88cd9166a44f4b5e81ab14960fbc56480210b423e6a591c619141e3e5c4e58b2314121e74658899d13462f4c4c38b010ea23d0c5f48243253641d2591c5ed1646280c2a496bd08764aa464e4b238c321e74658899d13462f4c4c38b01227a1d443a78bef07de090c219c49d201510a60f08b232b22283c5048a0d14061e744ce89a313362f4c4b78dfd130e2c045b18c8123fa1d445f78e5d1e36438c87d900f11ea411a1e9c43d01ba04d41ea81a70d0e078404684291dbe56445d88c5723a20f4c2888ea719f615da1e9c82507a610ca5d8d5912d7a315c3ec834d086730fc8e8899d1346266c5b888d516022d8c5f78be908660c048a090431fb2300c1f68bb12226578a62bca0f141a32243ce4b2396461e744ce88d51346) (ReplayFast.packedGroup 6 0x26744d1899b134a269c5e98b9312de2c0460a895310861a0c1f18b231506293c53c8a5f292227ec78184df1ea60c14a238b4d1d6e2b54b1f8f4c96471d9c4f98a4714e2567c52b9469288e137c93385f70f961f1c5a6847f049a5cc23b3cc591ca631fc360922b090a0d3408d8249068631ac107890d0d2643f434c43e38f3a26944a9899b182a268c580899d16e22f4c76f8a7d151629cc52489f514b24c0cb5484df164632ca1d2c2c500ce1fbc3fb85e10bbe1d9c04687710f2256841f18039092e1a0c41c91f5043e0e926fec06718c6176c2d2880d102a072c76f87451bfa1e744ce89a3133626945e98b7111aa2c0460a89530d063a2c41d87a71506293c53c8a1314be52444fd967b09be461c39f8b4d2d6d1e9e3ce899d17262f4c3d3879d133a51a47b6483b95162834981883a9bfb019c63185db0b4a20340e5855f09e61e744ce899b182a1a0c51087fb9bde1fec51488f797262f4c76f920d18fe121408d8b9318fe2f4c9158249241a46bc42a8a05120223da6f7ce8b17a63b7c53e8a8b141a27d452c920d1f8e41bc0d48f5f0daa37ba631c0670dee072c6318dfd0f3a288c5108067133a20345148b9300ce20549b1d65118b14c7e5c98c5918fe2f4c915824902361b044b7831b20fe15d4226869902f209d498f4dfd858a1a0c3b3808d101a1e7441e899d06322f4c5c98dfc98c7019c0e586f7101a1a0c63147a78d8248ac55b87a7270a282299fc4192e2e4e02631ca23063628843fd8a290aea1134746899d12de2e4c5e98edf241a31fc360922b20fe121408d869904925caa3fdce8d133a2e4c63187faa607520454552918f3e26745c98c7114513db6541883b1415318e5c98c5914511fee9818a828def019c3fd8f6d0dee173c6cd46f780ce1fec7b681cb0d064a442d285db0f3a267446a943d1dbe1d1437b8e8b267e3a2c3ce89a512a6266c60a89a31602267446a8b7117a63b7c51a8a37146628bc516949918c627a450095b11e0632045a686c5288e461c27d9730a67f27fc15c933f148e32b452b533f9d160ae49b18cad267d4d8e15c8a412e3a27b299fc97713d54aae6568a18a553137cb9046f799421bdcb9752918ff6366c7b65277806a00dc39a839f100d4746005800d07c634fa8b6d5a708e13db63fd80671eda410e2e796850aee047cb8d50399cf243727b6c1cb1e2e3db45144fbb91aa0ae417d834f1e9e23948a090389edb1e7434190430b4a019c3fd885b09e6072c76f87450abe26744d189a517a62e4c58089531eda48247dd514da1ba28d2821c0670ff6072c3ce8edf133a2f4c4b78a210aea11342bb8cd90a2253cc0a688070e162c84511485b8bb61e5c9488d41229a1cdc01c87698bb605443b447fb83963b7c033880d102a1fec2d285db20861e744ce89a3133626945e98b93182a254c7588c5d150628f453c8a8b149e137ca488f03108a146c34182bf0582103c4fd883110b62152821c067101a1e744ce8b93145213cc03387fb0bb616940e58767011a205476f87450abe3db4341883d0f3a26744d189a517a62c044a98fbb9f7628d45388a7d13b2437436497369f77410c7368a7313ea3eec4ed5043946627a44e78fbb9f8e5cda7b6d5951dbe1a0c7468e8b133a266c46a8c151eda27cc51a8a7114ae282c793834f18da38242cb82b905ba067c63588e51f7e322a7b6c8d517a648347b690dd06aa1b0431e8d5f14193db650091af146d1fee0e58067101a20543fd8f178f3a26745c98a291d635654ab59469290239b636090dc8ff71fec033880d0ece02340e596030aee1e742938511133a04040418bd3172605348a686830f1a0c646feca29144649ec51047fb80ce20343b3808d102a072c3ce899d172623543fd8dfd150628f450989770d0627ea6fed5952ad651a486e86c1141a29cc8978a488ff71fec6c7ca3d142635361a782fb057251023fdce7921ba1fea3b4c7970859072e0e58e150ed203dc033872f0dca2b6c55e857b0bc24b7423680391a170e6cb88476983961b8435b87690d063a344ce8b9318c643745144c63946a1864b6f4aa7933a2e4c86e899d17261fee55b8a008ed73eec1a0cd4d0aed072e5538d8f287a1dac0338769154e363c3fd85e10b9e177c046868300725bc40e5838101b2003c1a08e6d18c50d061c0872f0682562440147fb80ce363c685872f0ff5363e033880d0ed21dac1c08815154e02343418d8f0bbe1784b7881cb01b200e461e800f1bfa00a4736c0f500f6142c095855102e137f611093e69b1f2a9c61e876b011a019c39792450aee3dbc6a6d4f30a21342e012802718c52a9e3418aa681b318c423680d899132ce44ff476b80ce1cbc3b58c891006201c3c585df0bc25b8a644c39b073a37f43c5966e8ed71cbc3b58c89208603dc6c7822d15d22b6a644c39b073a1fdcb7896e51cd92bae07f8d4d23d12a9e0338ca10ed22a9c575808d00ce5b2c0148c890b9e205426d96f4991328a4b288e8d133a2e4ca648a2895d71da455380670e5e410c07b8d0b15d6177c644806715d617842ef872f0fee3c5c6c7c6af0f1e0d2a685c78b2caa43548e84c89961e200a575c067229a2e6c5874aa780ce32840338aa70e5e3d5c0e5838115d60d046a0880110061784ac4803886831cbc013878b1a16595435794ed08da0d046c7803895d7019c55383810e5e)) (q (ReplayFast.packedGroup 6 0x54e27ddd13f1f755516a309721141d54e6216930700aa00949c0841708e1518e2ba844d0f3a26744b78a23144a518c510553794ae296c9da91fcaa6b396451254f79b3e1f623b4c7970ed236ea94cca0b23624a6450754c5860e272aa31c70d23f94d9e7f585771ae7097c6b9483987c6072c41c86870c561b9c3298661033a11dc7468a17133a235463689fe90730f8c41c86530dce18aca31866103863fac1bf81230aed20e61f1806710722b8e4078d9a9073019c41c83e31b3615dc2ba87ed0d4e119434e8791011a1f64a4682b700b2467c9b395bb2d3e2b8a050c42d298a028401c4b3b967603aaa62d68f001d4d8e50c89ff18be273257ed48d08ca1ab24c8c4852ce1246e30c8a0a9073019c1f1899100ce0f8c3ce899d11aa2f4c41c95c72b76246c571ca191442286c30c8cac9237571c48d8a16932315dc9228abd0aea1194a468abf0d421a9407880f5001e00e40ec936292371e5c7e8968f085a36ec3b4930b071200dc50f8a21143227fc7488eed069e273459f8ae300ca551c35b80dc907315dc3b592450aea03c42328abf1edd0f8e0e588390bda0f8c57e8991152228f44fd8a8b0e1a188418282a30f3e268c4d389871602210c697875119e6511c24186bf093a132c48c891b10ba2b541c690ee9323072c57e83e3159e2642a33cbfb08e14316ab990dc959f1e744ce8a25172653145114991947227a451b870d0f3a0a8c86248f7a09215da1f1c06711ee1cec41c83e30c5638ac329803928ce4d6c330825303762b3ca3948f790720f8c47b8991145123de329803311ee1bac9ad499180ce0f8c57e8e2b13221e34a7b86b70caa426c2bb94f302464e94178951b954e1e7aa7bc62b0d5a119423694bbac0a15da4c8c06707c618ac0e58afd0ca620241c489910d6e52ec92287910aee0164aa554bb9d1a26744d38b931086437451c89e914020d9477e4e278e72389a9add35b0ae952be35b879d295b2674a49cb93269b437450b4afd8cfa0f8a41cc83903962bf4514879d133a25bc5c994152cda4c0c2ba86bb26994c2620b938098c701542bb4afda612072c41c8c630e8200cc57e4c63a6f24c2257ec3e30ca60d0241cca2910720f8c33e930900ce1cec39c862b0ca61e744ce803928ce19848cd8acf15fa06f4a394afd97263a2ca64956b15fa318aa48c791031a51ca41cc06707c6194c31593090e721cec01c94670cc2466c35984652922071441c54919f665a742bb548184a62b3aa39c00f28e303ec2bb5467a1361a740788578a8c70704796534d889a3962984ca2903964c249a6879d133a2e4cb289415aae61f1a9a6c3e30ca6019c0e59309269923de31588f6a69b1e744ce8b93104e201c4c886b71432321450f5335904e348a984c06703960f8c32988271646201a72cc6211cb1093e4f3824f14453606235893887c728a40e583e31b0228a293dc34f167d36060e58d810f3a26745c98a21282a59b4984956a9b03072ca31927b269a1e740338d810f16518c93d873b00721e344d18b010e16072c3438a21248a15dc2ba80fb01e21194354800f00524cd4afa527b80ce49ec4038d7f0ed5518e01a876a9b03019c93d880510020a3c9bc8d80a4f749ec5145457986243722e4d18f0b9151565f68a20870b2b8412a8384a4f749ec0e583e38d0e07841f1879ca87b051c0a880da87c717b44ce8a211726157ca0e8b93270e28e455c83e2a83b2894984c6cb21b90f8e30c8b9317a628e49848bb70f920f8c89e5415933a2e4c9c353e78aee1834983816b20914e1e3e387cb06aa4c229b3c577029610b29b1c2c7295d4d363a080330ed54c7e4ce9291972625bc3e48d8d0d221c3486e8a38a4f7072c413520d95222a0c94b8a8aa35f1e5c9a65165a94e202287eca4f14be31845095043901a50f27efc797073e36ea0e5c675039533a6674800e9edb1bc46504ec59452394eb288ec5142d37f622e80289bdf1cbc36f89909ba71934ae7857698c7280c2c98a08964715dc288814d29e5264631594bd11ef1abc8cd866090db2ba439b839b25ba50523b3cbd3172625bc3b3485b88d6459241dc6e119411e9e70a96548def1e5c6dd44f586aa2e4c46890dd06521adc7ef41cb8396289a1d2c2ff1321072e03381cb074a410a1f1c4850492046c7ba84f51ba5072e3d381cb00ce1bdc9dc8a210f3a26745148b9326c5072e3d383a5287a1bdc1f182c503963b7c3418a210f3a26745e98b9319b220f418c927b14511e9e0e58a2287c7019c1d290430dee0e9434188f707c6019c42d81cb1dbe1d1441d87a710da2a0a47bd3b900cd21b674689a512a6266c60a89a3160220fc4ce88d516e22f4c74587a72cf6293c53c8a1314be27eca4883ed09be1cfca239187169a019427d806d10d920ee746899d277220ea3fdc2491ee90f8e03383e30b9e019c1f185a50d063a344cd8c15133a0e9442d943d09e6072c2af88f70ff62a0a47bc1cb00ce0e94a1e868310b613cc746899d133630541f185a51bde26944a989a316022e4c76f87450abe23dc5388a0b156e1adc364808d2e6e496c4ec48f79d1a266c60a899d172623dc62c43e3874a50f43ce81cb14460f8c5418a1305f64a421f1c6f703963b7c510899d17262f4c62c8e53090a4c7a1d2c6f70636072c76f874500ce157c406881518c616942ed87f71bfa0b4416283a50f3a) (ReplayFast.packedGroup 6 0x285a797cf2f1532278c50a930f85724442797d2e705723cba973ca050f62284a46fd11113c508d617a855f046a237c51e94c906ca26cc49388d722d6273c18895c7261e0b6a46fc23505ea244c18891670c32237a11aca2d046a0c449894bf197e245aa84eca992b564b9a797cb3b14be5214644cccb13c12ceea6489b3117e137c84e48df94560e3c46f89e11d22284a46fc38f2b8e53241aa89b3135a235c45f8b6311be139478d8e030fc60ca419589ff19121cac8118f2f16754c4e5278a5113a2280ca6491471fed396e5158e5b14524c4c50d91952145396e5278a5114821ec62d88e8e846b244c51640a1846a396c0508d9d0f6214342bb85090242023455f95ec8143396c11a80a12c0b202c6cd55f3945e290452a8e9113a5554e1518a2103524f82a4fc7b70885517650586b914194cb666289e4a557527c52540a1846a19e40504dd38fae374c84840a1846a396c05092ab10321f5c3e9826306fe049cb4252ab846a1a14050956ca2cf28d45058a85148e29c44ec838f1d2141963a286192aa64cb4489945d145e52644f4950314661c542d88935081e10448b3834d0fb21adc955906519c1459e15182f70b621c54af985950b22459aaf9c2a305ee16c438a86192cc230141f79167abe62dac9f086cf22cd57ce15e82bb0fc220c44e088550d9e4182aa9c7452aa5028611a868501414daeb62948c814308d472d947301422894af9936b0f2a10b42a185750a520f7c25b95fd88e20094b1655f3903215543eb973d21212d1e35c8b46814308d472d94730142361c40c8a2526d7285c50f89e726d628ac50d95e18e2a16c482d536b9442286c36786cd0c3228ac50c8715071e34942d884df26d624d44e089c503a2103c49988bf12a63e3c0238f03159551ce40b93d0a8cf598c4dc4e5b846a19e45148a211cb6519c11a868528e6153c30c95e10d96571c50b89ff21ba0d544d9895d19b2143c02e930d1329578651c89f7141e3da435b959eabb753f451054c392ca28aaa39d4671cb608d4a61879328e61a1421685431a564b8c4098a292b9f28844ff8a172b9e1b2c86e89b312ba33844f355cf947227dcb368a0f03520bdc5f954c3846a1a14a6155b7ac522a4aad9c28b03bd56c654887151531557653f8715150953be51e8a4f153229e44f08a132b563a4287ed0fd13c1530ea338e5b132d519ea7794669c8f18bc7235467846a1a14a3382351cb6153ca61955d2b431bfcacfc08d0a1155763c98e492aaa023420083f70e12098c1309525001d530ea338e5b2aba4bf4a615595ab221c34546555d9cb608d4aae808d08020fdc384826304c2549400782c71c921eb48f8555d846a55562a78508aa8b152c284553992925532a33d46729df19e411a54e58e2a4c9aa33ca2928e6519c72d94b929de29fc5428715046a1a1472d9467150a0284a699326a8cf08d434282350f2a150c2168d2b1b7a15d420c841725c61e443d995350c66519ca725535ab9a25faa77c2350d0a51cc72d9539014308d43ca85430a52105c20c8dbd085a53bc72487910aea02840ed95cd0d4e1aac1d08291056a096612c825b05e151ce51494731cb654d4a6995552972551454290b5264d555611a879321be204c40094a725d5551611a86851cb654d4a9cd5e1298554d65109473046a54d43c990df1026200439d839f028e5a12809d0130f8d54d672d94fdabc228aaa39ca29046a1a1450b8a211cb6186450c8a250d960d5486e8323136626dc4dc895d12a6210ca31d6a91436500630c895d0c7e0fb426f88bf05820afc4f38a1f231220b41518f0302c63e841df5343abc24d0a9d2c189001d4d0ea349313a8da3a3a85acedd15093bf6524871f14a1396e33f82349ba71bec3e94dbba16a3312681d24528e5260627f883980da10a232ac89d0359194e3cb94a71b7519364b689808c93164c9894235846a289a1f1cf4b14b90c8e14d87191a0508d61f18067039620e4a318653046a1c2ca1b83412aba366c2bb85750fda113425d8dd31dfa0c8c3ec86b71732195472d87a5133a25bc9a143238aea1134a7994fd0f22185c32693a5142e19243d28a19133a288c4b7869b14360c8c6564efd8aea54e42bb4dd3839620e411a943700ce518caae865306823bf46e94357a8c22a1c1ab8a0ea55728e466289e89dfb15d425d8577286e54e26e9ce8b2b8e286c5118621255531a66368a0c8ed327d431089eb13da4aa44f24237897611c211ac3e300ce072c41c94630ca61da46cd85770aea557411a8c690f161e343f88dd30fa2048c1bd90910cc20ad49bf845d037a076c11b82912801374e3ec8b990caa55525d2c5112c062e645d287d898d315d4226857710120e249a894f30c9253f46a387d90d6e195472d87a5133a25bca9a8a228c931e443268dd3274a0d343d289a710865a5211ac5750aee366c329969f1d1a26744cd89a711a2210c324878b0f1a1fc463480250046048c07880f5056a1f6432a8efd08e200dc11a84669dfb0034ad995a698d32e643ec866104be0dfa324c57701be15d4404838926a2529c324879100b2351c167802518d1192630b86490fb20d34aca954506560ae477e89e4ab2b28e477e89e8aabb19f4a31555582420bc2aa5ca7302ca276a69fc00d0c5a34fa3b4c0670f2e36ec3b485770aea529ca9c5463839620e4a3155398f2e)))) (q (q (q (ReplayFast.packedGroup 6 0x3cbc7ebc8ad228e3f5a714ce290ae92e364b580a1171923364b58795046a02842a187b90a5a14a420c8417119a208c2ba8e290c561e4402b800f031a064c32f865d084a1adc375869d10120e248a78207145227fca33ca1728ce4372714cc631ace11c48e09664919b25ac3ca85430a52105c11a80a10f7259b440895571c5228f45278a7914262a64a5995ab1199555e296862b0dbe1e4432e8057031a003a714d66d1c520c44ab64e299c522862987d30f14a13cbe4ed871f2aad38a67148a331e5e275a714d30f0b2653244d989ad1372249c5b188431c521c7cb4b955722d6273a987ca15153228fc53d930f13c559b64b58e3704695996247865a999f333cb084c8b89d6322a8f9c1bd23e5598e32f83f9237d56b64eb95ad13b54cc62ad9330ac1f28dcad6c5b1169125ae4b58a289ae71564a61496b942e35ccad6949d145628641c7960f057e0b045128715264e555c4b586d10da6167463588292c97103c50d560f871e581c1aa960eac8f28acb22d5912ae64c9ab21c559061e1f0279dc06b124e235c5cf8f3b05c5583e69289bf11a23deaad6c0a122f3204c3c99178a9870c443e04d99871e3662620d5c7142e0d5450c8a2b188227fa7c0c34f0572137c0b2806b05f23a446288f81071a0e2c46988db11aa30544a988ef1b2a0f0c55882a11e5135ce6b98a28a147428c31594c2aac322fcaa7c621144553f6b05919b0d65524618887ba9ae735cc50b50a38b2622b44d99491124e1b7caa7865a9ae735cc50c8a1f0b2622b44d68b631436428c51554c38b2622b4a48c9ad16c656b45154d4fa2ca1ec46a78f2fae1a265a6a7c59329223cbc31586df0f06196c1f38d4e932f0d54504899714f552462c994c91e5e26b43108b6329fe2a323d8c9d713a6278c2c987b0a2cb29145208a51140627441c78ff71dee2f9a888c30f183535ce50b94c30f2608d40508a191ae624ec97d916523ca444406480cf29213cee0ce8f3a9a9f353ca64549193fe53f431587912b8e0e0405094910aee037c6a380f5059e2af401c818d0e761974b7f8808aa9f0f9cab05491a48a18ac05094910cba426c078812aa9fb571c5128a231436287c31086bb0c914596224844b210612fc8b24d73846a1e4ca618a1929fa156c3da91111c8e35cc31592452a9d35ce72380a12c1e15dc6b9878f0592351c01280230e0a15d4a82865aac1f50dc6bf8808a2232734ae389ff2222287aae7cc5113fd56961888c1aa9fb1e4c7618801051e52e2a61c8111d862c6c39b94b99afe0e7a11ac235145152762aa8e5aa8c71e5429f852d264a204c9714235846a28826ccc3550572366266bc79310261ee211ac2350aaa335ca31881329f9518e66b80a10f7228943c994c2a6870e0c22083df096e107280fc6cb14493f4e20584c508813ac629f87b899af08d466b8e5b903a136c3054cd78aaa08d2620c9cd132f0e3c6cc44f99fb6407c19542359452288450f899709f208d418691e50142310497b92fb1ec5310650c8593142e186450c9387144a0d544d989b5136e26e4365895d12a6210c44f9462846b288427c82350f2602843df899719ae29145198a750c321b2c86e89b31882156c26f88bf056e35cc2bb4cd7846a028466b89971432164c9c389b3124e257427c8e5b056e1e1c27f805d05de06745db8a249cb7265c50c8593270e26cc30c8b3ba93a22fa27cc9971676286472d84f913b228d4538930f141513e650c82f509f228cc53a970d1412275c36592bc9cb7265c59d83112b9d13e617a89ff2b8e164c27c9111139d13e6ae3861906aa343451289b30d9622fc4ca84f9189d2cee59d82350142335e3c98cd69677265c59d8a71148a29d4b868a551412186426f90ad15712cee4cb82350f26028472d8b3b0f0a186448d91111ba2276259dc997014208d43c98e5b0b2653244db89531366334c499892712ba2cec3c38eb1147228d45008bb705b213fa758c7870b260d5415c82bf0582283c5058a050f7e156c8ae8323169a272c1f68165105a17e42d98ab09cb728b45238a411406292c1aa861915720ae419189b3136e26e46e8895d11ae22fc4a9884313a22edc27484eb05f238c463781650356068c4168f4f1d023e842fe4b3b8b2653244d988bf09be28146e88b3a932f28a411a88111d861e4c05087bb05ea0e2460e8997061e287c75889b91086285c605cfd31399265e11a88111d862c6c39b80a11aae150c3858c1d1dbe3ac4ae3839f132e0534226857c932f26cc4da88bf12e6237c26f8a571642296246fca471642292211ac235181628a46e194b91cb6265c18895c7144a459c4b288de9cb70bd41878e5b1431302e6058a289e973d2c4e04c0b846a208c05087bb0f2a302a6e1ca7914e2569453d4c0b846a52e49a18a2a846b287c11a8a28919b3a4418889e0846b370c605960f119a164c11a89fe919b2334528560f8f2a0c3c2bb901b8a8641242964e5b9456164c45689b910863f5c4e64dc38e8a287c51494891cb5366617c806b1b323fa2605cdc3143d237e52888df142923365168a4714060ae41c7857701be302c80d88d1119a1b5436b89bf1372583c730563f9cc23b1c4df4dc39b8658fa6b9d62d05da0bbc5fd8d729b8702846e1563f945259443a28e5aac5b01440908088ac2b0c443df5611856e1e1c57f82eca627424c28d4e5b9cb6) (ReplayFast.packedGroup 6 0x286450d967b14495a1617c89ccacf727347c08a1ea2fb29e452f8a911f02278259dcb3b142d42763158cef8dbe52f259dc8891432169467782b91456398c59d89c09eb7427453c4cef911259bc50c9671102217842ef879319de1e4c15c834f2cf6295401c89d322fa0e247ad567b89be0d3c15c972111a631444e64cef857229e44f08039069e3d6c39b8ceea923205c3409490ace319fc2ad8d56acdf285c50c8a1b09be42b450f566d89261372b32c7c32c323a3c53056458aae05a4307560f871e2a5ab02cc6b10aa20a444c806505ba0b8417b81aeabe71b7c40a872f09b61ddaaebc06d0b2a13faae0cea52b1a2b54794959580da13faac6c6cf03562cd28e7c4e1239d55461a7955090a71c9c42945318f2e14c285bcfcf216d53363ee94ccaa9f03ecaa751db860a476a56ec2cb15b956163779584a7d713849f5404d857a0132aabc7452b294bbe3cb92eeaaa7206c9e84f8b85f23e2aaa8c2f72aa5506e17c941a8a6314f429841f783ee00a27adc2f91eb5553e7139550a9c348244ff4b4b88222d2aa6cc2c52b19345e1628d16a6371a9498d4add845e2b72602c595180941ce162907283ab18940ea4657804e195aa31c2cb29b1511e3109446998315fc66053e78bb615d2026c4e50099342e39d8d0aa5bb4b7457a53d38572575a9b3c2c727a5422e131908a9ce318cc738535d8b9e2b8a7a0c4791e814d0e01b935ca1f711e487d51a387b6468a989cad518d62ac40ea8828a15b0ae42c990ad1a19489e63583e9105216ccae0521f97720fca7cac6cf00021e744d38843134a254c4cd8c151346261c4ce8b711f7e13ec2d9843d1f2a0e2c14d87570be60f0288bc38d02ba445a206c79d133a2354636819d05f6269c4218f4f134a254c4d18b0117a60ae41a78b3f00da01944cd901b081a295c5e08a592e4233cc56984e309ee4504416890715620f4426385f6881b4e7406e81a30d9a0fa46358717081a20a25e0c6e717813eee61f89a71086268c580899d05f60d3c5248dad19e62b4c2088fbaa27f05742f99312a23716cc832c15d0bf1075638c81d50cd5406e38c913f0cd53e1e38b8ab0911308d4513442980ca137c752939d034610a40108c6b122e22227bcc391223537862758c3f133a235463689a710862f4c1a782b905f63cfc9ce81a3191621ac4618de100e13d2601f821a9d57532470fc9b3171b571c45f4235814208d47c38e1f1d562e347a492bd0f2a150c3df857523ca4be41c1844a9e933e1c11a8e1f01423aac5c687951d56150c29687bf0aea4be47a483831ec602fc47b4f498f2a18ac3738f490f22015c0c682ce9d5720646cd4b8d9c3e3e1c11a80a11d564af47bc80a1046a387c75592bd20362e347c39065142e0efea6a8a1914361c5469289c7108627144a989c11386518c50f893309be16c47c791b50b2a146c20789cd02ca49540498a210c3222fc15f909310620a6c44f8855049a0efa832ca751472292ca308a5b13ba520c53f861902ca39844e089c5124e24cc45f89531d4a146c15f82c10bfa3654207882d244d3aae80d8b8d046a387c7c380a11d563cbc7a5956c9e5f18ac373865b0cba06741f392c120ca1c547975065945a28bc4e78a0100d60be45cf892d11ba487c7f54f2f8dce18ac32d83e722ca3494a6a89c11e5e249c4ff8b9f13993aae5c682351c3e3e1c0508eab1e965b5c83295b69d57406c5c68f8722ce571c50b94d522ca53347978eab13814b069558a38a57b18ac37384770cb9406e5c68a2a9e970c442ad87bf0f163de43738e298cb6197420193669c3f3e1c5c6823501424af440c8e1f1e961e542a38dc10a5a14a4188830f082e106471492c09e973e1c0508235171a387c7a58a2b2b22289480d8a171a4a26fc4b7830f18361e2c2ba844d1446396435b8da32919406e05082351f0e4af440c8e1f1ef3156c2ba92f926853d2e11a92bd10322e34ae38a2b27ce3e1c5c68a2b2b2234944df88d129aa3d2c5028f7913193d2e5c68f871456564469289c12b8e286426f95609c3f406c50b8b8d1f0e08d495e881929aa28aca668a25138e210ca7080a11e96206450f89cd1f52279c0e1830d2a9e1f4470f9090aa9f0bccb1685769e9728acac8954f1e955386a70901b8aee1e5480d54e1942e3e1c5c68edf1456564469289c11386289450c8a1b1442334c5f7893309be104420788bf057e0b044e68a23105a495435c889f15614f9e5198a2f2932583a7a5d3e72b8e285c8b294d51e9552ce2478702a8c734944e28953143e16c4a13c5f902ca27329f3ca5125f628fa992c2b9071e3d2e6928f4b1e5d4aae1c792aaa5f729844f18a1514f63e0454952bd9b3608d28a7c81724dd451e40b8f049f0f08d440b8d9a9e5f57cc5024b8dac0a08d24b5d5c7142e233650c89ff143e3e1c4e6441f910203aa11ac0a1046a25ac3ca88cd0a7e1ee43df881d083e0c34a70862b1b7a1e4220fc96b0f2a233429f852d046a02843dc881d0f7e518c9928b8d0c561e4402b82cf031a197c20f93e6971b0bd45c68311284d2e3651495c7171a591450b4b8d94a2285451f89e32a1e4af2466d66d12d61e5411a80a1119a47945c687b50a523cbc97d85751ec636f420c8c111acd3cbe51480a1046a25ac3ca966d171a1ed48a38811119a0c3c17a8f2ea28f4914aab4f2f9432285c5158a1f0b26)) (q (ReplayFast.packedGroup 6 0xe451493150d6e30ea605c59316e22e4c925915c963b070c8f9827e88ef1b9c23b9687257909fe106820904fe077a3d8c6b90e1a2bcc4b9889f1f262222191c323144d0efe3158eea8647285c19186210c321e143c182350b4a1ec41df8b1d181633bc5108679257a2a34ade9561138133be11a8e4d0b4a286467786210f0a185ca6a8cf514f629cc53c8e6109ea26fa605c235142a280c60589131236283433c93251e5d2c7611a85a50bbe178458e8de51016361c6e98ede9bcb08d42d28a1b1432287c67aca2916db1894311861906aa164c3e589b3136e249c499895322ba32cc7a985f7007a43b47654b1d8f26188430b8a051406282448d8a0d0072099c58e8a1310165a5a58ec6250f060d542c987cb136626dc493893312a632cc7a9851b223600f484943bf846a16941df8b1d28e62db450c4cefacca297a5b6c61916da287c33990a314512db65418a8516da29c258eca031816451c48d43bf846a177c2f086212cde185c01c8cef14450c8e50b8a1b143e387c3d8823514322c741918de519ea53542d283bf0cf2289451595691382271c49988431f1e0244a60830f0ab644448f9878b1d5e01d403f8eab001d3abe3fe80d706fa4292755cb991b7d0efe70f87b1046a286458e83231bca33d4a6a8e4d144228944f38eab077e0c3c75786b715fa1e3c3198631180625fa757d5e114553aae5158b471445387e3d8823514322c741918de51c3e0c3411a8e4b0cf2070c8f981df040a468415882eb04ba1e3c8384e1f8f6208d450c8b1d0646289499283bf877e28aa6f2c4df0b4a2854ae38eaf2e0933d61918cf504690c8e58e82350b4a1e4c191880b1436287c4ff8d871ba6333c5128a231442279c35c870d09be24d4662840f130a262c4ae88bf12a6320432082c11e06462a667c30d1bc90c8e11a8793163a16941914b8d96e22e4c66788e49677164c26f88ad136626dc4938933117e254c8ae8cb31ebe0b0415f8f030bf220a40b2886b00dd0c8e5148b3b13fe588c50d8a1f144a2e341878c1b14421b2c9c38355189e26cc4db89b906460fbc4a9884328012cee50d84df16762efc2ad8a1f2ca22e364e690b911592cee59d8a08963b08d42d28b1d19ea51cc50a8a052e0a137c5c64cf58b4a28a451596511d1d302e50a8a091426164c9734b1d963a51cc4ff4b1d846a20443c996710cfe1eec17a8a290bbe17844088793163a4aac01c4b1d87122c741cf828118161adc3bc4c0ba1ba26e44218c0b143d2cee2c98eaa911347f464084548f63289c27cc8890b4a1ec42e885cd0b9e33d43c284f90072186431086230c4a28d451b8f3b147a28fc5168e1f14721c543f089c1137e235c5c98b3a9e7720647794b3b86ca2adc9338c531f9a1224b0244f98b9e169416884f910321f5c3e9834d04c60dfc09387850c3218847ad8f3b1032353c59d86e714452ceeaae87e71382400c46b8de716753d6e6d686e7148d3cee54286e71519266642c88bb030913e630c855f0b4a17b42e784f905a20e043c286170b9a17442aa8f5b1456398480189c1137e1a1446b8b9311a23cec303899925820d3c62889e106224d2a960c35b21ba1adc32d865d08060fe40ce81c1036e0b84014800f00ba45f607a812a9333189431186190f0a0b4454195af14fe26641ad92651fb6166cb024f3b91ae1a142aa87c11bce0bd48be8a1b14520d6c79d89cca2fb2a0c1ad8b3a9eb7188430c8f5b2cde420435b86df262a2a2a840cc3b00713d6e01c8a85151a387e36f8c3a9a0f1a04a614cf591121ec42e785cd0ba2169467a9499007228fc1688e1f10321f4c3eb826306fe049c35b8819147e15546a78615147213146834e1f85a2387c51c87150fc22e365c689c09c3f28f41688c3b0d6e387c55b4cf591121ec42e785a519ea20643e987d704c60d34168837f024e04a47ad8a19057242047c184df28c21c543f3900313824cc446b8c5113a5459696d87b8a1030ae447289bf210228aa870c3130f814206a6a90e114493d6e40c87d705a21f4c131837f024e353e2aa908099eb22243d885cf0b4a0ae42f6855f09f233d45308a5f1d1e0e3c1a7859b0b3a39844e089bf11ae22fc5c988d109ca138c27b8fdb06520b8442a8179106133d626f963f145530ee40e867f09b630ea59dcc5113b113e615c8a51149e0d3c747838f262a398424489bf1726234427c47b191122cec50b967b1c96188430c86170b4a0b446a78e4d12261ec4b328a5714b2297c33d89978dce2f048cd86ae8f6359ec1688d4f12261e0c8b286210c321e143d8932505a2244c97d9167258219ec7978a731f0256b23d8c2d11226459430c85a5264a1e14168917d0f6233d44cb4d4facf618646a79147229e3b7a6a7c2d122ca244c340932505a2459c6a78f5aa2cb28b4489932522c959ee2f085df2cf6202c3c986210c2e00e4b378a232d2f1b9c39d94bd100559ee50c85a5142e286c5148619143e33d63c182d10b26532467a89b3124e24cc764851aacdf18645104cef8f2633bc955555198c2278a955c8110e6e200a59dca1711122cec50c82d12aa2244c95593258ab6005c34284bd0bd6054c0a48dd8a5570b4497d92ab0e2a4c92aa8c889167659bc2ef85e12cf655443c98a2910163e12aa8c7931452202c5128de7057200e451089e72aa23da41c486b910061cec511567b9676) (ReplayFast.packedGroup 6 0x3e7e6f28a0e9e971784775c39d100938ce3c995a51452287c49384df0b264d8a713c18903bd33fe3158b2d1c4e38ca62dc80b277d199e36884c90b2e1d3c6d29190805f27fc0178a208b2b2164635897910521b7415e8b4889f716540b0c1610bf1093e4e0898512a2093c2fe402f805e286a1d9c15d0bf9093e3f483b30ead00be50f8f4b1432093c01784fb0cce16c438a8c051e5e279c17b82a319fd199e4fe82f7054633fc4788951130a199c2d785b318b61c645588eeb0d9a1b3c3a38f291f175a9c56a4eeb85460bdc30c84df19c235544ac89610bde17cc422884107860b5c6594c5b85460bdc41587570d6e17cc1e1834d0fb1199e17b82a319fe25440d484df180a316c38c87170cce3384803958d0e8e2b548eb85fc8ccf25644b18c151162146c33381e898b7301417b82a319fe26140d4861909be20ac7a18757126a1b3c263840f15aa31ac4248c5b115224c44b38f7703de3d4c55880950025316e4728c8f18b533fe0d484df12ba249c45588d7200e461cae081ef00d649f227dca191e963bac127802f09f628ac2d88715180a3cba27dccff1302078427d89cc99ff334c30c95570cd2102c7c585b119a61864334840f09be249caeb8cfe9f17257434281e10c322a3427d86b913c618fc00b855b25c13d2e7758a2493031a149928f4a9057419c670424f944227fc017879b0646202c3e981350d6e3bac2af8a1f049e286a27dc92710fa235c7c5424f94323b7c18d84fb11e225444b88985144a202c415824f1f3e131c26484df0bea17bc2ca87d7069a26043868751126a0a84207802110b2245c45d84550d2a09c4335896717a60a6c10c800101b926064fa82f72485093e3c9911b261a26041b08363049d3e7e6aa874f0e1a27d24c0cceb05420a6c1518f9f13e920ae40589810b2216543eb834d10553e863868c7985361d42415c1e10f261a146f387bb05ea33ac150829b139a01ac0b28e3115aa21247d080150bfa288c05b882b10f6025460a8f5293031e4c6f3911b18f224a4579889f2b1a41040b289810bfd41064ed8f9f8e1a20ac3a74c7998c2276c38687510e9e0a8414d882a89f73b7c4ae892711ae137caeb880b0f2618fc3208c7909f61f5c1a68f9f01ba0af47e0d30d05b93e7e34287bb05ea0b7415e8ac898f33e6c564498182ca446c2fc8e810b4a0d8c9188804805f3bac3cd8323005e28145018a091416284c5078965142a43145078593141a557c8d88fc104d100be775802f1b86260452f8a4f2b623e7c5414c1398a6307c64a402f9dd61e6c191831b0abe00bc52f8a79149e2a0c54884df0c32431454594d318f21c344b889851e861d443a782a10536131c41585b3180a24d442c8021081e22ec48b84550d2a086413880010cd6304c06e482b898e1c3430c84df15623a0445a88f500da3014aeb882b1e82248c34a8b3704e22b4a719c03919270e748f04c7999a6235c43e892712ba2a0c548861914f22a2c63c8d1d19e60f9c4fd8f8b08161a144f0855b208100be775879b0646157c50c90a314ae29c4a348a7f09be0d948628e3314fa46446a889b3005e324a862cabd1a1500be53f8a7d2b1e26d44db897312a6446c0174d0b961e478401c8b2d9a160b3407f911c805f24cc76f8b2d117e00bc2d782bb2189428e7758a190f26289436590a324e14b0601985e1227e54f2851c6cb12ba186431f8bb7124e428c52a84df117e20e415e8ac90b3a32ca851c6cb12ba3384493916b214627b44e992ab8ab6492e3429614a147164c493895d09be575c7cd90a2a3c300cc2f080fd15ea53c4007913f88da53d2685c73b045a342c318846d0d6910ce30c866b086642e2862c51b1f7e424a85cc6190cd23d0c20783f09f3f2a4426f8619153252146028935081e33fa797c61909be24d42088951130a27048da8f79232e344642e8f9f18d533fe30c87e1138225744939051117e563475291e09303370c4c0960d0b263444a36955d19fe314a688cf2f2e7526066e18a511f062a14549859306ca1b2c3e789b312ba249c6888981176d2cb653f8a7d1c662cb472c50a38d96037282dc5e12cad3bae3cd83231dd63d6e40b91ca9dd727fc5148a1b14323bac51584df1eb629c4a369469124a314c4ec89b3136e249c499895322ba146c2fb83e70cfe156c7e94f5b9e5e287a79dc7e50fc20e243858e829e5f16c42c984df18a626cc4d689b7124e24cc8288b6312a63e6c7bc85f7227e17e26e8c67f1ba13bae3cd83231d5f1e4c6f2d1ed102235049c88de49d5721145a489ad28f9379640891ed299e3b0a6e9c5550cf21f02677d73b14ad2666b068a5089eb285c4ff8cef09ea1d0e40c8dd289eb3abc75582351bca28642e786210b9a3bac51494d50b4a39844df88d117261e147ed8617115a43741aa926709ea166c194874304ce2662775d64715153abe75582350b4a37942e785cd1432286c757862b09be39844df8b93144a239451482c1057e22b486e92671f9e19e42cd86b710aa196caa0883107ce1134b964eaf9cc226fc5c990c514513aae11a85cd0ce6387e40e855509b61f048f292049bcb08d42e78a2a99eb155449d4cef93fe08d42e785a519de51cc40c87d30fae361c35b8d9f212212542498a2b2b222894a6a8a211a72416c2aa840b13ce4cdc82c4cef846a173c9d782350b9e17342e885a51456))) (q (q (ReplayFast.packedGroup 6 0x2b6a708c79b064600bc37a8cff1c22370c117819d036a06e4b73934f0d6e123c593870b1c9a15e407e911f1b960d3451487c9136626b44ae8b63192a2cd45424e11845e002416283751b8a4d9c1a480f7157e5934abd96e699ff1e6c191802f058a33fc8858e1105d60bc4187962d06922eec1169351074d38468fa837108ca384400780ff1cd215f48aa9540a2171e6c19182c522160724b5c826104be55ec1a1510b8f360c8c16281bf1c22003c07f8e6915b645542f595411c32428e23291f49cd32c543844e1188da35043848495248a3c446d9ce690bd535062368c1899ff0b141ba8d8719fe0bac3d5879099ff0b1467f81c904c255ec7084cff837e07de47386ed03ed304e2f0953c90f31bcc6d146f58dea1e6c191802f10f2304c67f86790c5e18b43cd8323005e47046a08db3061e419c013921315ea12e42384db38c5a1e6c191942f23ee01d457a84031cca198c24991de9a8303fc3c982c5061a36cc57a85df0bc21fdc01c834b04fa0a141024cff982618bc3cd8323005e1bd443c91c1038a1e4c3cd8323058a03fc57a94d90bc20ba402d9111014d304e3cd8323005e596437a4bb1804a008c38248798f2634d237ac79b064600bc1628879182619cc6a08cff176218bc8e080ff20ce41e437a81c506e24d44ac48dc8a0cf0b1457a80ff1cce5364173805a97633e7c5d8800d037a2cac012837301ee4d3c5dd8229074e00d423894be97633e7c5d88eaa9f3f008c0e28b2a9d5747d401480f729b133fe6a0802f10f2304c339879b064647cc7558bb10c5a33fc20184d70386477c732953c9d570b148fa91f705da0714b1694d897631bcc5d84d4198261e6c191802f173e1bcc339830f23e62ec43c591109a2b2e344df4bb18cb612345d84cffa3ee316e37984031ae9304e43c879b064600bc3a682c51046304c5158c5b148a292c52489eb149e16c435d8ccb85462e8a62dcc5b143d304e186898b0f16304a62dc5b11cba26fc5c98a292ae63212609c6790f7521e63cd8323005e0b1431588790ce6379436f90d50cba06f460996d523ea4e9c1d38e192a79304e2328bb187fa5a0a43cc02f0f360c8c315874d10f12e7e187898095a318ac37484651831262e33d830d2719260616291f523ee0bb40e2807f005121e65148a19143e28ac2c984df0b6255a433c924c8e9b316c333874c8eab54ac331474d86ea239c5cc86fb0dfa03dc9a78ba720e608a457b83a68ccf1b9c47345f58cc2023432e402f805e286a1e6c2bb1d9500f61dd83c1069a17d43aa87d8805f287c3cd8323005e00f41e6870b1432199c514874d10f2177c2f0803923da289243ccb1b14491d364ff870d0b26137c885892722ba45ac7cd83e70e9a18ac511474da21624cc49387170e321e4c3a6851d0a3e16cc849936302ea19e4ad28efe8e9b0d946b0815d223604f44a789571726210c91d91908ccf286401e866714561ca439589ff0b62164c6298ccb136626dc493893312a63e6c7c7911b1ac1199e3cd8323005e00f451483cda28e316c3338a93079a5642333cc5b2aae0f36373862b0cf207b632d8403278500f601e8a1e816f41e411940998d6e254447885f50fb20d343a6403d93fe00bc50c803d138226cc3cd83231826316c8948a28807b27fc50f8a19007a00bc3338637016e137c49395d719a6218c45589e701320bdc1518f9d0b2207b41e68ad10a01218e2079680879b211c6358013034a07ba0f6ccd311ae18dc1e683f310c6240c15e8ee10041026666989e71f3a0a8c17b84df1266249c455863709fa3e6c1e6898b105220cc0ae884710f2004c04c81ed231e3c2205bc92719a621f403582f902ca31840598b9f016e164404983cd17623e747654667805e286401e87450cce33fc68a83110cf6334c4998a2b1302005c2ad8f8f144602446468dd925e6073c01993fe9a2b208c6f34cff83c2334c43e89270c6e273403582f902ca31845cf80b70b220f345d8c01517620fca333c66713fd262e41488fd1d96487c2648d151315199e3cd8323005e316c514803d005e28643338a1e8edb1adc35d8cff14e5199e49385931f364574669876d0cce0f34431c6371d963e744f343cd881e0f34334476d8f26137cad280c1924e4d8a01eccd31266249c50c84df005e1e6c191831b0eda03046a08a09141e28544f28673228e16c47c78f9d1426146c2c9915d192a103c65983e7249a00f46f28617106a218c7554d41943e2864060802f1a82419c5144d418b2635026f2c673077d35061b287cb135a2d8c609cc95145503063cd83230f263e7c3cd8323005e316c3b68a19182635040608a1e9a8359c454840c1924e45741f38a250f2619cc6ab88111a821eec6f2878f0c5a18bc00780ff0181379632f865b1dfe24543808b0f059603dc1a54c138f360c8c01787930eda28646098de514e938ce82d80389827316c514879319a6249c2c9916b22ba3e6c4ee89c907ce19cc8f688111f3a0efc6a089db00721884a23812d2d351db64938a19005e38cc6098a09141e28548a385b11426164c8ae8c9507ce27143b68953208333244e54c139c6600bc50c8c13143e4104833d14714494106514892722ba0f9c3b6c67b2b4a156c6f380170f16208c225876d0cb5304e50c8e33005e28948a38a1f124e28a42c9916b1826278a719ca19005e1e6c1918c5b1c65) (ReplayFast.packedGroup 6 0x4a1c1c98e80811700bc2a1808b104626ac017874d29a6370c4cc8e6914522bac3ca852d11ee28843ca93e31a1d39a60458823005e1e546a8474d8116208c01787951ec9022e4d5802f0f2a022cb8b85431356022c01787950e9a35042d285dd014614bc2058a211b9328ac6d9d5911cba27046698bec9a8323dc29643dd888e0f749744cd599aa32623a6c9ab011600bc3a68a2b0f2a37245ce82c506ea35046d982ea9b930c3c5cecb9d144135061ba8e3c9a1f2e7450a8a9313fa2a34aab9424973b564449dc9ff14462894a1289e68e9b00bc291c3110d0a370219cd45d141d023e5108a230d722892045c08b06722862045c08b0c5e18b43c7874d135600bc2a3800f01fe2bd490985d90a4611c402d8025011d0ce6045874d135600bc3ca8b9d06720c4c49d43398f2a18b4317800f01fe0ce42ec878f013a016c71b86790192484c6b392f91ec5332e094808e973b00bc3ca89ab011618b4317800f067217642d2878f0e9a38d41889213235603fc3ec8379011e016c0488a2b1cba270443e80b393fe287c05989cc8673318c296408b805e150c045802f0f2a1e4416682cb13562e742d287950f220b34165800f06721adc51583fd9446289466589e686730ff419c87d908c24f025cec795001e14a41ef8574811700bc3a6854301150ff632d87d907fa4f02045c67b0f2a1e4416682cb1c6a1ee4007831101162d142ee8171014614bc1ec865b17321f448f14b458a5214b41ef90490af926ae50c8b45005e26ac3e18dc30b26343c3188633001e28ac57a80ff173a16942ee8dc900720d34b934d0f968a26ac3e1802f0f2a343c6a08e5fa5a2003a6a0cb4513561f0c6e18d410d6e4914575ca2b0b4a2baa687d4e301fe2e746878af49b933404ab44d1584c60e1a687c5dd007208b4a5e91e904c639a2575cc85251e26b24d5c02f1452343c3c789ab01fe34545ce834925922baa6c5c5431aa31a143dc4135826a1f4a68ad18f2781343e3ca879119ff0b2c166800f08da03648448abe968b00bc3ca8c11059a0b2c007846d0c563064324857a95cb1b9c9e148df87fa196a3d8cae519651bd64938c608c9303dc84d41838386521a017ca1b005e286204dd693137d00be3d8879b06463abc46f86f5005e1ec4a39874501361e6c19182c50636157c51484df1dbe287c0c1830f1442164c5a286490f8e26cc4d6895d124e2d8c8ae8ea519660fb40208cff13fa278c034918899ff32dc5114b458d82288a46fc6f5005e1ec4a39809b1dbe1e6c19182c519362d145228a4714a23bf45248a4f0b6232543609323138226fc2cb859912ba2e4c4b787c9253a237c1a68855290e24040ce90570c89326e3c988111b152d1601787b128e6026c18686f50e8a1e6c19182c50636157c50f81839dbe326c0c18a290b261f1c4d9895d124e32cc02e8d0f05dd219622a8f411689060e64d818314e61b0453c41839936137c76f82d10306397c36a86d70b2616c45c691951262253c7bc96cd0a35060e26f8a99290a2a2c7ee8b4b0fc22d2436286c3138226fc4e2893312de254c7c7851b1e06011c207885518d62194486818318e5326e26f8edf14e22a1454190b50b26345464a47b19432026c37a879b064600bc64d8dc90abe287c5128a2129a628a426f8cff14461c346898d51202626d44db83ed098e1ec44a9911aa30f552c921515593e62a0ca038a7c9c231c345114dc986ea352640587d69937026c37a8c9b1b91333ea458a90993728ac37a8ccf005e1e6c1918375143e026c51080091dbe0b1447386b71b3e59340ce818b1b8a0e2464d8d48999f026c37a8ccf1b93534c6e189991452164c3e389ad16c628ac2d8956899ff164c5144ccf81361bd43cd8323005e0b141ba8ccf19a2372467f4d498b6235226e4c09b0dea333c31a879b064600bc1ba82c5061a521c17681bf29b25a2c992962c999f1e6c191802f06ea026c1628ccf01fe47a43c894d920e6094c3ea87ab05d5333e3cd8323005e0dd404d86f5058a333c67fccff01ee59346d9c1c904c2239a6a4d5910fd133fe16294d90692009c01196b92961333e3cd832306ea0b14a4381bf1d5653644738495091e03f42ba8db3001d026e3cd8323005e333c67f8eaf013533fe1628633045e33fca278731007203f41a496e923e9026e017879b06460b1404d878b2e061e9c725879b064600bc162809b0f165c0c6e487a702aa352490947a781fe2bac851857c813700bc66786f50f360c8c1628cff22aa1e9c07f8dc91c22026c8eb918726a22eea8ebd1f7231f11949094af189be2bc28aac79b064600bc6678cff058a0c34b7087a71b924554a4391f70dc61194ab7515581fe0b1404d915505d2386456d515581fe016c7338af4813701d404d805a8f4f1e6c191802f199e33fc3d3800e99ff1ccc116944e8f4f11b40178ccf0f360c8c7888039074e1e9c01296d4999f333c3cd90c50645333e37a879b064600bc1628cff0f1618c431981f71b86208c007899901fe333c9f18a291c22164c8aa918715d62eec7258e19074d461e07f82c523ea0b9c232805b1cce15f28aad42f23ee01742328cb30afa248c2d28b63221755a45154e11ad72072412f91e883ef0dd40fb8e05001d33fe37a879b064600bc1628cff045e38440cd910b03ba0a2c1468bfca2171e6c19182c5290e0dc41b98ae11c9a)) (q (ReplayFast.packedGroup 6 0x2e4c4c387c906ca4cb45074abb95062a44509882b13f50cee017833b0af20cec55d93ae8c13155434280171ae60c44902860924152aee19d802f103204d46f38b9d145515e69d7855510321f5c1bc93c109aa416219dc02f0aaa19e46dd833b1bb600648708579006e48143028af5157515e66ed802f1b7619e42bc81dd0f9e00e42e68af522a915e62bc802e9bb70cec0178dbb0cf2376c01980a723560b3407f805b19963d928d5d1c1006600dc8d5800f03b206dca3151ab87f2196c64386b72d1616945159569145226fc5c9918f956e27fa6edc02f1b7619e42bc87cf0072173457a91c1231e46ac0db8bb12342197c6ed84032cf200a28d5cd83231d46865d88d14a31f543455a45798c0e00e42e685788c0f17443a6433b805e36ec33c86070f9e463c01b91a11576002c16680ff1eca41e41a58387004a11c419d4abba3823bfc165822906860d2c55d80f71a2a19728d0c0370c5608b48d0828d23563bfc5ffc2cd17fd46ae8d58dca9dff543477f51a1845a18ac5fe82cd234146ae1658abb28c54686116862b1d061ad4a828efea31f19e46dd87cf03ba00e42e68af522aa15e62358578a2ab47048d091ab22aa0fe42018659231e003a8aac65f1dfe24548aa51ab8cb619741fc891528b546868d0865f0cb62ec4a8a51a187f2100c8f7800f157619748c7d6790e092aee48a8aba8c0f19e40178555002e35cc188918f0066482c3038af50152528a8c7d3ff03be06dc6ed91a10419459e107829086770cec2bd515585960d0a8a7c2c517760d0c07b80ff2d72593289fc34d1bab37543f251218f1a1e2c1168bfca2270984a5850b58f9e0e9a851c25b0691073613081cca1130a043bf44f995ea08a410f937c89eb13e427a5013946a28fc51c896514793f669d78f5b903204d2757d573156d36ee40c93be95bf321c56f865a8c9327744b289d88af3491457a95770c9215e26bac1c5296133563758ada992345441de4c878cbe098432d47cf81fa321a3a6c74d01fa2bd4a78800e8e9b00cc01a913e8a470c4471a40a390321f5c3e983792782124c58986110c1659742ac816c805f00bc3ca808b0bb608d42a1957d0a5a102c20c841725c6202c408874d00720e6c59686f715ea1c2c00782cb1f1e4dc4a69834d0146148c43e8bed12ce2e4c51487cf20fe4c0a62dca29144a279cb288dba90fb534c8aa8a7e8e9b00d457d839d23c250da1eeca930d962a12172d349142902fe01280230e11022e05f82350b4a022c01782e528e619fc4668a2b1432398c4e28953137e2e4c5148a1f0b265cfc0b28fd885cb00bc05f82350bb21694045879507ba205c17287d70fa636445e881230af6474423843dd87ba55b431ac68113550f7698794ef143e398c4df8b9329125322172d14f011502fe045867f005e150c3ca8f5b0f7e02fc16291e5061e1e4417283dd0832105c2928d412e2e28a431a85a50bba00e40c7874d069a47d426b8f6307ce3abc5468c9115091d36162964d01ee3d92292c2c50f22336400780ff0f4e1774292803900b60b9c7b242e5861e0b142a187951c8e18b46a0800f0bb2177407f80391eca47d41728c5a817f022c01785430f2a19fc3df8f5b0e9a0c4c43e8d751452287c51580bf0b4a57644df8b9319aa286205fc5430f2a19fc3df92f70a5a14a405f8419082e3d8c26b84710ae935d67ad867f0a861e5472f85d90bba35d47c7800f0c5a3fbe1fc8efe9f1f18bc9684d75859a03fc04e803900b601cc3808f652a2a484c6b38d749ecb5c8c1a44e5f8a5a14a404e84172382397a43ec02f0a861e54045867f0f7e1d341898f5b10fa33647c785a50bb217747f7800f14563d945144fef8c6211b4a29873322413e3e97b852d2d1e33ea141c7810eee0a0c1574b45a1461ac23a6ca2b168a00bc3ca808b0d02150c5b789ab1796205c3a64b45805e1e5404586810a8626ac66c8bcb102e28a45a285a50bb217746e38f65a9c60b3407f803907120a1c1a487e5069a26fc5c991129b8f003c0518dc6968b2d14a9e4eaf9cd2584c4d64e698f961f2498186c128d12fc62c98bf099b30b2c7f74bf1939a27fc5f88c5299ab164c3e38c5328fa1b04505474d9a8216943a695d890fb1e546f28c1107f247ba3a6c9c1143e249c5148a19139a45ac4ff44fb98a627fa045ca2b10fa13ec3a68019005e022c11a85dd0bb216943ca956d144a285c1c78a2112ca34e4514840b0a8614bc24880a326e6310c004879112fe33443d98d8689f728ac43e874d003200bc04582350bba17642d287952ad2270c4e289c7130e254c4218cd9144a150c71b867905ea1ee441192bd09f60e3c511849108163352248c449088e124426e44fb8e2a28b401c8a3304ce13ea687c2a313cd33661898e368e9b28ac017854710fa022c11a85a50f2a3364ab6830f0f7e2894ab489c119a62574510874d14461ae41fe474d9c9228845f786190e993366045887d005e1e54888956c919b0c3c6e0487d811608d42d2802f0f2a150c5df8523144a28acab489c110fa334c4668cd922cd2336045802f0a861e545df8523145638dc17a88cc99b328645f7840b0a5e02440594aeb946629144eb8a09069e3142466d5c7142e0e3c46649ab8622370247bc619166a190c35b83e726d51d36205852f013a003c66c894889f727a44e782a3198a3ea40b284fb0eae) (ReplayFast.packedGroup 6 0x4e3c02e8a23144232c4427819d03c24eda427d3db0f4a269443f899d17a639441f88903109e005600a8cb9943e32e44e651558bc2177c97b92fb08e24f049099154a5f71004247969f0af54bde00583f7234d2b6e3e78adaa5e749142ba857708ca03c470a8f6ea5d320ec51452e7838a3cb2972c0fb0af94b4664588e4a5934acc35b86ad248a15dc2328f6ea58352e440352bb8dde59f293ec6b724e31e74921c99d17a644f4510523b965a2ba2918c39f2bcd48760298a26a3d30ab40df820ca3c718bc0dd865ca3c32e6401487d904be19728ebd1c115bd4746b39899ca39b0bec95d4aa7954e1e728d5c79d0ece2672665d153199545568a7800ea2a703dc0948f6515d1453e165803904522c3c1a1514d86164e32889cce3233e53dc72b50dfacd62672867cedf0f3a26744d18bd3160218fc53f8ad314f93fd64ce89a71726210cb9f94c914f228f47fa8a12a1872a0c50990cd13f542d62ba80370066359c1a0508fa9a62e4c4b7908929ba3634590914ca1132a4454591fd1505420690e8a82a0db437451a89e920de2802833d5df14653f6635c91429cb701f472d4f8d951e29fc5438a0f219e27da606cc0d12ed3d9eafe85749e97058c1de4e5b858a48541b8825306912e6e7a5920a9393420c248485b85ee2722029c053101628a479a8e5b00a62044405879310b62e6a43ed4eb10f92e6e2a78b9b0a120f9c4ff8a212cea288a5cdd4d3058a35143c88a250a9e2e6a609c95d176d2e6e51089e714461c345cd898319892e6e5e9906c90b733646098b2d173600e431885df0e72216a7a5d6cf02dd304e01a92c097372cb4609800f007203fc5cd4eff8346322a739d4a7073e2f849724e5b80a620444058f3514522b9c50b854f1442186486e89b312ba41aa717c6cb144138466aa89e69a8b153c5df40538f2633440294ae7a03e28821fdcd4513fd014e3c9805307f62cb47a58ae722a600e2573cb2d1e96384457388009c231ce458743fb80a61e4ca52879307f64f646ce89ff14520e245a78a2514421b2ca3343fb80a61e4ca5280530f2639246ce93d90a9e1ee405087ff0a1214341fd950092932524702c527001d376e86e9191140135d62a990c29aa30c34b7d4053a7b2014a67ace111449014e3c980530aa633d4680d08f0a1133d62a987b91f0a5682029c79300a601642a78b4f2b421ee25d8d1b3068d01661ea87d7211e46cc28840538f262ec43c8805300b2332a668c54f1aa1332eb0b851097631e4c6688b4f8cf22d3a5cdc5df17352e7640c87b8968b5d040b74b33874e02da58fcb1324252b46019800f059a02da55dcd010fc1181650d95310a3502de05b834a8c03180430287b88c27184c525493b94a2554453047cf844e1b9435747a79ece2a123bec0251c5d1d5611183488e7b589c49d4707806e00d4ad385748c271c3c52442359f1a29ea0f6c57701ee2e640f640a388064f02017c0a3005e173c11a90df10261554304cb0f0c0f133c3054579861e2cca19fc57d01fe0cfcaad44f5903a1a046b940a3805e07f49c580a286770b2c91683430696096c73940a3805e07f42e5823501464ebc2e5853f0f2a397c6a041fd805e1e6c0fe84f4866b19244f041fd805e155419a881d0cfe136c19d81fd1c3e173472d433b8c0e17440a3861283fb0cec0178555066a19fc40e87b90f1a1f049d984db0c1252742e685d1240a15e433f81fd00721dfc3c082890e0e34541a14609903a52742e685d121021c0407b8d4f024e0d1219dc02f066a19fc40e84db067652742e88607a23e42241d3433b805e155419a867f103a1f0426d8607293a1734902833b0af343840678d4e867719fc0fe80390e661dfa19ac02f066a0cec9d7881907fb0dd43eb433b866a182419d802f1b761cf45d883fd23ea1c146ba825723d10ff601783350af2182419d873d0d6e28ac24785750b4a0ff239ec679058a2e743c5862f2382444467a80ff20ce0dc40e28f650ea90cee0178f5b0e7a0cec3be91f50e12008c70291128efb1194b2e9213223e0e9c59382870ef90cee162833b0c6618c400780ff0f4e17342e88039223e0a1c5a28f648e7b18ac568833b0dd64d3c11686a52cba0e9a304c579066a18248a78375275d18262bc8335005e155433c8dbb0c121cf43e7878b173a2c7c26a84030896006455d8a2a963f0b148fa8b1f0e092e7632e865b037a07142018eaa957756443e7878b0cf200bc5cf830f004a009c20191f3056a2b7c32d81db0aea1adc2d293cb0fc20a444df820f12de2aec58ad23d150d2aeeac887e1137e270c4c3896f247a3d623e7c2c5005e444467a9587001203fc83c90668c132b44b6a4579866a0b1401785550d0a2efc186878b0f82262c40c93ae867752f4abd83a70ba22b6a19ac02f06760e243e785790c122e7419a8abb14550cd640c87d70fa64f0419a8b14973b00bc3e78fd88af31f3c2bc802e8f9f0cec1c4802f0aaa19e46dd8ccb145228ac6ed95e3137e1f3c5c983a7006e0a1cab987c9069a47a48e08eff001a536c20e8b9d037603dc01484d5080611026edc62b071242d41478287297a1ad435b86eb213611b407b8b9d069a4fd46ea4ccb805e36ec33c833b0c121f3c1d380a7050e46ac16680ff23d2332c02d4b9da39a3d92304c555002e0c44a1e83a7006e182255dd4d32b222aec3f189bf1386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5af400a41f194222a54a7394d7132900560298a2703e210141e580150566100411e83e71dbe534c2ba844d0f3a26745e9896f2b1508f6af685770aea568c3fc41f180a607c400a83cb06822c8c32241f1856620f416880150796014c2bb83410aea149c85a812d089a07c43c5878d174a3b7c9ed87a5133a25bc5108a23011e21346588699033a083c11e81e128fe4edca9d9090847b1a6413a8179047a06b4390885d112921364ce896f1442288c30d86908567014c51382b3080a0f9c02995bb144228948db8a228c8b50dc57642b3879606ea0f8d437029a20220ddd25b1ec100561e580150c8a101457a82c50aea15dc28880fd03e2009c1b88237037645b20f8ca9b091e5a240de91d8802b487432283cb002a213437f840123ea0fdc16280530aea54b49128ab508e212ec11181b91ac609948fb878b03e20aca426c645002a10048fa83e7058a0f2c47392250d6e098454f92430f4908de1cd971e802b005437f80530796191441e82c50aea15dc29392f901fa21340138371156a569c007823708e2088c0dc8d63096e47dc132878b23be07c60f895f4956b13e489a484d8aee03f42ba92f90a221a3c41e82c500a62a6c22e957923be5a24587803903b206d427c819b104e1e2c402401580a60f2c322883d058a3b7c168857706ea239c288857501fa4f6c35b94b304ae098402e87a504720d0c9db89a50736078443f95a7144238146588175035a226c42680148c8b0f2c3228405162d06ee01b840523822ad464381bb04460b2ca3c46458c8a487258bc57715ea03dc8d34aed904e201a43ecbc525ed19161e5857701ee15d457a8053234e0f9ca9692251ace4fbc11182cb006e2bb46b194d30f161914afa81cf219d1916a6982cb1dbe430c746947f133a06745e9864510f92bb657a857701ee469c76f83e722aa4f0454e87d90f3e1adc88943cba43a0f2c2028fb30a2215445768ce3162e4cac22693db144a28a43d28a230c421aec98f4b1787962bb41628ce31f66154420285272c0614442f085df00720e6c8e08d3f0ae60d141a582e9162e198269fc2c5144653444ce8b93145228941cd8dfb069a453c1a1800f041e3b9c205944899c7101429391c117492bb61e584050a223ecc2a88ea70af611346718aed1b1e422484786bb0f3a188498f4aed87962ba46718053104e10142888fb30aa23a9c1cd884f0512200c576812920f5338e1e584050a223ecc2a88ea70af6177ca1f87ef19c6351c238800b1a7d423e5068d4d146d42265078d4d1471351e37d934899c7289451183cb287e1fdc202884f041e14447d985511d4e15ec3f7844d19c60b343c8861729a226744b7870d0d35338e1e58fb30aa210142888ea70af61134a1f87f7109e083c8d987d90d6e338a5d8cbb129a1338e54e87a5133a25bc38686969763269443f8a9d0cfa082c0088cb8909f2ffc5d847f9a91a367c3818d4719950f5624b91f4879748742f085df0072213c3fc85e10bbe0f2c1ea83f708023cac2bd8ce3001e0b1c3c8818f16223bfe8fa914e87ab0f2c42787f307aa1e744ce87ff0e16157c2888eff265611348474eff858a4c921e5c84f05121fcc1ea87ff0e16176c279855f1dfe2ffc1e54eff909e3b7c3f983d50e1617842ef85db09e6157c77f83e707ee003c1e5914f069a42244ce92f7953a1e7a844d4d317a62e4c31f94a925ee29f4ac78a7e9dff213c3f983d50e16176c279855f1dfe0f2e76f83cb0f3a537c4ce89a3090a2c0433483c707e223f4486908921f7128c87d508992de2e4ca6986912bd2422277fc84f05121ffc5d8c5090a2215447538bb087ab0f543e987d725f6098c38143cba9a61e744ce8b930f8e28f450982b90795395e30d8eff2e41213e72b884f0592149c03e8edf07ce1004a2280f50052332ca69879d222726745e9953e999752348489392909f332c88994d31cae178442783f72bda5114007919f058e0bc476f934f833a32c451051139cae332c2f083d50fde213c8899444909f014c72b8ccb0bb61444995920927b64be4226805d0b4a13cc3d2899d12de28845119537011e213c0f091df26630f7c732484fa7b61e944d2861b12a6266c60a899d12de2f4c31f8e591ebe29d4427920d890a11fc2fb5067947a5c8450943cb9dbe1e744ce88e515162a4453c8a5f266213ac26483ca9caf332c72b93a120ce0f9ca68899d17a62884047913ca0cf00ec00585df0a224cac2388475091e4d2476f84f32b8e0f2ea69879d29be26745c988e507960fc447e8901241a5444a6e90670b3221541ae836b140148369068a832832284a9a5cb9320d94d266c887d89caf332c2f0934907ce511472b919f1b3e1f6476f94dea693332c28891a7265604a46cf844d0fb2534c76f879d133a4a446c751df8d0e477a8aac0250802469a665c5e10bbe00e466582c522aa0e6c2af9324a66f1c3453f533195222a0c3868fd8a64b1e744ce8edf264728a4987ca210ece288a97bca0d141e37ec509407780ee142e2a8850a9997014c8aa94d30736209c401878d25ee4c3c665907aa61f03fc07b8029043e0d0c12d8291039e469c1f390cea5ef0094200907b01fe469a8aad1550fa6239c3ec87ef27820de42009717234d45561cd805309e61adc37f8d9f22aa48241628dc506ea2e9c1ea821f045203fc3f78029001e1e4423a83c50c2e) (q (ReplayFast.packedGroup 6 0x5406185df0bc200e403b87371e56065c20094452426393c07a80290552264c73f4209942228ec5408f6913f1065e00a85df0bc2030c01c80770802511407a80290552065c2028f2b0e6e393c21884372b2e1dfa03dd4d121864d2c4ce40778186149c06180770bbe178401c80150cea1cdc0058009032e144403d932b0e0211c4331802709ae4fcc0e340778186149c03b41f59cce016a03bc5df0186178401c819700a6030c03b8015208607c20cbc00b002a410c07f9213059a0e6c1a2877d08e1030e0cb80c30bbe178420083f7001e3bfcaf682c700a65114904919f1ac62c420cbc5e10bbe00e40619603002a065c8e087011a4d065e061883d00a60054821855f032e07c65108a2729a226745c98a23145239b450b419787360b1476f8a2729a24c8c4ce40c38bc2177c061803882870e6c0cb40c38186005420283e700a6410c0a18193944e28a48e894d08287030ca2283f7001e3cac2a88e4f0aa2005439b85e10bbe176c82180530736453c07b82291a2a0e1c852833b011a0aa40ec877b062a10d490540c395d2177c00a80c30cea47047d98bf50cbe21e464385510d6e1c042888ea7236615ec238800d038e144402e8053002a410c0a195c703e22a9c6c74143802a0aac753805d00a6410c1cd9153068e0c5c15b8285176207c206dc2051bbe0a42061c053234e144409080c30af611342848551002a014c821839b109e083c76f8a2729a226744b78a211452288c3608698802b064c2e785770a920054028850c802b00540c985cf0aea11940298fff15c615dc9228abd0a92036cb1e96bd07ce07d400781431c92183c3f68f6f0d6e289c92194d083eb07d401c40db802a064c2e785771ffe2b8c55e924503ea152410483e70072003c0a1860d086a064c2e78ae3002a2af464985490aee050c1c0860d098a014c7ff89bd02964d6c2ba936d1d4e2a7406d879f062a26744d18bd31726261c6a3870b0d3a5bbc149875714490826b5e819283eb00cc39d87f9001e18cc3224193802a2e940fa819328e254ca0c9c23d080a10040c981f5002a2e94104850700a61cec6a6876a8a0f264c38442098012340c10441f580a608f42028ba5032610041fb80151c4a07d43858507001e4d6431982c7044a06e40cd947f039e4ae44264507847a064c5d28e252a6600520fac23d03262e94712801507ee10047028e2b00a600e4649800f26b24cd40508633058e008c11281b915c20bac178819b28fe141c0fa89c89c4b00541fb84011c0a38ac2028033165a1cec0079547058e1c241308b110aed3816029948d2122482455f800f010a0b1c1788d6385da06d418c4ba5832608f420080150bb6177c2f08ba5059201f401c873b2742399c02d857301ea00a4743899384c60984a92420980fa523484893a102e245f455f41938412264c00a9533132651c40c94d4d8f16358a104c053047a0f9c2028209132600540c990c5137a100439d8d630f1649f43b5d54f0aed08264c98193001208f420283e7002a014c2bb8d0325ba4e843b580510a1a10e41044993847a0f9c20280150bbe178401c8b2d1326014c6a689bc9b7327ec36589f69a9b28949388a211a7f1b2c5144993802a177c0c985e100722cb42d28009047a014c9d08a272b8e10141f38a9d29a249c44ce86b711aa1f64046834d0412264c21c8fa6962f01742864993934e210c4d28953141e2824ae289ca84130c5c5138a9d24e21adc3ec834d272e09fc4ff8db9142d064e00a8ba51c56014c11e8405174a10041fb83e7002a064c58b8c93001e4d6401189bd1326021c1044993802a08f458b819319262e940298551132635324deca8f15022a543658d3e841310049ac80a1080a0f9c3ce899d13462f4c5c988d51602351c3858e05039e28a44de8209087214324dece7d137a285a104c1b3041138168b48a2084130c5c1044d4d814210141f385511392005c5138d4d00ba4a9a6a6ca211d1a26745e98e8b2b8e18644ff8643167e540c1ad959c9a8f18cc7ab86b7227a282c51a92c915052c5e0c98053047a10141fb83e7002a342c007863300724f3439d8d470d5d064e029823d080a2e9420083f7002a366c2bb8b1701fa03c400780a100522afc31987d91ede571c1a6825b04be1fb43c881931a9a0c5c1028e3913fe285c5138db98f3a267446a8d5f28d628826a6d2a729c20174a6b8e24962f2e942bb823d080210141f3801500a635340918b169a9b00a495d81009a8f1adc9388d3f942228ec5408a952bd644f25d2c053002a08f42f085df2c122e9258bca210fb21adc58b4ba587ee10141f38a27001e49f4aa34b17a34a289a576cbed150526560ce921493271e5c97a43cb8f3a268c5809454847b08f400a8053157a49142ba857708ca4be41e592092c06149c34780290ff2479c0078633058e06e411280a1083a3cb4a3f819b088a073c0fa91f1296a1c2c426ca211b72289a3fcc033165a04021e5c1bb047b08f42ed801507964824b0185270a224cac236846525f24cc401492e7002a014c8ef8ae9001e088431982c728951916012802313261c2423695fa899f19f49eb43cb847a0ace02980c284eb571c54e89ff142e48a4514423da4760052061ca27142e35344ff4015802a173c2a485771ffe2b8c2ba86ff047a359c0468035099e12dc3068449023e05b4061850c847b) (ReplayFast.packedGroup 6 0x485c51441f1881e1c3426f879d133a268c4c388e505820afc414909310d623f404a806f243e30d206dc5e1058a1e448e080ff17fe2e9c9d440778bb600542d2879d133a268c4d28bd3130e2c044a980771482295452c8a5b276a295c5858f0319e63f647a186b907da131c3a884130542504203bca23144a288400a879d133630542d2805b05a201dc5da840b133a137c5e98edf0abe320435c929718f606741f383ed01b6065e4b78a1711ca0b0415f8007122e219472c40db9dbe016c2af839b058a1d9c514837501b61fbc3eb40db87360b142ef801506ea2e9c89d971705d61f6407b8089019a0324b36844280ef1e744d18b01130e26745e98a451492292c52386b9252e31ec3868ad3217233143a8929b12060a8432a405b944e28942af80150b4a176c03b805b01b6065c52a8a59145e28143ce862105720bec1a78ecd133a266c4d28331167e139427188d512a6297c27b88b9081a17dc33e84c91f621da20cbc05b002a176c06d84df293616943ce899b182a2ed44ff85a5182a3d4c1338197146e0bec1a7841105723e0488b8b3f00ca35820cbc4df0c425c8450b40db948a29045018fbb1459016e4ff8a230bb6286c00a85db0abe169403b8a1f0c4204043ce899d16e22e044cd8c150b4a3d4c0488bb50816268c580898712de2e4c1cd82fb2b1e1c34569840f039e28a49df87f301b61fbc02d40db857a0aec06d882903271af4774405b83261e448e080ff1eca016c1a6902a83271e3c8f783f907ca11342b9846127824f0c1a386b7041e1a52080c0151431036e3a886930526459a03bc2670f3a266c061807706ae28e203bc79d134a254c4d18b01130e26745e9899b1dbe01dc5018a0d141246c4a2e8a011416281494c866b1e86218c78182a125365cd203bc79d134a266c60a89a31602267446a8b7117a63b7c03b8a4914e6296453e8a3718d22e0417d834f057210a459f40778f3a266c4d18b01130e26745e98edf00ee036c52b92a91469036e3ce89a31602267446a8b7117a64a5c63d8d1d0e7e036c517883905720bec78340db8346137c859949b1e5222840eb8ad28187099c51280538f3a26944a9899b182a268c5808987133a2f4c76f80531406283450491b128ba282c50292990cd63d0c4318ffd1e0610447a982a11a3e4a6c63580971051014e3ce899b182a26745b88bd300a629245398a5914fa2e0426f8bb51ea656342088ea5081e31ac5638097191e20a2029c79d13462c044c3899d17a63b7c03b8a210f3a26944a989a3160226745e98c7b0e7e32041f6805314aa4ed46798fd91e06131c63589050825014e94b81a30f3a26745e986b919021cfc63d831b133630544d18b0112de2dc45da8f53107201ec5c08ac918d6025c459890d1ee60864388805280f7137c63d83ed190238fc5a688891fb22b0c2654077948a290452382fb0d72338494b91b70e1a068c21940538d2e43ec7284015802a014c2e788152385014e03b8abd00f6014c00a872f25e600e203dd21d00f60054029857700ee49143978b2d080a0f9c01994f3187a07c428694d101b6267407a8bd3001e2884b7886b7227901ee03b8b2d00660d04029cae900ee01ec0298015039630f439790432412030c0cb8023010a580c286840508621ddc6bc86b7063238ec514834d144e39f470d40c380f648242ed8077002a30f439787ef1c92030c1fb800f059201f428680db01ea07d206dce1500520aa473f40c39c922cb42ed851112924cc4995407b95d2005402981cb00ee30f439780db032e22f400a80770e5e30f402981cb01b6065c82180c3070204041fb84050bc205c418b8193001e5bc435b8a210c3201ec6bc82ab03b210d4105407b80f608220cbce1500520aa43bc40dba43a178400a807702020fdc0f881712086030c1c081970fee101402981cb0e5e08a40c9800f0c66036a114c01500ee040482180c3070210141f38c3d1c2a00a411094ed04ca185c0ce8ff283e34e8445e9729001d065e61e876f05525bc4014800f117a05c40c940db862e0e043ce899d1726235413a805d025615cc35a960b050a1adc06d906d1451064e07a8fd482030acc061c01510da01de061807700a600540e585750aee48240c98d67006a00dc0cb95ed0a1a10e491895ed1ace00d42008405002a014c3c6810106321ff44c4919e8203359c01b8035020203d4a8281b5162104060148101037e0ab40049210832f014c06180770aea064c6b3801509a2410c20293ef0802113416881cb06360b14a96922523ea3b7c0ba81b904720bac9db82f503c20ab40cb877a8327030c90480770aee15d402980150396410c293960303261cdc39a91e723ae07c20c9c0c32c0601dc2ba920900a600540e5904303262c8c404878b15be07c20c9c0c32c06149c03b857500a600540e591d700ee030c162831b2c06149c9048575089a0b4402980150396410c76f819309a21c1c22e84b7001e111401491f502ea06e4111801904725794156826503c20bd40cbc6b7144e1e844ce8bd312de28a45118a2120fe1a6439182192456337c45b41938aee03f4586857701fa0b143478527241215d400a8039156a064c8fa801909ae55e42224193858a13e455a82ab19ba54ec8fa40c380ee030c20283e700a6005482181cb0aea359c25b84d103261544224801727d228a2061c1bb00ef))) (q (q (ReplayFast.packedGroup 6 0x62417a830527b6279c00b8e728197005440485750f1a4be41c1846d08ca107484883570882157406580d105d9065e13380150a2a0404191805b143e137c3ce899b182a26745b889a512a6268c4c38bd30142147428d8f030816103c2088a210c323a940cb8ab11a3e2b54367863f121e1d641f389e7098a4cf20cbc15d012a025c2fe89cd098a23dc0ce918b13ce0c2c00b8c3704fd06261598ab081db1e744ce89a71086266c60a88d5143e03b42d7840c81db137c28d823d142d030e5128a230202005428a804d0646157c3ce89a3160233cc2078edf133a266c60a8bd309be023c510863f1902065a026c04d144d0266162837515690136061839b00b606241448bff238237143858101165a0c6c133855f0f3a26744d189a716e22c0404c8863052229d45438a0f0b6616bc31094a11702215c33488870a3207b4076804d1e1227da148c39b17fe47046e28b2d00b6288c3ce89a3130e2c0443184df133630544ce863704ce18845a68291056b16cc4338ab11206487c92f85ef1fe23ca2148c62110c6282447281ed05760af44f88007198a34bc48f86bd099502665968a23144a04043ce89a512a60e6c4d18a1f1e06016c06181890e160a246e28bff23822a744c38bc504ce07b44f38cc51a5e1afc04c911b1d0106269df839b006e20243c5878d15ea2ad41bc87d106ee13e4912937f0cc2003c0c4922d036e0ad2061c10107362cb426f801504ce157c76f879d133a268c4cd8bd316e22c0460a8291051237140618b4d07c6137c5398a8714fa28342d995c115610f8e76f879d13462c0426f899b182a2d341f18a25081b16cc26f879d133a2dc45e98ab1144257044ff43e38f3a266c60a89a3160226744b78bd31dbe29d403d8a7085231e744d389a31602261c596839b00b600542af88090f1a2bd455a837506f20ddc2bb84f926fe037c00781750186287c2d98a23144a099c6798ad30a32424c0e7804d05220a4c94c40c38a2a030a1d9c80d1b350d5e97c942a83db19f40f6433189be26744d38b7110863a94159d0eb1a3e2b541a883ba855b549c9c140d38546572202dcae9002a176c02d8b2d0646034c76242399452594445640d380b620ec02d8101055a1e3c3198631001e00542ed805b165a0c8c3ce899b182a26944a989a71086267446a8239143600542d285db04ce016c5968323142e00ec2f08f53143e0244781823d0822289415982f5060a4f6c5a289e700ea034a159c2b302ba0e3488b809507820d344e682a30846279a11ec41104790ace5588d6117be05942c88f291a3e0d441e142ad820208e42ed8a1b081600542d285db04ce016c59683230f3a266c60a8a17134e210c4ce88d517a61cec50f8411047a361c23b87ef14422bf430c86b70c7e0f9ca9c423d9ea6571c54e89ff069e43cc16e8f4f1f7e358211cc0150b4a176c02d8b2d06461e744cd8c150c09082686e8a2c81b72e4c0fa8a1e80b7005401785db1436176c00a80db0646169411c805b14321e74168899d133626941048c1512a63d4c11e8a73146e2a2c13acb6d167508f6207841116e22e4c26f82670c422394023823d1452164c1ab423d946629e462b90dd057e499c2cd963880b7005411c85db01b60c8c02d87450b4a08f426f92f7133a266c5c9827514e628dc506912f151509d6310906704ea164ca6442398bb6005406d832300b650a454e87a1144600542d2805b0bb6036c191880d285208e426f8745133a266c4d289530c4209d47828c15176a104426f8bd304ce27fc78186212e420ab451a427594125c8451942398e8a29145248dad145a280c61f82b9133a239411c8f05148d08e615c82fb069e30fc4ce88d505ba31b44d3884317a6266c4bb873f1cae3784461823881b7176c02d81cb002a1d1413385a5277209d45448a7714ba293454a86210b26137c1598a1101b62a049c289b3136e249c49989531d4a2ed42fb911b08223732159c59314ba314c4d989b712660f8c4a982b3176909d600a805b27720e6c0e585db0abe09d452c961914be18846338a05058a036c8d58a5684eb005402d93b903961d142d2855f04ea036c3ce839b058a0cc476f8267133a266c4d28bd3172630544a98bb5145210441c38a7314fa4c0c78196a921425aea1c3cb9316e21d9c538946906af499c8ae87cb223648341a0c367158d0cc65248dad149e46ac52340db81b617842ef91c110f23e7c77f8eaa84eb4bdc00a85a500b61d149dc823d04ce26744cd89a516e230544a98bb51ea609d4198859322ba17dc2fc920d093a13340988ac08663016c9dc8a288567103c20882bd0576424c414911b02ba24642c88fc8855b320439f802115aa247c55884cd076509d65c984df14e6282453c840f156e263c93286c90d8e0af415d8aca847b29145248dad1406293c1b282fb187e386c4ce899b134e2f1436486c711aa30544218d4b106e21646358871119208f4422851b057a0aec2078828847b1e1c2758c8b05b60b740cf80710473059494f422998623172105c621167508264ce899b172630545da8c5c81b71cdc1cd80ff17fe2eec13e91f509ae1dec247921280b700540178a270bb6016c50d4077ac32344c52f405b94462894310810109be16943ce899b182a14744d28953176a26745c980770c6e016c1688267143e3c0c0f88a170736036c3f793bf03eb) (ReplayFast.packedGroup 6 0xcc4875803d262654647ca8cb281db016c02984df248a287c3ce899d16e22884752812d144a269c4218ab110c22174451824504520c140764229802a279c0eb82b302ea0626972800e81db0a8c8ed83c30d9e058c56a40cb80f6014c026805b0196491408080a1083a03b4315899681db01ec02d80a109be014c026839f214e15f40968389107600543ce899d1346266c4d38b71107e30544218a1f144a285c51080db1d4a0acc1ab8aa113ce00440c482a31f6d032e029805b107601ec00a804d101215d4050878b08da107450c89970f3a269c4218a25142e032c15980ed13fe0e2cb2f41f5901244b4402407b80f6014a061cb0f0e9a00e203dc05b009a595c55e803880ef03ac1974053944e00540298077144a072c03d8a230452286478b80c3145103460e186628187188426f9651142e22b45c78c67136626744ff8927117e1e84a688cb3056e0bd4550914d00ba070ca17407b943600540298077144a072c02d810100f628a450f965118ce27fc162968d181626743d094d1229a2a8203dca29143e288c5108c31270901de00a80530abe01dc11480d1144501de00a80530f3a26745c9807b00ee296203dc01500a61d142af807b0186288c3ce899d13462c044c38b930e1a33cc0fa841114f21db40f8d0630e9d030e52280c3149d01ee3ce89a512a6266c60a89a3160226745c98bd30e8a534c76f807b1432137c5a681f526062a2c0f88a7d22360da41b396a9113e2b1a0fac79d133a2e4c0fa42b5a2c21d02156c01727fd0856129823280a7014c51341ed83860c2c17540539446286c029810103da28943109429153a571c65641ed80a64ee4512405380a6288a06dc41103d9014e00a855f00a6286c068ca1909be1e744ce89a313362f4c4b78b01182a287c386862110c62d3450b88e505820afc4188911111231cc10a80d080a7014c50d409785421afc3a8405380a6025c1ba82c5154600543d2899d13462c044cd8c151432287c26f89a71086261c5b8863705a20c6c3e187dd0e1a18844318b4d070643ac156802b2036036c14842ad8f4a26745b889a7108643ac4d18987134a254c15a838702ba0ab21c3ced907820a847a6409780a61d1476f8375058a025c54f808f269d025e3ce899d13462c044c38bd30e8a3b7c168870d15a6023c5108caf113e33143a8929b05424d12029ca9d00b61e844d18b011336014c0808a1f182a18dc4c3831b009a1f74b3484990e1a0e0c4ff87a1133a2dc44d3884321d6268c4c3849916021884431809705221af435f8d1f262600f47b840978f4226745b889a7108643ac24c84df134a254c4cd8c15005616cc0ae8f531db20f0404b82a115ea489c0ba84668707218c5698277056a3d4c09e8398855b2ac414886bd1dc90a463a8874f21da347a029c015143200542af870d14422a743d089a3130e1d1435c875105360f8c029407b80f6291211cc6bf053e1d420f6c5af1769036e35e86bf06dd013600a802f009902660059308809b289c3ce804d013200544ce8b930472285a05ac3551ef502661c3805b009a0ecc04c873b014207b414886f7071204043cb8015081a516406d82ad2a2e4be4232838300b6028450f80b5291a2a7205ac79d134a21fc3cb80b50a8a273474896c8816b14b42258091013a004405a89cc881b016c39d86f7050e1e5c05081ed006600dc319954727061adc08387911c920adc54e879f133a23545e989ff14420d3c86c80dc870f013450b42b387064be41ab933b08810ab6350857481b71cec4048287055902665128a230f3a013414889a3160226744b7805b006e028404c8cf3081615d45ad844d1ace318c8e08c2b1cb102664ce896f00b61c342ba844d23fa2882026c04d0736026439b86f71435026606d805b01322a743d089a316020a443cb8af505663e3c007968b004e1bf49e142b387361bdc385805b165a2bd43cb80331dbe19a420593808523013450d423d869a2cfa026ca27047a00540268ec4847b013402d8b2d0736040411e8737039620243c58291006e15dc2ba80f71ace2b7a148cb2d1dbe1d1426f851504ce00543ce899d1346266c4d28b7117262c0460a8953169a0a44539963726062a2c53e83ef223642844338ac7123e058cb60429189be1e744cd8c15165a3b7c4ce8b9313462c045a689a512a60e6c02d873710121e3413380150abe28a41c392670522164c2d987cb0f8e0d9c96342918ece29c2122c79d133a2dc48748c6b049a0924658423d809a036e00a8b2d02021e744ce8b9300b60e6c4138805100e1e341448343069a036c981954281b71e744ce8b9301b62a44b2787ca81b71e7406d899c83e34c0c5458a87221229f203dc07b14e9065e59581c10051030e5248a4b0f3a1aec386899d13462e4c4b789871602344ca918e590ea21d3c43185970b32091424d8850809b016c1d9804c80f71e744cd8c1513462c044ce896f17a63b7c538807b14e5013602d804d0142030c0f68197144907b601980370e7618ac3738e1d29da5024a5d4197802a1454080804d0646030c50f863704ce285c51180d189be1e744cd8c15134a254c4d18b01130e18843868ecd19e62d3443182b50a3a3c0c0f840c3944a099c00a85150202013402d80a10646030c39d8a1f01da137c3ce899d16e2269c4218033006e065c2d985af142e288475280cb0712)) (q (ReplayFast.packedGroup 6 0x2dbc1fb84e50b9e4f7c2128087004635bc95891b32b9a4dcc01982b127e21f643c886331b3d021e2e792b10a72021c28645cf8a72054c27c45c9943e27fc4e68ff7142d16ce16587548b5f0f84a74457393c627644ee89cf29aa34e22aec2f91e0d14667d2850c8a0f1e5466844f9a6e61432272c681102e3c32271c6cd24e911de4118f0c88cf0674171443783521b2c83041618b0a0582219c3c70825090e59a87512536090c0f19074886337e45368a790afe293a214c8d511ca323c17182bd10520d8c6354423a18e189c36c440d991e0aec36c862911c90f8e20592e0879733144dd8d248767054c19d438780522e646d14383949a4e7c15984fe867f1e3c1f2433b8bce00542f543318bc634aa15aca8f15a62a22033c01500cd0ace27084df14a50ab66778a6084bb2f4c91581a30e7e2e4c30d8c5918fe264416a836d11ca215478c8f74840b1f4c249861483e30abc13e82810685072e40c87d283130b1417691f7010a4d820a5cb8725c65252076c3650546448c1dd40579a5614bc2f185e500ae003c01c873b1361038ea4094088167005c33e8b1c8143086434c404d809a289a02dc015145501362d280150c95011626581ad113a247a00ac015005e289c02d804d0b9e38ac02d80b3008a01342e78d0b014228943978801100e1e2c3c695f300f64d6ca288be1073e15dc14394bd01ea1adca2c819b0f3a06744ce8bd301b72cd4510407b8dca26843bc404580b602cc03d80448187071432e407b809a173c3cb8e0b018600e40a8807a808b052c685804d0b9e028400a855f008902ce02d8abd009a205402d8a25009a20544078d0b0b9e028400a855f008a02cc2ba846d1452285c1aa80db00721cec37b838917c20a040718b9321ba1adc2bb95472c49038e477899d2d2a038c3cf40db809a173c06d40e385ea2a749ed8205013a4e62059c797009a01ee29e8bd4808b1a242f687dd1452286c50b8a192a620d543ce899d1346266c5c98b01182a43747e780cb048a499c35b86cb121a288431580450f0a0b0415f8b4d10521164207865b07ce222a022c9471166220446888e50c461894414821b008a3eb407185c880b7289c5118189039601ec02d804d0b9e1f0c07680a103e21c2c05988050f16285c617804d0b9e2e4c83f90dd14421adc32d95130ae902ce85380b283e301342e792c08397288c02d818900f607c482d8039144a01342e781cb09a61cd43bb877f04ba18442ba8577023e37f2142c6c70d9221520f8c04d0bda416c0f880388203132c3a7407b83120404026881500f504060808a22848b1b4487f4101809a2054512804d0bda062408081f189321aec386879d133a268c5c9898703e108a68318d548203013402d85cf2cd1016e02d8a268187382c1478d2280b701342e7805b0312030c05087c301da1cdc4038281295e1de2061ca2700b6062402685cf0736201c14488050f1a0d2c1a18123069a1cdc3e1879d133a2e4c3e486b729a604040619515037a5a220c4ca2902974d74026405b80b6289a059c04d0b9e15da02dc05b009a203c40a80b31452289451186bb0c4230bc0269291089a58ca059ca23009a2054512804d101e173c019805b15ea052c2058a2919e6259c5808b93134602cc3cf82c51539052e3cb804d0b9e54745ad405b944e0134407881500b603b6514807b959e285a02dca1b00b61fb4026880f0b9e2bd400a88150abe286403d91c128de2a743d0899d172627fc7578a2880f7137c1cd8edf0f3a26744cd8a29144628843b382b71089016e026807b1dbe0e6c2e788090f1a157c02d879d261e267203dc39b009a173c404878d101e2bd440a807b050a0d0c076810104c65be438241018f1617d2076c04d0b9e4e94061968a80f70e6c02685cf10121e344078af5006e01ec061968b001e13e40de833a8187097c11b40b3809a173c6fd834d156901ee1cd804d0b9e20243c6878b006600dca31800f2d1608dc10f944c80b701344078a28809b0054017804c80a721dc037404d944e01ec029805b009a4de4329404d809a01ec029879700b600d40598af5270102ce3cb84bf096e0cfc37b404d80f62af403d805300b600d402680b326f23f7a059c07b006a014c3cb805b267d01ee059805300b601343cb803900f635fc0fa40b3809a00e49a8805b009a014c03d80c301421bdc07680b30c5638a2059c07b00b6005402986f70f2e013401c814b27ce2e142368091013e0404a6889a510fe02cc50c414b80a61bdc385840b07950406aa68e490d4e062207dc09f21cd03b634e857480f7014c02d804d0f2e00e403d8b8501b7052c2bb407b802a016c029804d0f2e00e46bf807b0dee036c50c870b081603b420b8f670aee14b407d8545001e5344723899d2b8e28a45c988d52992164c57540ed9dbe2d8206dc04d1c6501ee0298797009a016c15a86f680a7005403d80530645032e7e78f37216d014e00a805300f63b12029c05b00a638ac50d805300b601ec05080cb0c5611dc5e095c7153a06743d0899d11aa3fac1a682db13fd032e029805b1076032c026807b02021e744cd8c1513462c04050870b143e289450b80391442036c8b4812d0c32073c334840b01da0e2c44f81d504d6074c4f3822905ea0ab49ed4229934e210cb8786cf09be26745b88ea50c32268c58088631336305406d898717a6) (ReplayFast.packedGroup 6 0x2fbc45f87e1030226fc470896f205e15a402484a3106222dc48884570d722e8c5928c47165d2c360c086190b0e162c1218855215e228c321907505aa2c32121d58d0d9e090a586c18120ea0b4c80d81d696174aac8204afd86920d0c0a683a695eb30144e089bf138a249c49988e112a6330c7cd8f5f205e15a48da88f9a23617dc074849b11f12ba66cf87d495c71e546c54adfa4924882567c22f2e492b0e39583950fc52b062c1901d1bad085e3118216957b10142674ab587ee1102529c65d0cb607145d049bd82a220224d8c60b1b0e1f4c2498702934309840e44997943a264e2bf8a1e931305546b5494981e215ea44ec58914a11ff6526858914d51ec600a8a528ecf021401446a38aae005c3fe468b919e26b2059c30b0165193634585688b5f19f45fa452780721754976441d9d8e27fa1f0ca2b235a286a129ca2b0bce177c8fd964083ef1d241e14183a00227ba03acd4900e901f6a5388030982201203ac04f0a1a01d401a94f303ed01d628680850306009c03e909909ba094c007807505d6579413080190faa48142d78e4080eb143403e80850306009c26e8253001e479403a920507c21eb43c84253a13200349b381b9083a006417584490f661f5a0fbc50d010a060c03e90990112003c9b3801903720bac3eb87d921521ecc35b86ef1d1228845158db31bba55a4ac889c3130e1d3c51241838052247c3ec408987ee142203ac3f7009e47942238e410f6613143ea8e130d6e2894aab8a2b00ab3414b20404f86ea0b141fe88191016205c04480090a4e060c027807d00aa0bb48cc91e50f661ed4013850f1cb603e49e389c8809f149c0c1838907fa063c044880b103201d4162837504a60174b16804f1eca19340fb83a71c32193e2a1852c8c9b1e540fbc64f03ed149e044800906ea19347f585268c9b02240798b9911cd149e16283750692536412b88e684a7022400482c506ea46640138cca80ab060c0448795031e0ff44058819058a0dd4a928539010e0e8cb5c83a7069200dc02a921a83ef29845298a551d1229042bf85cf175225320c7c089001600240178af52426149c0fb8f2a8307022400482c506ea2e9c0288657233102261fe88171016206403a82c506ea239c1298183031e0bb402e80892c5a367c1a48f6517761a8c1c4802f074e38640a8864d0f521e42326c64d1436193e50f8a2b143228742bf87b122c519363ca852c831f0ff40c18253005e239c40b880b058a0dd418687ab031e593401280230ece1e420c7c2c506ea0984b5c81c91b8a0d242f0889d001a063c0a680251b3e0e9c35a803708dd060e32788e70dce0dd4162818304a61adc1fe8817101601d4b1683491776083c1c4894915262a344fe9557247a19347544949ab221f8c4df89c312de261c91e8f591629193e1ba82c511ce0ff4176913b0f56193c3c8425391ce0ff41ba825317321bec042818922761ed44a3c6590a25094e129854f07fa239c40b88f70e06247e24a850891ef2afc45ec0850a191246284850d092a2a6a129c8e707fa205c405881900ea0b141ba802700461bbc12b86fd1aa206246e28349113a00643d987b501fa412428483a7006e27242488a21179e102c2d28dc880eb0dd43eb82c506ea0c3c176807f23a600bc03a889d05d6062c129880b117a00cc1198abf001e18c40148035102e118c66d48bd858a040c7b283a717752276162837527923712444c4bd092121fe3658dd690ef378c523486d8b36219636387c690a31e1415d82bd10623c24430872b0cd5213e0d18f1911c921362b7847d0f8d20f617d8fe8907316245cb47fd89b61a0c22447f999e20b6a3f7c7e31dee44623f6c58924991f4642289ad18a51dfe2aa867f21091dd6342876f8aa6005c6f38311173600d401992050eea4b7c713820c8edb2f14a68476b94a2164c54c4769a39e1f823b3c78f23ea485454d83491eca1a8c70647558f1a02148e3474d8f1a3ef2391d205097a182a390c7950aaa19e426d881d1c3e374c01b91e5281a12fc224470788a21c84348442387fe1442206cb9316e2138489c87c709fa093408b848718d620dc0108871120625ec383806f05ae103421188e48e0f000c02090d0881b2dc427e84871f36103441446f7800600fc9f5902f0d83129422b46a78b62169c51586a1802a287234bc163021a0f0a34acd3d145519562a5850c8ca700bc50e464b9cee2a62322ca5514be160c52946278b062872302ca1902ca28ac50e8efb0afe2f8a2f7ca5509be29122f5cf83002a0aca2f3d1ff145117861a48343029a447a2edc3890686177a159c5db056629022efd4d5142d176e1598daa8b9f274c6648a548ae7287c5158a29139a3f5c50b455d903a3ac2283c68116dd139683c92f106890ac615885a51e620fee7878a1e856314e458b95c7056223c446b89ff1e0e285a158ce631382235c15895ab2b250ac6ae383fa810f021c20291d4810f475434289ab0f2a14e45b7850709ca021c3ca8b410832202c5e7881908160ac42f4814f074610041fb85390a1a01742ae93c12bb915765e785a50f2a2d04205855c85631694200880b0a72143428c85dd00ba3a9c79582b10abb28acab489c119a615cca6a855d141634e4507457394722fbc51a455d8ae655a44e088d72b8e1572158ccff27825b4c7b283a6810f1a144d587950a72)))) (q (q (q (ReplayFast.packedGroup 6 0x4acc05689ad0cf611dc5b194832ad130de61b802f144d30de00a86e718561adc79a8c3689033ffc2404c359c8e003a240c6df144a30d400a86e718561adc61b86e70dbe30ac84d86b70902005451f94571531120661896310e2a041c35b87c9090228b43ce82451346266c67c898716c61d3c3a88e550fc5120635b87c70e2a3f3c62c84812285316638a81070d6e2b543ce89a31336261c5b1874f20221f8482287e2986f2a5454b94e514750f4e23683ff07a530d684d8c37186a00bc32ac0850ca930de37586e9153619540174c35a13615dc2d2802f22ae195402e8c2b002a1b9c35b8a2b186a4c5c5094c359ae223049568a28985700545158cd5213603dc2bd86e70b4a28a4602c6b708da1a948f7834b06920e2489f4bff89be2eb2233c7d90cc60d342334bf78a2a17b42d38bf72905044e089811b0bf12fde00a8a6897c300cc57e4bd5a1620b8a5e7c56b0ad2042c1e48aca9763154c02c850d010245125d2cbf705b511de04384768e7b23f448188b310ba20a40108b2f0b5a13bc7f246a78a121434a228401153505be3538681005e152c40e87c1005e0c44186816e8b4332a42d08c9882df05bc32a46a780b200549d745a18b4a102c9ef418f943e1a9c50d416f8b42551202cc059005d03fe80694fe80b30164aaa40a98252097c174837e80b30164af68f2480b3288c5d2854f00b6016440c818f0c021424286944501ee03f4753816f176202a46ec873d144102a60c780591032016c284944501fe03f42868ea701ee05bc5d880a90e1e2f3ca128a20979f14340c78509288a3a9c05d80bd00b2206407e80f702de482c04389e681531c3c50588fb13ca021c0548dd89763101c5cc93c2963f4d4405b4059805e34043eb855327822c7c02c428b851607725d4c6731aad2e963008a249743174c691443785ee2ae41b2843713652e6e89c8a18971f23bc7fd4335866a278a4e5c6d306ce42fa42dcb8f10b6272a5c7c2f9060627925c3c5e30e6a348a5c2c9e118be293a5adc0c118a52c6e39c960895d703bc1a540c1818226ca571ca7114e61ae453a452f801a002c3ca8543082e14a429781531b8d2686571880b1455114622893bc92d7244c4f448179d2e15a23f5c9d109c22752300c67f0c011eee50d84e714391e264a985ce8c03180440b93d10f121eec5ad87b88f1331f45e888170fae049c6b293d123961b848a38f252b8e3b7c3c985df0f2a07f415988bf138228ac6a787ea8c0331f43708817239618043c993d12b8e451c3eb8d651e4a3b7c3ca81fd056622fc4e085df0f1226845c2478998fa1b8440b91cb0c021e4c9e895c7228e1f5c6b28f251dbe1e540fe82b30f1223741a68aea91835a144ff4601902e334440b91cb27a252443dd82f50c02177c4b588c1102e1ee429f854b005e0aca460cc7d102e1f5c8e586e10f7252449e895c7069a451c460854b15d6234c76f884495d7571c5758a18918331f440b91cb0c021b84a4893d1228e3b7cae388bf11e21d7e2e48a2a8c03205ca4893d1239631f45e887d7024e1b8430093d911811806300875f1635180631386011af123063ee8d890bd600548a38edf11822862575d5cf13992306ae3878911ba2bac460857f14392e163f58a2a9703200c0aa880096db00e419d873716352d6e2ad8312965b055440147eb8f261e5474495750fd52306ae388c110824d8a591c30d05d925564ff8a2112aa279a47dd42513fd21e62528219117623ec01885c11e810e2e33a887886a72e4c47087cb0ad60d3406f834686a30e2c1c6835106a52ba61be8ae8963b281474e85b1002a28524d0c8191ae5222629f8cd68ecb22242944763a3ba15a234ec67922221e2c3c686fd070e0df434e41c78c5e071a3b0c2af0ef51d7691b837d1732464a03cc079001d1bf637e80c28c4f1754313475b90161cce7618803286e1306260833a8d3f1e54a37469d861e4fb2327c62b0dbe3bc221cc67b163a38d421c865e870f19e41c346278bae00e2217c54b103a4592214d1a309761aba1f5c7650ec618540a4860a874345dc16f918305c60af41b190ae862f0bdc0d4861917a62354670864322ee0b7c24383ed0f0e10a218ad01d0f8d0b3638b96db0e9d077e41683eb15a9033637080cd145107361628348819b03343978a2a819b1cbc3708e150dbe1a7439987310072189c0a38155029a1d843ae875b0d3e1c2c35b838907422b3c1a481df0f1a0b14166857d039a003c06687bb0fc65a444e08bc502561d7c2188e8501025342066c78d062a1ee418b8313019a04aa18bc207085e10e419f4315862a0c5c10380c90255189e0a381550e1652fc3af834d0712287c5148627251628aa292c6af09761aca090c1210f2a0b1401b822d1eca0d0c14790490c9e0bc41768cd90f2214940e489a10c6214e40138e87005e11ba3dac6af0d6a123c2374525806e0b1466c87910a5e07244d086310a4a009c2378e868c9f0b147b2879500a2390c66c800e82430b1432782eb05da5ae41a18349029a048401c464f8f2a0b1459196b9045e0bc43c88631001e573402883450f6a00e40aa864e8f6b1e5401a87b5074d2c8e3ca834306922bf40a6904900721ed62f192ef0f6a14b2090c79500a20484b1681030a7217649ba4b1586ca495a588c51b0b4e2872173c2e70a19244630c83ed07de334c2708be90e2a) (ReplayFast.packedGroup 6 0x2fe43949124972b1e745ca926498bb170493f4c598c322f4c5c988e5176e310616a87c898330d9489c4c0b996613f47cd90b097c7302c4a74bab8ab22e7259ec559184519ce2e18baa8c6b16ac5f18c188abb19cc59e41c7880a59b426e8bf50cc6009c0e345078c5a5402158c5390f2a180431a85070d0223042ae82b0986f16ac2bf84e1230a2704493891109f930862a987be86ff154c96c831100b22ec4284850d157e02a41bf808d04b6005c1064c198b5655a23c1c1a30f06323a5e6c6831af12e164c8928896b712b4137885c899b0fcc6f484cc805b13842b585690dee03a40168456969f3b7c5554b158f4226745c9859b2d862df2588d26710da31ac49087250fc52c2e882966696071b3c1b081ab20bd2b461c98bcc954f1c74b634a538b6e45442fc440d96e2103489b4a31857a019416f47838f061e1c79141df9f22190431f81a303bd275684d8a52928f251c01449ab8c521a4a4a3d1e3048d22262a6850d1f56091a121c01f04850c8e3e183228fd725948ca42cd8c320b323adc6010eb51dd627a87748f5f005460c40ed85ee03b2383d1bf2a6907f617c8b14820b1884383410381f22b42079c01503f9003e079800e81f303e4007407380e6003a028c051001d00ee01d800e8017002c08140a580160292004c009020912ce004810286070c0c860447793a2275489c89e0870327bc2c489ea859f15fc83242c989c2161c23f8c2480ab022c37386df0d6e015416482cf145228944ff8a2b0e2a2adc4d68b6307c22872167c6b70dbe1b9c045805500ae3cd416482cf0cf645e2167c3810f2610c41678a4f1486291452087c70b4e26dc4a995a519922742167c3810f2610c416784390f8e26cc49395a5056613fc5818b1d18be274c58e8c5f0b4e275221cca6d14f2169c52f42cf87021e4c21882cf0f8e284c53c8a5f2b4a3222167c3810f2610c415989b3124e0b3c50995a517090b3e50f89b712a60e043c984312b4a0b3c5854381886228a43e389ad16c610e2164c6e714521b9c0458f35059210c402b867b1356015435b80f513fe0b3e50f89471366249c8b587eb16b50b263738a2900aa015c3ca867b135614bc1158f3511123102115d1ef1821047e093811f159d051e02e913680af1b7c02b86e700aa1adc5128a2913fe28ac38a809da292279a02bc7af08ee1e4c33c80550f7e0c4c16486e713fe28a471186b701163cd42188ddb05ea28642598a1f0c56571c5d2819d0cbe0f9c6618a1b136e254c956805d0702426c37483f9028e00dc39d846f0d6a1e44115828700ae0b3c4048425013a169485580d4828f1e4c6bb8a3110120e7c8538147025528c63c9873901f703ec01c47af8cf21eba4a3d1911bae281a3d7c62b0f261e4402a862b05963fbc8f747ad8f2635b234fceeb007111de3ee8f350a8617ac2ad86e701160b2402a86b7086212cc9b142c990261e4c7c2805510261e4c2aa910e80ab015416483d38aaa19e466b42c980aa1e4c31583d30d3e0b1c164800f213611dc042842288ef01543c991110dce1a7c16382c9001e0b1402a87930dd21b7c00c87ad08ee19e41fc8f628f5b0b4450c8a1b031e287c50b827514511a7e02a87931821149e3c988130caa0e741cd85268cab204c3c98ec310061cec31344b38862249c4d9933888ef137425994a727f90f96694970280ab18ac02a82c513161ba4045909b0dce1b7c35b869f07ca11dc5158a1d0caa1d562dd8a1a8cab289438a86552ad11bae5128a2b0e2a1f8c32ac9bf13862e4c4c38cc513f627ac91089ee88ef02142a5894724290f9637480550dce18ac8fa86550d3e28a404582c50dd6426c35b8c1108ee2eec1a18a9b01e61a943aa9215001e10c415986590f8e286c1f289b3143e102c4998b1088ef01541628c1107121ba402a86e70c5647d434f8a290dbe022c84d86b70eaa11dc5154655858a18ac11781bd1b96536c57e44399d12442a02ac43900aa426c37386df0caa208c5a747aba2c6286a21cc0550dce022c36f86b70c5610e2240c589143110e61e583d3861a070c21c43cb8bbe28ac51483d31432162453489ef14621c541e543d3ac0e5a4202ac08b21361b9c36f86b707a61e34ba0805488ef53342188c2080ab1e545158a2908ee16947448481098a015451244818c221ea43064477aad2524c4df43d38f2a1b7c35b91e50f5e1eb43d58a2b07a6289402a84c50e45015638a805487a71b9c36f8a2b0bbe1adc51494cd137e2e4c50f8c8501eb3cd450c408ba1360054615848108ee03d40459603010a0f4c32c850d0f1a1ebc1774323a1ba55aa07ac6b70dbe426c24086e708ee2a9c51386eb0dd20c8c631878d18ba1e744ce8b93186e00543e4834d0f3a31642d28577153603d4ac182f098c70c8c23b862b1a52391c0078c5d87f25a3a62cc99d13362e4c5b187c72ad230d63b58a7a8647019c5538477002a1b9c36f84811856426c35b862b0f320c8c1e98c35037a47cc32f82f507ce1e844ce899b16e22e4c5b1947b0f8e5804a664c358c5611dc69484811856005436f800f08da49147218e4d1c9639aa1e9c62b07a634a461a4323864630de2029602954f005437386df18562a6454a95ab153256c45f24477802a1b9c36f8c2b08ee30dc35b8aa6986f58c454c4477802a1b9c36f848118561adc61b8a9115262a3c51c8a0f0116)) (q (ReplayFast.packedGroup 6 0x95c1318b7488131adc37f87090046098412b826305e2176c20483430bc22bf41a494db127200cc028931b0015102650b8a2916d643720b4c5550c1615543e084090aaa05a2204cc8900310f661b289fe82d312f42aa87b90f2a4812067c67f103a136c64980cf004e125414140cf99261c8c39085550cfe20743e084db1a9e182c067816902d612f43bf803907b230ec38084089927207426d85550cfe1f0439090951913033c30a47238e42155433f881d0f82136c391850f01924252391c81d0cfe3c3439085550f82136c391877f01924fda391d083006e12fca06472189b6207433f855500321dfc22583d919121c842048f0d0e451c8640e867f0aaa157439090e081eb03d42798c930ca532de01785789927289467a8a231452162468989ad16c6324c3ca83e0992728942ad924b0a4d165602c8a1d143e28ac31b87c319ea15fc2d584e11cba26fc4e189c711c2261c421856b0ad2263c2278453198a0aec15182f704721a5c2ca4c6f903255143eb81cb092a424204ac09501262aca57cca1d14324d8c6618cc10ab6005c1f384c508952ba65da92cd126126eea8082ec926f202c3dc415b8726056ca094935a66e29f2449c34f27c1204eaab8a928fff28946798a228fdf1594197475380f25522393c7271eca15dc2bd84b900711c9e07e8af886d71c3c8fe429786d63f2c82e41e385ee0a5c1c887270fdd067e0cf81a505ee0c6c0f1858d0b1e3ebc63584531166086422889bf138e25bc421869b0e4a0e4c917445198ba2174392903283c7069417b831b0d12314c4d989ad1372334c5b188cf10863174228815f03c65922228c4510ade15a407485bf1d29139675384e48847108c17744b180e200047a444479e3a46120e3c4050cf2153c22584470962071a3a0c71b0b7e2f5a211c423237d141e31785068e6f009c37d92d68d3f1e5c6918803073635da32ac6270d3d1826511914b13cd181e62983810c0e1624534914b14cd181e525914b1491175e1aa9139143915e62d0852793ce288cab9920f1d5110be0a093ae868f095c1a343d39f5608aa144d2ff145505061e98140840b1c647c3414b8c4e182a0a0c14b13fe0a2440987930aaa1ef417a842f0282149c313873b0e6e175c51085790caa28a4574816d0fae08148484289902615540a085270c4e0a243ff85d70c0e15e4162834323ea501426a86148c0f27fc0a5c14b002a1eec00a8a1d0c12181c4b882d110261e4c2aa87bd05ea10bc0a085270c4e1cec76f87370e16288418980ab144a1d0435b87d329a51d060d486411446258c151889323fa22c40f782bd0576114c6f880128c1310bc4f34607944210bc0a085270c4e1cec39b85308b43120450e453192ba59dc5114527828214c4147855510261e4c3de842f0c121684293839f2c8a0c4a293c5310282155440987932302149c30392ea8c13155440985310c12204c3c985550f7a0bd4217918114421954514453190263b0a0a5c8130f26174c0a5414190261e4c3a085551376335c3de830d230215e42988a2105ea19546a9862704ce16948f28a17002a287451289e7139a286c51487bb0c320a8c0e58d870d6e288c386893508161d4c16082bf2126056c2de8095028224da3a9c8bf20aa26141f38db50ea514c63c988130e8214c232aca1718de0e2451286551b5131bea0e8b6b86aa26e44218a251a1e0eea4ddc8130f2615543de842f18de0bd44dd8a210fae1f4c1a686b713ce2dac4ff4c6f885e155466b867f10261e4c4dd8a21002a20042e98a2513fe324c4f789ed1b7218642738c6e99271e4c4098741142e34fc7b44c6f908a25644d68641157256724ddc7931026571c3a0c80310020e6c31345a1809e204c2aa879300fa072c3008627100226c43778740885f15543428cd682df26ec8d6409b9442288c30d87751cf2026c0b78a1f27b2153c515826d137e259c2d08cb7143505be4f380190cfe05ba136cbd320d505be2a5861b1aae28ac38f85f1264e05bc4b38b0117a625bc4e1922b0c7e1a4491e8ca91e360684139887882df3264205877e8137026c17a8775139a288c510874509e639e40f08681061a27fc1368a1f103a05bc2a5842f1e1a28746ab871f04ba26fc1f0426d86ca186c0b29701156e26cc4da89b912ba235c8308973108618fc9ca81a31c624a7c1e188c3118a09b4459882903be0f2463780a0813728845118e7901361a046498a1f0a9e1efc6ab878d0f2a28ac50d8cb7137e2e4cb49918e992720742a587c08137279c511867f27b2153c51587bf0f8241bc3c68795103a1c7c4ff8a1b143e026c64a47759cf22884511867f27b228ac665881d143e324c6e88dc10f1a1dd450d89e720de27fcb4989bf196d324e1888c929997154c68387c11927279c187906f13fd1e0633f84db0aaa1e043e093330e4516f627385bd012a147207dc7971aee46bc07d4ab586d216645cb466f882e2ad213cc66f04f219a2648c39319211eb640891ed170e1eb2644c02509b3136482c4321a01217f2089c5a70b0626744cd89a5172630544a987cb049a2384273851d022617e4472856b0262011c6358321284132163648ca91e36412c64c4c7d8b1e381a634c8151af6189c4004c63910e440a56bc5890819201e2e2926a8e8f189c40347178bee17e42418ad6887b1c5c3a38f8b0879317e0218ef497f3) (ReplayFast.packedGroup 6 0x167e3df850d05ea37aa2bcc68106b60ae43c587950d5e4e8c2e8854f0a1a01743b7859e83070ae45c98c53156e1adc468838f2a52083c17b85610c6e39e4a5588d506b6060c2bc878b0d5e1acc39891a30a1214442a9805d0b3f5a1416e41838c6e235415c8949030515e617b831b0d020ac42bc881d16a915e617b86811726314c3ee87c31d1219142b08b9318a623441c794ab021e2adc244952905723f6c46a835b0af20bd459c91b918d605e496845799cc2271c42182d1063630842e4447791aa2e4c1ad82b909e644bc6289139005e23545c9835b0f86060c53184f508ed158617b87451726314c468838f2956043c55b848905723f6c46a835b0ac20b7442c89790db215e427b95088af32e4c55b82f70e8a0ae4468838f1fb6314c24494ab021e23542b0885912f21b6459c95290d1a226c0bc81af03c200844a280ad9726314c468838f2956043c55b8489057202b447285ed0aca167a2b0d30d1726314c55b86b705ee158417c82b911aa0d6c18d8681139a13d450c8a21143e154c7a28a1d10b614322b0c2f90f8613cc98689cd09ea00bc21842f79726314c468838f2956043c55b84892a520ae47ed88d506b60bdc01f885910aa31ac44d88bb10de22045128ab90ac2357c17c8071268e13dc075802b030a23922b0c179035e314c087838f05a20c6c0f096292b1e3bbc81188ed00561c745b180eb0ac21f9a17bc2dd05c20bdc0bc8a2510b22ae42bc49498c3224e62b288e490b70174170819d0bea198c31595ec8fdb18ec81047c1880a1524287477f8b1e2e5a3b2d1030a051d563ce899d16e23e6c61295d7215d1c8e1fb928d0a1d1c86a968f2b0af51bf626385a90bed1bb6788833b0ae9192e3ce8b5d0eb118260428b98859f16b416746078c3e165615f88448af3226c0d74429906e215444388310792440a069c8551096034a204c64b0f962a621f1c4650dda55ba144c129129211b4aa441b78d8e32120c6c25f20a5038e31585f529fa038c0db818d0f2a119400a82890a1a0f8c54d85768513285c0e081c5051106363c8818d292d06de29c862b0bea53f40718a1708ca00541f181b71456400c4ff81c5037a10220dbc1b7038210266a1802887c718ac2fa94fd08d60054725919b2481094e2ca87e084735b44395839112d1078e36a8c4d2d51067e9d780f584a610a401e84091e3e208c2f6825301ea150c42d80190cf228acac8802f0af2067c4fd8a6d1522293c4f08a8b05461384035823907c6334c0f19571288e162c2c3840b18d6112422884c51a590f8e54889fb054626144e086fd199d078e4938cd30a060f8cab8419f90b618244fb89dd2c52292c5348a8703c601ac270858906ca181c310910d13660af446b819f03f915e650989e5141e280c5039353141a48846d28ea8881303d41298019007a19e451585792b2200bc3908409141e280c5028a0726a628348bd8c1f24411c865368a9114be2a2c8bd89c1124e24cc87e95f71bfe10c41f3840b22b5102639086091496102453447218c12296a2bcc02f04a6149e33c816980aa18ac0b44253805e094c01e85790a4e28a465b8a688af328a42bc8a4a8a4f28a42c48527144916563aa8a1c8703299c2c48a4884a718ac02b86790cba196c0e281bd0702100c01483f928ea094c8fa800f1775094e07a803d04a50e0601791a32a81094e50b802f145638e45148a2504a60e04699425385461c5412940f5807a19e407a862b0b2a015c017865d0cb6100c1fc8b9f02de53f434ed19b006e468a2cac03d01ea10a6315867900ae00bc0b4c4290cb900f633c803d005e05a434e89ff13ce289450c859514451bf63ab903b154e11442419016847308e41b081a5130a235c171469d8c562f043738429922a196c21486b28c0b330c1f385f71fa62ed21e6c9c512a627044998927198646d47af8f9b079a3b3a0b4c679103205a201ec679009e00f495e8058807b013c34e86790e1200f430b878b0e8628acac88a17003259044e08cd3143e18142a18b430ec918167448a1b0c0a273201ec679007a013c32e86b714561c24ac896411386261c5128a2301ff3aa44f3403d81fe1d0c33c804f0e121a7400c86fd1456564471c803c8dfb1e542a184170ec903fe02786790dfa1c240de838706fa1a748df807905da0bd45159591009e1d0c939803d8bbe289407f8a1f138627144e3898712a6210c50c87210afe00f415189ee8e433a24a1347098c562f0437394fd0cb6468c20183f9006e466c0b743e587ca21fa382c1a905ee0d94629906f174a26cc36b82bd0576235c5ea91c48dd747bc3c845e1a41200ba1f2cc13136505360a684b285cf0b1431982e719d10f2e16283e5045e2b84567416f8d5e1acc25d846e82d30f2c0e580cf028205a42f0802e82d3050451580cf144a1c5450e85550f721e540b484c50dd627ec52f82a302dd1bae2aa87b90f2a1bac1598a1b019e05043c591ad275e1fb450c46eb819e05042f0cf35275d14c64b289f289ab2e4c1b28b9a88130d942c485bb157505be0b787568797033c1e585552c8605a426a81410f724b6c20493af0f1a0504a908f5b27821c0c4ff82570bb6578c5108531138112f6680802e88130504067805701ea27fc6dd951e87971adc0b484d50aaa1f0417a80cf02821ee4870878b0f1a5b742048f3500ae00bc38283cb0dd6))) (q (q (ReplayFast.packedGroup 6 0x10e16987a0805704d46ce4001816a28ac5c992b306b61f2c24480430496000446882b9071e54a4a558179021e216441b8c6b12f2250c02588e50aca3c0401581e10159012e125863b0d1a1b62015c04317264acc125835b0f96122442c88bb10aa226441b888711a20ae40d78c7f0436012c075802b02720a1202fd6250a65010e15c804300022e4c1ad87cb2566122446a82e100be18dc08c857911aa31b415c88d117263f6c05a805b2c1d010e46a82b906b60b845c987cb02324acc6af805b11a213dc021807704823f6c19781390aca03ac442886f00e20c045134077808613dc08c8489106e21c4065405f91aa0ae41ad82e117261f2c08c8d5f00be13dc021807701970be4038407797260d6c3e592b3091202d446882b910d621c44408837209e09047ed8a85065e0e5c2b280ea80bf235415c835b05c22e4c3e58119256612246af805b11ca01dc180805f1502431cb794077857223945c992b31cf21a2446a835b05c21f2c08c8489000202d446880cb150a46ec1208fdb065e00fc3128623106620d44438871117601dc89c807081972e4c1ad87cb02324acc24488d10572413c647883710b2221c43888bb0962086c2c482f68003016c46888d517260d6c3e182b905a20c6c3a292b30f9637ec7e686b709121b2c00084f30196163c0be8d5f05c220dc42c8871117612c418082fd283e2a044fc862b0b5d05f606588d117260d6c05a87451bf63f343e592b30912163c42c88bb0b3e159444d82b911ca1fb45c18a2a819700042798b9306b602d43e592b309123f3446a82d10ab2032c0f082ff122638042f68f74819715640c28b9325661b2c1ad87cb1f9a37ec468839480032e4c02d8001016a1d1452680cb116622049328a9702fa0d6c3e592b311a2235415c8b83071a0b8427b806505ee239403b832a800305f45c980b50e8a4acc3658fcd06b637ec3e588d1030a00045288b83072b0e3408793d30b3e05e489388b6871b2e4c95986cb06b61f2c2448fcd1bf6234415c883710b2060c443889b117623940d7859f00960e32000c18517264acc365835b0f9612247e68dfb11a2235415c92650196216444088b31136167c17b82dd05fe06bc000838d82f2586a17bcb9324ca0d6c3e592b311a20ae427b806511ca03ac09c82f6830b2e4c1ad87cb256612247e68dfb11a2235415c8d5f05c20c0408c883710b2215443888bb096213dc032915911c901de1ca8397030a01da17bd52929560bdc0c2417d97260d6c02d80b50e8a1f2c95984891f9a37ec46888d50572157c89c858f0ffa294441b885910aa21c445d8b8302fa357c1708301096105f65c9835b0f96163c959848911a20ae4204841e816b234446a8b9306b60ae400a814525661f2c244855905f62ce416e8e01049620dc42c8887113622ec05a817d1bf6167c01f838d01d6159447290f70fd90e36015838d050b408ca94417d94d244e452540b591aa2e4c1d2855905f60d6c3e58e012566122459c824b004225ec42a85ed09e63dd40be8285016a1b620becb9306b61f2c46a855905f6380495984891672092c42c88bb11a237ec0be859f86b60ae419593d304e6408a0becb93256623541d2855905f62ce4125835b0f96380415c848909e617b47ba856511ca05f43118eb2883f060c472429794961b2c523428597260d6c95987cb0b1e0a1424488d106b60ae420f840911c905162ac814517260d6c3e592b309121d1446a82b905f623947008297237215e64c791ba883f18a4364841e828b2e4c1ad87cb256612241d285ed002a016c46888d5057205143fe82fb18da0b74700824b09ee167a0a2c3a5102a13cc2bc80b98ba614d45c4860f028a02e484f4579874a17b400a805b0af22e4c1ad87cb2566122446888d505f631b4700824b0b3f3dd420488548af329ac2738a5c8ac3186452b455980b6289a29fc62b2afd0e961d2801500b62e4c1ad87c305721f2c2188d851d0a0bec2029440883f2344785868d083d10262b28f1902f24f4a1d2c01500b6234446a8b9306b60ae42048a6b14c60e9470492b30f96413c63f84890b262b5442c8855118a22ec43782fb05ba12c43cf8bc32835107e759832e8813005402d8b9306b64acc3e5904f09123a142c78855016b23541ad82b905f631b48dc884e80b710241c08b932566016c0a080b527b2107c3658a711e8a29920c1c24b28161fb205ac05b016a2e4c1ad818314de44e4528418380b62e4c3e181410305016e05a805a881302d45154381816a016c50e835b016a0e0420481411f8a11de2c18a1e88132e4c5b887c314de10242a5853f0ab229442c4893a883f29d47a28a68870302d446a8b9306b61f0c15c841f08ee45943df82f525661f2c59c82dd0d6e067402e865d0c561434017838108621aec0a0881d152511de05a88d517260d6c15c867b1456016c0a08fc10f961f0c58b8430883f02d496d42f7805603aa0c1c4311a1902d64688b9305720e3c62994ab05ee158431b8477016a00bc30c8939148502d615c8b9318a62adc468838f05ee158431b847711aa25dca55810f09123f6c3ee82d10636060c2af80b51eea17b44b540b5871e23445c98ab70ac218dc73c8183057202d4a5580df18a642a42af86b72a52083c17b810f09123f6c46a835b06361a042bc82b10b3e152c19d812d0c322394635804b083d) (ReplayFast.packedGroup 6 0x261c4e08cd312ba1eec38a80eb18de288c50c94d5169240545a3891105822c32066c055145218043ca8a1b0f2628ac50e85bb0096285cab489bf11c21eec51285ed1fca033451081cf13fe01d461b8a1880eb015451486010f2a1e3403a854f178e424203ac54f00e9033650e87951436015451486010f2628ac2dd9569138217b44e28953124e1eec3c6878b1e6a19e407a8a19131608c2025c79314561e5450d80551452180451280cd009628748c289c512a62704493804f13fe041c012802302ea287c3dd81cf1e6a19e407a8a190463265c57c41cf944a073c510404b86f21e3402541cf8c321c548c289c11386257466988bf20a2261cac68863057a3d0c56541758c02072c7ad8dbb0e05033602a8a290f1603340ba8f5b228a04d49e087a907c6265c5e38a1882eb0154514804f13fe1e4c5158601144a1c543ca8a1b00b2288c50e87bb04a618844e088bf19a60af415d81750566218c63b41758f160e1c33c802723c1033602a8a29009e27fc18d8601144a1e5450d8793145605d40e78a1d0f7603342dd9185137e25bc1188a231692114c15e82bb106220b445b88a10482072c50f82b30c6e3cd41e68a188567288c512918513861c54510808f088e23ec44f81d68483289438a86b7247a2cbc5d142318f2a01545148175039e1eec50d8793145628742dd8601144a46144df88e10ad6037c02789ff06361e2c3448f5b157e561450f86ad2a8200a425a8af5135228620e7c6010f16016455f87ae82eb01545148601144a1e4c5158795089a033402c846501f34aec01440cd943628743dd85bb0ec6461202ac055048203e406691a32aa903361ec8a1f01f228742c187950f76090427a8a210c3201541598a2501361e4c515818f14361e2c0ba8a17019a089c1168039025a073c73780290e1611d464a8abb138226fc45f8b9311c2375c2b586d700920434a1141cf80aa0acc51284f5013605d450b80cd045e089c1ec8a1f01f228742c1878d039e1f2c1a6836513fe02148cc41cf87b2287c07c8a1d0b061e543dd8793145601543c689ad16c6233c88081291e4903363c6878b0d661ad470a80cd15d64e8a0bac3d9143e03e450e85830f2628ac3ca818f1d1d03e612083d90f2a1bb402a84f501f20acc512809b27461e34354935102ea59fc50b417580aa13d479282b3144a026c07c86a908da1e5450d8a210e160f6450f8793145632544e08cd3187a27144a989bf172618640c7878d0f1600048268fe113fe540404285e1005227340dc819b039e19c420881651db20c8207cc32509ea01541598a2501361e4c1ec878b0d5e1ab4232846d01f200a47ab82271e4a285c5159501048e27fc02d88ef0b9103e602a82b3144a13d404d878b064a1ab423686af0482288430c879314560f643ca8a1b020e03e450b83150daa1b5c635823102ea322c792808513fe571c45f88e28463008c118961f1c9615da07cc78d0f162b6c11783b32b9603e2192c24109ea01541598a2501361e4c51583d90f2a063c35b8e150dda0c5450b80f718090c563c98a2b07b21e540c79314848301541598a2509ea026c3c58731048259546c0846b0af6153c248424180aa0acc51284f501361cc424c8a210c321e4c51583d9143e1e540c78a1b0f1628743dd8583048239bc35681070d6e1f1c98889ad16c6233c5f38f790ad60c9402481391d7d09061ec8a1f143a160c3ca87bb00aa0acc51284f501361cc424c8a210f2628ac0c78a1b0f1a1e2c226846908be15a418a88e111961b544df89b717ce1f2c1c492cf069a285c3e78463048113d679a805487b3015479a83d90566289440e80550a96026c70a850d024a353a1ecc2b3144a20743ca84f50f010ace02a87c30f2628ac3a28f3525f901563c98a2b0f861e5450d878d0f1600bc50c8a1d0b1216ec02a92fd144a03d438a898b07b22aea02ac7950f2628ac0178a1b143a2864159855913fe01545108579143e078e3f581e28af328640178a1d103a13d44e6806b15be1adc3c044f589ea033a02ac67f0f2a00bc50c8a1d0b120acc3c5924d0f2a286c3c98a2b143a16ec3c591ad19521c2c5118de500aa0f9c3568cc3089a205a2acc67f0f2a1e4c515802f143628742dd8a190b121e343c58e8f142e1564510838b13162e7c06789cd143e2f8c66445598c321e543c98a2b005e286450e85890566286c0f189bf0fd62e3450f830d019d078e5a585bb0b121f946548f7918ba219c48b81e315e22ed4574893107da1da20f1c6190b76162420781e308ae0c542b486d7119626dc490432386461f1a27bcaa11a6d12f63b3936c829f217c1a5814f0981035e6018cfb01ad032e8df85510106032a258c8031a4652f46bb44638e623a0a1c2cae1045e0e12142c34d0509107e017854b103212f2204c62f0c5a25d207cd61f2a9103be1ce8343068a03bc6e580f90c620e3455f8aef0d590e5658e8a08871b08bc11380f901de118c014432fa60a1f1a180c6cb14e10bf62cd8ea285ef144420383ff2122510a170c81518d235ec39a865485a7141c28842858cfa070c175878f2cc509061a2800f801e00a20c2c00116f505f6318946e821f2f04373865b29fa1234a4640eb9032361a065c3f70a1d030e54c8fdd15d902d631580c2815b02b42c7858d10b102b63e587c706d21b5442c4077978e00a2025c0f70e4d)) (q (ReplayFast.packedGroup 6 0x28ac279802f143a16ac2c981690ed227fc0ba85731cc61f843f295d9058a1c2c1c48de500ae18ac05a8bfd1cfe08b415745738b2626fc4e289530bf2059456b417589e619fc515802f143a16ac2b989c502ea1e222b9c02b1cc634d4aec4169850a19fc51584f3005e28742d585930056156c8888a1b02ea05a2090ca1f03c60a1433f8a2b09e600bc50e85ab024215cc466876f02d305a4aec476f8b2626fc5c984fa8ae7048471b82f50f86287c51584f3005e28742d581e30b2600ac18989cd0ae63324162894d16c61d9e60895d88243287c0f1876f0ece287c0f1876f1c7228ac279802f143a16ac3e18593139a15cc0b28cc919ee253c1a68b93024206623b7c2850cfe2334510859313fe1c144f3428589e61f0c0cf41e383c600ac955876883c713cc01789ff143e28ac50e802b050a1a145b7854309c228840f18a1a850b287c51584f30b2600acad28769005e28742d589cd13fe0594186828519ed1da6168876797e2287a293c0150a4d0b5630c86cb124624a4493884515e626cc5db82d50f9905ce0928172842725b442286910d260afc229844f04262b2a0e5ca29103218040158555173a19e43428767167a289451089ff13ce050451586012006285c7ad81cb19ea1adc41547679452050440c802b0aaa1ef45ce86850cf228ac3008313009e361c51285df1442288c5a389e68ec720748c04175938205d44e2475f87de161c661475b98ba3de4558419b97b237320bec02b0a9e36c206bc06b1aba24b446e83a0817f005457d82c5168a035c0068633045e3a0c59387b50d5e0a2c22f80bf296e066a06bc17d01ad1d0e550879e8e7b18b4399c79728dd0f6e31683db0cb50b1e16392508e6317cc1e143ff87fe29d2393c9871d511c6668f83c281c700ac38c408b8116038a390c02b19751c664028801073a1cd41f1441b883636ba02ac12904c60152384ca85151a46dc54946f98f0a0aec15e8643000e559a379c4050812349a346c2ff0d191bb634184d708951b763cf8b070c8d1b6652f8a5714b60ab443f87b08d8f30e43cf46a989a21122346c1a916ed19ee1b282e320ba017467286428ce31c3472c923d1e861d4439e90568ccb0d9c9438e1a8cab2dc457f43cba2421d1a1c2d06111e2261467542e78c660e120a6c2c51c8613cc1a6836706d221544808da1033a0bac17882e7010a54041e5814d1b9518ee11391988c533f5c2da85b70b2e166456346058e362ac22faccf5284905d6493893302e9178601583111841172648a93208b3f059467b433f867e47ba19dc03700660cea2bccb5b18d51566015873289eb3e4c22b449190b225e436e447ba19617a2231c02b02821d6c405860107c64bac5c044618bc646ba223c0370e6a1d82211c62b13a9107e96c8abe883b4cbcaa443ff97ee296a1f1c02b067600e4aac8ec287b3020c18581c308450c86203832081ab33ec06a43cd8c5653f433043b390ba405a1c3c6751f6909aeb828a1482a7054c621423f8b7a0c1c0b28d1f07820d441e141e783ce08c631087152c6a1f844e089bf19a625bc33484a31cb1079e5628cbf1e8e08c4812813f10c2228c55887151cb248f411f89b3136a334c5e28987191a1e7c3a8817f03ce075a11fc7c90f8e046c11f847b15a908c6310871504d6270c806900f04e608c4b17426b8e2a261c580875104d632321bfc7151346266c4c38b63201e1d421a3c62d0c5e300a190c6f30cc50a268fa8f64816f046c7ba4067ad22288c91f85da809b00cc07e80b7001a0a2402682c5163d013614480b7001a03f403380591e2215dc3908461009a0dfc9e086f90fb1019e14480b7001a03f403387210a11019eb2b80670aa63c4414480b7006a359c288837f00464a32033c067051302dc2368f1080cf005403380fd1ea228a473c8288862b2d9461f4289944e56ec5bc95d9207d066673c87c682072a5c5a88a84816f03f42bb810323de05540a980b71e21040e8f780fd2cae05541a5810303320a240158790851347bcb2b815501fa0d2c08181990f2200542ee879880cf03f401a831500ce47bc1a3834b0f1615dc7888153016e11c4081848f031617d205bc0fd068a41e423294f1051200a2033c06718560362033c3ff0c5a0034190831501fa00cc05b82c500ce0dfc2bb406780ce321a1bfc00d006608cc7888511219611849e092f0864303f4019802b1f1e0c842bb8f1102aa0c94288834708c211b401482330252432a1a3cf8f0456040a192c3ff04565112190c02b01fa0c841ff91ef0456542c83c432180563e3c07e831520f21e3c1628c870cf6541c3308263068d0c5607e8af685671c6463c42538d921b1c635424194ee2974a3b85a7002a29aa118d5b9130505d64a9860481e723845c984311a261f1c3e5856b0ad21b4c368810d079e128c3ed40cd86c63d2a03ad1eb15f9015648f8028809723dca46402b8f2628ac3ca878d0f1601545148601144a1c540258a17019a03cc02c841f00563494a7489c7108603ac95e807481d7285ca6a860113fe1d7c1bf965e819b033450f879514361e4c5158a1d0b761eec0258055145203ac3a186792b8e1c2433240eb80aa28a4300879514361e4c5158a1d0b76012c50b9569137e1eec5108619083a01545148601144a1e5450d8793145628745108447019a287c2dd804b142e55a44e388431386) (ReplayFast.packedGroup 6 0x28742d685a909c20d341b4836701c621fc4d989b51372249c4c388430d96164c27f82fd00ba31ac68f82ed10ba1d643a882f50be609ec1e040e381c6027401589cd061e306c51040e3813a02942a180bf0b4a36f40158a1f0182164c071892713661f1c5108c112ae5038e0528543013a00ac5df80490156006450f816506ce0da41aa8015143a02fc2d685a909c2164c27f84fd00c20f9c07188e1129e17fc2628f630cf22882071c4e10b26038c4da89b712e6254c2ff84c9106e04c463140e389c2164c1229217106e31ac2148887121a001422b9102817f287c0248015143a13842c980bf199205944a8894f19ee249c5c988e106d20d9c27e887f021102fe4e6809d01c6287c05280c10092005450e802b0f86151c079814f10fe1b2c4da8987249602fc66289e6817f0c3c2a3802b0e1602fc67a414f944203ce04e802b2221038e50b8a1f018202741688049002a2874270859301c617dc37e84c901e626cc4da89ad124e25cc46784fd0ad215ac7f283c901ce039409886cb02aa33d43448457029e245a0aac4e10b2626b4467856b01ce15a44d9892709fa0f247f28155215e31ac30f890d1d82115a0aac4e10b2626b446785691366249c27e83c906ba053c48b8457188e4ec20a7c59310ea04e2098c3c907e63b2c47e8903121a217401084570e26084436989aa81e7285c02480150bad038e2708951129e249c5c988e109fa1f1c4a093870ad20f9c35b844d0799029650f809d031e029450b82d104ea286a052c0c1013a0124162818f002a28742708a1f0b2600ac0528131222219e407184ff09fa01741f3814f01e624c45c9941481e713cc27085930f8628940b4894f01e623a450d414f803247949bd4131818233d40248015143a287c5128593033226dc4a98a21059e09a451140a5814a030404e8049058a063c00a8a1d09c2287c2c984f300561a247248131029e05540ab84ff09fa01741f382ed23320bc48f28027044e098435892f926be527c1ab41578182012400a8a1d143e249c4d981e3144104c60158d350139029604e82c5005604c4608804902621cec39c8039073a00ac2798015013a392434482c5031e287450f814f02aa38641a180a50c75055618d84e10b260d348fa87cb08ea26cc4d689b7124e24cc467895309fe13f42b4856b0b9e22e47df83c911f102960b9962d02ae0294ae6414f805602747248689058a03042ad8a25061e492c4bf805d18060f1406087c300920c6c0c78015143a138450f859309fe248c5b88927182a233c4a789b31a9615a42b586d9048a3eb447c413181821f0c04e8049058a063c00a8a1d09c2287c2c9802b286e04c42ad9111061e1bfc0cc8edf1cf21efc5a289b326222b049058927089a10ec21f849723ea5842098c70b0182027402482c5031e005450e84e1143e164c07184ff00ba04c41868b2305de0d340e18cf702ca0574aa58a2504d22762098c049002a28742708a1f0b26027407184ff00ba13f41f3870b01821f0c0c7802b003204c43fa865702aa053c7c78d9706a624c44a781698bee173c2628cbd1769053e07180c1031e012400a8a1d143e164c0cc8e79136a26dc4c38953029d055607180c1031e02740248015143a138450f85930cf21ecc76f8e79171a253c4c1814f944a0b3c37e8f030522173a098d437058a15641f18b29096a12ec22284430cf21edc37f83d505d9038e060818f143e164c5b88927129e26cc51285f9242e552a060c09d009200ac4088c9b2ce219fc5e5801902620b140718d7b018238640aa91f506e2200c0a784d705061cbc1198495001a39942224131813a01244088bcb031e0b4450f8a17026230743978811005601f45968b6c8263288c1058a1a818300ac4088d7b01c619fc5b684c109a2503204ec9ff0262012404e819b02e902760b48049002a28742708a1f0b2613cc04e80c109f502760158a252b4a149c67a9573013905d60b481310092287c01592010a8e2ea42918a2513ce452c2938a2282d3287c0248015143a04c44ff8169144213842c984f30c3205d43428543050a0af451283e505aa313c0ce936315920c4400b810704fe4a8485e42858092005450e84e1143e164c80f931083c721fc51241758092005450e8a1f144a51ac1f2416993fe04c40248015143a138450f859302ea05a40cdc7ad1ae105d64088015143a00ac30b8edf183a1cbc2d28d770d3e12c440182871c461adc35a87cd089a40720b4c049002a28742708a1f0b261f42098c049002a287450f818f143627fc2708593225226cc4d689b7124e24cc467895309fe45747cd915f0ad617e47af8169026222fc8568ebb00ad042612281090ad105a65da8cc10c323b2209cc4e1136626b44db8927119e254c27f856b19923c0c01f806e82431ca43ad41098792008448183f280af00fc08580e88093287c515859309e600bc50e85ab1d1e015c50f81e3050a1d1451584f3005e28742d584e10b26285c09089b3135a26dc5b188cf12a61f843f28f79144215a42b584a70272186455888bf11060124074801d0212066c2fd412183c60a14279802f143a44e4090802b06ca27fc1878dd0824313cc0178a1d143e28ac89c834d00ae164c0cc81e3050a1d142d587690ae627fc3f28f3b058a0e242ed8345044e58b48cc40b580d62b5a02bc121143e078c142867f0e8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f4c46a87f90c81022e50c802f143a01240e5899714521804512831113ce0a8c18789ff05ea287c0558a2b07f600f451081a90116032418d8a3101b20d841b180eb07de31ac0698881115222bc4708953205e0b3c07440eb94320124514860106220c3c017803d144203ac30f89e713fe06a4076864281d70bd418789ff14560c444f38a19009228a430081cb005e0fec01e8a21035203244cb8a1d09c2289406c836106c603ac16f8a31215e03b480386430c3a2b32076ca1d143201240e58a290c02289450f895916c61a52075ca3105760b5c857850312be481a06cc9ff13ce28640248a290c0200f451081a9146228940e58a1f12aa0b8c15d8695035213844e089bf12ba471483088e1200e1b3c5e740c9943201240e5802f1452234c5b1822a811727fc50b85df2b8e224a026c31113ce0c3c4ff802b0aa61ee40458a290192013400a8a2b103a289421b8a2101e603b450b40c981820c444f3830f13fe022c5148109144a10dc51081c70192309a045c02b1756022c06c802b0aa6180449b8a2b144a1c5401585530c020c3c4ff831113ce24dc51080f501d628740d482f50fb20d340ae83e11382235c8e28ced05c505760158553069a0c444f3830f13fe06a449b8a2b17560bd48ea83e7238a270411540f5944a17d451140eb8aa6107a06cc55301b210140ae40d98056154c49b8109062203d2026c02b0aa61ee400a92d90a1a14240458a29104601347d58701080e251a026c01506220c3c3ba804d2ad9022e2a9850d002a0c4418782f50056180402c8bb1083e0d3406c824719b2571c075808b17ba255207ac0f517ea1014204422b8c02289450e8d3d143d04263008a290092286411589e70aa628740158c210f72355c17a830f103a28ac4ff8a1f07f6160c27d89b3135a235c5b188cf021209840d48a2084c3067432795d882130d945d28bf305c61e1c15d856b0ad22aec08584a7021108ae34085e08283005450e8141143e28840248a1927b2289443f89b9108626dc4a989ad119e26d44b989871366334c4ae86cb0a9e27340b2802b05660f9430c913d07ce05344f38d450d0a27fc46083650356504c0d18389020a288c115870b0e761ce46d38039098a131c09684412406102c33641059cb204142298670845700ac4e68141143e059400a8a1d0b0643d20a6c015143a050450f804914324f64512887f1372210c4da898713662574365854f00561f0c21b8cc51da235544ff870b19ea179c264814c84231544379420b873a0e6c01c87350dc2084458484b904161ac2108c6e10f161abc105c3330fa907763cb8b871af9076e3e387cb24ce093424391ba838324f44d9884c833f1d241028133877604cc1e14177a4c219ac42a8177224d066e1b4963a82eb0d1ca1740c18182072a0b9c73b1aed05a6288805d08cd05765cc80810a1d013602680811c2a30f4b7893a300525bb4123415780fe0d1c5954155934a254c4cd8b6314a5053e91c913112b504c60b18cf68213314c4d688cf0fca0e4c7bc83650eb621844418f190ad6015c88682bd01d103fe60b8a1e80b7012450c80c1145603fc0c7805b142e0d9416887c30a1a14241fb91ef09ca0e2450f89cd1df2286a07fc7c3018200ac34287b9104628ac1b282d10562042451587c300561a143dc8823056214bc8f780ff071251d41d181310d4e35042d28dd50d6e39e40e08fb4826317a427c852c821314bc8f7802b0d0a1ee44118f3519b203fcad99475074600e49d182ab045a0424342802b272e422c103877b085610d4ae8850e821356047b2847b2c4a14b207fc4e50a19033e2cb886480b728ac18d805b137e398a060c0c1019e03fa060c0c10a96042407fc14101fe576a084c02b22fd03fe79a80c081e70e045c740ed8a9600acaa283251f563e3c85d40e398ba40ec42e40c180922862052c5bb0c322cdc60a88cf0a425b4447f92550ad2103c27a406b8542272a033c5bb16c6233c5d6875b0ad6220c074404989e6194c3e180490aaa0504052802b0aba13cc07680f5144a4aac2c480c10a5e019ca648d13045651f2033c049028200ac2aa80a50aba13cc07a92ab14561f0c07680c10a5e289433c858913fe26cc46b8d310bbe47bc4da8973124e13844e6806b03fa140c0ce83e70cbe198c31586b719ea468403340c193fe27342c48c1913661bd450d40a58f8613cc02481410aaa030407180ed005e28742c4802b014a289419789b3124e03fc92580f3143903fe02481410f860b92079c04902821f0c1568589009205045158c610c910296024814114561f0c27980e30aaa03b40178a1d0b120292076c02b177e067a071c02b0ec50306024938b0f8610bc02440bf83b60774145828d1d0502962f682e5144a314c4d68b63136a261c29882a312ca03b4aae83930722331481d885d0eae1b4480b404981820124512409d9dae01ba024c09d014a150c05f85a51b7a00ac5df8a1f0182164c07187cb136a26e44c388430092444471c80f3230e1aec07f40f380563042024ca1f0b26012400a8a1d09c2038c3e589b3124e02740528543017e16946de802b177e030427f805d1442164c3e589b3136a261c4ae86cb01e617cc08482f51ab60bba084c5930f9626d44c380f30d9626e442184f30f860f0c3a58c5a81e71b2c70840e3813a02fc2d280a50a8636f450f8049002a) (ReplayFast.packedGroup 6 0x289c00a8a1d182a16f44b68a230fba0c1ca68816517be26944d385850b02254c4218d950bfa347c11f83c107860d343ec86b707321c4c139923c807b00543dd803d1452203402488450c363c14510403d943e286c0088a27002a2874467818f0f76160c2b4844f007a1e7202cc8e50582084a027c58318950126a1493b92b8d00f64ce88e11726160c6eb864d022500be2a88549139a00f44f385371436063c0248a1f002a28740088a270c5618cc3188a2100761e744ce89a3133626944d38bd3160230544a9884311d216f42dc8161081e00bc18381651db20162024c18f002a286c50f89cd143a00445138013133a268c4cd89a5134e2f4c5c98b01182a254c421915f11d216f42dc81610126103c027830702ca3b640248a2100b301643ec8ca1069a1c6451240598c321adc3708b35144a31d49894049809216ba027ca1f143626745c98a29005e375c51086b70b5d013630c8beb04f2480a025c58d038100f601e8a210c56012c36f8d26809700f45108015143a28940088a270c5607842a884050a9214dc4e68e7d143e286c0c787a5133a268c4cd89a5172620fc60a89530b7a457c474816101260124330819d0b72103c78481e903d60a6414f80af1d0217f2024c6b70dce375c514403d83c2005450e8011144e00f4512804915421e7c4ce89a3133626944d38bd311aa261c60a8953108615442a48537139a0c6450f8a1b031e3b440b28fa90b7a05841a685fd06a2451450b87d9004a1adc0c48cc513fe09ec5818e80809300f45128011144e005450e8a291a76160c2a48a1e807b14dc0f08015143a00445138a1b0aa2152473e87a3133a23540179429101a04d44ff8977142d00be4ce8b93143e28a46eb802b8daa18640894013a6ee00460248a2b005628a401e801113ce2884009814d139900ae0248a2b005e202c01587d321161f5a015c0491456202c015802f0a9e1ef40088013101600ac189804f1b0e01f42314049809228a43008a250396287c3ee804b143a1a544e388431386261c38a801113ce004c4e68cc51fda3b42025c049145218045128715007a2884017801113ce004c01580590a9e1424200804b13fe0c4c41587bf0d6e0232024c03d00561f0c97e8763007a00bc3e192fd0136288400889e7002627340158a1f0a9e19fc3df8e39062617c411c8049142e0b14721802b2cb501263148ff8807b3cd4017c05b143201240e58a290c0228940178a1d09c200440158679007a24dc2a1804c80b7286402481cb14521804512802f143a138402d804d831e013202dca210a86186400889e7143201245148601144a004c4e681cb143e00bc4cb8a1d09c200ac3cd816500b6013c31a8a2b009a202c2d285ad0b5235a4400872107120a3c9858fa90a5623c4205892719a613f427f866d07da0184784405b8022004c71c861913ce286402489cd039600bc4cb8a1d09c227fc9b181a901ad013650e8a1f0022279c00989cd132e249466489ff129e255c02788e11086285c2b58fa9063e3b42008c0110182287a008c08b009a004c015808702fa33443428d450a9e3cd417a89ff002228a40a0805a802327fc79a8a1b0bda18044058a2b002228743dd8585039d0046300854f031e004c02c85190a1a1424235805d1392004465c928f10f5021e02680870191022e04580950193013429c8a29002600ac6a289ff00b63ecc0a04095802627340b2808b145217b4026802b031e33dc1b28d4513fd022e2f6804d002627343008087031e022c3dd801514564864ab4408b809a00ac6a289ff002627340268087143617b40c7802b118205942fc8951129a235c4998b630a3a146c668854f0822103c4058a2b1ef23cd404a850d144201748c1404d8026273450c802f0092287451481cb09c2287c4cb804d13fe24942d589a1031d013650c802f143a01240e589970d0a287c00989cd02ca28a4300802b196a202c31a8a2a8027004c02689fe80270fd4009404d811601343d9801302fa022c02687b3002600ac49f89e7009a28840648a29086e19fc512404d8026154c015804d0f7d032604589e7144206a43008a250546202c5158819143e4c3400985530e2a20ac35b80c90d2a567c50e40c98c321c544e089c312ba22ac66989870c8607bc5f7875707ce00446db408b8026154c0158d7518461ee44f389ff0cfe3e145128a2101ea10dc51481350026154c0158f851442308c4ff8d7513ce285c7568f68802700ac009808b0ab61ef2045c08b144228640248a290c0228940e58a1f0056202c515802f0e2a186450e899707f6138434a92ab138226fc4e189c713ce2574669891111c2261c42182a320d244f43218be917de15ac2b48f430eae1b3c0f2849d079e1a5c3ed408b802600ac60d401394320124514802b0116202c0098f851441004e50c80491452022c4058601144a0c444f382a3061e27fc17a802b0352004c50b834f1d5a0e12009ca19009228a43008a250622279c18789ff0352022c405802f143a13840e5899705460bd450f80ab0c32032406c86432cc225844b18bd31436210445889830d3e140c0f7870b00da004c3a88f4310921b3c56a40d983520a8c1f683ef01a622a447781ef0026211c42588291462019446c88db15e6563442a869702c60d8c08e40d387de0fb45e983172b1a2b32064c61903520aec0e890c11152)) (q (ReplayFast.packedGroup 6 0x84641d8035002a2874514847705de13dc50b412b8022017c01b81450e5e00ccaa38797107600d400a8389073652f414095170f1e18c48d1846f17f6122ca07877b0fee10b43478cfb2b9a10c418c82ed0429017e3cb872f1aee202402f84190072054421687970e5e35dc404805f083200e40a88145002a04ac9af802709161d82095c7970e5e202458781450d624d9412884270ef5017e3cb872f1aee20240a2805f025607ac5878533042218c4b12828709a2130a143c2110f1e051439784af0d561dec85184468423051439786ad0f9e0842095c7970e5e04aa108c4af088d017e3978d771a46051441d80350ee2017c0f581718f2e04ae6bb880913120e7a02fc7971aee202400a842d1a5626242a2853702e200e421884c308d25894ae6839f05de28a4234845f18ce31944ff834d00be04aa0edc8d5210206ee5c98015143a388c5ac8a33074a28220b6c011002a2a5451d8e8505ee1a2c45641458022051435b883b006a289c00a8a1d1452052661890dd1bae28ca0a2c2ef006a385437186b71076003c00a8a1d14521e744ce8bd317261f1c13084311b0a021430c89950c8104966bb87f71bd9047e80485f681db1b54089409184f21cb201ac09114520bbc617872f006a0a6450b800f102a200c3c58747002a2e4c0a288ad21ba27fc2d0942d005e58f445e822109b200a2048c81524dd00d60088a27006a2c3c50b872f102a2e8450d872f001e205401a8b0f24de2e8400a8a1d01da047c04885491432162451440918022029c00a8a1d09ce136c40a86150c1641640a494050c4e04945e6940f06321adc510879f133a02445e98d5b05e5047e26d88150aae1854305816b0c4e3854a0740ed89b628a42f38b9709ee029c075c683002e155c90240a780224f6c51340358e5e20545d085d509a649dc400878d0c16184401a8557014e05b4b519355023e55242348415098502464ce95c700e73a64510400f801e205439786df01d5003e17082d5045a1cbc36f862b0d5a003c1ce803908d212bca1d87f10dd5003e0078675077d003e17081db03760b5439786df03d618ac356800f05de0a1c00a8a1d1552468c24691ef01da12e49fe874d068a01cc1a69549153a1e84048899d13362e4c60a82110f960a7c53c421185c2076c0dd8015042210c20edc2e103760bbc143862b0e5e1b7c356844d0c6e005450e87dd0d121d140f985eb086253444ce8b71172623842b484391d36076c27e412b825603b2186cc2d12790b86315872f0dbe1ab416a80150cea197434e83be850f0bbc315872f0dbe1ab422682d5002a1e5c258880d061a0b841878037050e468c40485a51956005450e84310f3a26745c988e1142e15a427088ad149d0c3e39786df05aa18ac35682e10f2e00546bb8809061e468c6f7430f8f2e1cbc40486df05aa18ac35694a705c31e5c57d81eb045a00e46bb82e0861b1cbc315879705aa0c34404830f067a4b0a187c7970e5e0c34404909d0dbe18ac16a919b0cea1972186c6df0e5e18ac3cb84b1101a0bbc16a8015143a16946bb822d0f3a26745c9830d13c2273c23b88ac861b28a423b8bdf18ad0bf60ed943885ef004400a8a1d14ba139c1208a951d0a15a2177c011144d0b8623484b719f614ca16ac6df0a7d084636f821085973b7c3cf899d12de1a4c4fa8a7d219a2832158c015143a293c218902e854b1abc00786ac853f457c52f4299902a0f2c170428d8d6e2a644fe8a8d28be2f444d1872715250a2e2a88fb2842b285c50e8ff5042a1e8461f94c4842b004453b89df14222a5417c8b9082a746fc6de841702a62d020c5c18b04290a16b8a8bc8850722ec138427f879211e447c4275a3461442134cb1b223d0236319808c831347d40c442619bae1f241b28a08847f141c109412182421f8211dc2fb21ad08ae0d490cd0d1a0b6c08b84e28427144417b84070cb25232105c5f70a36127438b417d86ca0bec63387a11c3616642cb899b178a1b245b18fe915aa4a041c8817c83e71b7c3158d2683d718cc95240f3a1260af407941e98c320bec9ce814f03560af43ef9235105a0f1c5f6417f83ae05fc0028c7283cb21740f28d4b1db231aa0f2d107250a37da0e7c38f237a0ee44418ad504760cb20e5c5070ca22dfa0e3c08329f107063ec834d288106ee397880d0dc2328c105880327820de43c58b131cdd060e125899d11aa266c7768c6b092218640d18f01108905de0c1817682fb05f42da8ab082fb26744cd8b9316c6214c3f0405f8c6618c435584b9096e017c0e6416f833a320c320416187de44f20aecbaf00da18f41d0414d8726171a0a0ccb322ee140424283ed18d620c415e8eec811347d4203866105d21442027c089009d047617d8b66821306a433d40f58112574a02ad2372326152402a850c81e713ac47240ed90d205ba075c4db0cea1dda007c22d044e0e3401c845f2686003a06cc6d515a9035e70180c98c322fe458540c191860a92057c99b182a268c4c384ab248e364c83b409b94ca005454240958f42266c5d68b15158d023616581f28117571c5138a1913fe27347f18a16810f293c6338a4c80fb16940dd8e8880b718bc55e404f8a12143420095d4809300bc2a885490a6e004e01e899b002500f60c78a1f144600f451280150f76286c50e8a230022289c024804f1451012651289cd0022) (ReplayFast.packedGroup 6 0x219a1cfd03d0a6e33649e0804f0dde1f621cdc53507a501664ce805913350e361b38ad4870b196c330867d12290e0e911879c8703161468f435d95420bba164c79d133a2dc424f90ed0592171a1abc75109061d5a1a9c16b0c190d460b58bd10fa50ad62d882b48487006c121433daaa626c2098c5990261054e29b815283cf1aec0f340098abe0022199c55f0965002e2af800a8663157c239432f8abe11ba196c57b14390c962bb8a1c863f42ec50e4319ac3e2872078c0f1143903de07b8a1c81fb03f450e43138bba2872188c5d114390c3e2e68a1c861b172c50e42fd88d6287217cc5d914390bde22e8a1c85c311b450e42d588ca2872016c58900590ad638a8f2e8563151472f42a58e1e23ea14fc5890ded0a663e18e6882a7032c0a9415b85f2056a143c2fb16050a0686180ec80ef152403b41978cee065a13fc47f0999043e315810e84eb14dc33742618c5e133a120c24b0fd908562ba8a1c810f15f450e40118022021a045c0110115084600895ba8207004408141fb802209020fcc011056907d600881f483b700447c641c9802253ea0b6c011276d05160088ce6827b004418c413b8022207a09cc01113f104de008882482570044544411f80222a3a089c011104103b60088a9481d3004441340798022297202fc0111499011e0088a10806b00443cc402f80222a0200ac0110d0d003e00886890e8a1f7400a8a1d0e5e003c01a883b028a017c01784310bd601e40238a77152a2a0452e8241149a03b4098812b07ce03a466140478fba17ac00a8431143a1d1451480471d3629145208df30226291a023c11f14e229543ce861918ca497c771899d1346266c1aa836906ce0fb41f788e1160230546358b4d1102243422b8046823f047c76985a90f3a3194612899d134a0da41b383ef081a254c8048d18823f319c5ef8ad7129e26742fc85f70f420edc3e589b3135a04e449388cf10d650e42b4890d241a0f2478940ed80221f742f58015086228743a28a77152a2a0452e8241149a04ac098868301d250e41f680ed12a2253c4998b9311c216e485087db05ed03b600885f7199213144ef8ad7002e24c4222840b11d103a64918b71124e30544a789b30b7217dc850900880f300443ee85eb002a10c450e868900f229dc54a8a8114ba09040768a4d13f204ac30c81310e0a0244635885516762204486886f142e07ac01d80e912462dc459b8c15129e2d3408f40e9802229341208a77070650e403783ed19923c840164079802a28743ee879d133a268c4cd89a517a62dc4470883f160230544a9807914f22a0c52f8439149e0ac44fd82cf11d216e43af8f031f5a0c14207918c80f31e744ce8b9316e210c4344807905fa291a03cc43118ca0d9c1b4834d0f3a267403c8b93115a1f1c47085eb0daa18646358ee311020adc023844d0d5a1ac431986312d720bc460180e8808f15a42b7813b265100be0a28047155200bc28440ed802218c43568469089a003400a8a1d152a2a0452e82f702da3a1430c84e7127a232c1528b0f117e26dc15b90f8808f004402f8145107600d4007872f0e8a04dc09e8a27002a2874344879d133a26945e988e103b6254c18d81eb0076011c03c8a791506297c21c959d0bf2186427385690ad6190c0b1827e80f326745c982610f96314ca758a051412246c07640478f3a266c60a89a31602267400a8a1d0d1219140e485b900f2011a09ec137002a287400780351076017c0a2872f0fba1d1409e81f90f3a26744d1899b1602305451480e90c8a07242dc807883f3004453b8a950482539c4ef8e850b3d01e600a8a1d09ce2e4c3ee86890b1e16346c281bb209e186464781eb10aa31ac01d883112fa01e20e4ca130b06282209ec015028a1cbc00b8551027a1ab43198247254d04f6341813d091a1bb209ec46f26be1aa209bd209002a287439780351076003c0a2805f0e8a0bbc3ee80e908ee28a2074c0e914f210e476a40e98d1204dc5388a5513ae18643ce84e7060e31944ce89a3133634dc67e836906ce23845808c1514661b546358b4d0b7a07ac440890d12fa00ec074807908ae15ba09bc13714ae274c3ce816517be31944d296af0b520da41b38953201217fa09bc4e70b4e2f7c4ec861902271e74095899d02264fe2098c369026104ae36a93f91582253c09b4091a1422ab47e34079881e024443140478f3a266c60a85b909ce269c42189a3160220fc4ce8bd314f22a0c4fd85850b0223a48af8619060a103c7718047231a462409e92391e29017e10a82110e5e05140e481dd05de20ec01a807900be18c4554841a80f3005421882c515f61e5c5878039101244742d280df02560c34158405f89a2017c20c833080bf178c02f81c904225b84397814503d609d4014807923ea0b1490a82ed03f607e43bd427588be125c21084c2842b0724397814503d6084416287971c8600bcae9421180220bbc41d80352b7628a407fcb7b002a28745c980ff13fd072601a92e9143e20ec1778015143a1e744ce8b930bce2d62095c015143a35dc092822d223a0d3435880df0f961134345856c80bf00443cb8145107600d4007872f002a287402f80370066551c09588090b4a08441168c070d5e1ac41a6878f0c621134237911d004e1df406f8051039209d4a17843105ea15b449e88cb178a26dc3cf87cb1529))) (q (q (ReplayFast.packedGroup 6 0x296a012c01321220d3417781b3039e1a84a148025207a287c4e68a2529a205944cd89a5134e30544a988430786063c50d8bdf09ce16f46ca8380839f083400983750bbe0d3417781cf04ea080c53d42758bbe53444cd8b631716287a0e7c20d039e004c84883750bbe0d3417782d5042a169450f8f7f0405083600981cf24660dd417781b30bbe07665128b671455073e012801306ea177c1a682ef0366073c10690c903b1073e0d982ef00260dd4848802508ea0d343d089a71086266c5b1899d11a2177c50f81cf040743244f141cfabb21f8c2db936907760ef40b181ce819709d4286402580260df41bd8076802b1b745104013a41200540098203009203d200ac013228a02143ec86e11b0e4db409b401385de338c00980830aa2032c843819d1dbe143c1f38ff2802700946718015002510fe53f89f3126a3312009c025246e004a1dcc3891b8a177a012d209004907265bc821c804b07241dc8024836b46b43f085ab14a900960e4936d004a14441fb91bf05e20bb409e81b5006a23ca206c32d1e560c921eac2230b662f84199423f89ce08742dd83890819084e52a823f0b9d016e1ea805a83930bbca68821313362d8c04281c9143e177c1e983d597a21f621e9c43f145507260e488e68427084c2ef82ef2aa60a9e15394d0873b177cafc42a793362d8caf18a2a84eb0f541e98508842706cc17788e704264ecc2a480f5010a01dc00691bf004e088c2d98be115fa0ccc01b84710a1208541f385a52c561c22131c7870add097e1ce800a841b083453d423f8b4e16ac5304235946608d469242378f4a266c5b18a1b0b763972109c609042508765c5916314a9083650f85df1c5900963eb8025026d06fe04181be840700348df9145010a0bc417681b5027908062308237161e35dc9e240158fae1e5c29b80f5002a04f471e4015a8520052012c6f1291a084c11f87d9004a009c1748e7483b3275c8ce89e283931f5c5e88136837f100428541b3a412029a0a9c5df031e3dfa021c95d178a22fc0218640828b04fc934414382863a9c1968325091a505a0a1c50d0a22180c246821481f716ac5eb409f8cc2067464f40158f2e14dc81e8153017a42440df82f1002a027a05ec703088500562e98461207a137429b8797017a00540a2827501f611140a182630419050e10889ff00ba1794230914f05de097c50b40fbaa02424471e40bda07a14dc3cb80bd043a42440df815304ea105c720820105d5027e81e880f08c2203426e85370f2e14b404f80bd24124dd4a1b89bc813f0bbc40685370f2e14b429484172b9a40f4407846109ba027c6de9091017706e40b6409f802a14dc3cb852d0a52105cae6802300ba1a844ff8211205a097c04f80bb01f60ccc225814307ce072205ec0230f2e110410e852d205a573400b80fb017a06cc0ec82a70405110620b8723002e390212fc2b924f508766bb8797054e111c10e8444841b40f422184610d4222342848ca10a1a1f64a4683e707ee01741a693c113fe0cbc220820d04222c140e4420da07a110c286850907ee1a84230832f08821f6412d825f04aa4f04a468ca10fa62234011811f041a285a220c79726de1104ae6852c841b00bc4ff83f70f2e04ac6068139088e14b42948fd1205a109405e820c888f1e5c6bb87f70fe63374222cfa311e5110e014850d02521f62220c5e51aee118429b95ff02e6551c027443f97161f7409b8c0108771f4c3eb8263042a2cc4192443985fa0852068c67701a110de3c786330c6226ea21ac2d50d6510c607b842f1ce20c7a217c2e10c621ab2216c2d52a810d263c78631063e0d22215d60b00720c4410a44298e3a1812213c6ad0f9e0b5401444218c7e191c30f824920e9106e01480f706490ffe17e830f04290b4e9fd8081213d07ee16a8214831b413c7048b0a820b1e7494b91a5133a268c0d181ab11c225bc4c3889f020905a6270857f186500f6202867d05a63ffc28492d5007a16bc32f86fb031a012402dc1370fad00f6169823f04220b4c02d92d50c5a572c5cc87d9069a19f42028663033a08fc02e803d193e27fa01ec2d300b64b5431695cb173208fc446828b1ffe19f4202812b023e011c0fd816911a62d8c65f803d14550b4e446828b05a610647ff92d51d4e23041778a2b2b221e844cd8b631cba1694a4283ff064a079c8d68a5885a719f420282d3154910660248fb2882b0c7c19243fb936627041fd44118b2a50ca206d2630ad50f6e7bc84508553112425f920484a309441548afc86971f64054851085570bb417881c302790a3e31087dd277e04dc33b8409081a169417c8ca9055626fc4b784110fb20cb49e0844d07b6122c34d91ef0ef6083c147834a88230c7c3ec862d11be4f02206c67708120c9418f83db042910263178d8284e709ccacd43f58cee0fd21fdc9211e350fd60e18ad90396198a1f9c21107cb02cc1ae43e3889a08520c5c1cd1eca062a189cab111ea186c58c8c73079e326217cc31305f200e21eac2152b860cb21e9cf2b1ace523c19243cb8aa22f1a19dc33b06490efe78c8854877314dc28643b794b21ae452b43a590ee292a1c0c58107010c9e4b788e10f0e1e1434c83270add0e7e3cb839e80c71e7c4d2895313462c049f2857f184a0fb416784130746242c482806310ce138c44f43a38826241c485882d03aa) (ReplayFast.packedGroup 6 0xbec3ce899d17a62354143899b16c62dc426f871d0e361e0c568842910c221740a0806d00ca077a011c2ef11ce0dd416280090f86367c11d8a8d15262a141469297033a44ec175830b004508ee0048a25143656446cf86b70bda08ec1c483930722371412b802908ea28643ce84df1346261c3a78751075e08f605783b2847756442f68a190f3a26744d1899b16e2261c5b1874f0ea2465c87890ed05360eca100c919040108d6082822585aa523210ec4e30521086e18c832484330a4468f86cf041b402c3ab42038bda4452100c4e3037d070627083ef200906fe2658d1f0eb1065610a82d505c24f04014841501ee2b3a0b1c62b0dce0ffc3ec842b05aa4f0207cc30d020a0c9416a80f701f104a6ad4892a820b0c3410a40fb899634ba065c877148e280c30d82fb0f3e32bc4ce89a3133606ac0d1896f130e2d8c012409f8012286202ac05511cd009665f900d0e1e491c09f802480475c64b169072801300241774013801e2892004c0230832008c00486f1002610141a58386809f048c19240139456004c01182110012013c197879f13362d8c37885ab0fca1f8406583890e1618ac3ec8f3b0d5e1f3c9e08379066e027a065c32f009e02f66e78a22813f39d470e86770b9101f615d96aa809f06fc01180090de2004c10887d9069a4f0420381c10a220adc02e809f0f421e2c316862f133610545b185a50ece28aa004c01300120844011863709e628ac09b8ef3277e013c1c7807d05720d3c5c180bd07a627044df89c711ae2f14468884318da0b748998c9d131a0ca40668179035e00fc44d887300e102f65bc823480fb004c004821114122de41e9404f946628dc51c870f01f62f5c2d2843a80470bbc51080230026571c0048211009e27fc35084f300fa1a243cf899d11aa234411d8a1f0c32239427784ed017a285a03ec0230026571c0048211009e27fc76f8a1f169e1e7c4ce88d504761a8427684ef09e6269c4218a17069e31b44bb82dd03463c640038833116e231c481887101964a7c024807d1445032e0b18c5e817b0d3c6368b3f03463c6441488b710d6086c2b3856517be406203ec79f1346261c4ce896f0d8e068c0d584f3236e1ae41f390571f42143c34c805d24f60862011c04f00460e7c81e93c108c214dc3cb93b90d4202f4198820123de0fdc20b833e80470bbc0118a1a80b7068c91a40239442013c004801300b6287c03e80490a1a0834011407d809e1a8400989ff277213cc511808f0209016e004801304221e844cd8c15009e1a8402d89ff143e26944a9899d00fa4ee453f86a109ce146c5e9831b09e6323c30c840f1dc60af475e88290b0231ac0d586f881030d8c271407d82c61614614405b8012063a027ca2b05de004c1088b7900260024027805b047a398a02dc05b002608440278b7921a5016e03e868f07ee14dc286804f019640f40098009064a037ca798051153603c4319822500b6571c2ef9383069a1c2c14a8a1680fb004c0048211009e1e844ce899b16c6305403e8129043a06d4ad7820304f61f7c7308c5d145e23a4273819480fb004c00482110f422674027899b16c6234473185a5072a57c4192838f2e15013e51582ef009e27045e2801325ed013e03e832f0b56091c29b800900265764040804e865f002450f4247848e01f2195cc8f01e509ae00183cf0ae1091e004801304221e844cd8b63043a06d413d8c15133a27fc5108a1b09ce37fc0a28195991e1864079407d8012004c123808100fa14dc1be868e80fb0024123807d032902062a883cb0a1a4f04040805a832b004c0ca4247826a04dc37087d902864f0203ec0130b4a0c9407b805b2782100403e423d842216acb868a7114662824101834f0f3e26744cd89a711a22d8c421832b2e1e0ef40738567237a3e44763410384ee040a111c1a31e3106ce2d58a1e832b08440ca414385aa0cb4097c43101fa4e8a094ca050b7609aa02ac0f7173100de5b381b280130154094854d0012206c26d83510c2900260948037025e0024177412f825e1a3c1fb8247010240f4014854d041a2afc31982250d661abc292832f061a0c949dd94f2801304a401b812f0d1e0fdc1238081207a153411180cb0012050a111c02923de4f0411183d506860c34a3a8471042900de1778a2b0252153400982111ffe00dc0df820d2b8e4fdc02e8081047a4512106c3cb083e4f0a0dfc01313fd00de094854d0026084410680130252153410893f70796142404093c1017a0fdc3ec825723de091c3d08afd07aa266c01b8b631ace06fa1bbc2112bdd09d63858b792c81083611b80ca837f08542d28e5c82531524094881b09b6416430a8127205104a6177854900260844094909f00ba3a9c0a180232b8e1db44e0820d2b8e0844b208f97167e0d3c50b41438026223434783f707ce40f410887090286177caf74143a78247bc05e907d0fb104a6515801329a2266c0a18b63037e152413a804f8a1a008e753802302520ddc962804e804745145678023009d050e5b181bf0a92004c284850d07ee3a9c196832505fa169418880392736050c8f78f64837f152400981bf0a120df62868ea7081909d62ef87aa841b285493d8a3e837f084411b8a2a82874f040a18b13211a3ccc196402584e62c92009c013212206fc012420394f60e3c51941cfac922a4a0d9ca9322c6)) (q (ReplayFast.packedGroup 6 0x239c1a28f6520e61bec5de9475001a11c4043402398ba40ec5539202803f0bbc00f8305004601145108a250a2a17b40048a2b0422286403c8abf046a1c5430c84e111ce590450b89c1137e270c4e3895d19a622fc470898710862fbc5f482c1161a090c07c80e10b82039481740f98b7e128c2b440e185820afc90183a305360f3c0b080e104c5007e515801f01f2289207dc433184903e62ef8b66803f28ac011804501f228942f68a2100121e7c4cd8b63133a2f4c553874118ba217448c88611146268c58089870e2a286430c8be909c2007c07d88e482530f0494183bc823b127424f892e803f21740ae801f04010116515804505dd01e60538e2106b901160228023023a04ac344807902524eac517412980122b142f6969915a246b43f08aa70ce6137c3ce8ab1006221744ce89a30c32053444b88a512322f4c4c38b010cd623940b780fb8252007407d411daaba011401193d50f3a266c5b180091bea1e744ce899b0d122b44ab485bb0b861c5426f8a390c0e1cac30c8ab111ca23d41609093105a0fb4445811d234905be42e891909c606fc1f782c90c8e18fc30f811e82c30d5c106415d9562217456a84e302c1053655888f510c2186426f8bd3191e2394079807d07da222c31f811d88fa1162022c04505dd034e1c8829b203643bc1ab836e808b008c34487c3144a581c08e804501a6295c50582fb02831e844d18b0110c6266c5b19197130e267446a8b7109be2ffc5538ab110c201f47718eed0c4a0a444168a311f3612240c140d3808a0474b038a250f3a26744d1899b130e2c045b18141140a0bec5e987e3154e1e0c1c9856116a22fe490181a901a62d5a0a0c5ed16c6465c26f8b7117fe2a9c018885d114a246410e801d175e132c3a78d2f0c7223945f481298302075a022d60700462b141f08044823b581c5128009148e290408e8a0305f61e7c4ce89a313362c045b191971be604a433440818f3e267446a8bd310ba08ac901929b01024502094c7e1154e145c195411d80122904523960700460b141ba8045235a16ec30c89c117ae257417a816f05d501161ba82c511ce451437780f7032a3d9470c830f0071008e004802305de28ac022812914fe56bc08e8a0a82532864ac88141141a04a451b4141829a1ae40a0414d941e28e4ac8812985f64eb2022ca210bda2864512812905a21c3c35c8139138226fc4e1895d178a25bc4c38c81194e49741b58b250e9e025c24d8179008904e6387964082574eac51a411f8c96355415081ac80f34eac51c402f87da2aca011ca2b004614542f6800900f23b7cac8802f05de0e9419c82fb023e288c3cf899d13362d8c4d18b01130e2f5c3f18139154e0e4c0f0866b17f2171c430920309c2263c002807c823f0bbc3cf899b16c6268c580899d2b223b7c53f812b039e1f8c3c1924f03c22fe41c99202805f002401180790636047c177802f03c2564476f85150196053453e8a0d05f630fc6578b51133a268c0d18bd3130e2c0444f863f17de0b341f6841303ae229c485414dab223b7c0a08a0b05f630fc83b8bd716ce26744d1837f208a25bc4c38b01116a1a4c04b82710cd505062f6814110fa27020a0d5910fc62a9c1c9821120ee46dc5ec83ef0765047e18d95911dbe047c5438a4b14fe283c17d8bd70f3e26744cd8bd312de1e0c5b191a50e7e1a4c348924f10f104e638786b90d7a4034553877307261d5c5ec83b2825723545e98a8714fe27dc362861b03521e0c5188643215e01b41d0402f83b60504095802f054a04e20a0ce8d1d16032c4ce89a313362f4c46a898716c6050453e8a0d13ea3cf414390cd0352401c1f687850c3e2b3416f414192de1c3c996875105421dcc3c1802480f3023c0119591144a0bbc76f85150bda002403c8a4914fa1e744ce89a317a6261c580863f0e9e2fbc16683ef0866132c484891c80f328841ba82c5008640344e0895d178a19043cf819d298d010e1ba82c507123714107923d12e225745e28b350f3e067454f40238bda00240118043020201e45468a930d722a12080c3b714b501e601187c3001217b402182ef06720bec1d284df0f4226744d1899b16e223544c38b0116c601e408086cd02ba3b7cac888ff232e0862080c2ef0f42266c5b189a3130e267446a8b7114fa1e9c35f86bd232e2ffc5538ac7156221748748eed00da225c48c82e30576132c69781ae80f30bbc3d0899d16e2266c5b188d509be2a1c53f86c50d86323c605815d18d61f142dd83da80870c6c76f8043025628ac08f805f19ea00bc03c8047054a08c426f814d138226fc4e1895d0282261c640891d0201053609584df023e33d411891ad232e2a9c558803110c223d4452814112ce07e4901817f20a225c20a0cbd311ca39441f6807c808728acac8804314b2296c5208a57140a08c417d8c3f04762d9c5eb837f09c20532021d5911dbe010c3ce899d1346266c46a898716022d8c3a8814114fa282c7d09197201a2d8433582fb01e60eac8a04043ab223b7c5438a4b14fe51845078b4b05f6010c656895b17ae25c44e082bb0356171491e82731e3508ee4ce89a313362f4c4b78c8f130e2d8c39f80248283050406584df0f3a26744d1899b16e225bc4c38b630ea21d3c8cb829b054243b40ef8a0d05f608f20efd297235205ec01240cb819629220a0c6131f32) (ReplayFast.packedGroup 6 0x4bc192404394560034344800500ae010c2ef8211143e1e844cd8b63133a234446a964125022da43958ab1142e22d403c89fe808700340118009000a015c10887a113362d8c4ce88d516e2287c9408a1901460e444ff929510c22ac451080d30c321e0c7c483e911ca06ac021807c81471b843f187e50e16169421781eb0829015e011800d00ae1e744cd8b631cc6008c00686e10b4a07eca4640578dc2239a006c00d05dd013e2bf85ab1716048462e8883009e253c4ce83b10bf1013e2708b71009d0036006800500ae28ac2ef8097a33a287a02bca2b001a015c4cd8b63000a02f450f405780461e84a6882f51a2e0842006ca231456001450f809704221e844cd8b632bb216dc2da89a71086268c580883f133a23545b8800d013e015c01186f113fe034c38f924f2c822184147884b13ce3e741f48361034a0a74b5940978f3a266c5b1800d00461bc438f88e72c81015e0c795d913822f143d083f329a1003600682ee804b2f4c012873f16e2186c3c18f0111ca0af4857850105b25192006c00d1455013e47084ff00ae40ba021c3ed24690036b0e80050366010c2db85b50012013c108800d14421e844d3884313362d8c4d18b01133a025c07089fe812f1e844d38843133a033498e400d842229245238efd001a280c5a8831b0f3e26744d18be517a625bc58083910e7e00c41418312809f010c2db85b52aea2f945118391077228843ce820f133a268c4b78b0106250096640804e80470bbc0028137004a3bcc0128689000a28ac00487c30152084401180d501f2286404b8a0b17ae1e7c2db85b5133a2dc446a80d3134e210c4cd8b631346261c3f1924f0196028a069c1a72bad032e2c884c921c9028e5638d1f1fe20d8439840978f8600240028a2b004a1a2405482110046035407c8a190f3e26944a9899b16c6268c4c38bc51e86025c28a80a30f3e26744cd8b63019616dc2da879f1346261c4cd8b631a4a26745e989a710862c0448d8b5117de090c069815d10ce242c21983d1175d03e6011879f133a269c421899b16c6268c5808a4b14fe283c5eb80e18c322d8446a8b7117a61e0c3f1924f208e3e240f495d71d4a412a06aca2b0e2a02a40028a2b1f2e00246fa87c3004a1a2410880230f3e26744d3884313362d8c09b8a7f019a398409a8a38819b1cac39485b70fbe1e0c066814f07d1008e3cf899d17a6266c5b189a31602291453a818714e2282455387830c322d445b38bf90fc20504ac683930b8e0574011806d062d02a60128005026e361a051c7e9049e3c0c1c98391098e344204bc025000a04dc515879d178a361c10880a30f3a268c4c38f43134a254c04b87e91e060e4c1c88d10812f1e7404b899c814716d4263824e812f032c58e402585de1e744cd8b63004a00145159591026e4efcb204043800a287a012c79d13362d8c51595911a4a28940128139146d00960028a2b2b2228940518515004a266c5b18d250086288c4cd8b6313462c044c38cbf012e4a0455390e31562219c794890b19e60f4407d4043945656440048a49148e21dcab1804301510096ac8899b16c634944d18b01130e26744b78bd314e629c45719621012e0092051c009000a28ac51289a512a6266c5b189a3130e2f14ac880a301aa03e43f18c9701c204041d7875081f3296453e85b11e060ad2070d59113362d8c69289a31602261c4ce896f17a63b7c5eb8097192e51b4080866b004b4a6c01240d593362d8c69289a3130e26744b78a7314e217bc571809703bd032e5e988d5050e2dc4553928121c61e0c55883e91f12575a054c0cb1495028e0028a2b001229245228a4b25a62902045c145073209ec081407985720d3c8138c6c809f1cfc635404589c2162caca400d94063bf418a9698800b0bbc00292331456001400685df008a4abc5114045aaa6084200fc0fd06220c92006d3b3000b0bbc00285df008a0034adb8a2b04222d9a006c045000a007c027800d0c561b9c29e80090cfa10243ec8bc10cb6364405483f923c2049c045801701a9011600f8005001a177c087867d06ba0762006c0050bbe01140068377145501162ef8a2b06ba57ba006c01f000a177c05982a6800b007c00286e711ce028c9dd826900f2058c7f5862b27820de42018737066653c2002c04f0a7a007c002821101c20d72002ca2b000a17b451295910f3e268c4cd898716022d8c72e8a2313ce1ffca23900d1a5e0a8c254839306ae0eca002ca2b144a0784006804f0a2a17b40048a190f3e268c4cd8b0116c6397451187ff15a640342548aa70726171c90184e1000a0112006c04f0a2a007c1ba800d058a28acac88a250f3e2d9c4ce89a30e82288c2ed8393072225bc580862119e6083c430869b079e54ba070c2c506ea002433e80b303860aacb168ba7039a3d94a3a8bbd11d6064401c820702a214ac212826120e6198a03cc62b0dce19f46d18ae480ab43b4805404f803e013c10883e5014d013e1778a2b16f201e42ef801f00aa5904731870b0b4a00dc31586e70d5e1ab43ec82d504aa013c014407980f228aa051c62b0dce1abc1c280a31fd501e602a801f02c628945d98a1a80ab0e74515801f0012015411b800c80ab564450c8a250f3e268c4cd8b0116c6286c8cb8e5d09be218c2e180458f3e266c5b18aa7144627fc430807d20610036162837500aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1346b081a905fe45c202cc0f71c2a04ba021c0431441013e186853d09b61834b518324808727fc1088043008b001451440438f3a26743c186190f3a26745c9904f17a62e54b548c6b1e023b8c15e90af2e2648d2012c0250f3900ee3d0899b182a2d8c4038094804b2b5c4ce4023842a0b8420a400d85f2002621c832501fa00e2003c4e11c2d0016177800700123db40024007800a00344ff802305f6009400486a1013e18dc3d0899d16e213842bf84fd27ca01944d28953059e268c4c38a25000e2392011c00d000a27fc17d80250f42269c42189a512a6268c580899d11aa2dc435087dd0f0a0ae415d809f01a64f9416b82cf0afe289437e901b0045009650f809f000a1a842708009101e4efc00695c713fe0bec3d0899d11ca188451186e72325008e1f483992681002600482ee800f188c312882d000e0814481921e80130034011800500120094007821113fe1a845108a1909c21e844ce88d517a6323c50f8a250afe0a1c3aa4025800a1a8400689ff013e08443d0899d16e201143d0899d14420094511402385de003400289ff05f6203c35087dd0012008c3d1899d13462c0401d95c700861e5c9ee8ba104d21c2cb3788e509c226247be8a4680871e8c2f58073133900ee40781348047003400289ff05f61a840048edf0046571c8e48a18804700140218edf001a27fc17d86a10012008c3d1899d17a62dc450c84e1008a00ec47240439dbe003400289ff05f61a843ee80090bd6010c9d995c71555010e76f82fb0f4626744cd8bd316e2286402288450077288415e808f01b9008e40681dc801b0bbc002800d0c6e1a84011800f0dce18ac04f84e100761e5c399879d133a268c4708987009e15fc0b48c2507ce0f342268c11144a0adc8df83c507be15a42b788e50b4a00fc04c803302e21c2c5dc8eb480770014350809f09c2003401186e70eba00ec3ce899d11c2287c2bf8c2507ce0f3422692b5143500ee006866700471e7401d800500861454350809f004600343ae899d134626945808953143e3db451184e116e213f41678a25142e1bf4679898f078e0b041d1403b800a010c3cb86a1013e1384011800d0eba0b4418d8375058a1cf468d8aa318aa017489d82c7033a070c01d8791143e185c3d089a512a6268c580883f09c226741678a23144a279c38686fd131e3ddc7ce82c31561010e02c804f000a1a8404f84e1004600343ae86370f3a26744cd89a516e230544a984fd07ce010c3a286f101a20d7450d85a719823d7c08e827e808713844ce8b7109fa26944a9899b182a268c4c38a23144a285c0c78a1b0c42263c0218f031ebe10440c94059809e027c011800d000a1a841ba82c515464f943d0805d133a44ec470818b01be302450d404f800a00343ae8a1e80470014006875d00c500365108059001a008c1688009009e2864002800f0d42138450f879d133a268c4cd89a516e22c0460a895309fa13fc16783ed144a285c37e860700f2145430c88e5058220b41d1820517d901e60c78a1b17be3c0c7df809c80c71a84004899314310166510809f001a0014011800f0d4213840278375058a03bc58d80590a2a1e5c34f812526e2202401c83890f3a309424c899d134a269c1f78b7112a6210c27f805d22760bb40ce82f5143e2894031861912b6053c21e8b6080b3027c00680050046003c35084e1009e01643ce899d1346266c4d28bd316e22c0460a8953038213f427f82cf07da017489d819d144a063c50d86fd1e063efc30c8d59262501660068a1e809f027c002800d13261a82021c57f0dfa0b0419382bf08a6010a011c02328520012011ca21001a00143508a250f3a26944a9899b1346261c04f84e10046181c50f8a2309c215fc61283ed0dfa1ae48d482c1008720c402140239446008c50b40439f420b3c4304023801a00143508a25013e13848d482b7252e06741ba913b153e01749f28a1e801b00144078d8714420014350809f09c2554c0068a1723261adc2f680230086013c5128a2306ba029c94b91a90f3a067415b899d0caa4ada027c4e10f4231544ce89a313362dc44708a25130e181c27e81c1205e0fb408580e701ca3acc41482a10402192c250875080870014350809f09c2554c0068a1723261adc2f682d10b16161c5128a230c361e7402c899d1346266c3888bd3130e31ec1f6804280470014350809f09c2554c407800d142e464c35b85ed05a21694011804f144a288c05392972352067415b8557153e0dec19e404f89c21e844ce89a313362dc44c384fd03820fb451292471446010e303861b252e104444a89190996047a011c0050d42027c2709553101e003450b919305a2162c2c396dd0fae009c249834d067a18440ac8023144a288c1ae80a7252e46a4063819d056e4ada011c7a11336269c30388430786289451182a3054241d494b400d901e0ff2002c2ef145600340218005001208443d0899b16c6286450f8ca5009d00361778a2b001a010c00294d5012d0036011800d00f2303c1ae8043000a00243d0899b16c628640278a1e80f30bbc5158043000a002450c8a2116e6287a021c2ef00460034370804300f2028c0028a17122619dc204862b0cb60fe41c5819706320c942d28a2b04223a4a051c62b0dc2361c08782251c89010e02182ee80f3008c00686e102860034b6c802280af) (ReplayFast.packedGroup 6 0x26744d1899b172623545808b63156e314c7dc8ad109123dd408c82dd05760af40394047808a00440368047063603ec50c87a10a2a17b405e40eb93b646ec12581fc817b26745c99265134e210c4cd8b6313462c044b795d906ca2adc9278c91222a171c51187df094a12a43108fb904a60a1434d406d802203e402386df0c564354004c3ff00720c44004405f89b603aa023ca2b01f600442f680fd008e017c50b80bd000226fc477835b057201b46cc838f1a4a32441de8b690e56252a07ec0fb01f218dc3a280451c4603f45018a01071e1e849368d371336269c70d859b16c6210c080d2391e3646ea07ec0450f3e26740008a1681f70044071cfff01f1033e2c484e100f31e8403c8c5480230bbc0678011015a29ec07195988023287c3a280f9019e18dc00880450f4226944a9899b16c626745c98b7101f218dc3a28593257e05543e58f6b049a3424933924f162221748dd886b090e4a1427e850502ca5ce2008c7a1134e210c4cd8b63133a23545c98a03016a004455b8e09252a0d940be924f2502165c42e91bb10d6199412581652595033e1778a2b143e03e43cf81f3008a266c5b195d9144626745c980cf13362d8c4d18b010c421c7c78d866913fe52847048fb904ee412a05cc815017103763cb92ef0d3e2c3c0b980dc81f3006c1774005800a404a008c005002103ce00282e681df001436c40ed800a30d2074c0050669039e002956481cb00142f340e3800a1daa070c0050559037e002965281bb00140fa40d9800a4eba06ac0051331034e0028dc281a30014a4240cd800a3f72065c0052b55031e002813a8187001454540c1800a044a05ec00501d902de00280e8816b001452740b1800a2a42056c005153102a60028a5e814700145414099800a28f2038c6d701b1010e8af8c291d72302200dca21008a006c04c807113fe010c27980a9014629d2054c6a10f3e26745c981e2813301c400789ff0d42006c02184f30f3e26740228b931cf2375c12e8a7280e30014038801b0f3e26744cd8b6313462c041728dc3145618645fc928114522e4c0c64071803628ac002879f13362d8c4d18b01133a2e4c5e9861900e2284c504805b25022ad40644071808a1d14038879f133a23541b68b97006206a404c40718f3e26745c9861917a6016c4cd8b6313462c045e280c9072620f2032c6d50b2e33f2026c6e30285006e02184f30bda006c35089ff00ca1e7c4ce8bd3172623540228c7d0146413c0568ab7114a1b5442a804d00e2296c29a867b044628943658c5880cb006c0078815008a39e403281dd2a35019600789ff0d422dec30c8bd317262cd462088e509ce31c452c401b800a17b402184f300360784022806505ca028c0188a92814718643cf899d1726413c5e986cb155e31645db87c91322068c08d83bf016d0196022801b00ca28aa038c79f13462c044ce861909ce323c472807d081e2d7c13c81d680cb1d140f080318f3e266c5b189a316024a4c4ce91050c322f4c5c9805b134e210c0189151072649b44178128806318645fc9293019200c41b488c92e122e5a02dc6d70f92092432040418f3e266c5b189a316022674020835f0efd01065c9904d0c322fe48828b0b1db645ca00dc9ff0036010c3cf899d17a6235402089fd009b06a42a4867a8083006c4ff879f133a2e4c827899b16c6268c58088d5008217b402184f3009a2594949910513ee06a462980a100e101363cf899d1726413c4d3884313362d8c4d18b010002010c026805b13d201941b28c910191016e29a80a2809b441430c8bf925261d145c9904f09e602a40d480a30a9a383c064804d02b6274a026c61900b60132054cb93209e27b45688c5316162174060819a814723545e9810881431e7c4cd8b6301c631ac04fc3690efd015e3c382c1100e424c4338ab11bfe245c416845907ad010600d85ed008613cc02b8040810331ac62288b30141015e73c8edf0f3e43344ce825d13e9010673c8a15141a279498c879f16a22f5c165899d1336074c0e88bd3172625bc5b1913d121e1f2459087e3063a21e200dc0050c322a64ace89fb142617b402184f30f3e0a044ce89a31336269c5e988d5107e2c045b1884316ae4a4c5fc804100362a44ad88bed16ce2fa45eb83c7027e2144040401b800a1a244fd959d16ae121c30c8bf925261adc50985ed09e61d1404f8a3d00362b4462e805714bd006e433897b0db60d8414e928722ee006c05881ee813f027c7938f14808300145e98b57090e186454c8bf925263f740618a8b17ae1f8c7ce8eb70d7204fc07980410b8d027e1ac8f3e813b1b442c68cfc80f71abc03d877904fa0aba038c0991ee9006e00d81a5053a3b8417183c3057a059c9c48070812f317404e40418f3e266c5b18c5d134e210c4ce88e111aa2f4c04b809f06c646e466682db0c86010408581110f0e0aec13183bd0ad60f241c885bf1565027e62e8f1518d6027639296c708a1025e04b80998232046c17140979eba168a047c11b0c8226443fd4079816a2672021c04305dd01b61b6859d00da4432039cc99191a3c6c13b909280cb041c63e8e1500af0c3402b40438086286202dc4e909d6016a031c36d1cf62e5a02dc02118d6240c41483f100b501363ce89a31602266c5b1929317f226745c9904f182a23547718c8f100e0af48498b0b0a3e)) (q (ReplayFast.packedGroup 6 0x19d46df40eb81d60002066c0cd0f8d03ae04182c71111039e62e80d68077137c01d40e58b1203f2068c5a526ad033e21780f12a8e0c62066c58904110016002804480fb2b5c525400580fa0012056c53b000101f603e8fff015901f603e879f133a2e4c5108a250d964d32065d0df0f3d02b605680448177009452540b9860229d205ac81509b6155c5e6814a80fb01f402240b1a86a000203ec07d015a3ffc002c0050d421e8c4ce8b9301ca2e6a056c0050d421e7c4ce8b93143e03945ac40a3804a286203ec79f000a003c73c94ac80f31e8c035c99d172603fa031c049206a56d2002c0451456001450b806b0f3d001651580790bbe001431b8b6700c628e203cca2b00f201f401a800504ea000436f862b085e50c203ec07d0bda1454051807d0bbe001431586df16f202a618685150bda59047318b690e161cac21786af0d5a171c16a82fd025a00e49e68221043600a204cc8571122199203cc79f13362d8c4d18b01133a25bc5c98b7100fa17b403c80050c6e028c04c95bd206e1c7c3108c8d1e361714b4c886304ee219c43696ad122e06dc22a86908147001431b879f1346266c5808b632b7a5bdc04cd5a900c628da03ec0791f86001403c80c10f3e266c5b196410e1626745c983230d6e177c78d867500fa287c50c859318ca3634315807a80fb00040028637181e1e7c4ce8b930646266c5b189a3160201f451b8a2d249e499c0db407d871e018a03cca2b0bbe001431b879f13362d8c3f181f300c64da2039c0af00a901060138076805f1c549294005800a010404c80ad014602a4065861916ce1e7c058899d1346266c5e98b63182a398469280f90b4a034438580cd00e602d4073802f195901ce000821505c20b5425e936d0dca4c047aa9500808328ac0208a352b5e018e5b3879f1a6e26744cd89a700e62e4c5b1884321ba3c6c91c8489237501063cf899b16c618644d18b01252626745e98b9300b6269c4218005142e010403c806301720324039c38f24d9018e52a8355071e3244101405797a623945b18c15005f181c30c8b0111fe0b044038b85158601cc0178056809f00042a480f4800b001402285df009e2a140318a34809f28ac0228a170bbe00140278a1880c7291c5b3879f1a6e26744cd89a724da166c067404f86aa1e7c69b899d1336269c936859b17262d8c421904d1cc234946488579077500160228a2b000a1e7c4ce8bd313362d8c03180bb009e01f205dc0012c821c2c73185a50a6a22f428483e72b6a07ec25e80f51b7a03cc05d407d933a2f4c4cd8b6313462c044f48a35220a4a4c7e380a0800b0014022404f80822882002c0630a6a0014027801103c21e7c4ce899b17a62e4c468806b150a186402d8355115a163c2c6850907ce190c83a82bf0c0e05e43f7406b934e210c4cd8b63133a2e4c9e7400583c20012027c1e100c6001400085350a120f9cb1e879f133a266c4d38bd316c6210c035809b227a1b2c0278a9280d717b428a83551cc23244692838f077612b413785c680c7011450b8a2b0f3e26744cd8b6313462c045108b93209a01e450f401b86d22e5a002c005147e28d43a2803080230b44000c2ef008a018c4ff83650002084407586a080030114084806313fe0d94108801b0c6e1a8461f809d172e26744d189a70b06163c5c988d5130e2c044218fcd156e2b5442a810b111e0004008821705b605dc1518faf078604cc9ca816680231e1403e964b0cd1000610880010036018c4ff8109187e26745c9958f0022288a000c06b2b8e018c4ff8001187e47344ce805d213e06ea035c21100d627fa008c7970736004407dc0b701b9000603189ff06ca0bec00d86a1187e02745cb899d1346269c2c78b93000206ec4d78b0110863f34517810b10aa218c03e91cd00ba1f02035c011030a28e2031c2ef1456042402289ff01f617b41b282110e2a30fc0358b6700c62f5c5cb899d13460e442cd859d172623544c38b0110aa2b548258ab7113241143348d2f04824172031c365042230fc0358b97133a268c4cd89a717262c045b188432996018a085c1f7033e045456a406386ca324455387150142018c7ba82a30335018e0508f7500c61e1415d866b17f2480a07dc2ef143e28ac10889ff008a03ec084c0111449040e92c82a302be058207dcb6719f204fc3d0899d1726266c5b18aa701f5040618681fb083501b62d2806c805b1b0401640ff9bae1f1c2c48a4481f73f3470480e3a1c62ac47f38ad481af1d0404e8ac6818706dc03640b98b8a0e5c3f240118422004203ccb931fc2035a008c2ef008a02e400889ff0d421d14061800700f22862061c0e301f502e6022801101f620540ee89ff0d4202e43a280c2817302e400840fb81f6011207ec583148903ee07f801080f3162403c40f98196458c054401180220bba075c8391431011e0508ab1090e11f44418764802327fc07c8011008e3ffc02287a109aa2672067cb9316c6210c08090dc818706140678a2c817b096c1284047808e0bba036c96f07c61a42023ca2b13fe03ec00880f900da011c05e80b50152030c3d086211346266c6568b0116c60aec15e8ad100e502f62f686370e8a02f43cf8365133a268c4cd89a7172623545808b631086499455b8c53249e324424481b714b246ec0758bff0cca02ac4a540bd8bda290452487a106ca) (ReplayFast.packedGroup 6 0x2d4084805301ca001c0358aa10e8601e44ce8b9311c201f43e586d10d761b4c50c806f8156315408b802110aa245c437829f00dd01ae059810900a602d400b879d00d626744cd89a501722e4c4708c1512a602da029c1090d4228ac06b86a101be02d401a800500a6019409a811e81bf005c5158109016a035406983ad01c103761668228816f005c002831b0b0603bc6eb8c0900861f2c2d384e7021a221c126856908fa20da05ac017016e001405680b501c62a8406f8a2b01ba55cc03c40df816a2a8406f40d79542035a071c0b515421a8451580df815a035e3cf899b16c626745c98017143e289450c80df02aa4964553926701c502d60598017016e0014056803f016a037407e40b581ca005c0558a2b01a616ac3ce8f7f026202ec632815500d60e441d486d301ad00fe00b86a101b100963198348802f011400280170182009401f8aa10d421d1405587a1133a02d41458024802300442104001831600020a2c3f50001050e11f8000828310dc000413f8556000209dd087000104e60e58000826f07b4000413582ea0002044c089000102ce059800081eb03d40004133a6020002097c981000104b628380008257108c0004129917a0002093c1cd000104960c480008247004483a412184b2000208fd46f00010476383800082334854000411582da0002089d1f5000104468fb8000821f2eec0004085810a0002041c083000103c600881b0819f0bc400040c1858a0002037c01100dd02f61b8800081630dcc00040a985d2000204cc1c5000101fe0dc800080f706f4000406583860002029c30b00010096022801700a603fc00786a1004a2a8473c8057890233f2012c001002e003c02980ff0d421d14055830b00020014162879d004a267452396931491014e0228001002e003c73c80050d420b1407e805315421e7c67e8e1b133a160c1a68bd314e2356c84340538002001416292a3038d005e00b8044809700042a0808322560b4c20395be808f34d4000403f80020c2c0e181750161005e5158001002e02cc5508057051618dc3a28a1900221e7c4cd8b63133a23845c98b71178a02ac002831b09c216249109139049a3174933804716d22c448dd804b090e11f42819103007e014a023c79f133a2e4c933899b16c631749109139049a13842c48b7111c2001418d83912076011a02bca2b0002001400b805700ca136c2ab85ed01662a8433a828b01560b143cf899d1336269c5c98b6310862864933807f0fc601ec3f2407f87220e4c50d8bff013200ea03dc5a50e160d4c380877b052602f41dd834d03e1019600084db0aae19d4186835305621e2c1c58f9f0051015e00b828b000a033c00080c101660b1402b86df0c5602a402c80f100f6300c20e93a280af000416280570c5a18bc1a3831f2a924cbc67d833b1665015e000867507163e7c8fa802901ee01fc16394d8802f0114515810f002e2a843cf899b16c6268c580899d00ae1d140328481172e33f412680ab02160094523410f81fe015a085cc5d021503e62c4858d13d6291c07c80a18be208e4050406595421e844ce8b93000a019402f819880cb2a843d0899d17a6266c5b189a316022e4c5e2800500be288476f8a191322016c5118bf907f5015e51580170e8a015c03280a282170da4064406595421e7c4ce899b134a2e4c5b18c1512a602b40e481b504f61f7c50f8a1b1bae28842c184e7253a082a02bc01702122a8403280571cf24afc50f40658f3a26744cd8b6313462c045c989eb148e03e45229281047217c4032810b019104269048000802f005c02240cf8e8a028e05580a2816b2b5c50c4017802e1d1405580250169005e00b804480bf00041628059065a002416a8288802f0014084805f145639e476f8683002e155c26d844b07ce1a8c205879d133a2f4c31f8edd16c1017e00086830616005c8f48e210052040402c80cf00bd04260878a2b019b015c3ce899d1726042202bc00500ae02a600080590199015e000879d13362d8c0028059058a015c0e68f6517760e245de83a70fc6021c0a8870b0151043e000830b000a0b1484b834d23ea013473c90da8217441c09840a98d560b8435280a9084d0426b288198819b08bc567863323ea1b8c21a40b58002482450c405780021e744ce8b93000a0d348fa804d0531001600280a7000a2a840228001016a0f640e18a190002015c3508589000a0bd4632879d069a26741798b71028d02d60028aa1008a015c35080b5144a2884365810901fe30c40664109800201140848056816b015c00780b500ae1a840228e7902910426904806b0d4103f673c806b80d61e72068c00121b649e465840579456015c79c8a24819f0c3c17b808681531d4c00040578002001417a8aa1014e177c51580a9019e034402b8677181e070c0ba8aa51656288c0ab82f30162048c15b840d000e542202bc79d142e286c5109531143226744d1899b0c32015a068c0012c7a029a067c153145502a60008005008a029c55082f501fa15040548677038605d4838815705e62cac35b834d02d603446ea40a9800a03f4053804501fe150418387450f3a285c50c899d13362e4c56b8b6321ba40e41868d250d6e02a438583ff064a1e2c06793070a5903feb1e800081fb01147298005015a029a07cc30513d501ee33a807a81e727f418489e281e3))) (q (q (ReplayFast.packedGroup 6 0xf7454982a31f8e331404e820502be2b5200ccc150b7a139c5b18005063600dc8b785bb1bfe2eb41c880930eb609ac2b888f508ae00742c68066802f001c00880151cfa1e7c4ce89a7108626944a9899b16c62e4c5e28005002e14d409480bf009e01ac03b4009802a001c008801901c21e744ce89a3133626944d38bc517a62dc45c9898716c6254c421800901aa137cb568e7d002e17b400d89fd150a0f745498fc700e6355200dc01501d200443ce899d16e22e4cb56899b16c6493c012929d007500260038011002a1e744ce8bd3134e210c4d2895313362d8c5c98bc509e639f400b85ed00122a141ee86190f92023c67e4009800e004400a80e9003203843ce899b16c60014568899d178a2e4c4d28953134e210c73e8017001208b413385ed206e21740129105253a008c00d8c6a804b1e744cd8b63206e269c42189a3130e27cc53f955d0205008e2f684f3133a2e4c00280c1220a4a747ba810724da0e241a180bd00ed006600a8007000a0044060879d133a266c4d289a7178a2e4c5b18953108639f400b8101061a02f4113802500ea00340828add0045005e00a80e901a628ac009c165250219945ed924f03c9001e3448011002a004c00c8017000e00ac3ce8021133a266c4e88a4713d62904882801f014900ae00a801114a227f454289e301e629842c48b7d198e1e8c30c83ef07da01a4030899d1346266c8c58bd3107e2c0460a86411eee45d42dc80711561005e002805f002d006600986890022005473e879f133a268c4cd8b0116c6006400f8cfd172e09340108a510216291a00fc0f9113900660028059002e040405e8227024d005e00880151cfa1e7c4ce89a512a62e4c0098745002e29444fe8a8513c629ec0768091133e0594b5792670bfe127c8044017819a004e00280150022006400b8013003e04f401586e3024900b662e80c88057152426d80f503d64e8c1f582a8803f004400a8e7d0f3e26744d2895313362d8c4d18b0111c2001400f8cfd172e084c1a68143150a00ac53d401f97a6160c2c78a5514e227c453d8ad11f8e0322009c0c1009a01640898013024d005e00280110182005c29a81291c2a02fc84f80f50c66023411790d501522bf200bc005002e004400a8e7d003e160c2c68a7113e2028453d401f8022005409e8e7d000a030467e8b970d6e0d340a091eb15fa004eb5c811480230054008801f0d42004c73c80a700ad004e00f86a10d12004c010c4e10b12001418d879d18ca30944ce836906ce2dc45c988e1226e1f1c2438021106e245c4439103079200b2009ca190023007c35080110026078400a80311dbe029ca688cfd133a266c5e98b9312de28842c7858d0c82016c091817b02f2211427385630d322962018c01f0d4200440098015001e534405389a3133633f44c38c150b1a163c01889d914fe295c2de9259056616e45634031802a029c30c80490071007e06c81e1002a1d14053801e80230044018801529a226745e9806280631e5c00280c1258618c40258133213d004606c8013002a004476f80311442029c67e80390b0614d450f40398f3e09b44ce40319dbe145400984f303c20054a6880a7133a33f45108b930f92046c5e9864100b62644091883709e205ec47240118e8a004c0f08015000a005ca6880a7133a266c67e8bd317262d8c2c6858f0f920044542903b18ba493c1a0401199fa163c2c6858300220f9c2848535006229ea009ce2f1cf2004c01c404b801e03ea01cc015014e00e201fc015014d00e60f0801f945600c451040178182013402c81131eca003200ac045002a286400b803f0705005e3508a2b002a005c3a1807f1542496401c401580a60014041854d002a03ac289840702250056029854d0106005c01f800501822a843cf8513133a0f9c5c987c9069a04ec0ce8014802f00fc02980ff00fa005c00280c1007e02aa00bc6a10096014c07f81e1007e007c2f6801701c203543ce90db133a268c5b88987160243a4037808b01360b341b383b500aa1d62045c79d133a2e4c122803f21b62dc4874899b182a2d8c26f8bff100e2a9c1a0406f802e1a8400f80e10f3a26745c98245007e436c5b890e9134e210c4cd8c1517a6137c002831b015e01bc04d808b0c322edc0a78cad02f6048a037c03f21b61e744ce8b7121d2266c60a8b6309be201c55383670129012e00280c1007e007c00b8a9314b61e7486d899d1346266c1a6836706d22c045b1813715a2032453f403f803e012c01f8aa10e86267447080ad000e028c24086bb0da21b4c5cb806f007e2862056c03f00961d0c55086a100fe1b4c5158039803e26745b8899b16c62e4c00b95691432286cb5685c509be00e201fc28b007d01fe00b8a24809702cc01fc01715cd00e65538094803f001400b8053007e01fc0258039154233f43cf899d17261f241a684810a820304350830d003e041419280c70c1e123c07b812f0052031404c80ce81574a8c09b407f8156001400b8053007e1adc00f804b01761b4435d803915421e7c4ce88e109022e5c1268a1909c201ba03cc79f13362d8c0734039816600fa00fc6a1018e0c342a080c1020a0c9400f860f0c1603dc24584af022604bc0148039018a026410f812104c900fe03c803f015a01f62408c4880f302b401f8017015638bc05d406b80fe0232029c0170156) (ReplayFast.packedGroup 5 0x44a007c139001b04b428840098006005400280c10012003409f8085008204ac84d80290132089c00c826503fe005a006c11301620102004c007001e001406080030c564b0c35080150f3a26744cd89a511c230544a980a7144a496404e809f106e221c004818f000e1a84a018a1e80130054002831b13a6275c2c18042800f011401f80070012003400480070f3e268c5808987133a25bc5c980050636543c5468a93102633f43e48ad3247a39649298ea0801b288c0f38a24801328ac00480070f3e266c5b189a3130e26745c98a25013e2a9c01780788013001c3cf899b16c6000c00295690b4a28940068d210011003631582d50dd210b48fc808708b60c7a004c1130182043c1a180f710d1001e00980071456288c3cf899b16c600244ce8b9324ce268c58086211e362fe41c9801a800f001c0018005006a011a003c0130f3e000c00680071455006e42e8ab104a633f470d859b0719001e3a2879f13362d8c4ce8b93000e57642d29267144600244cd8b6313462c044ce86210e3e030a003c79f13362d8c4ce8b9316e2000c31b858922724884126926716a6121c00391ba801b26745c98b71002a0014060800d22720d340a3813e801b1b7c31590d50019004e0098a188033009c04c81108027000c7ff8a2b143e00543cf89a5134e210c4a9899b16c626745c98bc500262732008c0650cee05141908701010a0462004c3911d3d000e0018044800f025c635400380061a840088015000a030400380091cf23b7c73e80cb0f3e33f41a6899d134616245e98987143204540ce8641087d002600380030d42004400a8689001239f43cf899d13462e4c4c38b01003233f46eb85891496291c06e89ea8033008414b4009800a00443ce899d17a62e4c00487c9069a005c0ce80da802f030408a40098022005473e879d134e210c4cd8c1513462c0441f800700061a84004801713b227cc53f8a570ee6496404e85bd0b72057c563885503aa074c44c80f10605005e003901e8013001400a80c12586012c3188633171204f408e40078006003c73c8011002a001476f80c1027a03445104003800e39e400880150012000c73e801f19f9000e00480071dbe39e40088015000a0c6c2798e7d14421e8c67e8e1b196226744d1899b0b1a163c1b38bd312de2c045b188550c7e240401689fd151a0684a23808100060fc2004c005000e3b7c73c8011002a030473e87a3133a266c5b18009027a0342004cedf1cf22a1453e8edd00da32a2003c689000e002400b802101a9005e0048015000e03a434480111cfa1e7c4ce89a31336269c5e988e1130e3054421801701c216f400c89fd150a)) (q (ReplayFast.packedGroup 2 0x1a841a68b9a8003000c002800f000a002400a800b29a226745c98003001a00f4000400d869a1f2435b80888017001400180110002000c0028113080e00340094001800a000c0038015027a006435080c1027e0454042807b0016000412f805080171a840608343068a08cc02880330015004e00180050716) (ReplayFast.packedGroup 1 0xbbc0228001000a001c3508003002a0304a68899d16e2002409f805d226e2862004c007002a53444ce8b930002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441008 : (runProg 6 (evenMask 217) (s2441008,get4 s2441008 0) p2441008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h51 h52 h58 h59 h61 h64 h91 h100 h105 h110 h115 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2441008 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3258 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z997,Z4049,Z997,Z997⟩,(R u100 Z1730 100),Z2466⟩,⟨⟨Z460,Z3441,Z460,Z460⟩,⟨(R u71 Z1144 71),Z4150,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1920 6),Z2691⟩,⟨⟨(R Z627 u69 69),Z3635,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,(R (R Z2141 u44 44) u58 58),Z2801⟩,⟨⟨(R u1 Z806 1),Z3826,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1529 u96 96),Z2331,Z2911⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z3313 u96 96),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1034,(R (R Z4070 u27 27) u91 91),Z1034,Z1034⟩,(R u100 Z1827 100),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z513,Z3500,Z513,Z513⟩,(R u32 Z1178 32),(R u7 Z1968 7),Z2732⟩,⟨⟨(R u70 Z664 70),Z3703,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1434,(R (R Z2195 u44 44) u59 59),(R u51 Z2818 51)⟩,⟨⟨Z849,Z3861,Z849,Z849⟩,(R (R Z1582 u91 91) u96 96),Z2353,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3337,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z4113,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1846 100),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z563,Z3534,Z563,Z563⟩,(R u57 Z1235 57),(R u71 Z2004 71),Z2758⟩,⟨⟨Z709,Z3743,Z709,Z709⟩,Z1468,Z2256,(R Z2855 u115 115)⟩,⟨⟨Z884,Z3883,Z884,Z884⟩,(R (R u32 Z1612 32) u64 64),Z2398,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z425,Z3385,Z425,Z425⟩,⟨(R u70 Z1102 70),Z4131,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1883,(R Z2592 u122 122)⟩,⟨⟨Z590,Z3591,Z590,Z590⟩,(R Z1294 u58 58),(R u57 Z2070 57),Z2781⟩,⟨⟨Z752,Z3782,Z752,Z752⟩,(R u32 Z1492 32),Z2280,Z2889⟩,⟨⟨Z951,Z4030,Z951,Z951⟩,(R u65 Z1682 65),Z2424,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3263 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z4055,Z1001,Z1001⟩,(R Z1744 u66 66),Z2481⟩,⟨⟨(R Z469 u66 66),Z3456,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1152 71),Z4159,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1925 6),Z2700⟩,⟨⟨(R u6 Z635 6),Z3645,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1395,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2805⟩,⟨⟨(R u65 Z821 65),Z3830,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2335,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3317,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1041,(R (R Z4075 u27 27) u91 91),Z1041,Z1041⟩,(R u100 Z1831 100),(R u57 Z2506 57)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3509,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1193,(R u7 Z1976 7),Z2742⟩,⟨⟨(R u70 Z676 70),Z3712,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),(R Z2217 u105 105),(R u51 Z2823 51)⟩,⟨⟨Z860,Z3866,Z860,Z860⟩,(R u32 Z1588 32),Z2384,Z3084⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3352,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z4118,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1850 100),Z2568⟩,⟨⟨Z567,Z3550,Z567,Z567⟩,(R u121 Z1252 121),Z2025,Z2762⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),(R u100 Z2260 100),Z2863⟩,⟨⟨(R Z894 u66 66),Z4015,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1647 1),Z2406,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z434,Z3410,Z434,Z434⟩,⟨(R u7 Z1113 7),Z4136,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1890,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3610,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,(R u57 Z2078 57),Z2785⟩,⟨⟨Z772,Z3787,Z772,Z772⟩,(R u32 Z1497 32),(R Z2297 u61 61),Z2897⟩,⟨⟨(R Z973 u52 52),Z4034,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1698,Z2432,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3295,Z141,Z141⟩,⟨Z1008,Z4060,Z1008,Z1008⟩,(R u51 Z1763 51),(R Z2485 u110 110)⟩,⟨⟨Z474,Z3472,Z474,Z474⟩,⟨Z1158,Z4163,Z1158,Z1158⟩,(R u70 Z1944 70),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3665,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2809⟩,⟨⟨(R u65 Z830 65),Z3837,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1543 32),Z2340,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3321,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1051 u69 69),Z4081,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1836 100),(R u121 Z2531 121)⟩,⟨⟨Z538,Z3515,Z538,Z538⟩,(R (R Z1213 u72 72) u96 96),(R u71 Z1991 71),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3718,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),Z2221,Z2835⟩,⟨⟨(R Z870 u2 2),Z3875,(R Z870 u2 2),(R Z870 u2 2)⟩,(R u32 Z1593 32),Z2388,Z3095⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3372,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z4122,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1866,Z2577⟩,⟨⟨Z573,Z3560,Z573,Z573⟩,Z1269,(R u100 Z2043 100),Z2767⟩,⟨⟨(R u71 Z729 71),Z3760,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1483 32),(R u100 Z2264 100),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u51 Z902 51),Z4021,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u1 Z1655 1),Z2412,Z3199⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3417,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1122 7),Z4140,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1901 u69 69),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z610,Z3616,Z610,Z610⟩,(R Z1320 u122 122),Z2086,Z2790⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3805,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1512,(R Z2302 u61 61),Z2902⟩,⟨⟨Z982,Z4040,Z982,Z982⟩,(R (R Z1715 u2 2) u36 36),Z2439,Z3244⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3302,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z1025 u5 5),(R (R Z4066 u27 27) u91 91),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1777 100),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3491,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1170,Z4167,Z1170,Z1170⟩,Z1958,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3689,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1426 u91 91) u96 96),Z2188,(R u51 Z2813 51)⟩,⟨⟨(R u65 Z837 65),Z3854,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1560 u27 27),Z2345,(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3328,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1057,Z4086,Z1057,Z1057⟩,(R u100 Z1840 100),Z2547⟩,⟨⟨Z554,Z3522,Z554,Z554⟩,(R u57 Z1223 57),(R u71 Z1999 71),Z2754⟩,⟨⟨(R u7 Z700 7),Z3733,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1460,Z2252,Z2846⟩,⟨⟨Z876,Z3879,Z876,Z876⟩,(R u32 Z1601 32),Z2393,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3378,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z4127,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1876 u5 5),Z2586⟩,⟨⟨Z577,Z3568,Z577,Z577⟩,Z1277,Z2051,Z2776⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,Z1487,Z2268,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z925,Z4025,Z925,Z925⟩,(R u65 Z1670 65),Z2419,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z453,Z3427,Z453,Z453⟩,⟨(R u7 Z1129 7),Z4145,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),(R u100 Z2687 100)⟩,⟨⟨Z618,Z3627,Z618,Z618⟩,(R u32 Z1387 32),Z2126,Z2794⟩,⟨⟨(R u1 Z798 1),Z3816,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,(R (R Z2326 u110 110) u125 125),Z2907⟩,⟨⟨Z988,Z4045,Z988,Z988⟩,(R u100 Z1722 100),(R (R Z2458 u44 44) u64 64),Z3254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3259 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z998,Z4052,Z998,Z998⟩,(R u100 Z1731 100),Z2467⟩,⟨⟨Z463,Z3443,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4151,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1921 6),(R u100 Z2692 100)⟩,⟨⟨(R Z628 u69 69),Z3641,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1392 32),(R Z2142 u58 58),Z2802⟩,⟨⟨(R u1 Z809 1),Z3827,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1530 u96 96),Z2332,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3314 u96 96),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,(R (R Z4072 u27 27) u91 91),Z1035,Z1035⟩,(R u100 Z1828 100),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3501,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u32 Z1181 32),(R u7 Z1971 7),Z2733⟩,⟨⟨(R u70 Z667 70),Z3707,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1439,Z2203,(R u51 Z2819 51)⟩,⟨⟨Z854,Z3862,Z854,Z854⟩,(R (R Z1583 u91 91) u96 96),Z2355,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3339,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z4114,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1847 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z564,Z3545,Z564,Z564⟩,(R Z1237 u27 27),Z2005,Z2759⟩,⟨⟨(R u71 Z714 71),Z3746,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),(R u100 Z2257 100),(R Z2857 u115 115)⟩,⟨⟨Z886,Z3884,Z886,Z886⟩,(R (R u32 Z1613 32) u64 64),Z2399,Z3158⟩⟩,⟨⟨⟨Z428,Z3386,Z428,Z428⟩,⟨(R u70 Z1103 70),Z4132,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1884,(R Z2593 u122 122)⟩,⟨⟨Z592,Z3593,Z592,Z592⟩,(R Z1295 u58 58),(R u57 Z2072 57),Z2782⟩,⟨⟨(R u32 Z755 32),Z3783,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1493 32),Z2281,Z2890⟩,⟨⟨Z952,Z4031,Z952,Z952⟩,(R u65 Z1685 65),Z2425,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3291,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,Z4056,Z1002,Z1002⟩,Z1746,(R Z2482 u110 110)⟩,⟨⟨(R Z471 u66 66),Z3467,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1153 71),Z4160,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1935 70),Z2706⟩,⟨⟨(R u6 Z638 6),Z3651,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,(R (R Z2165 u105 105) u110 110),Z2806⟩,⟨⟨(R u65 Z824 65),Z3831,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1536 32),Z2336,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3318,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,(R (R Z4076 u27 27) u91 91),Z1043,Z1043⟩,(R u100 Z1832 100),(R u121 Z2519 121)⟩,⟨⟨Z527,Z3510,Z527,Z527⟩,Z1196,(R u7 Z1977 7),Z2745⟩,⟨⟨(R Z682 u110 110),Z3713,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1451 u61 61),(R Z2218 u105 105),(R u51 Z2824 51)⟩,⟨⟨Z863,Z3868,Z863,Z863⟩,(R u32 Z1589 32),Z2385,Z3085⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3353,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1076 6),Z4119,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1851 100),Z2570⟩,⟨⟨Z568,Z3553,Z568,Z568⟩,(R u121 Z1260 121),(R (R Z2033 u8 8) u36 36),Z2764⟩,⟨⟨(R u71 Z723 71),Z3757,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2261,Z2869⟩,⟨⟨(R Z895 u66 66),Z4016,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1649 1),Z2409,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z437,Z3412,Z437,Z437⟩,⟨(R u7 Z1116 7),Z4137,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1892,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R Z602 u5 5),Z3613,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1317 u122 122),(R u57 Z2080 57),Z2786⟩,⟨⟨Z778,Z3789,Z778,Z778⟩,Z1499,(R Z2299 u61 61),Z2898⟩,⟨⟨(R Z975 u52 52),Z4037,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1699,Z2433,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3296,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z1013,Z4061,Z1013,Z1013⟩,(R (R Z1768 u3 3) u36 36),Z2486⟩,⟨⟨Z478,Z3483,Z478,Z478⟩,⟨Z1163,Z4164,Z1163,Z1163⟩,(R u70 Z1947 70),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3666,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2169 u110 110) u122 122),Z2810⟩,⟨⟨(R u65 Z832 65),Z3839,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1544 32),Z2341,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3323,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z4082,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1837 100),(R u121 Z2532 121)⟩,⟨⟨(R Z550 u44 44),Z3517,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1214 u72 72) u96 96),(R u71 Z1993 71),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3719,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,(R Z2222 u105 105),Z2836⟩,⟨⟨Z872,Z3876,Z872,Z872⟩,(R u32 Z1595 32),Z2389,Z3096⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3373,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1089 70),Z4123,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1869,Z2579⟩,⟨⟨Z574,Z3563,Z574,Z574⟩,Z1271,Z2045,Z2768⟩,⟨⟨(R u71 Z730 71),Z3762,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1484 32),Z2265,(R Z2882 u52 52)⟩,⟨⟨(R u51 Z905 51),Z4022,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u1 Z1656 1),Z2414,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z448,Z3418,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4142,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1902 u69 69),Z2684⟩,⟨⟨Z612,Z3619,Z612,Z612⟩,(R Z1321 u122 122),Z2117,Z2791⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3806,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1513,Z2317,Z2903⟩,⟨⟨Z984,Z4041,Z984,Z984⟩,(R (R Z1716 u2 2) u36 36),Z2444,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3304,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),(R (R Z4067 u27 27) u91 91),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1783,(R u57 Z2493 57)⟩,⟨⟨Z501,Z3495,Z501,Z501⟩,(R u32 Z1172 32),(R u7 Z1962 7),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3690,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,(R (R Z2191 u44 44) u59 59),Z2814⟩,⟨⟨Z840,Z3858,Z840,Z840⟩,Z1575,Z2346,Z3052⟩⟩,⟨⟨⟨Z368,Z3331,Z368,Z368⟩,⟨(R u6 Z1060 6),Z4087,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1841 100),Z2548⟩,⟨⟨Z555,Z3524,Z555,Z555⟩,(R u57 Z1225 57),(R u71 Z2000 71),Z2755⟩,⟨⟨(R u7 Z701 7),Z3735,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,Z2253,Z2847⟩,⟨⟨Z878,Z3880,Z878,Z878⟩,(R (R u32 Z1609 32) u64 64),Z2394,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3380,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1097 70),Z4128,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1879,(R Z2588 u122 122)⟩,⟨⟨Z578,Z3569,Z578,Z578⟩,(R Z1291 u58 58),(R u100 Z2054 100),Z2777⟩,⟨⟨(R u32 Z745 32),Z3776,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1488,(R u100 Z2269 100),Z2886⟩,⟨⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z4027,(R (R (R Z948 u67 67) u91 91) u115 115),(R (R (R Z948 u67 67) u91 91) u115 115)⟩,(R u65 Z1673 65),Z2420,(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨Z454,Z3432,Z454,Z454⟩,⟨(R u7 Z1130 7),Z4146,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1914 6),Z2688⟩,⟨⟨Z619,Z3629,Z619,Z619⟩,(R u32 Z1388 32),Z2135,Z2796⟩,⟨⟨(R u1 Z800 1),Z3817,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1525,(R (R (R Z2327 u105 105) u110 110) u125 125),Z2908⟩,⟨⟨Z992,Z4046,Z992,Z992⟩,Z1724,(R Z2459 u64 64),Z3255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3260 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z999,Z4053,Z999,Z999⟩,(R u100 Z1733 100),Z2469⟩,⟨⟨Z466,Z3445,Z466,Z466⟩,⟨(R u71 Z1148 71),Z4152,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1923 6),(R u100 Z2693 100)⟩,⟨⟨(R Z631 u69 69),Z3642,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1393 32),(R (R Z2143 u44 44) u58 58),Z2803⟩,⟨⟨(R u1 Z811 1),Z3828,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1531 u96 96),Z2333,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3315 u96 96),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,(R (R Z4073 u27 27) u91 91),Z1037,Z1037⟩,(R u100 Z1829 100),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3505,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R Z1186 u8 8),(R u7 Z1973 7),Z2736⟩,⟨⟨(R u70 Z670 70),Z3708,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1440,Z2214,Z2820⟩,⟨⟨Z856,Z3863,Z856,Z856⟩,(R Z1584 u96 96),Z2382,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3341,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4115,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1848 100),(R Z2566 u58 58)⟩,⟨⟨Z565,Z3546,Z565,Z565⟩,(R u121 Z1249 121),Z2011,Z2760⟩,⟨⟨(R u71 Z717 71),Z3749,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),(R u100 Z2258 100),Z2859⟩,⟨⟨Z889,Z3885,Z889,Z889⟩,Z1640,Z2401,Z3178⟩⟩,⟨⟨⟨Z431,Z3388,Z431,Z431⟩,⟨Z1105,Z4133,Z1105,Z1105⟩,Z1886,(R u51 Z2606 51)⟩,⟨⟨Z596,Z3596,Z596,Z596⟩,Z1306,(R u57 Z2074 57),Z2783⟩,⟨⟨(R u32 Z758 32),Z3784,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1494 32),Z2283,Z2891⟩,⟨⟨Z953,Z4032,Z953,Z953⟩,(R Z1687 u105 105),Z2427,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3292,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1003,Z4058,Z1003,Z1003⟩,(R u51 Z1758 51),(R Z2483 u110 110)⟩,⟨⟨(R Z472 u66 66),Z3469,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1155 71),Z4161,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1938 70),Z2707⟩,⟨⟨(R u6 Z641 6),Z3661,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1416,(R (R (R Z2166 u105 105) u110 110) u122 122),(R u51 Z2807 51)⟩,⟨⟨(R u65 Z826 65),Z3833,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1537 32),Z2337,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3319,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4079,Z1045,Z1045⟩,(R u100 Z1833 100),(R u121 Z2522 121)⟩,⟨⟨Z528,Z3512,Z528,Z528⟩,Z1202,(R u7 Z1978 7),(R Z2747 u125 125)⟩,⟨⟨Z686,Z3715,Z686,Z686⟩,(R Z1452 u61 61),(R Z2219 u105 105),Z2830⟩,⟨⟨(R Z866 u2 2),Z3873,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u32 Z1590 32),Z2386,Z3087⟩⟩,⟨⟨⟨Z391,Z3357,Z391,Z391⟩,⟨(R u6 Z1077 6),Z4120,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,Z2571⟩,⟨⟨Z569,Z3555,Z569,Z569⟩,(R u121 Z1261 121),(R (R Z2034 u8 8) u36 36),Z2765⟩,⟨⟨(R u71 Z726 71),Z3758,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2262,Z2875⟩,⟨⟨(R Z896 u66 66),(R (R Z4017 u27 27) u91 91),(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1650 1),Z2410,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z440,Z3413,Z440,Z440⟩,⟨(R u7 Z1118 7),Z4138,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1895,(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R Z604 u5 5),Z3614,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1318 u122 122),(R u57 Z2081 57),Z2787⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3801,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1500,(R Z2300 u61 61),Z2899⟩,⟨⟨(R Z976 u52 52),Z4038,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1701,Z2435,Z3242⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3298,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z1019,Z4062,Z1019,Z1019⟩,(R u100 Z1773 100),(R Z2487 u110 110)⟩,⟨⟨Z481,Z3488,Z481,Z481⟩,⟨Z1164,Z4165,Z1164,Z1164⟩,(R u70 Z1950 70),Z2723⟩,⟨⟨(R u6 Z648 6),Z3668,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1423 u91 91) u96 96),Z2170,(R u51 Z2811 51)⟩,⟨⟨(R u65 Z834 65),Z3840,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1549,Z2342,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3325,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z4083,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1838 100),(R Z2537 u115 115)⟩,⟨⟨(R Z552 u44 44),Z3519,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1215 u72 72) u96 96),(R u71 Z1994 71),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3721,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,Z2250,Z2840⟩,⟨⟨Z873,Z3877,Z873,Z873⟩,(R u32 Z1598 32),Z2390,Z3097⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4124,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1874 u5 5),Z2580⟩,⟨⟨Z575,Z3564,Z575,Z575⟩,Z1274,(R u100 Z2048 100),Z2770⟩,⟨⟨(R u71 Z732 71),Z3763,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1485 32),(R u100 Z2266 100),(R Z2883 u64 64)⟩,⟨⟨(R u51 Z911 51),Z4023,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u1 Z1659 1),Z2416,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z450,Z3420,Z450,Z450⟩,⟨(R u7 Z1126 7),Z4143,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,(R u100 Z2685 100)⟩,⟨⟨Z613,Z3620,Z613,Z613⟩,Z1375,Z2122,Z2792⟩,⟨⟨Z792,Z3810,Z792,Z792⟩,Z1514,(R (R (R Z2323 u105 105) u110 110) u125 125),Z2905⟩,⟨⟨Z985,Z4043,Z985,Z985⟩,(R u100 Z1720 100),Z2450,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3307,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1031,(R (R Z4068 u27 27) u91 91),Z1031,Z1031⟩,(R (R Z1798 u67 67) u115 115),(R u57 Z2496 57)⟩,⟨⟨Z504,Z3496,Z504,Z504⟩,(R u32 Z1174 32),(R u7 Z1965 7),Z2729⟩,⟨⟨Z656,Z3691,Z656,Z656⟩,Z1430,(R (R Z2193 u44 44) u59 59),Z2815⟩,⟨⟨Z845,Z3859,Z845,Z845⟩,Z1576,Z2348,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3333,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1842 100),Z2560⟩,⟨⟨Z556,Z3525,Z556,Z556⟩,(R u57 Z1226 57),(R u71 Z2002 71),Z2756⟩,⟨⟨(R u7 Z703 7),Z3737,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1465,(R u100 Z2254 100),(R Z2853 u115 115)⟩,⟨⟨Z880,Z3881,Z880,Z880⟩,(R (R u32 Z1610 32) u64 64),Z2395,(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z421,Z3382,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4129,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1880,(R Z2589 u122 122)⟩,⟨⟨Z579,Z3570,Z579,Z579⟩,(R Z1292 u58 58),(R Z2061 u72 72),Z2778⟩,⟨⟨(R u32 Z749 32),Z3778,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1490,Z2272,Z2887⟩,⟨⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z4028,(R (R (R Z949 u67 67) u91 91) u115 115),(R (R (R Z949 u67 67) u91 91) u115 115)⟩,(R u65 Z1676 65),Z2421,Z3211⟩⟩,⟨⟨⟨Z457,Z3434,Z457,Z457⟩,⟨(R u71 Z1139 71),Z4148,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1915 6),(R u100 Z2689 100)⟩,⟨⟨Z622,Z3632,Z622,Z622⟩,Z1389,(R (R Z2138 u44 44) u58 58),Z2797⟩,⟨⟨(R u1 Z802 1),Z3818,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1526,(R (R Z2328 u105 105) u125 125),Z2909⟩,⟨⟨Z994,Z4047,Z994,Z994⟩,Z1725,(R (R Z2460 u44 44) u64 64),Z3256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z3261 u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1000,Z4054,Z1000,Z1000⟩,Z1736,Z2471⟩,⟨⟨(R Z468 u66 66),Z3446,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1150 71),Z4158,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1924 6),(R Z2695 u115 115)⟩,⟨⟨Z633,Z3644,Z633,Z633⟩,(R u32 Z1394 32),Z2158,Z2804⟩,⟨⟨Z814,Z3829,Z814,Z814⟩,(R Z1533 u96 96),Z2334,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3316 u96 96),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,(R (R Z4074 u27 27) u91 91),Z1039,Z1039⟩,(R u100 Z1830 100),(R u57 Z2505 57)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3506,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1190,(R u7 Z1974 7),Z2738⟩,⟨⟨(R u70 Z673 70),Z3710,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1445,Z2215,Z2821⟩,⟨⟨Z858,Z3864,Z858,Z858⟩,(R (R Z1585 u91 91) u96 96),Z2383,Z3083⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3351,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z4116,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1849 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z566,Z3547,Z566,Z566⟩,(R u121 Z1251 121),Z2019,Z2761⟩,⟨⟨(R u71 Z720 71),Z3750,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2259,Z2862⟩,⟨⟨(R Z892 u66 66),Z3886,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u1 Z1644 1),Z2404,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z433,Z3390,Z433,Z433⟩,⟨Z1110,Z4135,Z1110,Z1110⟩,Z1889,(R u51 Z2613 51)⟩,⟨⟨Z599,Z3602,Z599,Z599⟩,Z1307,(R u57 Z2076 57),Z2784⟩,⟨⟨(R Z761 u8 8),Z3786,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u32 Z1496 32),Z2289,Z2896⟩,⟨⟨Z956,(R (R Z4033 u27 27) u91 91),Z956,Z956⟩,Z1693,Z2430,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3293,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1004,Z4059,Z1004,Z1004⟩,(R u51 Z1760 51),(R Z2484 u110 110)⟩,⟨⟨(R Z473 u66 66),Z3470,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1156 71),Z4162,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1941 70),Z2713⟩,⟨⟨(R u6 Z642 6),Z3663,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1417,(R (R Z2167 u105 105) u122 122),Z2808⟩,⟨⟨(R u65 Z828 65),Z3835,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1538 32),Z2339,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3320,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1048,Z4080,Z1048,Z1048⟩,(R u100 Z1834 100),(R u121 Z2523 121)⟩,⟨⟨Z532,Z3514,Z532,Z532⟩,(R (R Z1210 u72 72) u96 96),(R u71 Z1988 71),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3716,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),(R Z2220 u105 105),Z2834⟩,⟨⟨(R Z868 u2 2),Z3874,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u32 Z1592 32),Z2387,Z3088⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3359,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,Z4121,Z1079,Z1079⟩,Z1860,Z2574⟩,⟨⟨Z570,Z3557,Z570,Z570⟩,(R Z1263 u91 91),(R u100 Z2042 100),Z2766⟩,⟨⟨(R u71 Z727 71),Z3759,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1482 32),(R u100 Z2263 100),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z898,Z4018,Z898,Z898⟩,(R u1 Z1653 1),Z2411,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3415,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1120 7),Z4139,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1900 u69 69),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z609,Z3615,Z609,Z609⟩,(R Z1319 u122 122),(R u57 Z2083 57),Z2788⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3803,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1506,(R Z2301 u61 61),Z2900⟩,⟨⟨(R Z977 u52 52),Z4039,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1710,Z2437,Z3243⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3301,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1022,(R (R Z4063 u27 27) u91 91),Z1022,Z1022⟩,(R u100 Z1774 100),Z2488⟩,⟨⟨Z487,Z3489,Z487,Z487⟩,⟨(R u32 Z1168 32),Z4166,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1952 u110 110),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3670,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1424 u91 91) u96 96),Z2181,(R u51 Z2812 51)⟩,⟨⟨(R u65 Z835 65),Z3841,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1550,Z2343,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3327,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z4085,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1839 100),Z2541⟩,⟨⟨(R Z553 u44 44),Z3521,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1216,(R u71 Z1997 71),Z2753⟩,⟨⟨(R u7 Z697 7),Z3724,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1459,(R u100 Z2251 100),Z2841⟩,⟨⟨Z875,Z3878,Z875,Z875⟩,(R u32 Z1599 32),Z2392,Z3098⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3376,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1093 70),Z4125,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1875 u5 5),Z2583⟩,⟨⟨Z576,Z3566,Z576,Z576⟩,Z1275,(R u100 Z2049 100),Z2771⟩,⟨⟨Z735,Z3764,Z735,Z735⟩,Z1486,(R u100 Z2267 100),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4024,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1661,Z2418,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z451,Z3424,Z451,Z451⟩,⟨(R u7 Z1127 7),Z4144,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1909 6),Z2686⟩,⟨⟨Z616,Z3623,Z616,Z616⟩,(R u32 Z1386 32),Z2124,Z2793⟩,⟨⟨(R u1 Z795 1),Z3811,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R (R (R Z2325 u105 105) u110 110) u125 125),Z2906⟩,⟨⟨Z986,Z4044,Z986,Z986⟩,(R u100 Z1721 100),(R (R Z2456 u44 44) u64 64),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R Z3312 u96 96),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,(R (R Z4069 u27 27) u91 91),Z1032,Z1032⟩,(R u100 Z1826 100),(R u57 Z2497 57)⟩,⟨⟨Z507,Z3498,Z507,Z507⟩,Z1176,(R u7 Z1967 7),Z2730⟩,⟨⟨(R u70 Z661 70),Z3696,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,(R (R Z2194 u44 44) u59 59),(R u51 Z2817 51)⟩,⟨⟨Z847,Z3860,Z847,Z847⟩,(R (R Z1581 u91 91) u96 96),Z2351,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3335,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z4089,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1844 100),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z561,Z3531,Z561,Z561⟩,(R u57 Z1234 57),(R u71 Z2003 71),Z2757⟩,⟨⟨(R u7 Z706 7),Z3739,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,Z2255,(R Z2854 u115 115)⟩,⟨⟨Z882,Z3882,Z882,Z882⟩,(R (R u32 Z1611 32) u64 64),Z2396,(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z424,Z3384,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4130,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1881,(R Z2591 u122 122)⟩,⟨⟨Z580,Z3589,Z580,Z580⟩,(R Z1293 u58 58),(R u57 Z2067 57),Z2780⟩,⟨⟨(R u32 Z751 32),Z3780,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1491,Z2276,Z2888⟩,⟨⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z4029,(R (R (R Z950 u67 67) u91 91) u115 115),(R (R (R Z950 u67 67) u91 91) u115 115)⟩,(R u65 Z1679 65),Z2422,Z3231⟩⟩,⟨⟨⟨Z459,Z3437,Z459,Z459⟩,⟨(R u71 Z1142 71),Z4149,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1918 6),(R u100 Z2690 100)⟩,⟨⟨Z625,Z3633,Z625,Z625⟩,Z1390,(R (R Z2140 u44 44) u58 58),Z2800⟩,⟨⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1528 u96 96),Z2330,Z2910⟩,⟨⟨Z995,(R (R Z4048 u27 27) u91 91),Z995,Z995⟩,Z1727,(R (R Z2461 u44 44) u64 64),Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441008 ok2441008)
