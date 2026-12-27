import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 68726792429645) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 3490127) (lf 11476967587) (lf 11476967587)) (node (lf 106115557138589) (lf 125358956118106) (lf 106115557138589) (lf 106115557138589)) (lf 972894631594852500)) (node (node (lf 9961593105864873607174) (lf 1859795) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 3187075) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545760) (lf 68725718605909)) (node (node (lf 2080579607) (lf 3195139) (lf 2080579607) (lf 2080579607)) (node (lf 26941189365801) (lf 13422362631) (lf 26941189365801) (lf 26941189365801)) (lf 44535120453701) (lf 53332555735073)) (node (node (lf 10805813397) (lf 3162411) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184553) (lf 98967321215016) (lf 136902151184553) (lf 136902151184553)) (lf 5302214727) (lf 1062975421309026468))) (node (node (node (lf 1089541) (lf 15906676909) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 3359067) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823350956091) (lf 139653278580836) (lf 69823350956091) (lf 69823350956091)) (lf 14564368537)) (node (node (lf 1187977) (lf 1711436585126035516) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 1105925) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15235326147) (lf 123709890977949)) (node (node (lf 101715631349911) (lf 3244301) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 16912449543) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 123709890961569)) (node (node (lf 6375596055) (lf 3506485) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455803985946) (lf 116560312827956) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 16040845519) (lf 15504023721))) (node (node (node (lf 1368199) (lf 17114718443) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 3424613) (lf 2751782947) (lf 2751782947)) (lf 140200686117039) (lf 1794139)) (node (node (lf 10403111059) (lf 1720444884026638398) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 13422862408) (lf 12684992683) (lf 12684992683)) (lf 97926090784102505085681668) (lf 9298167940976811278492)) (node (node (lf 50031738707987) (lf 3227927) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 14227767313) (lf 33538661834773) (lf 33538661834773)) (lf 129207314768067) (lf 6913024035)) (node (node (lf 53328528793625) (lf 3277117) (lf 53328528793625) (lf 53328528793625)) (node (lf 855787295844155546) (lf 128655343566906) (lf 855787295844155546) (lf 855787295844155546)) (lf 5704933443) (lf 16711753897))) (node (node (node (lf 1417361) (lf 1958125) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 3195245) (lf 26940786663433) (lf 26940786663433)) (lf 11806208975238779502624) (lf 121510733439131)) (node (node (lf 86321931657363) (lf 17249067233) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468971) (lf 16912523388) (lf 7449468971) (lf 7449468971)) (lf 1630279) (lf 15101321423)) (node (node (lf 1286173) (lf 3211553) (lf 1286173) (lf 1286173)) (node (lf 828761849185206420) (lf 17046683665) (lf 828761849185206420) (lf 828761849185206420)) (lf 100344827939109294114947140) (lf 55531981545509)) (node (node (lf 8264866511433774596240) (lf 3211591) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311917) (lf 123158724870216) (lf 68723839311917) (lf 68723839311917)) (lf 51132995624981) (lf 130307900137643)))) (node (node (node (node (lf 548899) (lf 13429788191944442740780) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 3293521) (lf 15235080355) (lf 15235080355)) (node (lf 139100905971885) (lf 138553095848026) (lf 139100905971885) (lf 139100905971885)) (lf 14967054535)) (node (node (lf 1302663) (lf 17249018073) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 3416479) (lf 96218878664867) (lf 96218878664867)) (lf 1597507) (lf 53332555767885)) (node (node (lf 10671562903) (lf 3326211) (lf 10671562903) (lf 10671562903)) (node (lf 11215908654132681342992) (lf 14630469639) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1477224663142154308) (lf 1585320401457250336)) (node (node (lf 14832345237) (lf 3309867) (lf 14832345237) (lf 14832345237)) (node (lf 1116998273120764072) (lf 116559507521576) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 7449731143) (lf 1612349146651181094))) (node (node (node (lf 565253) (lf 139104127590573) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 3277149) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823350956079) (lf 139653412798566) (lf 69823350956079) (lf 69823350956079)) (lf 16711885001)) (node (node (lf 1204243) (lf 140754468831452) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 1089553) (lf 3020251173) (lf 3020251173)) (lf 15235375299) (lf 139103053766861)) (node (node (lf 119307817394325) (lf 3162383) (lf 119307817394325) (lf 119307817394325)) (node (lf 417827) (lf 10200743953) (lf 417827) (lf 417827)) (lf 58829979607107) (lf 8302034753247350751392)) (node (node (lf 10805829783) (lf 3424567) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559979) (lf 126455917625396) (lf 105016045559979) (lf 105016045559979)) (lf 53331750395977) (lf 16711999689))) (node (node (node (lf 79791760605864921497911300) (lf 16040911055) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912548903) (lf 3359079) (lf 6912548903) (lf 6912548903)) (lf 864796144299262110) (lf 51133398278171)) (node (node (lf 7748434236364146507923) (lf 140754603065566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906250925) (lf 14630821978) (lf 15906250925) (lf 15906250925)) (lf 125907571876035) (lf 53332690034767)) (node (node (lf 102815008792731) (lf 3424537) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387141674136125460) (lf 15033171985) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 1053962173398212802) (lf 15772459235)) (node (node (lf 53330676293661) (lf 3408193) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026805) (lf 109964048269376) (lf 35738222026805) (lf 35738222026805)) (lf 12470404363979179180050) (lf 61030211084331))) (node (node (node (lf 1679493) (lf 2105581) (lf 1679493) (lf 1679493)) (node (lf 1333091880732508168) (lf 3285391) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 106115691421873) (lf 999920078253867210)) (node (node (lf 117108525670547) (lf 141304224751841) (lf 117108525670547) (lf 117108525670547)) (node (lf 91277957943850287122169894) (lf 1105937) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630151012419) (lf 140202833862815)) (node (node (lf 6241361947) (lf 3424547) (lf 6241361947) (lf 6241361947)) (node (lf 170428463464486) (lf 102264782405656) (lf 170428463464486) (lf 170428463464486)) (lf 15906480331) (lf 1603336999258325028)) (node (node (lf 1335331) (lf 3408201) (lf 1335331) (lf 1335331)) (node (lf 95507501207548606221221916) (lf 16644636744) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1531274456545771540) (lf 129207851638955)))) (node (node (node (node (lf 1597573) (lf 15906726061) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 3277139) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697948) (lf 128657893703776) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122060287918278)) (node (node (lf 1695903) (lf 140754200232120) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 3539325) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 68725987057693)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460911) (lf 15301640199) (lf 12953460911) (lf 12953460911)) (lf 13490512069) (lf 141302345490653)) (node (node (lf 2214846491) (lf 3211569) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 126455112319016) (lf 1531963) (lf 1531963)) (lf 14027448519) (lf 15504007367))) (node (node (node (lf 1613957) (lf 61030076833871) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 3342687) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341883) (lf 16913465468) (lf 8523341883) (lf 8523341883)) (lf 136904298930389)) (node (node (lf 5570207763) (lf 139104060407996) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 11275378728) (lf 4094042157) (lf 4094042157)) (lf 55530236715075) (lf 123709890928797)) (node (node (lf 7969822190145161576596) (lf 3293455) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550840499) (lf 12080021521) (lf 12550840499) (lf 12550840499)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 12819095707) (lf 3359035) (lf 12819095707) (lf 12819095707)) (node (lf 103916399583387) (lf 139650057355316) (lf 103916399583387) (lf 103916399583387)) (lf 14027448521) (lf 1876169))) (node (node (node (lf 7379454313395251101828) (lf 140203773485287) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 3506535) (lf 96218610196643) (lf 96218610196643)) (lf 1144019871287591070) (lf 12765570287955625001034)) (node (node (lf 46732801122323) (lf 140203706269886) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486564) (lf 15301910628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747322053) (lf 69825498701855)) (node (node (lf 120409073885339) (lf 3162395) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447603) (lf 15435874321) (lf 103916265447603) (lf 103916265447603)) (lf 6241755211) (lf 15504007363)) (node (node (lf 106113677910169) (lf 3547567) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504365) (lf 125357211287616) (lf 33539064504365) (lf 33539064504365)) (lf 14295916691) (lf 61030076801067))) (node (node (node (lf 918828892453732484) (lf 2105553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879653541) (lf 3359091) (lf 11879653541) (lf 11879653541)) (lf 141300197744825) (lf 990912328639266970)) (node (node (lf 117110136316053) (lf 141304224555201) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 11274616839) (lf 11745452199) (lf 11745452199)) (lf 13893181639) (lf 140202699612367)) (node (node (lf 4093878293) (lf 3227941) (lf 4093878293) (lf 4093878293)) (node (lf 1396149972701069334) (lf 119856968712216) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 15906480325) (lf 15369789637)) (node (node (lf 6644080675) (lf 3539273) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187741) (lf 123159530176596) (lf 106115557187741) (lf 106115557187741)) (lf 121510330785941) (lf 1062978719843958954)))) (node (node (node (node (lf 1335443) (lf 139104127639757) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 3424597) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 126459138850916) (lf 1564735) (lf 1564735)) (lf 122059885166742)) (node (node (lf 139273) (lf 208915598770236) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 3441023) (lf 129205167055019) (lf 129205167055019)) (lf 97322144410151951708749891) (lf 105181121517887267174711324)) (node (node (lf 1261025489527685128) (lf 3211529) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953460905) (lf 15704342535) (lf 12953460905) (lf 12953460905)) (lf 14564270277) (lf 123710025113761)) (node (node (lf 2080595991) (lf 3375413) (lf 2080595991) (lf 2080595991)) (node (lf 32439015923739) (lf 139649252048936) (lf 32439015923739) (lf 32439015923739)) (lf 14966972619) (lf 1071983720075411622))) (node (node (node (lf 319495) (lf 69826438291535) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 3490145) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341855) (lf 136903762026649)) (node (node (lf 5570256915) (lf 210015244632158) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 12483338298) (lf 7315365933) (lf 7315365933)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 1269787) (lf 3227925) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 12885426193) (lf 12550824083) (lf 12550824083)) (lf 129207314784459) (lf 6778806339)) (node (node (lf 14966841503) (lf 3506491) (lf 14966841503) (lf 14966841503)) (node (lf 102816351084699) (lf 119859250413626) (lf 102816351084699) (lf 102816351084699)) (lf 15101206729) (lf 15369576617))) (node (node (node (lf 368669) (lf 140203773485231) (lf 368669) (lf 368669)) (node (lf 1035923583082487942) (lf 3441003) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738356260897) (lf 12765570287405265141786)) (node (node (lf 46732801187861) (lf 141304359002305) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 15704563818) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 15101321435)) (node (node (lf 120409073868947) (lf 3391773) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973625493) (lf 2031633) (lf 101716973625493) (lf 101716973625493)) (lf 7315529805) (lf 8634112179769926238370)) (node (node (lf 123705863938201) (lf 3490115) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860061) (lf 138551351017536) (lf 68723570860061) (lf 68723570860061)) (lf 14698569923) (lf 13355938164155175485482))) (node (node (node (lf 253959) (lf 811091) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 3506547) (lf 1400875) (lf 1400875)) (lf 106115557105825) (lf 53332555817037)) (node (node (lf 7822230220957683957892) (lf 17248821441) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 12482723847) (lf 16040452263) (lf 16040452263)) (lf 15503777987) (lf 9371954918371161129118)) (node (node (lf 10805813403) (lf 3408169) (lf 10805813403) (lf 10805813403)) (node (lf 101716973658265) (lf 128653061865496) (lf 101716973658265) (lf 101716973658265)) (lf 5436465227) (lf 15906676933)) (node (node (lf 3422904355) (lf 3260747) (lf 3422904355) (lf 3422904355)) (node (lf 139100906021045) (lf 16644735060) (lf 139100906021045) (lf 139100906021045)) (lf 121510330671253) (lf 59930565189709))))) (node (node (node (node (node (lf 548871) (lf 68726792429613) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 3178833) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472885) (lf 126458467762266) (lf 139101174472885) (lf 139101174472885)) (lf 990909030104334484)) (node (node (lf 1302673) (lf 1859763) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 3219847) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595480224) (lf 51133398294557)) (node (node (lf 2080563219) (lf 3219847) (lf 2080563219) (lf 2080563219)) (node (lf 35737416622121) (lf 13422878792) (lf 35737416622121) (lf 35737416622121)) (lf 40136939708425) (lf 1585320401457348688)) (node (node (lf 12684894365) (lf 3195179) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184537) (lf 102265856147496) (lf 136902151184537) (lf 136902151184537)) (lf 6375989323) (lf 1892455))) (node (node (node (lf 73733) (lf 16980484301) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 3391835) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 128658296356966) (lf 4362592303) (lf 4362592303)) (lf 15101272265)) (node (node (lf 1319057) (lf 141304224653533) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 1089543) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624729795) (lf 121510733455565)) (node (node (lf 119309428007063) (lf 3260685) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187619) (lf 16912539772) (lf 3557187619) (lf 3557187619)) (lf 58829979623499) (lf 123709890896033)) (node (node (lf 6375858207) (lf 3522869) (lf 6375858207) (lf 6375858207)) (node (lf 11584825526706189451290) (lf 119858847760436) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 8781650092566125297862) (lf 2040039))) (node (node (node (lf 1630343) (lf 16040943823) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 3457381) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 52233044189267)) (node (node (lf 12013723795) (lf 141304358887615) (lf 12013723795) (lf 12013723795)) (node (lf 15906218155) (lf 14227767301) (lf 15906218155) (lf 15906218155)) (lf 97926681079912863791333380) (lf 9298154428528259072156)) (node (node (lf 10404224882845128286226) (lf 3277079) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 29140480991253) (lf 14228267092) (lf 29140480991253) (lf 29140480991253)) (lf 981897982156300482) (lf 7181459523)) (node (node (lf 53330676293663) (lf 3309885) (lf 53330676293663) (lf 53330676293663)) (node (lf 846779546229620890) (lf 16644522042) (lf 846779546229620890) (lf 846779546229620890)) (lf 5704933395) (lf 1117019166727536808))) (node (node (node (lf 1679505) (lf 2105583) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 3244397) (lf 26940786647049) (lf 26940786647049)) (lf 1441187619047604256) (lf 121510733373595)) (node (node (lf 99516071190675) (lf 17249067201) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 17046683653) (lf 4228243495) (lf 4228243495)) (lf 43435608825923) (lf 17114603743)) (node (node (lf 2214830107) (lf 3277089) (lf 2214830107) (lf 2214830107)) (node (lf 846776247694688404) (lf 17046839422) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432139) (lf 59930162274341)) (node (node (lf 8265006124671624773776) (lf 3227975) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723839311901) (lf 125357748158536) (lf 68723839311901) (lf 68723839311901)) (lf 46734814781461) (lf 131407411962059)))) (node (node (node (node (lf 9518817198302440767492) (lf 15906726117) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013887651) (lf 3342673) (lf 12013887651) (lf 12013887651)) (node (lf 139100905971869) (lf 139652607492186) (lf 139100905971869) (lf 139100905971869)) (lf 14967005335)) (node (node (lf 1433735) (lf 17249018041) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 3441021) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 68725987057749)) (node (node (lf 10671546515) (lf 3350935) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783085) (lf 14630838362) (lf 106114751783085) (lf 106114751783085)) (lf 1477220814650114056) (lf 1585320401323032608)) (node (node (lf 14832607389) (lf 3522861) (lf 14832607389) (lf 14832607389)) (node (lf 1116998273120764056) (lf 119858042454056) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 7449862223) (lf 1612345298024710182))) (node (node (node (lf 1122437) (lf 9298226494919463764140) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 3342685) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823350956063) (lf 16644915306) (lf 69823350956063) (lf 69823350956063)) (lf 14564270233)) (node (node (lf 1543675923) (lf 140754468831420) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 1187973) (lf 4094009387) (lf 4094009387)) (lf 8338874188302428700867) (lf 139103053766813)) (node (node (lf 119309428007061) (lf 3211535) (lf 119309428007061) (lf 119309428007061)) (node (lf 417811) (lf 10201735192) (lf 417811) (lf 417811)) (lf 12175256455500821782594) (lf 9445746397716005191840)) (node (node (lf 12819112095) (lf 3473719) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559963) (lf 128654940913716) (lf 105016045559963) (lf 105016045559963)) (lf 12396576851988690042896) (lf 16711999657))) (node (node (node (lf 110512261243017) (lf 16040911023) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912532515) (lf 3408231) (lf 6912532515) (lf 6912532515)) (lf 1144019871287689390) (lf 51133398212635)) (node (node (lf 1220629) (lf 140754603065534) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 15033171973) (lf 12684992677) (lf 12684992677)) (lf 117111747289283) (lf 69825498701915)) (node (node (lf 120407194837147) (lf 3473689) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387137825643986964) (lf 15033573472) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1679437) (lf 15369789635)) (node (node (lf 53330676293657) (lf 3440961) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026797) (lf 116561118134336) (lf 35738222026797) (lf 35738222026797)) (lf 1745107) (lf 59930565173323))) (node (node (node (lf 1417373) (lf 1941713) (lf 1417373) (lf 1417373)) (node (lf 1333091880732491784) (lf 3309935) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 141300197744829) (lf 8191345281055680184474)) (node (node (lf 117110136283283) (lf 141304224751809) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 1187975) (lf 11879702699) (lf 11879702699)) (lf 12027628456416746422278) (lf 14967070927)) (node (node (lf 2214830101) (lf 3457315) (lf 2214830101) (lf 2214830101)) (node (lf 170428463464470) (lf 105563317338136) (lf 170428463464470) (lf 170428463464470)) (lf 14027432133) (lf 13134568224772871192612)) (node (node (lf 2617548835) (lf 3424585) (lf 2617548835) (lf 2617548835)) (node (lf 95509714830349899919622172) (lf 138551887888456) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1531270608053633044) (lf 1071986469458690250)))) (node (node (node (node (lf 1204359) (lf 139104127639781) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 3342675) (lf 29139809902627) (lf 29139809902627)) (node (lf 9298023808194401632412) (lf 16644833376) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122060287918230)) (node (node (lf 1695919) (lf 2072701) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 3359103) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 68725718556749)) (node (node (lf 13745439023113) (lf 3514795) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766697) (lf 15301927012) (lf 106114751766697) (lf 106114751766697)) (lf 14027399367) (lf 123710025212065)) (node (node (lf 2214846487) (lf 3244337) (lf 2214846487) (lf 2214846487)) (node (lf 33539064487963) (lf 128654135607336) (lf 33539064487963) (lf 33539064487963)) (lf 14966989007) (lf 15504007335))) (node (node (node (lf 1105927) (lf 61030076833839) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 3375457) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216705583) (lf 17047683198) (lf 69823216705583) (lf 69823216705583)) (lf 123709622493337)) (node (node (lf 1812127763) (lf 1153060608667254972) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 12080021509) (lf 7315267629) (lf 7315267629)) (lf 46734412128323) (lf 139103322218701)) (node (node (lf 7969822186296669536392) (lf 3326223) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170915) (lf 12080783412) (lf 12148170915) (lf 12148170915)) (lf 129206509478091) (lf 1859683)) (node (node (lf 14966579355) (lf 3391803) (lf 14966579355) (lf 14966579355)) (node (lf 105015911276715) (lf 105565599039546) (lf 105015911276715) (lf 105015911276715)) (lf 15101206735) (lf 1876137))) (node (node (node (lf 237585) (lf 131407411994831) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 3539303) (lf 127005338427555) (lf 127005338427555)) (lf 1144019321196232862) (lf 12765570287955625000986)) (node (node (lf 29139004497941) (lf 141304359002361) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 15435874309) (lf 1433647) (lf 1433647)) (lf 125908377215173) (lf 69825364451407)) (node (node (lf 102815008776339) (lf 3195163) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996995733) (lf 15436226662) (lf 103915996995733) (lf 103915996995733)) (lf 7315497035) (lf 15504007331)) (node (node (lf 123705863954585) (lf 3359043) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504349) (lf 126456722931776) (lf 33539064504349) (lf 33539064504349)) (lf 1794259) (lf 13355938164705535475786))) (node (node (node (lf 253969) (lf 2105521) (lf 253969) (lf 253969)) (node (lf 12416524453) (lf 3391859) (lf 12416524453) (lf 12416524453)) (lf 106115691323553) (lf 999919527894007962)) (node (node (lf 117110136348821) (lf 17249018081) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 11275395112) (lf 12819226795) (lf 12819226795)) (lf 15503794375) (lf 140202699612319)) (node (node (lf 6241361941) (lf 3309861) (lf 6241361941) (lf 6241361941)) (node (lf 106115288703145) (lf 123155503644696) (lf 106115288703145) (lf 106115288703145)) (lf 15906611405) (lf 15369789605)) (node (node (lf 2886000675) (lf 3162443) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472891) (lf 125358553464916) (lf 139101174472891) (lf 139101174472891)) (lf 121510599237829) (lf 1071985919098699946)))) (node (node (node (node (lf 1597587) (lf 139104127639725) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 3473749) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 128658162139236) (lf 4362592315) (lf 4362592315)) (lf 15101272277)) (node (node (lf 270353) (lf 208915598639164) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 3473791) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 123709890978005)) (node (node (lf 1261025489527668744) (lf 3227913) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7084346957107568115856) (lf 15704580202) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13490495625) (lf 141302345490593)) (node (node (lf 4228112411) (lf 3391797) (lf 4228112411) (lf 4228112411)) (node (lf 94902964506261946789871642) (lf 102266661453876) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16040714443) (lf 1892581))) (node (node (node (lf 581639) (lf 69826438291503) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 3514795) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405487) (lf 123709622395033)) (node (node (lf 10134659219) (lf 210015244632126) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 12885426181) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55530505183301) (lf 9298167940976811344076)) (node (node (lf 32437673631771) (lf 3277077) (lf 32437673631771) (lf 32437673631771)) (node (lf 837768498751226002) (lf 12886089792) (lf 837768498751226002) (lf 837768498751226002)) (lf 120410416439491) (lf 6778806307)) (node (node (lf 8191210140627843104918) (lf 3522875) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7010609527555859234970) (lf 123157785346106) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8265082710607389065360) (lf 2040009))) (node (node (node (lf 630813) (lf 140203773452495) (lf 630813) (lf 630813)) (node (lf 1035923583015338118) (lf 3457387) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 11806208975238779502624) (lf 122610379350227)) (node (node (lf 83417800140907063963435012) (lf 17249067257) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 2031621) (lf 7449485359) (lf 7449485359)) (lf 8412670170696942895236) (lf 123710025195727)) (node (node (lf 837756402579759250) (lf 3522845) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 2031761) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 1876069)) (node (node (lf 123708011454621) (lf 3227973) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221977645) (lf 139650862661696) (lf 35738221977645) (lf 35738221977645)) (lf 14698569875) (lf 131407546245347))) (node (node (node (lf 385055) (lf 811059) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 3539315) (lf 58827831877675) (lf 58827831877675)) (lf 106115288670369) (lf 68725987057755)) (node (node (lf 7822230220957885309060) (lf 9482770506747171569856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 12483354682) (lf 16040583343) (lf 16040583343)) (lf 15503843527) (lf 1843297)) (node (node (lf 10537361557) (lf 3424553) (lf 10537361557) (lf 10537361557)) (node (lf 136901614280873) (lf 16644243480) (lf 136901614280873) (lf 136901614280873)) (lf 5436465223) (lf 15906676901)) (node (node (lf 6644129827) (lf 3293515) (lf 6644129827) (lf 6644129827)) (node (lf 139100906021037) (lf 138552693194836) (lf 139100906021037) (lf 139100906021037)) (lf 990910679573217476) (lf 59930565189677))))) (node (node (node (node (node (lf 286739) (lf 13429720636300764741676) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 3211601) (lf 11476983971) (lf 11476983971)) (node (lf 139101174472877) (lf 128657491050586) (lf 139101174472877) (lf 139101174472877)) (lf 990910679573102740)) (node (node (lf 1433745) (lf 1728691) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 3375485) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933327044768) (lf 68725718605901)) (node (node (lf 10256524826167014998022) (lf 3227907) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35737416605737) (lf 14227767303) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453641) (lf 1585320401457348640)) (node (node (lf 14832378013) (lf 3244331) (lf 14832378013) (lf 14832378013)) (node (lf 136901614182553) (lf 105564391079976) (lf 136901614182553) (lf 136901614182553)) (lf 7449731147) (lf 61029808365607))) (node (node (node (lf 172037) (lf 16980484269) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 3440987) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592287) (lf 16644882534) (lf 4362592287) (lf 4362592287)) (lf 16711950553)) (node (node (lf 1450129) (lf 141304224522429) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 1106053) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 139103053766869)) (node (node (lf 88520954912905) (lf 3293453) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187603) (lf 17046683655) (lf 3557187603) (lf 3557187603)) (lf 58829174300739) (lf 141302345474209)) (node (node (lf 86441664369572614550798358) (lf 3359031) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11584834533905444192282) (lf 123157382692916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1712209) (lf 1892553))) (node (node (node (lf 40134926082057) (lf 16040943791) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 3506533) (lf 3154452519) (lf 3154452519)) (lf 140200551866543) (lf 52233044189211)) (node (node (lf 12013756563) (lf 141304358756543) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 14228168788) (lf 11879686309) (lf 11879686309)) (lf 112713432342723) (lf 9298167940976408625308)) (node (node (lf 10404368998033204142098) (lf 3375385) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661720085) (lf 14630469649) (lf 33538661720085) (lf 33538661720085)) (lf 1053955576194228418) (lf 7181459491)) (node (node (lf 35736342732825) (lf 3350935) (lf 35736342732825) (lf 35736342732825)) (node (lf 855786745484361882) (lf 138550948364346) (lf 855786745484361882) (lf 855786745484361882)) (lf 6107586627) (lf 1925227))) (node (node (node (lf 1286277) (lf 1958097) (lf 1286277) (lf 1286277)) (node (lf 1333091880732508196) (lf 3309933) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1441187618913386528) (lf 122610245066907)) (node (node (lf 117108257235091) (lf 141304358772929) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 17046741118) (lf 7449468967) (lf 7449468967)) (lf 56629748359235) (lf 15101321375)) (node (node (lf 1946378261) (lf 3359011) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 92369177608216) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 1603340847750594628)) (node (node (lf 8265006124671624741008) (lf 3342663) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570810925) (lf 126457259802696) (lf 68723570810925) (lf 68723570810925)) (lf 51132995510293) (lf 131407411962027)))) (node (node (node (node (lf 1204357) (lf 16980484331) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 3195219) (lf 15235113123) (lf 15235113123)) (node (lf 7084401006900703232156) (lf 125359358771296) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14161600663)) (node (node (lf 1695879) (lf 141303956054201) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 3473789) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 53332555767837)) (node (node (lf 711652314142883974) (lf 3416479) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 15033171975) (lf 11879702701) (lf 11879702701)) (lf 1477224663142154248) (lf 123710025212121)) (node (node (lf 8117414157133615939732) (lf 3359023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116994424494424216) (lf 123156577386536) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 100949364644900102929465414) (lf 1612349146650951718))) (node (node (node (lf 1220741) (lf 1957999) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 3277151) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341807) (lf 138554169589866) (lf 4228341807) (lf 4228341807)) (lf 16711884953)) (node (node (lf 1812111379) (lf 140754468700348) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 10201636888) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 123709890928845)) (node (node (lf 6789122479188201341064) (lf 3244303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 11274616849) (lf 3959840803) (lf 3959840803)) (lf 12175328513094859710530) (lf 9445746397716005126304)) (node (node (lf 14966595743) (lf 3506487) (lf 14966595743) (lf 14966595743)) (node (lf 103916399648939) (lf 16644472884) (lf 103916399648939) (lf 103916399648939)) (lf 12396644407632502292496) (lf 15503794345))) (node (node (node (lf 6198790635083801870468) (lf 17114718415) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912598055) (lf 3424615) (lf 6912598055) (lf 6912598055)) (lf 1144019871287689374) (lf 52232909905947)) (node (node (lf 29138736029715) (lf 140754602934462) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 15033475168) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 53332690034719)) (node (node (lf 102814874558611) (lf 3490073) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464594523139899412) (lf 15301640209) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436448843) (lf 15369789603)) (node (node (lf 87045020344130017658339344) (lf 3506497) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738222026781) (lf 119859653066816) (lf 35738222026781) (lf 35738222026781)) (lf 14698586323) (lf 59930565173291))) (node (node (node (lf 1679517) (lf 1941681) (lf 1679517) (lf 1679517)) (node (lf 11342766245) (lf 3342703) (lf 11342766245) (lf 11342766245)) (lf 106115691389105) (lf 999920078253867162)) (node (node (lf 99516339658901) (lf 17249050849) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 10200743943) (lf 11879702695) (lf 11879702695)) (lf 12027736546106338197510) (lf 17114587355)) (node (node (lf 4093911069) (lf 3522851) (lf 4093911069) (lf 4093911069)) (node (lf 170427658059798) (lf 109961363914776) (lf 170427658059798) (lf 170427658059798)) (lf 14832771277) (lf 1603340847750348836)) (node (node (lf 2885984291) (lf 3457353) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187765) (lf 139651399532616) (lf 106115557187765) (lf 106115557187765)) (lf 12544200348022960848916) (lf 1071986469458690218)))) (node (node (node (node (lf 1335431) (lf 130307900350669) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 3375445) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298010295745849426076) (lf 138553498501216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 118761350283414)) (node (node (lf 927837191354318982) (lf 68726792364093) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 3383707) (lf 102816082649251) (lf 102816082649251)) (lf 5570650179) (lf 68725718556701)) (node (node (lf 1261025489527685140) (lf 3547567) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11879686313) (lf 15435874311) (lf 11879686313) (lf 11879686313)) (lf 14564270279) (lf 123710025179345)) (node (node (lf 4228128799) (lf 3260721) (lf 4228128799) (lf 4228128799)) (node (lf 33539064422427) (lf 16644374568) (lf 33539064422427) (lf 33539064422427)) (lf 16040730831) (lf 16040911047))) (node (node (node (lf 73735) (lf 69826438324303) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 3408225) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216705567) (lf 139654889193596) (lf 69823216705567) (lf 69823216705567)) (lf 136903762026697)) (node (node (lf 5570224147) (lf 2089087) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 12080685108) (lf 4094009381) (lf 4094009381)) (lf 55530505150531) (lf 139103322218653)) (node (node (lf 7969822190145161576584) (lf 3178773) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12148170899) (lf 12482723857) (lf 12148170899) (lf 12148170899)) (lf 120410282221763) (lf 6913040483)) (node (node (lf 12819095703) (lf 3440955) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276699) (lf 109963645616186) (lf 105015911276699) (lf 105015911276699)) (lf 14027432137) (lf 16711983305))) (node (node (node (lf 368657) (lf 131407411994799) (lf 368657) (lf 368657)) (node (lf 783718705347707014) (lf 3359083) (lf 783718705347707014) (lf 783718705347707014)) (lf 1581121) (lf 12765570287955624935450)) (node (node (lf 46731190542357) (lf 17249067261) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 15436128358) (lf 3288719403) (lf 3288719403)) (lf 125908377247941) (lf 69825364451359)) (node (node (lf 120407194820755) (lf 3244315) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447589) (lf 15704342545) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 15772442819)) (node (node (lf 123708011454623) (lf 3391811) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860085) (lf 128655746220096) (lf 68723570860085) (lf 68723570860085)) (lf 1728707) (lf 13355938164705535475754))) (node (node (node (lf 385041) (lf 1712305) (lf 385041) (lf 385041)) (node (lf 12416589993) (lf 3424627) (lf 12416589993) (lf 12416589993)) (lf 141300197744817) (lf 1810525)) (node (node (lf 6641530511650192507012) (lf 17249018049) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 12080021511) (lf 16040452267) (lf 16040452267)) (lf 13893165251) (lf 17114587343)) (node (node (lf 6241624093) (lf 3162407) (lf 6241624093) (lf 6241624093)) (node (lf 106115288703129) (lf 125354526933016) (lf 106115288703129) (lf 106115288703129)) (lf 8707854109071898132676) (lf 130307497681093)) (node (node (lf 3422871587) (lf 3195211) (lf 3422871587) (lf 3422871587)) (node (lf 103916399665325) (lf 126458065109076) (lf 103916399665325) (lf 103916399665325)) (lf 121510599237781) (lf 1941613)))) (node (node (node (node (lf 1597603) (lf 16980484325) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 3490133) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356244527) (lf 16644866148) (lf 35738356244527) (lf 35738356244527)) (lf 14564368585)) (node (node (lf 401425) (lf 1711436585126035516) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 3506559) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 123709890977997)) (node (node (lf 88520954929301) (lf 3178765) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 2031623) (lf 1466419) (lf 1466419)) (lf 14564335817) (lf 123709890961617)) (node (node (lf 6375596059) (lf 3424565) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051498) (lf 105565196386356) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14966972615) (lf 16711999717))) (node (node (node (lf 1122439) (lf 13503516619794991923246) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 3375461) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405471) (lf 136904298930329)) (node (node (lf 10403094675) (lf 210015244501054) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 12885991488) (lf 11879686315) (lf 11879686315)) (lf 55531042054213) (lf 8265136760400524181660)) (node (node (lf 50031738724379) (lf 3293461) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 13422362641) (lf 1482805) (lf 1482805)) (lf 129206509461699) (lf 7181492323)) (node (node (lf 1318945) (lf 3178813) (lf 1318945) (lf 1318945)) (node (lf 855787295844221098) (lf 125356808634426) (lf 855787295844221098) (lf 855787295844221098)) (lf 1728595) (lf 2039977))) (node (node (node (lf 9887797121271134814212) (lf 140203773452463) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 3539307) (lf 1384489) (lf 1384489)) (lf 1441187619047702576) (lf 122610379350219)) (node (node (lf 83418980732527781374738436) (lf 141304358969569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 2031749) (lf 3154468903) (lf 3154468903)) (lf 8412670172895966150788) (lf 140202833862875)) (node (node (lf 981871590655615122) (lf 3440927) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571364) (lf 16912449553) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497029) (lf 59930162520133)) (node (node (lf 123708011454617) (lf 3342661) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221977629) (lf 116561655005256) (lf 35738221977629) (lf 35738221977629)) (lf 1744981) (lf 131407546245291))) (node (node (node (lf 647199) (lf 679987) (lf 647199) (lf 647199)) (node (lf 58827026554915) (lf 3252619) (lf 58827026554915) (lf 58827026554915)) (lf 7121298999747529801888) (lf 53332555816989)) (node (node (lf 1237015) (lf 3162371) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 12885426183) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486430125394151096454) (lf 53332690051153)) (node (node (lf 12684861595) (lf 3457321) (lf 12684861595) (lf 12684861595)) (node (lf 136901614280857) (lf 138548666662936) (lf 136901614280857) (lf 136901614280857)) (lf 6376005711) (lf 15369543845)) (node (node (lf 87650737709102135901454371) (lf 3342667) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139100906021021) (lf 139652204838996) (lf 139100906021021) (lf 139100906021021)) (lf 8117540287063797563540) (lf 68726792478797))))) (node (node (node (node (node (lf 548883) (lf 13429788191944845393964) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 3244369) (lf 12013854883) (lf 12013854883)) (node (lf 139101174472861) (lf 16644784218) (lf 139101174472861) (lf 139101174472861)) (lf 14967054547)) (node (node (lf 1695889) (lf 15168323762) (lf 1695889) (lf 1695889)) (node (lf 10994736881380318609451) (lf 3391869) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602263833815416992) (lf 68725718605853)) (node (node (lf 10268893331) (lf 3260675) (lf 10268893331) (lf 10268893331)) (node (lf 11215841098488869093392) (lf 14228185172) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 44535120437257) (lf 12986944728738600452128)) (node (node (lf 12684861589) (lf 3260715) (lf 12684861589) (lf 12684861589)) (node (lf 864792845361676440) (lf 109962437656616) (lf 864792845361676440) (lf 864792845361676440)) (lf 6375989319) (lf 1612349146651181126))) (node (node (node (lf 303109) (lf 139104127590605) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 3490139) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523358271) (lf 138553901154406) (lf 8523358271) (lf 8523358271)) (lf 15101272217)) (node (node (lf 1712273) (lf 139104127525053) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 1187845) (lf 3288703019) (lf 3288703019)) (lf 14161633475) (lf 121510733455517)) (node (node (lf 101715631349909) (lf 3326221) (lf 101715631349909) (lf 101715631349909)) (node (lf 483379) (lf 17046757502) (lf 483379) (lf 483379)) (lf 58829979639883) (lf 9445746397716005191888)) (node (node (lf 10805829787) (lf 3408183) (lf 10805829787) (lf 10805829787)) (node (lf 105016045559987) (lf 125356405981236) (lf 105016045559987) (lf 105016045559987)) (lf 53331750412361) (lf 1892521))) (node (node (node (lf 79791760533807327459983364) (lf 17114718439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 3539301) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 51133398278219)) (node (node (lf 14161240211) (lf 140203773386943) (lf 14161240211) (lf 14161240211)) (node (lf 12685025453) (lf 14630469637) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 1826911)) (node (node (lf 10404369013426501148690) (lf 3408153) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1387141674136125476) (lf 14630920282) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 1053962173398221003) (lf 15504023779)) (node (node (lf 53328528777241) (lf 3375425) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548349) (lf 139650460008506) (lf 1548349) (lf 1548349)) (lf 6107586579) (lf 61030211084363))) (node (node (node (lf 1417349) (lf 1958065) (lf 1417349) (lf 1417349)) (node (lf 1333088032240467976) (lf 3342701) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 106115691421881) (lf 122610245001371)) (node (node (lf 99516339626131) (lf 17249050873) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 1187847) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 140202833862863)) (node (node (lf 4093878299) (lf 3391779) (lf 4093878299) (lf 4093878299)) (node (lf 1396149972701069334) (lf 98966247473176) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14832738507) (lf 1603340847750594596)) (node (node (lf 8265006124671490523280) (lf 3375433) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570810909) (lf 128656283091016) (lf 68723570810909) (lf 68723570810909)) (lf 1531274456545771588) (lf 131407411765419)))) (node (node (node (node (lf 1335429) (lf 15906726093) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 3227987) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9298023808194401697964) (lf 126458870415456) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 14966907031)) (node (node (lf 1433759) (lf 16711884985) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 3506557) (lf 102815948431523) (lf 102815948431523)) (lf 5570601027) (lf 68725987057741)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 15033491552) (lf 11879702697) (lf 11879702697)) (lf 1477224663142137864) (lf 123710025212113)) (node (node (lf 1302559) (lf 3178801) (lf 1302559) (lf 1302559)) (node (lf 1116998273120665752) (lf 125355600674856) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 14027448523) (lf 13208364209366475784230))) (node (node (node (lf 1351813) (lf 69826438324327) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 3318163) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341791) (lf 139653681234026) (lf 4228341791) (lf 4228341791)) (lf 123709622493385)) (node (node (lf 3422724115) (lf 1153060608667254972) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 11274616837) (lf 3288703013) (lf 3288703013)) (lf 46734143692867) (lf 139103322218709)) (node (node (lf 7969714099905612644488) (lf 3260687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840787) (lf 11275477032) (lf 3959840787) (lf 3959840787)) (lf 12175328519692063703115) (lf 9445746397715736690848)) (node (node (lf 10671579287) (lf 3522871) (lf 10671579287) (lf 10671579287)) (node (lf 103916399648923) (lf 138550545711156) (lf 103916399648923) (lf 103916399648923)) (lf 14027448525) (lf 2040037))) (node (node (node (lf 7379382255801213173892) (lf 17114718383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811084653856798556166) (lf 3457383) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751483038) (lf 50033349713947)) (node (node (lf 46730922074131) (lf 1153061708313116862) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 15301640197) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 69825498701903)) (node (node (lf 120407060603027) (lf 3522841) (lf 120407060603027) (lf 120407060603027)) (node (lf 1387141674136010772) (lf 15302008932) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5167996997) (lf 15772475619)) (node (node (lf 87046200935750735069642768) (lf 3522881) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723839311931) (lf 123158187999296) (lf 68723839311931) (lf 68723839311931)) (lf 14295916739) (lf 59930564976683))) (node (node (node (lf 1679533) (lf 17248919761) (lf 1679533) (lf 1679533)) (node (lf 12416524455) (lf 3482023) (lf 12416524455) (lf 12416524455)) (lf 106115691389089) (lf 999920078253801626)) (node (node (lf 117108525703317) (lf 17249050817) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 10201653272) (lf 12819243183) (lf 12819243183)) (lf 13490512067) (lf 14967070879)) (node (node (lf 6241394717) (lf 3178789) (lf 6241394717) (lf 6241394717)) (node (lf 170428463366166) (lf 116558433779736) (lf 170428463366166) (lf 170428463366166)) (lf 14832738501) (lf 15906676963)) (node (node (lf 3422855203) (lf 3490121) (lf 3422855203) (lf 3422855203)) (node (lf 106115557187757) (lf 119860995244116) (lf 106115557187757) (lf 106115557187757)) (lf 1531274456545656852) (lf 1071986469458493610)))) (node (node (node (node (lf 1597575) (lf 130307900350637) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 3391829) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808193998979228) (lf 139653010145376) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122060287819926)) (node (node (lf 1187857) (lf 208915598770268) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 3408255) (lf 129204361715875) (lf 129204361715875)) (lf 6644392003) (lf 105180088500219139439820828)) (node (node (lf 1261021641035644936) (lf 3383707) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953460909) (lf 15436144742) (lf 12953460909) (lf 12953460909)) (lf 14027399365) (lf 141302345490649)) (node (node (lf 6375612447) (lf 3309873) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115755) (lf 138549740404776) (lf 34638576115755) (lf 34638576115755)) (lf 13893198023) (lf 15503777959))) (node (node (node (lf 188423) (lf 69826438324271) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 3440993) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341871) (lf 119311307448473)) (node (node (lf 3422773267) (lf 69826438225983) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 12482723845) (lf 7315234853) (lf 7315234853)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 7969822190145161560200) (lf 3195157) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 12483436602) (lf 12550824099) (lf 12550824099)) (lf 129206375243971) (lf 7181475939)) (node (node (lf 14966579351) (lf 3473723) (lf 14966579351) (lf 14966579351)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (lf 15101206733) (lf 16711983273))) (node (node (node (lf 630801) (lf 140203773485263) (lf 630801) (lf 630801)) (node (lf 1035920284480454790) (lf 3391851) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 35738356260913) (lf 12765561280206010400794)) (node (node (lf 46732801155093) (lf 141304359002337) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 15704342533) (lf 3288719399) (lf 3288719399)) (lf 7822338331541218279556) (lf 12913153249393756454942)) (node (node (lf 120409073901723) (lf 3277083) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447573) (lf 15704662122) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 15772442787)) (node (node (lf 106113677893785) (lf 3424579) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860077) (lf 16644571200) (lf 68723570860077) (lf 68723570860077)) (lf 1728659) (lf 13355929156955920744490))) (node (node (node (lf 647185) (lf 1153052362329948336) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 3473779) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744801) (lf 53332555817045)) (node (node (lf 7822122132367603810436) (lf 141303956119745) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 12080701492) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 17114587295)) (node (node (lf 85837127663781805736280084) (lf 3375401) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136902151184565) (lf 126454038577176) (lf 136902151184565) (lf 136902151184565)) (lf 1695823) (lf 125909316706469)) (node (node (lf 6644097059) (lf 3244363) (lf 6644097059) (lf 6644097059)) (node (lf 103916399665309) (lf 128657088397396) (lf 103916399665309) (lf 103916399665309)) (lf 119311307415701) (lf 68726792478821)))) (node (node (node (node (lf 873787397950718084) (lf 15906676941) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 3539285) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356244511) (lf 138553766936676) (lf 35738356244511) (lf 35738356244511)) (lf 16711885013)) (node (node (lf 663569) (lf 1711436585126035516) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 3539327) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161584323) (lf 139103322218715)) (node (node (lf 101715094462613) (lf 3195149) (lf 101715094462613) (lf 101715094462613)) (node (lf 434227) (lf 2031751) (lf 434227) (lf 434227)) (lf 7969930299079227113608) (lf 141302345474265)) (node (node (lf 4228112407) (lf 3473717) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455804051482) (lf 109963242962996) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16040714439) (lf 15504023753))) (node (node (node (lf 1237127) (lf 16040943847) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 3391845) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 9150593986187708924056)) (node (node (lf 14161191059) (lf 1720444884026638398) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 13422362629) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 9298167940976811344028)) (node (node (lf 50031738740763) (lf 3211543) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 13422960712) (lf 33538661834789) (lf 33538661834789)) (lf 129207314800843) (lf 6913024067)) (node (node (lf 35736342749209) (lf 3195197) (lf 35736342749209) (lf 35736342749209)) (node (lf 855787295844221082) (lf 126456320278586) (lf 855787295844221082) (lf 855787295844221082)) (lf 6107603027) (lf 1646761))) (node (node (node (lf 1286289) (lf 9372022478413690945710) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 3178861) (lf 26940786663461) (lf 26940786663461)) (lf 1441187619047702560) (lf 122610379350171)) (node (node (lf 83418980840616371454885892) (lf 141304358969537) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243499) (lf 16912449541) (lf 4228243499) (lf 4228243499)) (lf 8412670172896167501956) (lf 123710025195679)) (node (node (lf 981886983818403986) (lf 3178785) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163571348) (lf 16912621692) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315628109) (lf 59930162520101)) (node (node (lf 7084274890716363292816) (lf 3162439) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311925) (lf 119860189937736) (lf 68723839311925) (lf 68723839311925)) (lf 51132995625029) (lf 130307900334251))) (node (node (node (lf 647215) (lf 203416228479026) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 3449251) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545776) (lf 51133398294605)) (node (node (lf 1677910035) (lf 3187075) (lf 1677910035) (lf 1677910035)) (node (lf 1450033) (lf 12886007872) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 53332690051105)) (node (node (lf 14832345243) (lf 3522857) (lf 14832345243) (lf 14832345243)) (node (lf 106115288604825) (lf 139648178307096) (lf 106115288604825) (lf 106115288604825)) (lf 7449747535) (lf 130307497435301)) (node (node (lf 11208532131) (lf 3457357) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 123159932829786) (lf 106115557138605) (lf 106115557138605)) (lf 990910679573217428) (lf 68726792478765))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x18a459f4e158c3e2d6a709c3c908bd38465738aa7012e0da41b781ef065604046214e0f91aa232a706c6c70cd9247648e805c9c171b1c4604e038d8e1b2c7014e09887e120a703c0d70bd1381625e87649c0719a45a348ff99ee1d9247ec8ff11f938061ef889a9bff035c1a44dfd897a37ee3b28df999ea179a69bc5d31a6d37de040883d126228bc5354df584f60a043298651027a0504294852318b137ce673876693e72a044f94411893a159426e440f882201ac2074df18b9a19b2695c8ef1bde33f44118d2a9bdf22b445586b91b0137b639a8737184a20fc6154deb913637a65428917152631326f3c0c3021933f62038cfc9bcb174c2e586c29bbf377c6f1c6b3104e22a26efcd331bbd37860ed86b50e55377e45488ab0d6a33f26eecc970a85376e2b784d69bb315bc26e4dd78146029c5a586250e5d375601f80430c3137466e68827105237426e9cdcd104a208c6e8cc6b00e2373e20388ac9b9b22a4455840518d5372e022811a9b93187c5fe4dc7835206d42414c6b8d5631aa31dc63b0e5d346e3108d1a9b8b1b843934d5f830a15cc6af49ed94de27b26e1cad70fee2b3a6e0c427117536fe1be88909b7b225c6ddcce5150936e64208c9e9b6f2a244bc4d559aaa2b6a6daca95147936ce21388bc9b6332ec51e4d8f8f461ebc6d88ad29aab1ef45578027004635543d187af04ce2b4c6c78ace9b63360c56749bf950626fa6d7c8251b5b10244554da7881610246d34dab8e92221a2bfc57d0afd36a61b98d289a130dcc6844da7904601c2698c029004a34c26d2c33107da0d72499c373063211f2485c081121624ca6d1c3d5073d368644187ec9b3f05643394d638ba6358a6b5cd6b0bdd367650b8a891469366e380850e9b33126c27e4d97907222e26cac31f0695364e36388bc9b230fe44584d8f9aee360a6c6c81f00e125fe48a897e92f729fc4bd4d8b99ca28f26c4cd7f1135361e4de834e9b0b33dc65b4d838052009c66d4d819046357a6bfcc3f133935f661f8a189af71cd43c34d798e6a1e2a6bbcd6112f135d637a8d7390b623226b8c8b91adf33945194d01919634044664d6d85ee02526b5ca190e16243c51b4d6998de2a4a6b3c6d3106a23024dec99b139115fe2bf88b887d726f41f54d6586ee22424cdca891335358e36c86129ac32a2451f4d5f904a01c24a6ca3b1299334666888ba9abb20bc3c74d5b89a217ea6acc9a5152a271a4a8ca8112a1355e1e3845e9aab1e8c3de8ad304922aba6a9c1b908a1354645e858b1175353e1e388ac9a9b1b8c4664d4b86620efa6a4c6cb1a8f02040a2892b12a72a0c4a94d4587f20efa6a1c35b0f013506643878a9a7f21342d988769a7b13540384d3b879e226a4bec91112f934e643f8999152a29c269bc6eb0a7e19ca69ac4cb0bf534ce41480709a631a2c2f74d2f933624344bc82669a5b1b1c45c4d2b8d6e22a2694c3190909349e5448a869a4b19ec4868a871135348e67289989a43187c44845138c4a2374371872f0c26185c2ea85910a2613f2665c029004a332a68fc9a5122e25dc1334d1d8c3e346e2e586149a33314c4cc4d17887e313a68ac90d1495344e36588bc9a231b1c3094d0f8b96186c37186129a1b1bbc30c4d0b87f222aa684c319090d34162e68d049a0f15043394d058d3619b2681c92b107602024d1c9151345340637b884f012933fe48b8a93117533f6202807099f717ac489c913143933e6270861499ef17ac67aca4314de286a679c34b19e32874677ca3b134133b64f48ceb9512285a674c34b0ed2339e63d899e99cb2a545494ce391060d72670c6ed0c31337e33d889a99bb139c3c34cdb8e6a1da266cc39d1363245c4d84cd7804e00941a54cd589e633224f7c91313dd334e40988aa99a329fc54c4ccf8dca1cba4f1ca7d13c5333639e887e999716fc2f54cc98b96187430a4cc78806121a662c4031155330e4ab898794d2261a660c32107aa0d1a65fc31f04920d2c3c58cbd933232ee54a8a48997315bc0384cb7897a1da265ac7350ecd32ce2df887e992f159c64b4cb18b96187c3094caf863e2a4c54c8917121e26644e389a90692117c656c11106d532862cf8ca099570a6c3f94ca9907e1fca653c7370fee1f4a652c7370fee312c3e98ca3950a295654a8a5499430bec04a4c9f91b6232264ec753003d326e39b87d899332a544bb4c978ad222a264ac885075e19b2649c447088a0252648c84d191f23544644c8d96e6035c5d24c8b86d21e24644c9ab190f29bc5274c8584960934621cc430015320e06585e899030d1c108878098ff111c37b88d098fb05643364c7b9222290a63cc4bd0bcd31de124836898eb15cc3f54c73921a266c1a44c71921a285c2f44c6f922e2852636c7810f6e08da62bc00b043e315a635c6a900e131a61fe881898cf0cdc19c801e98cb1fb43f982cf0ad201c2631c62b0c293186495890380ba240c48f48fd91fa002a62fc7550a821fc262ec7550eae007a62dc0d918b3002c62bc05d11fa2a0448e4c55950223f2629ca951349206640d881900e1314629f86f10cd1313e19883ed077d313621888ba98970f7c44c4c4989e61842623c4bd17c1311629d84aa988702044808a83125531064958080987f243c5454c3d894212743f54c3b8baa175c00f4c3981e2180261bc02d017a05ec0ad808300e1) (ReplayFast.packedGroup 6 0x1c3448b83511a422d6a1a8c91706a23af45af8b630e1a1b1c33a8b5b0b96187c75c861509c2285c4878db31d9e2cec1bb8b32921f2a644878a4d0f7a1e8c5978b531da71cd471b4eb98c3e172c3d787bb1d720e0c6df8b3b166636cc1ef8ec89da3020c575811f01760432767c31f014a028c45e8db308322cec2418381078e2cbc766c89b043a2a4e54889a3068d245e1a88ebd0d8e19d404380830e221be432f8b5b16be23d45b1808501062cec2288db31526245c542889b078e0f7c1e78b331a962cda765c0f1026d3b266dd889a9d8f225c762cdbb11713b0e0e583df1d831c1444d8ebf9a4e28d275ec70d010e020c35286af0df13aee39e87869d73020c57580631556043400d80bb09b2180267cc0fd19f13ade18f83469ce313847384e8d81963ada524c9a514920da43c48419105a232a488c0eb06c50d4602f80630dc61bb4360870d014e029446a8e771222398443b882d108e2d4c5ab873d0b962d6c30f87af0f761ef44488b4f06a22cba488c91116b528fe1c480f1071d244602f80630dc61bb436088d51cee1c342e5861f10c23a34488435186a22ccc10e8ead133228f43b48a3f1d6f12b4300435180c62aac1a88357110e180425084d892232d5c3d18b530e7a1ebc5a787bd165e1eec05380a5010a020c575887711961fd420c84490492244430a80fd06de269448b8a3d1d5e2ccc6df8331021a3ad674188869d5f087465a491196a6021c57584e109fa1e2c2528a4f110e244418e89ab06d13a3603186ed00be1b8c36088d51cee2d5c05380a501463a3443b88cb0fea229c40e8419087e121c59b8eab064e2d3c39b8b5b0f7a0ddc5978b33049208741b487671b6b36d44d24e8d8dda017c03186e30d82235473b8b57014a028c41688c7108e120c5a983c707e6100c39e8b3716660c847468b5a9d5b245c5248e4c9d1b1ef43d78b2f169e08741248347197a1e22386c06300be1c3437186ed0d791c367468b430d8e2d8c3868b4b1d5a203405380a51cce21dc416883f16a63abc59d88b91526245c51e8b5b0f761ef43d788ab167e2cbc5a78403097a1cd45998eb3843a1da2757c0a5014e203443b883f16a620b433a8eb3122e2a4c75747e58fca0f12759ca33147a2d6c3dd87bd0f5e2cfc5978b4f097a1cd43828769039608745958b331d6318b46df4eaf884e22fa756cb5716c63a9c45c882f1d572d4c754c7a316b53a9e5498917147a2d6c4738a170f8a029c0528087010a1cdc3dd87a3167e217c25e88771d4b1fd43b24ea183961c12486c0d706951c365b18b430d8e19d438687110db22d1c2df8b5b11221e8c5a9890d16661ebc7508ea38f7a2cba750cb53169e1cd410e87bb167e32dc743ce8714793a7e18f8e9d849221fc74dc7891a2b34545394e999532384653f89a8921b36fc6b2837b16562cec597890d142f1ebc5a7490d8492109c2df87350f762cfc25e80450bce285450b8a95121a26945108a4912f219443c4878b04ce161441d84e51c213a5e54c8e9594fe2932749c21d068e339c65b4e91953a244c2f34e8f8e9e1faa746c06300be1b1436c86c29d1738ac744c36914e62a244d34e87863e3a1648b8a7110fd3a0e00c801b0eb132765758aab0ea23272740c3c7113539fe1be81369cfb0c7c1a44e7b9122119c04280831cf30fe42244e77814e02944208e75901a21da739c3c7068d39c641687869cdf34641b54e6d8d4a19a21a9c353165618b45ad4e6b952a2662731c3c711610d4e0658e6306a62d7c5ad8b570e6e116c3128b4b0c3e38a45a1876b0d1639aa1a9cb570e6e116c1a98e631cce032c45686750bea2d0c5ad8e290ed639ae67a85ee9cd31a7c4564e6396ae1fdc5af8e631ccf239c5ad4e658a8a19ca689c4211a25398e1a987f516ae1fdc4558b5e9cc32354455435386a62d6a72fc8d511510d4e087805f1556187c07d80f706a6006400d80bf0eb61e8c3ac88869cb32a7c4e7c45f122b24544e74e5384922cba727c82f0f0d28fe1e380cb06ae0d3c599445b842228fc4868947134e27245ad8e4f1676394c3de8b2f043a2ccc22d83311cb20d8272ecd7d113d116e3de8b2f043a2ccc59d8b3708b639660658e589cb7245c5388e2a9cb31894314862d16962cfc5958e578396372a22dc211014602841b08365063a0f1c20d836b06d203f412f812d08b62cac0e58e558c4a2d2a729c88f16b531be2df8cb30bd631bc5384e4f96b6393c1c08377165e08745994e4f96b61ef4597821d16661d6c05280a300c601844448487080620ac3d18e4e9ca30c9c1b54e4f96b622245978a3f121a292c5ab8737014e02945a98877105a39361248788987f30fc5204e4b883210c424183f3166d392641787889c8f097c22e4e4589761d92721c41b06d5390647688a8947f28fc5ad4e3f8d16225a71ec8ed116538ee47788b29c731fdc44c4e3784921e2a71ac68d1c6717042e18c589c630ccc19a801e9c5f1cdc3fc84bf0ec928fe70d8b2f042a086c51f8a1716ae1cdc714862d0c3e2cac5a187650fea1fdc3fc8b5f1c5a19d42f785e70b822b9c5538097019e035462c4e2d91ce22a2715c32710fd38a6314861f167e12f45a14e2786d233444d4490195062402712c1c918c331840404e23856a0abc2324e21863e0daa70fc7d90faa154c2954e1d905e370270dc7bd16b5386606983489c2f)) (q (ReplayFast.packedGroup 6 0x2f9279dcf11170e2e2c79b8b889e73172c30f85fe9e6f12f4659876518f629da79ac86b0b7615b44544469888210142038469012a2a946c0807111523cc62b688769e5f236c3ca87af1cbe22b45a787f5078e3cbc59b886111961e8c5a987bd165e3cc45998f3386423c8a798c0850106331c2244f2f91b61e5445683c71cbe1fd41fc8b330f5e2d3c3d18b530f7a2cbc18f8f229e5702546498f278dee2332791c21d1dfe3aba78ccb1f01293c5e0da86189de73bcc30c4f158036007473d4f138cda19bc25385449e231cd439b8c229e1f05f43384d779aee099a494ca8112513bfe67383469dd712742a24ee18f0e36c43b24ed1805a061c6c04da795a2369c5d34e319cbe22b471885cb1cca3604753c02d0062180a732c5cb030e102c2ff861f175938c65d08ac51b4d3276190834698cf179c67a876898bb32241b44a418fee225a51ccaab15d638c250cca7f143126a61dc8886934b33d43b2491783961c1451c8a3b153a36ca3edca7f14811e5648b835101062bac2e98b5b0f2a18b43ed86191dc20d445ad89170fb61e546338351122e174c4d48b5b0fb61864441873301fa1e543148b3f0c5a2cac3528b4315562bac33a8c5d0e9202ec5a78e291e26269465b8211193a2ccc18f80d706d63bac2f74c9d96b61e544478360934b28f45218a9514de269450d85e710fa0daa633c5d30c3218b40418aeb010e018c78a47db96b61e5431489a915d6021c63384a50fb5319e4d489170ba60d445558aeb110e32743398f0d076a0ee463383af1e1e13e45a98e65101a317a732cb6316b6245c4d486a5168602940518b57105e239c75384831e2222ea64ec9a916b61e543148aeb010e128c3edcf1909f91e565ad89a9122e174c1a8808501062aac575808700c6184c3088c9d11a6233446488910fb611243ca8887076a3994633479593522d6c64e88d3122e0d442e9808715d6232430887951e4d252653f8948993b2d8c5ad89a911ce327275ecf17153539962518672993b0d4448b85d316b626a43528b430c2618442708c9d1676109c4488f1909c203f40418aeb16a63994086837d070a2ccc597831f04920dac4d58a6f149e3c243c64e6595d6021c00d8f22993b020c575808700c623ac663889116660e0c1c08b2b021a379c59780d71cca221c39987490e9e2d3c5a9821d197d1f6e1c18467021a379c4558e650fb6221a4d4c9a916b6017c031861f0c4a1b124d4cb5f16b6245c2e983510cea184c07e8eff1d7a2ccc64e8ed1166e32645458a7f13523cac5b18e210832106c46688df16753cb646f88909e572cdc64c8a8b14fe26a418f8ed988620daa768c675122e0d442e9861301fa184405280a315562bac63384a3093619cc30083af076a3b44787847d16c62cec2138f1a993b245c5ad83510ba6184c77f861115d6021c76c8107110e3274793c4a51e471eec27e4ed98ba6184c0418aab15d6021c031810d017618042e98613003618444438e650e92144426c4ebd922e3bfc34d8b4b16b60d442e9861301062bac04380631d7a2cac0868de701823c8c5b188871cca19cc3f18ed89e47174c30980c1010e018c793841908623c8c59b4f278ba6184c06080fd16be3c9c794c8f51ac93c9e45a80850106021c0318b3b08a2072c7918b37079e0c9c792c45f1ab20daa791ced7078a221c790c7e90ce53bfe1a88b5b014e028c02f80631dfe1b1278dc31f1e363802759c7351d6527ae53f89ea9db7187476d4f1f82da1c1278ec73d105e393278dca8b1c220daa4d7c9d1135d3c6648b85d306a202140308aab15d6021c03184f90f22221c6338f0d0ce61514406883f0fda082c14e4f17990e1e1a78ac10d1ccb006c0608e649e27220c48b808500c22aac57584191e262d8c2188427166e2cec1f983bf077a05641068c5d053d3c4e20c8f0e9e23109c59d4f0f86a23b3c4664f0d8106017c785c0c502b53c1e00d84f9021a18626ebc1cb0e15245e1a880a70146017c0318dd7122e1af477886c2922f245c5ad4ef991aa211c4644ef389fa006c00e84a51cf70cec4434e6b814e0294416882f10ee20345ab49179df23bcc5a78dd706a23c1c7858b63119a232442389170f7a21845a98b2f11560f1c73d8b33043a0c7c12483471cd62922785cef90d5e2d2c5a386cb1e0e3bcc5a78f090f462d4c39a88b9153229fc5268e538f7a394a784c0a7014a20b443b87a3101a2d4c4178b569c9702940518e4a9e0f239c77c4f059d2e22e277cc351014e375c051805f00c61b0477c872e9e070924780c04504cd3bfe479872e9dfb20b445d4efb866236aa77cc8f316b53bde474872e9ca7394c3c44ef58a861fc2779c7af16b53bc6476872e9c2b172c3084dd786a2385437d871f1bae2d6a73cc4031cf133be50e8cef06913bbe25685e69ddb108445d4cc7814a028c1bb8cc69dd7314c50a4ee9878e22aa773c7370ecd24b649680809c2b017c0318e150d793b9640e8e609dc720b443b4ee19bce221a6b7cd6f0e093b7e74c836a9dbb28ec51c4edb8b96312276ccc9f16b53b5e00d81591cc9328e65187d49dab03f41b54ecf91b62d6a75ec0a301420df431c8eca9b6f36dc5434eb986ee0294051847d118a121a64cc3d5113531563f58883077d29c65ab884110ed245e423884116a61cf45ab490f801631544af470d90fe099c64c8a7086a3) (ReplayFast.packedGroup 6 0x92c3a087889e87358c30985d702b93d0641788b89e770a6c1de4f3586620ef2797c2331b493cae37688d09e3f174c4434ef3834e05e40f04eb58a7a12aa74dca99117139e61e283bd02fa3192732c7f50fd936364108d8c818f031c75a49df9502277a526ca7f149a1e2272dc32708620e7a718c5cd0d4a22b46f88e2b8cd20b3c0be8c9700e111360da81b91961112e226808f089537f65458a370d223c7c44d4dfb8f1a33466688a4c9adb0bd414f4d018d721adc0384c938d661ad40384c8b80da01bc2064a4f86c20d740c380f6943b2f041e78bd48a271cd46fe446991b63cbc3dd87a308d22874289808901162a9457b87bd149e39e44568e611bde1fd440688251b02062440e8aa5002a2c4c11c8363063a3d52527c7a30a262c5c2348af711b61ef45798249119620b44208b1b0e7a1e245278a6f13562184730840307f22bfc57d8a49864e106c1b445139eae3cbc46d8d010f7a144c177884f11b63cbc46486e31eae1eec79a8877101a1fd4363844105a6324c20c8a1d08d21e8c6458f1114922b545d48c0317ca360420588ad1bde19d45fa8cb3897a16fc6fd4a4991b63cbc3dd8f570f4611a450e84191926144c169884f05de110446486c70dc6322c79a8877101a32cc55c8b9b17063604524840b063a21f44568def0cea35b45db4cb391b63cbc3dd8f570f4611a450e84191926144c169884f05de110446486c70dc6322c79a8877064e29246594da794e621fa659c80d0fea2ac479d8d811bde062c7324a4984921e8c28982ef109e236c79788c90dc63d5c3dd8f3510ee203478887f50d8e023c20c8a1d08d20da452489a713562a545448a6f147a28cc5398a4f0f1632cc71888a71baa2b146d34dd58c3e3d426d3c7f51b02062c27087bb115a37bc33a818917422f745f88d150eda08441b28363111e0df44428de70c2934562808702996732cc3b284bd17bd322e3d78f3515a230045e88acf16222d3460c8bbd171e21dc6c08327049220346d3816106d2306c4568def134e26ac39e867517e62a2453785bf1366288c52786531bea19443c4813f073a161429183cb18c1144e7978f57192610643d188db012a1bdc4648db9105a144c3de87af1832306c5de8b8f064e30ee1248a438e7a322a289c7bd1eae3cbc04a86f71b721e8c78881b511b6290c464882d196206ac2898c93083230ec5db8bf517120c9c1248c8a98773cbc46d87bb0f4628747ab80950dee23246dc8f411a2a096478888850b7a220441688611cc2062c35e806900de30ec150820f0422319c25e8be5176a2e1c1248e9b1c5535b678887f5114e208c35e818906c608446338767097a28f472d8bb49a2b19d47a04a4391b61bdc464882d036a32c46dc8f57083228743d187bb0c26186431684e109fa1294443831d10c21ebc3de8d6d115219d47888dd514862e2c5c487871a2a32ca6eacbf518062f945bb8b910b7e12f402285e719da142a6b6cc1918362e3c39e8a43849231743c34a1d9eae3cbc46d86ed0ba623344648db91baa213c04a81b1036a19b433986190d523d32234c7a31eae236c3dd8f2f067a11a437685d3119a23246ea8c93109e02540da8ef288d31e8c2348a431e9e3d5c79788db1a021e8c2348a431eae236c3dd8f2f19263d4c7a1861f0c5a22b47308675103a30646008c1b177a2fcc5ba85bf0e7a0c8406b8a1d0bd134760208d6c88d33d5c79788db101a210473088cb08d20ea464987ef002e3772521cf5711b61eec7978f111486187c7a88f530f7a0f1c7ad831f1a3a3caa521cf111eae236c3dd8f2f14861fd44548e610cea3d0c7ad831f1e562c0c5858b07097a16fc2f38a1d943a32cc51d8a7894873d5c46d87bb1e5e290c7ac8f5b909e11144654f59863e3d547954a438f7a290a7abc6f519213d567888f5494873d4c30f88db0f763d0c730881d101a1fd445686751e5e1e8c5214e8980820bdc12a4a439e223a247ac88cd19220c7c7ab844314853a264278e8911953d6637b86f51e220c7c7abc0951eab2c0c5858f37160d3d4e46d87bb1e86398440e880d0fea22b433a8f2f0f461ef443088c911961bb437a86f71ea23a2404a8b1716062c2c5798b1b16262c1c10e873d0b7e3d22744c41908820c7c7448a439e22290a7a8c5cb1bde3cf601680310c01290e79d8f3d043a1d9c5218a6f14363d441e48bcd17963d1c5e44f51976e2ed45dc8f478b7e31e2744cbbd17a20f241908e889e8711a4427884d10823cbc46d8f431e8e1bb42e986a9119a375404a81b1036a19cc30c8f4d894615127a3cf4303161ef446d8f2f08d22134427831f1082211c1e38f4700de3d3458b8b1b0e7a34747a7c7af16253d3604a86f7119a06ac0da851319621af268ec03f00862c0c68e8af29e8f3d0c0c586750f7a11a4427884d1082211c19e8f2f081a3d1c37b8095154a2c5c5818b0b15e62c6c695873d160e16fc3d78b131e9708747a4c4bd18cd3d1e46d8f2f109a213c18f8847078e233423384431122025430f87af162e2c0c5798b0716263d1639a8e929e8711a47a0c8611cbd3cfe2e9866c88d3236c79788cb11921bd437b84690dc61bb43d187af0f761ef479a8f3e9a3b3a4c68e8b069e7f10641e3844905de21dc3fa88a7101a3b4479c831f1d133cf460c8c1b17e630045c782490e7a3a246594f3d9e223cec7918bf51d26))) (q (q (ReplayFast.packedGroup 6 0x94c3cc4fc185363e143f64fbf9f0a1faa7dec0930b323eee3f98a9505393ee6021803f0c293ede0e587069c931cf47244f079bbe3c1a7d8cfb11f6b30bc3fb8c209f6706cc0ad4fb1985e3b4c610435386a62d3a7d7cf111f5b1fdc3b24fab985e30845ed83cf1c713c1e6d98bb29da71cdc3b24ddf886222f26d3cc2117323b4c6144b278eae0ccc4434b2390c621a43f54b1f8b9e1d544434b1b8666221c101835c962f0d7c1b283330471014605080508a3704dc28d805096270c9c39b8241042a0a041b68b0383fa26aa541ca831606225a587cb0b0d8217ea585c601031217ea583c3350ba2221a581c89907aa2e9433d8ba295ff283c33d8a7495f701b40ad4af7805e00b41b24af3808601043cc4a8984022a22577c21d19812bae1b0835f059608e2574c5cd0a8214e432e84d90bf52a0e541889695c30c8410e8346954b106c22e4aa18a8212aa54ac7eb05861fca544c2bf046d2a0e5dd867b17712a0610d8cb494ff23c46ef4a7d8baa3c1a53dc7951c59007e562801e94f32af453c4a7795c229da53acacd14e929be56e8a6e94d32b945344a6195b2298251dcac1147528be55a8a2e944f2ab45134a2395aa288a510cad11441284e5588a1294232ae45084a0f9592283a04acaab012928365558a0c94132aa4504403d805600f2019caa30065271601089c480a300ac028404d80560132027c02b009d011e04c8046809302640244047806a011a024c035009102565528094802f005c04a4015802a0252009c0130129007e583801e94f32bfc00f4a779646007a53acb0f003d29be58f801e94d32c9c00f4a619636007a51dcb03003d28be57b801e944f2bbc00f4a23962e007a510cb13003d284e579801e94232bec00f4a0f9616007a506caeb003d2826574801e8117022c00f40898112007a021c043003d0106020801e807b00f400f40338066007a4e2caa1003d0236046801e807f00fc00f405d938a0172005c9c5001502065178080940328bc50449fb945e27ea49eca2f1279248e5348922921329a4484490794d2241a4fcca6913f12656534899492d329f44b4490594fa24124b8ca7d12e1250653e8940927329f449c491b94fa246a4b6ca8312d927fe5418a6093eb2a0c4fa49839506260a49bca83126d2606540898092eb2a044ba498d94fe26324b3ca7f12cd256653f895893b32a246d34499951212624adca8912b505de544817693af2a2451149b3951226ca4aeca9512b90ba654a82e8925f2a5449749d1952a288215dc9d1057524c64e88930924f274449349bb93a226ea4a7c9d1129d163651d858c92cb28ec4b249d59476289a2b0ca6f0ac107f653781fc90ff29ec43f49d394f221fa4c6ca7510fd262e53b887e8b9328442e4496d941a17224b5ca130b9125a650785c88b1b28042c6456193fe158224cc9d50931259e4eb849892cb276424c495d93a61262174c98d05d10aee4c582ba83fb25ac0fe495b92ce07f24acc96903f924c64b681fc925f25940fe41a592ba06920bbc95902ed249e4ad8176810324c40404923925e020202ec92700b92486490805c9213248c02e400b9212002a483c90700152416482800a99571d5c6554fa98e6e3cda770c7351dc1321601c8c849abf028c6af40c7818a031a783c0171e0d3b5e2ed8ed69ba723bc6e94d5d8e7a35726a2c3311a8937864788de0820b00dc0824309813a0c22654c74f19510c1e04e8306839b026c0e641cf8136073a06ec02501b9037e01280de8443009c1104223804e088a127c039049d13ae01d84ea89db00ec27644c38052130a260c0290981011e01180468b5b027c2d645ab813e16aa024c0230091036e01280da9f4f23ac7ab4fa586ee3692797c3731e5d331e4758cc69b33010c6cc4e7791aa39da6edc0311bb537660188dd89bcf00fc6f344fd808613f226dc03109b5014601e80508b77029c2dd40f5805a03d207bc02d01ed03e601680f88637029418d41df8146077a0f2c0a303c9013601e804c83cf028c0f3404f807a013a0f0c0a303c132860218ca0821b00fc08642598082096212ac04104a9135e01884d681f700b407d423d805e08f20f1c0a303c5095e020825684b7010412d44dd8062137226cc03109b1137e01884de847300bc11c423b805e08ea11bc02f046d3bce0518ef29dd715947754411806210427d1c62511213e860e5845e9f3f062c3628f9d80de105a7cdc53f0cd13e6629f87f09f2f1bac3344ccd89f61e62539ca8914e633327cacd8111553e4e370872e9f2320344554f8f83ae121a7c6c53f0b45296e5378a5a9f1710dc45d4f77868e267653f899c94af2a2452b492b82f2120248fcf7b106a02044958a83123e3ddc3ff87fd00b93e2614582fc9f0f06cc1df4d5f9156357c4564f85901e20440384f8385260ef2494c92901013e0629987ea9eff0b0c14f4f7d8f7a2fe27bdc6911ef30f9c44d4f779132225c1f383e50d1e01727bac2e705ca0da27b9c4391ee31b4445e4f6f81a60f9c1a44f6d886e31827b5c1730691249602e8a2f12493da643c87649ecf19ec5f74f6581fa0db2696cd2d0c213d8e39a8bf2920324040054da19b420ef24edca7d13b53d8616c82d706d13d7e14c83bc9ebb0f1c7acc0cb06913d5e1f988aa9eab081c10283bc9ea719ec44b4f51878e2a1e5448a8711313d3e15f83bc9e9b) (ReplayFast.packedGroup 6 0x40f610e8a99133a32741e3907f1532267464e83d107a60c841a58cd7153a3b7450c8a9710f21cec39c908d0c5a18a4805903d2122035c8475091a0162d0c5628b0517ee2dbc5ee8ffd019a19d448287030b522482846c73510f22a644ce83210696335c54b8891210e035c84683831652423e5768feca11b21e459c8afd1fd941fe54c87db20fe1d9a845ca9706421cdc4ec85bf206e421e3d18bf4a09b2e5c5ca8b8b0d962e2433b85bf15e22abc5968321209a2e4c8438b85211628544e88ce51d0a194c32888bd1172050409f8497086620b42c2903f125a2e3c39d8904a1174234448838321154236316908b8bd2422606b8b64a10f1b2c5788aaf064210841e488bd15322a5c54f8e11131a26cc4eb8915073e0e743288fa1028204fc0fd8497120224fc842c10506d541365788aaf165a0c846ef8a99152e26344d989d720c21d146fa86530ca204f40a0813f0a46149c4828921125a0f44219839c9bab41346ea8c1517fe30345d28c1306422e345a58acd182e42146089009179e108457083c91fc626644d88ce5073e0e7445d864d04f220b44068e850e661fb2842c61f06422e3410e8c170b961cdc74689a7152e377c218836b20331b1c807c0fd196137566ea900f17022ad45998baf17461b2c80c8bab20122e7421088bd1532384480f8baca0332e0480c8baca107171c48250198d96406483bca991c2210c480fcfdf0492405a807cdd5209a403c80f9076a1031da4620855d120541fe3fa88aaa0fb201c02e8a66a03f407c60f8b4f15a2300460d86cb1bbe402454c8a9f17a22674708891520f710841e4907988ba327412f8fdea03f407c19086c70d962b245a38c09180e301465890091cdf03f45e684211cde2b8280fd037203e30c4814c7a3184d407e7f1901f1fc61e8c8145077a01e0c846ea904d0bba2e5c5c78b2f15622e2c5c986cb20122e1421083c9117a2a6454b8a9f133a38444d98915073e0e747d0813d02820f24190845d193a0d241578f61042e0374839c285130e24ea807cdd5209a403c5c78b8b0d962e5483990758f462e42839c61f0e6e0c842e5882f11722a647088e950f0e138430a80fd1db141c6140895aa01f375482683210b96403c36386cb1802301c39b821d0c3e18442708e8d1496393c837c7a31805403e8078feea0db2d4458a8c60a01f403c10e8737064235844cd89d90ed2123c1a580b1043a1cdc6b0876900521d9c3fd87f913360c842e58e8d193a187c1e98b1d16b2248448282810482256a807cc01183a377c54c8a97153a3a544d98edd201e1eec5f1500fa01e1e8c60c500f969a2c44567832120a640aa781c21d1d19375682685cb18422e6461a8c0b17623754363906d201e2b844cf8c871866187c30884e11e0541b61908c21173208742e587371866187c30884e11d1a292c781c7a31b4d37565d88321186a2e645b18b2515c630841c88c331e06403c22a8ae10792267c4cc89a118f6321c76e87a30f7630a45f6821d0e6a3c8c74287690fea15746ea85c70b8a22a40c5840d0cea0a9468a88070f16297c12188fc9e073c0c3dd8bec9e07172c30f8f0320d71e8c6144f03843a0c8439b8e8d12f22d845928ae320d6291c4d18ae117b6404c7818b7ea0d7087419087371d1a292c51a87670ed212b430085fb019619d41a5899913a23a1468a87870f1620cc3e382430caa20c48234e8d9ac2266c3b48e8d069541a60658600a09b1ebc609904d0f5e418c833c6cb180d41964178c4ca0c71ebc61950618e86417e2e289d8a0bb0734385505b848e090c621504d8f5e413461950598b4a1c0a82bc5a510ed415631085faa09b1ebc82650538b8a171c39e882f064239243c382470486139c482904711fa24b421a839f07a60f4448e90518cf2413a826d04d206e2e52827c5a90e05407e80f8bd6a09b1e6c612504b87a2412610c8346a08f171c2e2813f188541164f9891ca07f1d2440987eb115222ac64b903ea08726d45128df5073941062188fdea07f062c35e503d96d62f2c81dc0d70cee17a281cc915153d40de6ef843104923a647ef5035886231da819ca99152e2a7c4ce89b3122a40c61a4839f1f42117c0b180ad032240be0a280dd205b24e44aa502b8e7a20bc4ec8a97117140a656a8b5317a640246115027930223f43a18284a04b173c26784aaa04716442dd5021886a10cc630501f95ba2d6c8048c2aa03b0374483893aa0370c9c4c65019917220bc80bc7a3175140560a08c58a02718e4801501192722482807cae516c630bc8048bda94d729ac41e500d88362f6a805c09f01361c22804cffd0d721adc40c8cfd1155401e5a3801700260054507500586422762801c383112140067f081429fff24144aa4ffd915222b420388189ff733946ef4ff9928224b27fbcddf1feb276454b4ff38fea22a27f8c1cd1212258a7f7ca971bbd3fb61908ceb133627641a58c9d0e721cec06c80d107a223f448e8feb8d123fa625f85e69fcf14b448289f69fcb257c0e64fe388422b84691cd2311793f864a98c4095c30f245704fdf864e0da27eec28d0fdd3f6e300849b0c293f66609867b180d3f5e37a86f7002d3f567dc84a50c293f4e20d83cf08b939e614d8e789fa303cc200835e9f9f06cc0ae4fcd982e19ec6054fcb835a07827e4cd8d00e23f1e26a87809f8b0bd417c820e9f87)) (q (ReplayFast.packedGroup 6 0x2a7c48a8a9713662a644ce832108420f241cf839d06921174056814505aa3f8228dc3010a36383461850b5802e004c02050b3869205941cf50af808a09a2856c7d50aa61f62840c95313060a141d180ad028940ce3a488170f0140c6022850e9c1b30cc7068bf8a053087439a8eaf10764202718c32108420f248564e0d972a1a9445485cd1d4e383481486c716b638c2814c391117a108481485cd0d4a3a9c5ad8dd2a0531a9445688a9059e17347538b3b081a38ac0be81870ce2180c2cc880d1dd5408e10e876c9c1b1a9445683c70b9a3a9c3208a99195a26745eb8c9d16b6374410e8c1c986f374c5c2451b8602190461b8bfb172e30d42e6851b0d8e187c65880fd0bbe0c8410e843106d6269c74687352051146e28d85de995b2a7c48a8a9713662a644ce832108420f24818451b9bbe2e5c5fd8fe317b208741908a99153a26747088edd193a0d2c1e983d11c1a10c40658b5f037a32b45be86390706146c3004e0d95be2d7438287090aae01745158698995b0c846564c37872230dc5b18f0f17f930de1908641186e2d0c5628b8916822c1481986c70da21b3c2e98e2b0d5231ac7068bf31ba220a45e58421079242bc81188bb139627244ce89b306920e7c1ce80ad02ca42c61708d46a15f0f241908a99152e2a7c4ce89b3122a42b61a4839f08ba3e8422f80ad02c60c0c06e8939125938365a18ac520661b1c2e98e2b18d61aac3548e0d13962a646c09023958a2d0c45583c719fa0b1c5e584211f4222ec5b7882d0c5a1eec43b90230c2138ae45688a91c5619b2706cac5168626745708e0ca1573b9c5fb5033958a2d0c190864121562fcc6e88bcb08420f2481988bca05f02b481750ab958a2d0c7f18e0d9ba62f2a6eac819115530de19083910b9a1a9445688a9059e3c3c0318f391baa30dc7064f0f8d4a22b445482cf0b9a3a9c7188f0f1026209c038817d030e19c4301904d8b323baa787c6a5115a22a416785cd1d4e38c4787818700e2325c33880bd1f653c3e16785cd0d4a3a9c2ff86030c6a15c426c8071093a3c3a6eac2cf078e3a9c30f8f390bf6032c0c38571081a01c41a48e4b1a450c066ea830117622eb45d08ba517464134854c7af174d429e5d28ba30d96377a826c3272099429650185aaa09b1b2c57a8ab31bbe19dc2df8a99152e2a7450c898d13ae3b742f387390e761cdc32986510e0612fc0a085791fcd0c06180904d1825428e39f87411885428633f8fe8a09b37541808bf117fe16fc826909f8f5e303284ec9bb153d41365c68321209a2664742873521371e8c6075099901a22a2826c21d06420d2c57080d7179e40f45b943019baa0c046058c3317fa19dc2df8b99209a425e3d78c20a12b19dc2df8321121e381c1098219142a33ac4e88e85146a194c3288703027a050424b854d18b14136190821d121e2dfc316889107062f6c57089991d0a1cd483543019baa0c04826508d8d1a1a24481504b8642412a81fc34b1a3321e42f1876886030c045fd8c0918621b2c68c8dde9cdf18b44484d198d9619dc2df8adf16420c8454c8a97153a28644c689d71dba381c3288653027a050409f893d0bbf1ebc60f43018602377c3658bef180e177c8494cf38b52143a5a3c9ed1295177e3658b4516122b1c36786d1064208742ef8b47121e2dc43168891070631345e6843115c20f244cc8c5313623a141b58f75073e1ce439d8c41016624025a3c5df043a1b2c5a28b09158e1bfc5a38b710c5a22441c18fed179a10c44e48e12968f08745a28b09158e0c8406b8fed0696251c4cc8dcb1d0a2f7c39a87a91805177e36586c7064216f42ef8b4716e218b44488613070639ba674cd1915c12d1e10e80d70696268448985ef097a1eec5ef45df90f208742f085df19d12586673834a921f035c6798e0686032a7476e8a9713ae2a6450c83210722243c5fc8adb163a2d6460385bf0cee1b2c4c68e070ca61944399813d028204fc290893d183a0aec615903f102622ac45487f103160b0417a86bd053a15bc10087808577125c54b89d7153e37d43a285230a4e1f2c48088fd123a31041e8821906020aea49ec4971fc61cdc39d8901001625844fe81cd0e0e15342bc852c921f243c3658bef21262d1c5648a99133a28641908ae11279243e4878bef211a424e3d78c00a12317042e188fca11f1a24827508d968e2b2454c8a1906423f8c49ecbcd127a21e439b8c051ffa19d47038b71207b18b4801493d843a2a6454b89d9133a1f6c3b485e30695243e54c8a19207a243c49e907f0b7e19dc70390370c5a1ebc5ba50379122422c1c18b750f3a40dc5bb508ba06e423283fc7af17e524f654f8915152e275c4d98a99133a0c8421083c91f420e7c64e834908be0e7422e8cd7027a0504109821901360c0c1428989130a24f449280dd0cf216fc328898d092e2414829c7af1621243e54c8a1920fe422c31686291532286454b832120c22a7476e89d7133a335c82985bf0cee26343298e070e0a1d1409e8141027e2bb448781cca0a72a644ce832119ae2fcc5ee90532056423a829cb05153a3b748058a9713662a6474a9053211f1e745fa508b8642224484585bf0cee40ac703908d07062dd43ce8b76a11b2f443ce8bd2a1172fcc3ce903717e941fe54f8915153241ee708899d20f540f67f1908b207931e62df867718f1) (ReplayFast.packedGroup 6 0x266c86fc5d321b318b48355085a07a30c2835c9a7152e0dac45e8d1181fa344203cc51b00f20c02806d0851032373203cc079064240348358b7f21b22f6c86ec3c9137941ae8068b99186640f45ed83210f5e3084570899918a60da4124906aa1b73a1451e8766a01b403486ccb6315ca374a86bc145073d43468688bd6a1ab18ac2798614a04f12f42f5407980f2409c868cb5b15ba374a867c4bd0bce21e465b50cd85b60b9413248af915e19b41e38139073d43064948c41123a423425f85eea04f01e48138bd68967170425985e6a04f190403c8b95204e1b4436784211fda22ec19083c9137a42061908b1d16b242044cc8c5313620dac7fc80b3073d420619090b90692034458e8b591ff242044d34ff986d63dd47fc8104a10326cc1cf90b1073941ee2f38733095a1e02813c6411fda22f42108bd69ff715fc3814fed97ae2a644ce904b21720c8466b8a9f122a2a5c4d98421079242f422e839f073a32741a4830303da03440a28b1d12aa255c4828987186e0a127f0c5bd1d09265606885ea8d1340f45bc4079932a01e43448fe11fda1b1c36886cf116e3fec7848321204e22b41e38c9d133226c48665027a04e1fd433a8dd3207a2ab406b890f069621e46f94ffb864222ac4549081078e101433a8795133231ac62989b100422a8c554839f073a0b84491892d12860dac1b480b3020a090448285c1121d3fb67fd90271fda1e5472588ad117a0f1c54c899d19393fb67fd8ddf0fea42141908a99152e2a743ed899d1dba335c3b388790e6e402c7f68aa310322c627fdc8ab078e32747fd89989fc3265403c868906420e4486790d10d8e22dc83d90c1136a3f8445683c7219b0e7c09c8f3e9fc343343fa83210d563f841e48f231b02434e3d18ad4a0f70e44867882d064222ac45483c719161aac64e840d1332266c16382c1136227241cf81390f5e434c5e88fa120f5434e43b87a30f7616ec2c786730fde16f47888e84a1a30e4486789950d1243448608a991bbd43064ce8c9d078e0f2486088aca1a320b41c888ab11520f1c33a86ab193a10344d082c71dba415c3814689843a1a2481388ab115210143ca8c6b21171ebc56846898d1208741c88ddf0d8e433c866908aa19f017c0308795081a22b2866d0c30ba638ac3558d80a11708741c888ab1152322c355840d2116431e3d78bd0a11722ac45486ab0f2a0f1c45b86c7043a20b41c890c7133627247d0908aa18f22ac45486ab0f2a0f1c10e882d06420e441a480d721171ebc83d4cc3828a330c142507b80ce42fc5ba4689843a0c8483d8689086a433a83dca99133a4204813d0c31e12374a344d0270d8e1b3c3445027953e245454c907b043a422a03cc079204e3132862c4bd0bdd409e54c899d193a0f1c45688ab0f2a1aac8628a99133a32741e388ab0fea0f2445687950fb643041908cd7152e374c5518aa9204d01e66268995043a01e436786d10d8e0c8454c8a97133a26cc3449081218642146c08795115a174c1e3866d0272392c1cf50858d56373a840c8ab11520f1c2028795069231ac06b9037a07a2ab2344ca99133a42e454b89b30432084c01383210c821a242198421157a2cec59c8afd125a31042e98e2b218222ac1e3834901a2420461b89048d132a644ce90b9043a19043449037157a2cec86085d31c5540de54f89150792117c04d8e0d103a2c42344ca99133a42e454b89b31c220c8432088ab078e0d241cf80d101ae05144aa8941210901e64ca832111722a6454b8a9f0fb6267448a8cd72096431c0398079086a42f43448c9d06960f1c06b88ad11561e543fa90c1204e43246e88aad0c5a40da864d03d16e9409e3b388791fd91a2621a88b900f601e40398a99133a412c85c832119ae2a7476e8a971366084c86790cd219222b41e38349073e0e7406881910e0a1a242f0891d204e2632864c21d0f2a4322866c4352199433e10e8a9f122a42f45e8881d219b2a5c4d98a991c220c8445583c7073e432e0cc836aa18f10c486350c9a19222b420390c4a1931aac86250c78c82265445c8a99152e26cc54f891520f6267485c832119ae43241e38c9d06920e7c10e821301a2035c0a2895512ae25444af81cd2196101420390c715ce1e545a78905115230dc4098b56a18f4334109821d04222a644ce832119ae00c45518ad1120a17044c690c70e661e02866cd8118d622a2865ca9d1dba2ce448486890e0943264ca88b915322a7c48a907b133a42e41908cd7115a22ac33a87950d56431c1a580d70fea2a7476e8a990fb643143b684bf20163fc438250c7843a43166c090c3903a2b42860c6ab1fc32af46c04c378b821d0c4c64995965e2ac44ca86c70ba638ac63586ab0d520c841c88c37105a22dc7f08b85079242fc5b289bd81ae3e844de8348a17f174c31686130c220424083815b0ce6165c25185451f72206485dc75705221fb261bcc4d15622cbc4ca86d10d8e174c7158c6b054a30da4cacfe1170a108445e8a9f122a2a5c4d98a99133a0f242108af1165a190464e90bd2176265285ec3c90386117a85dc3d115622cbc190821f05522e3c1ce8dd108422e1261bcaf115622cbc5968641186e265654c899d21722a7c48a8a9713660c8421083c91c1a11741cf834900fe02b40a28957132a0c1a85cc32107a642de06c83489fc32ac45978dd29c1b)))) (q (q (q (ReplayFast.packedGroup 6 0x512872c3d5064233ce1a480cb193219d479c45df95da000c5cc8c1700f230cc2ef8a8b133a2bbc84b47a981962ff46e48601095a134c5f6804519e5177e5fe8b990b9a30cc1ea8c9921ca267c4d08c7b13da25345fe910116fe372433a85ff0bf61ea406584ad17da01142ef5101883640f45ed47a98bf612b488087a918423acc61450e58cea0c84883834880072bb4320807900062e342188d4796922b2c586832107aa304c8728a8b150a26744d88ce506920e7c45d88bd1aa2059405690f5033a351a872c32107aa326444c855f21ca445c0b48173073e447e1a4899d1369445e34b89091451000e576864100f210c40018b890b9a445a88ec0151425445e5578b2d06420f548599117117a2a6454b899d1a4e26cc64e834919320e7c1ce82a903da02b43478921124a24244b8898912ae088c0a28e3900f60a1288bd0b315e22cb419083d50da21b3c88b8a8b150a26744d88ce506920e7c1ce88bb015a42c288bc6c706420f5464c86750dfa2e5430f8f390bf6385406584ad09c214441a48b87133e27b428447d1802a29ba001d1170b9a190419083d5216644646398a8b150a26744d88ce519ae3274825834915de0e7c1ce88bb117a084c05682e10da205144aa89571272261c06e8285105e1f444c689690006444c5a6879d16a131ce64c867506420f5430f8f3920d6032c639511b934e26cc1cf50b386420f5485951198c820c841ea911915162a144ce89b119ca335c64e904b06920e7c1ce88bb117a084c05682e10da205144aa89571272261c06e82850fa226344b4800316b2444a88cc64106420f5464c88990d1e43945ac911b15b6446288dc8bd15322a5c54e8949133a26cc76e8cd706920e7c4818909015a43ec502893b00fa06640c880dd0e12046402285aaa2332c74887511797f2437e19083d521be42ce7bd8a8b150a26744d890b2a1bf2d04561864106420f5486f88bd15322a5c4ce8e111a4e26cc1b58c99073e066434790faa1bf2c145a08ac30c820c8488791131a4e437c5b751159ef635fc7b751138d9e1b4419083d5221e2a2c542899d136233941a4839f073a22ec888c0cd2161443e36786d106420f5464c88990d1e439448189251882299488788bb15322a5c4ce89b321f60e7a887c32107aa20dc170839d100a26d44ce8aeea1cb0c848725011a0220372827c68f209d443661f88989fe3240c7f88c40a21720bc61251098b4e1c22883c0cb1e713fc636784b30afe1a3c7f88708a20b1f3414251038b9a17fa880c4d30bf543fe1098c58a1fb133c2fd50fb8642412c1a48909015a43e64ab8144a1ef001400485c895db01e45768c1717321a2c877cc9915162674577909718652bb603c843115da2e3460990ef21f222f487b8a98a1f30c841ea819d073e26d487bc99d21e32bbc84f50ef98262e3432090f116922b2c19083d521ea43bc45d50f59076426a878cb8d0c822c345658b4921e143ce1908a8b150a26744c689b1073e0e740fd87d1050a016410c814501a20d32878c32107aa42fc6a890ef95322a5c4ce8d27136642e48258c99073e1a4c82b8951123942fe19083d5124624a44ab90bf193222643498695123a439682582ad19b333644cc50bf86422a2c542899d1362415c1cf4aed86420f543458c99150a26c4672839d117622f41708cff0d1632645428ce5117a1b3c36888bb07aa0c844d8839d05c20e7c5478edd1516267450c8d270c8234c480f8aed165a2bc44918c4112ae051406c834d0bd207b4873508581b20d32576ca19203e22f436888bb05c226741908c9d2172412c1a4821301ae437c5764cff8da233fc5ca5057864242e41a480d10289407e2e180d10bd133fe3458c99151628646988a8f1dba2a14672899d06420f5464e90b920960d2458e8b590426034467f4ffb9006200462c4aed96522bb467fc30109671b3c7fd4301925212cc6204079860201e45d88baf174a2e045d690e519fe22f454c8e11203d3e5619788fc99ff2ccc55a86c70ba638ac33a86ab18d642145ce90bf16ce072c7ca89c720ae33fa7cacb33156a117c1e38f94a0af20b441288ab078e0b1c22f89cd1dba415c38550bf96662ad42e98e2b18d61aac35483910c5a42fc309882d064e313476fc0fd1dbd43b606a811aa1d722b4455882918d543a625e850aa1cb10848428b9c896724742598900a10b2ccc55a8dd287a31cec39c890080f30c0403c8c15182e2e345a48b0d0c820f445e78c13146328c4570909e94630f242108321133226c4672839f073a22ec45e819d05c2162c28dc90b14621b5a1e8cb4b159a374a03cc3010a3601e45cb8c35210a2df461880d715be2d74590832107a20d244cc89a11362339448990e5042608646ef86d10d9e43a46208433073a0b8445d50e9a11a381c873c5c10b862402872c0d70642190461883d1069226844a6899919ca26c45ae8b2108620e7c1ce88bd1176067417086c70d9e174c620895321ca372c08a8beb01fa18a430950e5833a071c37f81450b86243a6cdc9a1129a244c4cf89ed18f6035c02284bd219e177e6cd8dca87a30f4410e85de87a3035c190834b1342244c4cc8ce518a60f441e98adf16ba2c8421888bd11761b44367836b06d23dd407f8241125231044968905123a423425950e3840a0a72842cb97064230c48428bd90842438457085dea1c3) (ReplayFast.packedGroup 6 0x139c75e8d96a0e7134c300504b9a4e41aa7f2c025004e0d3270cc3d519323dec44c868f1c1b200c48e4cf395322a5c4ce8d2719e510ce219800300f2239c5cb443380f20c84001843311ce2c845ae8bfb11ea2f6421083c920ee2df470c86cb0da21b3c60490e10ba618b485c8e0d189a41ac4d990809c3310841e488bd15322a7c4ce8e11122a41e2219c3210bba10cc7f28b2115be3024365906717b210841e488bd15322a5c54f899d1366245464e834920960e741cf914708ba084c09e814106063862833c07911ea000a7f6c9d1146538c639a898c9c33037449a898111fa4184142493d884222f2219c0790bba000c32084331fca3864656893c9c332d7459085cd0bba0c8445e8d510d8e1b4430f8cb101fa38645be836b20d6438462989b3138e38c449e4e19917a1b446a888bb16ba2c84320832111ea2f641e49147226a272c4e4899d136638641a4911107393f9603c88e700053bbe7d986708867000c03c8421086533fe79c912f1be12d1e2cb8544927b23d45ec443391ea239c5ec42bba26e19a203cc00300f2224c47d8c1307aa0c8415d843117f21a2c64c8a85136233941ce88bb127a22f215dcb59163a2b6c6098b9508aa0f5419082bb180e3f6436587a9193210d42198a8b150a2a3c4ce89d119ca3b7466083492096084c8808fe4927b0b8467f42bb886242cc2ee8431223101e603c8c1280ff1e0454487f080f301e45a38bf916b22c7456d8c31172a2a7476e8a9713ae2a644ce8a19064242e403f9067180e16fc33b909513b2194432987330a42050409f82bb127a30ac60e88130fe22a24777878080ff2d1c03c800317f22e54618864111de3fb203ccb470006177403c86cb228230c203ccb470006450c5ca8c31180e01e48a58c2516b22c7461885dd153e245454b89b315323a544ce8321209623bc5eb8421079242f4718839f073a117464e834900fe04f40a0821304be03747249072a2972e5400188ef17ae3f8c3cd8c1ca27b19f489e514998561cdc60e4079953e24540018079228f10848a2c3c91f41450e61886410bba2d1c0019141995a01e25a3cb47182544fe3ab8886a27b04f43294b47968e377a89dc0450a1544e60d980c8a26f06cc33841cd839a258e49189628aaf1c242ab8704a26314843f5512f82f602f407a4b47968e0c8400183910d8e1b2c6188c070d4a37c409c9131225e01e489ac32107923e841cf913393662722897c6cb180e17343638b7b0c4244bc4cd906aa263108403c512f8b9a1a9475385fb0bfe37c433480cb02f602f40ad849d0aca0d240488083078e151440c88b09ed70c847b550b1904a22c25a3cb47182542061908349073e0e74068819d21612d1e001908120ce2d1a893c81311613dae1e98f6aa14f157c48150818006377c8408bf9186210c4853508197f21b3c3688641186210c46269081079201e286ec03700720dc270cc32107a63862853c07920ef0c8486e4b47917a10845a3505d84f21fb25a3cc3100f323bc5eb400380062ec45c08079175a41dc853407980062ec45c0912720ee01e2541c3d711320ab41ce46fd886a10cc6204079800601e45d88a831742449c2e68ba520ba377c33a86c70dfe1bf430f8cb11e72385444885fb01fa032c270811f095a14445b38b9f022a2d1c284505d95062e8482e8a8b1c2244ae8958ddea25b200c540512b8d8e32c407e8ed9864e3b62894c421224541766ef905d1899449e0018bac9fe322f421984351136225c38184b307ae15646304a8396622acc5d283910d163fc45d186cb0b7e429c54c8a97153a349c4eb8edd1506226c32986510572154c1ec839300ba26344fe84970f9614b42bc8702a0bb226c44b83d707b24172892c5630b753fc65d2868b16622bd45598b81175a10c47f88a8b150a349c50c8e1119ca22ec45e8d510da2174c8548b67064e0dac7ef906b1eea03fc1208629188224b48738905173e12bc2f35123879e3e82854c5d30c5a0c9c8354ff1974a2e045d684310d162cc457a8ab31136225c1eb83d91fe242a445e8a99153a28647088edd0e0a1c0c2ac891d064e0dac7ef8111048242442f450f19666004c00b8015145d42a65d28b81175a3fc4345889b07b20f5c44b843116622bd455986d10d9e0c9c82e88bb15322864708836b1fbe03fc1208245060141765d286cf0da22cc457a8ab320ba310448188012151417641d90169fe32d9c3458d3b207a2e724afc4b312523fc44af855920b943be86784bd1002085471985e6800701e400190f117323f348774f678d163d9a878c00300f243c45c68b8b221f10c43d450f180060c8403c83d5221e2ffc21890f11332268c4d88ce515220e7c45e8645193143c68788c12a21f000c03c843121661ea45638b09168a301c891899913463394548910f1179448e3d48aef21253f9680584b30e0a24a40b58fe4a20344540669100a243172c30051018d9612cc3818c41120624042a685c50ca12bb60c281368f5319ec3658c991b7622f22efc585092e310a001caed00062ff42e68b9916c22b8c60b8641064201e41ea85df21661ea44cc89a318a626c4548839f073a326444c82ad0d1e24244ab836b21cb066405981448f532ff461990b316c22b8c19083d506922bbc61090e515162a1470889eb13620e7c88087a9219643ea880c0ad01ba24d44a8836b0332)) (q (ReplayFast.packedGroup 6 0x287c4d1834b043a2ac63de8ab0a3971ebc8df8ad0a3930df455651c7826e04cc0d481e2a38b20343f54d9d9b3a1c128e1c7bb147547060498448a37f0044007800d0f461ef43dd8a2314263d1456051bd897e12dc62c51bb9d0a2a128dcc5990ce146de442861f1e7942160d681e29143200c1f088a09dcf186c8424817843e3b9a40ac817102a01c28dac0f106bd46ce204840b00e132e645588a90812102c65c51af87f60ff48d751b18836469c1b551af9a0201c42b888a8a35b3c3c35288ad11520fec1fe857100e140ee2df903aa357054433851a9951622628d3c9d9134d46960bf83c2a3472f6c20d8bc6a3430efc16083c4a33f0b740f982829eff352c1e182f31efd46761b59177084a24a28cdc7db133a1d9c8ccc87b068d465e0d681dea32b153c2605193a1be1d928c8cb4b002a004c53a518f8e760c8c4c64c57842e315a8c6c3e5100622628c5c73b064627628c4c03b120645ea8c3cc531d0a0dac1b4873f01fe0404642518587aa1a04678c34919e217a28c1c3751b49460646f903ca2ff23946a6517d835e04328bdc58722f3068c620517786d60b8c1b65175819a0c941a4517387be26743ed834f068e034c066887b06461d9c3b48801100612c462c4d3d8bfe18040c58d3ca2e31dec3be85749f77220c7dd516f89a219128b6c015002e00fa8b5c1dd026d45a63698d96a2cf00b401886049b8b16cc6e251658c2a16746cc5163813e02642878b3ca2c3207445450ab8fea2034855515f8b6e1cc28aec3170905456e2df8652a2b302ec07a5157862e21da8aac8ed1159454e0f682a9050945460f88222a29f2a144e88650a29b26ec548514b8bd6450e48989d2a283077439551379e72180435691358a22447e24d84d8a233173434d85fea04f035c81351158e6e3a4a889c6b51159444635684d8a20b33c42f5441d91ee10744098795115137867fe86b51bc1437e63d898aa15308741334d3381ae372a624c8271a65107620e8749102600bc018878086a30d446245095805a00c456286af0c090d4605180a706a21cc2842c5cb0bfd37867fe8dd5080a324a624c0a3014e1cba564cde1001a2b2434f85d3189219b40ea815a99ff09ac13382d70611312634f86d90e551c0602e8a0a8cd70c841e99084883b334c2038a7e84c3188c62440038722000c20e8bb1174a437c84a88f5173a108413086c70d962e8c3dd866b0e0234ea335c5d30cea1a2c5d0861f1e7232c42fd8e15017633fc08480ef02b61e8c33585971b311c065488d27122a44a48548b6684c323d45ce8421079e2e945c088bd15322a5c54f8e1113d6349c48a8d3b0cea1a2c33d8ba1174617343dd8b9f22522d9c31c85fb095a117c22e8fdf0e02098428751038d2244061ec889aa1f728dc6fe904f12390b9616d82e504d143d61eb8898a1e709a413382af061143863ff8898a1bf10740018baf11ce4252731c6751cc54376197839ea17f072c2315095883a2eb2831c2491fbd415e3a082430f113eae2fd8ebf893a38662b284d8946310847d0441d800601e420e8a309a8f3afc383441d973230cc1ea8b6115c6305c190906318420874577899f133226844d1899b11ea31ec4d8894d152227245ed8c991ef622647d58e190fea25444c08d47083a2dfa6a3cfcd182e1a2c5fe85cd0cea2b9431c8d470bf603942568cdb185220fc3a78887187a1fb41058af2883b305c34581cb224610746e48fcd182e1a2c5fe85cd100619ec33a8d470bf6032c256811521ca1da41d1873b22093f9648181c3060631026a3c67522063f32518c079000630d44738a3099e7184c07e8e42995b072c06e4c738b7e179a518c0791865258e0e481730e0919162e5861d0bf510ce31085fe84c7173435285fe80f30c84001807908662c345658b49171a239c60a83d511ea2f3c210826317e2191445e8d51117643d46398a3115162a14548899d1362245485c839f08be06740e7c963039d28c65a48b0d19321a04518464587aa0c8454c8a97153e267469389b3122a42e464c839f08be1a04349819121f5098e21083d50642177465686c70b96351c30f8e150c8a138464c8a8b152226744f5891515c20d24660845d181a032c1318601095a134c2858be0995b10841ea832119e622f2639c3d5064237fc4cc89a313622a441cf8c99033a1a0485f4645864219d43228f39073e032c88f46ff933a0d22219c0790642000c21983d518e62cb457886ff17121a2c64c8a8b150a26744d88ce51fca1ea41cf839d117a354445d819d05c231044a990568dff31cc21983d500f20c8400190950f5223d45c28cad117a1b1c65880fd06d63c6c62986ff138e117a656c8f5170a177465650b39a4e269a84ac07918e6000c7f2c42111ea2e12639c43307aa01e4190800318e610c43d488f5212a1a2c64c8a8b150a2a4470889b119ca24541cf88bd1aa222ec0ce90dd1fca02745528b38a12b1ea486f8bee9fcb0c8454289b1073a0b841cf8a8b133a3f940408923188226244ab90f30b86439c0a28213210941e63c087b509ad419e6bf8c98a05f35fc1a44c7388660f5403c83210bba419c83c86cb0da210c42e59095216631cc5458a85133a26c41a4902f073d42566398321222a1b2c1ea8a8b1522267448a8fe522462ce457e9112a0f3177421887a9117a2a5c6568d27179a17346394ebd9072) (ReplayFast.packedGroup 6 0x283c3408a7711d222444568387078e1edc3e0834915a22b044d084bd19f510760f88abd001a003c008841d14ee0f7c18f80d712bf0d244ce8a8b1c011dbe0f88abd07be0c7c8e5441d8c4a043c18f81f1067a0044007800d11d23f8444880d7070e1edc3e087ab15a22b0451184bd0e6a17bc50d8a1f18f6268c3b283490fea3ba20f8c011001e003401781f115ba3e94517831f12be29dc1f988eb0ede3f847349095141e289c2df80d70c4a224420e83811d0a284c4cc834b043a430a3b7c1f1001a003c008895f14ee0fcc56e88eb115a3e9c0178fa5145e00c401689a5207a289c89087f5063e2b640328011001e01a40068ac50d7a035c2e98891110e0e043b7873314262b4410e8df3069526961f988eb115a19d47d3800f001a00440178fa5145e2b640328069206e187c3148ac50d7a2b0406b85d3134a221a6cdc0d71b35269639987f50ede2b4425e89a50bdd257e007800d00222b74449895f003e422c30f8065006200b4034860122ce1734360508b806200b4318912092bf2b744af908a9ff7165c30c4ab191ea40f24afc00f001a004401781f115ba3e9451791cf15ca0c7c22a8aa9154600845588a3d148a291c63d8d6119ca244c76e89a3151a1ef4509821d06960d1c06c80d707ca2ab43dd8ac1097a4254566868b1ee6179c44b895f0b7a10dc86c4ab1801e0034008802f03e22b747d28a2f0f762b047fd8ab0a12b18f484a4ffb897a0c7c5548aa30042087465b8ead20461cec39c80d901a23fea756c21d1d59483e8178898a40b09543cc51f9906a24a2861d0c3115547de47788aaa3db10e41b581a111793a9e40090230ab6225a57fcea715fd45ae21c810106d52b262e686028f531b2c45e8653083204e41df42e998a62aa45518021212224a40f581ed086e3d847ba82e883e307c4008800f001a29ba0f8c00d001e00443d48a771572473c57291f9145e2b24566916b23da07c479ec01f121f187c2efc5cb1e7907c63658431064e2aa455180210cee16fc703890f142a339462989d11d0a23041b5865103e23dd408080ff0bbd47b6006800f00221ea453b88eb206d45ae006800f0022283c007800d00221ea453b91f9145e23ac5558f0f158a2ae41938ad90ba6221c8e587a30f5e0f1c7c8875895932ae41938ac90c4a003c006801123f228bc7f088eb212a289c06b841d13a63a14489899906920f1c8f688ac883b003c006801122d6298420e8ad10e6a434a8b5c7370e7a2b443ce8ad4a12b0e0c8b54ac99fc223ac008800f001a16fc50786250db22b227f0c011001e003400f863121291ea655c87a91fc247dc55a4fe18022003c0068a6f0c4a23dc4488011001e00341c08a13064e0f54018802d0022003c00687af23961e8c568801f14462bbc30087351fc226628b5c02d005645aa8fec63d22d51ea68e78ae5157210c41938aa915460044007800d159a47dc51787a907aa283c7538c991bd62a2c542899d1c2233944d88f731aa20e7c1ce82e11882254c1a4836b02ca4392753c011001e00343458ea70b9a007a8fbc011001e00348fb8a6ea39f48148e791fca41b0d842338362a417123429551fd91c647f2904ce81077d47f68fe88caa40f26bc1b65205a3fa238c46451858b7e46124e0c90913820fa2901c6f30cd1480637488cca30b035c8c251f795b200b401791f6a3ff3a041b151fd95ee1bdc22188e31199478e008800f001a16fc8f151fb87e60ef28fccad9005a00bc2018362a3ef0ddc1b051f587da0ef28f9c621021947c620c91ef8d8e234285ec41f217910d621a8f70a3db0044007800d0cea1a7c50785bf0bd147ae231816d08b947a63158612a3cf2b448618780a3cb085c87351e38dda283a56cc011001e003456c8a6ea3c30a643f64ea78022003c00686750d163a9c00f51df884e0da2793c4431e4d475e6298c768ebb349c44b8ceb13b21d742f351d5837206cc1e051b7805a00ac0e981b502593c96016802b026e04cc0de80fd1e492bde427884d01292b6656c8ab506622ae48eb8af723aa46dc20c843115ca232c466884f109a1bdc04a51d580ce019447388f5082546de8eb8ad9156a0cc455c91b7158a0044007800d11221eec3de87af0f4618b45608a1315a2288c8ea8a26a3bb18948edc8f71ac94766848896f0441475e56c8ab506622ae41bb8abd08360044007800d06f6284c1be8a27236e2b1444587bb0f5e1e8c5608ad11446475602284bd23a31cd41248fdf134e26ac6b0897d13da321c3b282690a1e1e243fa82ff0b4a3b8a8e6c065005a00ac8e351bf8212078a882c7390e7623f26cdc21d1b360d2a56cc011001e00348df8a7711ce2b648454ead897a32dc1a5887922092b663dd8ac1236e2b1425e800d001e00448df8a77063a11a48e587a30f7a2b941e38a23142622ac39a821d101a336c56c8a3d105e3ab2677ccef0bdd470e1c28890a37f0044007800d238647448db8ac5063a0194016802b0f5e2b448df888b11e62b3434591cd01ae2ab409b8133035223d40f151bfa36e2b143d78ad1097a474418e8011001e003444891bf07be29e481b838101ae284c8e6821d112a25843b651bfa36e2b143d78ad1063a46fa77fceff2045474e04884fca3a346dc562831d0022003c00686290c5a18945608a27159a035c34591cd2115473e37b86f5088202528e6c4bd0bde))) (q (q (ReplayFast.packedGroup 6 0xac008800f001a04bc0de90850356069c5558ae511a2234c70989a11421234e0188069155a0424015802d025e06ac03281f1012a42145558ae5119a23446fd8ac5159a0034008800f0c26174c5078677034e023c4e48d2713422ae464c8a7711a629ba4d0cad900ce003c4d083c4955707c40348aad012a00c40848dfb158a2b340068011001e0194015802d025e421430985d3141e19dc2de81bd031e0c7c55e8aa30042109c3658db315322a5c54f899d1c2226344eb8915206e0dac1b481f70ca2456c709849701663ffc0a149a5922a355a305c621224100c60348aad0022003c00680311bf6007a1b3c68b1c0100c60348367001a003c00881f1157a00c45728427012a2b3403281e300d22ab418f802d005604bc07e836b134e384454c88bd11761b1c3658a0f0ba629bc6b081f1012a01a455691cd15ca0c7c56c8011001e00341c288870c22284c39984e113b2182c5308dab0e9e2b44511821d1a3232fa305c82f15562b521b3caad0022003c006860c806301a4556800d0022003c3068ad900d22ab40f8809500ca078c1b3860b110e00c40168601158a0034008800f06ce1bb45078095159a19dc8f1800d0022003c18f81f1157a391c5458e01134a29da305c02d0056181c305812e9c8f1ccc4c64dfb8c42177a1b3c9a506cd353e2c38786934b0044007800d08d229ba1b3c1f1012a01940f18069155a0cf40338011001e003453b84171bf60d9c306c62d14dd0d9e0f8809500d22ab4016802b0022003c00691cd025e03f453781f1157a0f7c04a8acd00d22ab4008800f001a243c1c28ac514261a2c700831f15162a444ce8e11122a0d1c7238366812b019c032833d03e2025420b860d15ca1b8c0348aad1a9e26946fdc1f1157a2b640338011001e003420c841b14220ef47f988d09a9f189c016802b03a6042409749a5863e07c455e800d001e004404a8a7707be01a455686271e4a183457286e3134a03f40908f1b0cea1cac46e8a6e934b0f7c313802d00560044007800d025e343c6b181bd158a283c22f86811392349c700460d83e22af4006800f0022025453b83df00d22ab4313831f15522a8c016802b084e18341b580fd025e06f422f89cb138e26746728349117635448f680ab1ff118361ef8aa9154600844d38e111a4e266c4e58a99189638041a3909508be22f445d8d51056e157c0b782db032e318204ac069155a189c18f81f1157a00b401589a515ca109c04a86c70c1a1c6c6d98edf025d18364d28ae5012a1b1c0f88abd084e01a45568627063e00b40158db315322a7c708891506d603f409781bd0e26353c22f409591da07c455e89a515ca109c0348aad001a00440078627063e025407e836b1356321c306861109c22aac5118a6f15b20044007800d11220e144438a130e6638da555cad90f22221a306c31f134a2b940f88abd084e025407e836b134e2aac0068011001e22042de860d13b237ec39a873715aa29843cc880d0f4e095417887ec9bf700c401791e6812b2aac4d28ae500d22ab40068011001e189c016802b025e04cc30b81d309c23bf404a84fb0b22288c0f88abd084e01a455680670022003c00691cb14260c6c1248dfb105e39d453051cb8022003c006838514dd3bf60068011001e29bc04980111df946de14c87f29dfb1eec3d184fc955707c455e89a515ca109c0348aad001a189c56c8065005a00ac4168efd025e358c30b8aab037a074c0ae859f012a0bd445d83c5153e2ae448a8e129dfb07c44d2831f15ca2af421380fd06d6384454c8efca1ff0bec22849a580d22ab431386e311ae232446682fb21fe2aac0908109134a1cba555c627155600b4015812f0c2e074c65050ff80d22ab48db8af699f707c455e8ad900ca0044007800d0832106c46688cb14221b9c37486dd19f5436614c84450789430e1ef8427063e2a6454f90b7933a384448a834706d2097c84ac3df08b9422e10c90fea06f0f7485b4e138836384a7f9c2f5012a215c14f4fe1931e0c1a7e7c4b712092bfe45e8d510a3526f607e8d0e934b165404a40698022003c006806914dd107646a88cc80d30c7c0f88abd0022003c006841d159a01a453b8f3d12bf0f7c06b868b12bd0ba65668011001e003457f406980d211a457240699fc218a45608fcf083a2b344878ac501ae07c455e81cb063e2b645548065004201a44d289bd02020f1c1ed83dd11ce22b445586750d7a1fd42e988870e66207456884bd218a35ac50a8a1b0b4e16a47428c7b123a0ba43b54fe191ce07c4087833d0edf1dbc4484fcf83e22af456c80650022003c00684190836109c5088ae511a6232c46686ed0dea1bdc67dcfcf012a0bd41e249a5883a2b340068011001e243c56280d703e22af40e5831f15b201940348115128e25144cd8c5306920dac1e383c90832109c5088ae5077e234c45688cd0cbe1af24d0c841053d1dbe3de8386883b18942ef8ac5083a19d406b810f063e07c455e833d134226941a4899b0ede2b4467d88dd15ca3ba6213906a99f722443db8386934b0044007800d078e0f7c53b88e911591dbe31285df158a107433a833d0022003c00689a50ede29da4d2c99f18f6043c0f88011001e00344748891070e1eac3e08a2315821cd425e8ff30ec9268631285df158a107433a80d7021e0c7c0f8833d0022003c00685bd0ba6) (ReplayFast.packedGroup 6 0x46d290bd2130d6a324c6c0921587f622aa800c6590ca2066c0b49000a42722b445483fd1b01484640c840b115946663ed899d23321da28ffc5b90c5e1c9a722c8011c89413e82787030e0a169c0b68c60a3cf110c46651e391b2473e42e91cd8882232a8e5c8bb1aa207d416d8c40a3931e9c12a51b98b7223e439851b38052009c3b651af80ce0ca448251ad80ba299c40251798b9a46e46f8516d9656005400b8013144d459e18f8368a24307243468704997314646ed48ff897a23fa006c00d197143ae00691aca1a700348d750b5801a46ca833c00d22d931260068c48902b003440a4dd5801a3752804c00d201134f60068d3c9c570034715505b801a43aa806c00d201937360068dcca093003485a4fc9801a3f227fec00d1ff93f060068fc09cf3003473c408b801a022a7dfc00d1f7d02260068088807f003401f408d801a0232020c00d00813ee60068fb8808700340214af3801a2bca7eac00d1fa9357e0068d5e9a0300346804d8d801a3632649c00d19253e160068f84949f00345274def801a37ba6c0c00d1b0134ae0068d2a9ba300346e84a7f801a29fa67ec00d19f9374e0068dd298d700346354c6d801a31b2038c00d00e131960068c649033003440c4c69801a31a27ffc18b02fe0f027f9c57109b13d762b285429ea305f40ad4f3d8d5e3902792c2bf05393bf60c084829dbf06140f04ead82fe05722bec57d22f139d63a787989c8f0d7c1b1837b0471355e0068d5691af235c4544c57897e12dc62b4dfb8b9a22c47ae860299f71cd46a48a811bc237ea540ccb5150233ea6fdd05b1882099415989029bc3091c86687889aaf23c46f04d49843633ee10a8c5899ef085c191834a95ef035c5624ae5a0ce330256ec74f10aa478256cc85111952b36022903100ca142a562c4bd19ee2aa2560c4fd0c31243e022890e957b0f247994ab98daa22f255ac84111952ab61f380d3069d2aa610e8ead10f632da551c82f1175283e25887390ed126860e58114921f139428548d38d16257c43e8e068bbf18c446e88908af710ac63042e98cd216843f5424590ae1bc446841f5832a065c45e41f191a2218c46640958e661e241de8f511495008669389c8801f0b8c007401183ea07ac1a3400f85ae1172006c011001e00340108a6e80cf0cac2e189d880cb15ec2d6402f8e1615f42d5402d81563162015c4af18b100860338ae500562ad456c802d005e0d8c006800f0022019453b83f915720c9c0f88abd084e0d841be8a2706f6284c1e3802115522a8c48786250c522b145668ac10396011451889cb1392271c4a48e111366339408c811b1fbe47b41cf8d51117a03fc06a82451a9101960f88abd084e0044006800f00562ad456c802d005e0d841be8a2706c60f1c010862500ca2b32033c02115b200b4017802b156a0d8444681f1157a019c008800f001a025420c841b1422232c7ad88cd15ee210414f81b307890256008800d001e00ac55a8ad9005a00bc1b0837d144e0d8c1e3802103e22af43128469159a29dc032c1cb1342117a010c00d001e00440158ab511a60c9c5088aad14ee07c455e8ad9005a00bc2ef8ae5084e0084566836106c60ba41e3889b1522245422f8add03964722010c02b156a2b64016802f06c60f1c0f88abd0bbe2b94213800d001e0044469832714222ab453b8329065621ec5548aa30042019444d8a8b150a2a4474a8ce5122a354445d88bd08be117456e82db0d8e065c0de88f30f460254620872f144624042dc878b09ca2b02032c02b156a2b64016802f06c20034007801111a60c9c5088aad14ee19d48b38ac50d02283c56e837d11e61b64008800d001e0c9c50881f100ca1cac0ef81571e7d177e006800f002200ac55a88d3064e28445568a7703e201942ef867522ce2b143458681159a283c36e8a6f11ba36fc466872b088e077a556cad9005a00bc306c3f906c5177e008800f001a18342ef801e8c1b00ac55a8ad9005a00bc67d91ff159a00ac55a81f1157a2b640168011001e00340178a8b15222864708891515ba237455683631b7e02541e38a2706de117c07e81110c1933ee0068011001e00ac55a81f1157a2b64016802f1aae2a3c5488edd122a2b741b0836306fa0f1c51381cb08be1c1420c8cfa9aaf00ac55a8ad9005a00bc8ff4ad1896e179a469c02b156a07c455e8ad9005a0044007800d005e234c20d8a1115a20d8c1e383f914ee0ba444d8ad100562ad40068011001e07c455e88d30836284456c802d005e0d8c1fc8a7705d22b341b0842715ca10645478edd15ba0df451381cb0e0a33ee3638ad591b62332568c1f1157a234c2138ae511c2234c0f88abd084e2b9420c8d4c955b07c455e842715ca237467d48d380562ad40f88abd15b200b4008800f001a00bc46989a7135638446b08ceb190e272c56e836106c60dec1be83c71426289c22f845d06060c140df81c5012a1e8c51187af15a21cd479e8aa9154600843c587890b12310448184bf19b61d9410a855f21ce179a555c681113526864e48d2705d2226a469c369012a2b72306cacd001a0044007812f1ac6283a097c5bf0d0217a204ac02b156a2b640168011001e0034017836106f6284c12490d280d30f6c824403187b60d1c157845c805701a45568011001e003430681f100d22ab404a80310212023c55e8065005a)) (q (ReplayFast.packedGroup 6 0x4a261ef923d169602140418087200e19ec8f7cc4b151e2a4476e891508be10648f78704966f48f45a581cb06622cdc1e7841b24962262943c05f16c639dc5af8ecf14e14a1622f846505b20c1a941c84111c64a0621f88ca86a71e541a94b5780be3b3c5b143539cee2d7c5ab87f70eb6385c7548b530e6a0d4a73bce171d522d4c39a805f16c61d6c3ca8e7711aa22a43fa83538eca12b42e583529c2f385c93fcb5b00be11a45b14e1796863aa45a9873500be2d8c5af8b5b11b629c43dd8e170ec938267048b3695cf48f45a58ae7012e2a9c1ef91751ef63162714ce291ac949f618f836c86a717ec1a98602a4f7040408c510987c222627b4c73b03d61d9a79ac8a916bd017e02f8b5a9d47172c3014e3b87e638ea68fc83b198f22ec1718b32814318142ff85cf09b1018668f836c80bf1eec0508b4300c22cec3ad8cc70f2a017c0318f390c3e487481e8d6509b2392e00d80f4998f018447a8b3a814b40f408640a39ed2179a050c0a10f462d4a050c087010a020c0308b3b01462d7c66390f111d6392c0508ea3063e317459940a38142018459d923d1696021404180870d1623d4051837707020e0c8788b2f16560c7c10e8ea3121a32f459940a3814a028c242848708320f1c053cec91175028639a8061167648f45a580a7014a20b40508b5f11ea21dc3fa87bb24922cfa755c2b305721192735c55f0ab21c2a733c2b1060d394e367910896671cd43c44a398b9a401a4d4c7f70e6e38e43b383c704220d720ffc1ff0471018670d8b2f00c23aac415c4270e6a092466887888143239c73540619d5601847338e6a80c3386c5978427247a2d2c22a88b5014e02940428083010e2d7c030882b0fee2d5c93e887711f622243ca87a311161eec5a98b3f0e6a09244d488391076028454c92771b66401c36385d30cd249d430840a1884e2b9c05180a1012e2a9c7088e9523be0dbc3c58329065603f42728135120a2cac080892c93531e8c7298b52905701845af8e1b165e109c04288b5010611542288a93166620ac5ab8737135222ec54b8d2714ae22643ea83c7079e09e479a8b36935322d491e80a7014a20b4417887716a61e8c47d482b81060214043923d16962d7c93c90071c362cbc5498b3300c2109c22a88b506a2029c052927d10ee1fac47d85410f461eec51c8b53167e221c39a92490b9a2d0a030cb5f0eb60184031882b16b6386c59787f515262ccc91e8b4b084e49f40418085010e49e480383510f461eec5a98b3f0e6a49245a185cd135249ea549c21d063e0f7c5498c4aa4fb20b441f88bb16a62a6439a8a4d849229324d4c79506a2017c00d85410cd21fcc33889a91f6549ee51c8886a4f319ec6de92778d9636ca93ac4a309f949ce20c88baa4e30f8c937c695113512e634984b90bcd49b632888970a421fd43f544c38eba130a935c5d9110d31f62ed8c7ca4d308b41b1523d96b623cc91e52679afa04ba786c3510cda221c1988f0ca4cb08441334a0d818a3c3419b8a0ca4c70f3c44c526181ee0d8a92fc3e108b949762a08668a4b70c9c721525983821c1292bc4a509f94956159845ca4a7186c2fd4e41901a3902877c1bf08bd3c260ac83c29cab1fdc3b34e17897a2cfa701c801112d0d461a88b5a8e031c042d54b4f940a16aa53dc0850106021c37686e3200e19ec5a5445b8d02225a1a8ca1706a2187c1a88b431c2e0d443998b4f16ae116c65b8a3d0c4a339452a8b4b1c0629ec5af87f72491380e1a8862516962d5c3d18b530eb61e54399806100c61fd4415846916c620bc45c87d30a42380a5a7c35111121ccc05380a5169e21dc3fa880d16be492472a4b4f8f7a2cbc1a88889097a1e8c5a987950e662b9c04b8aa7105a210443087e316c622a45af862516964924701868b100622e47848a99143218b42f790ef01aa2caa1a8c8810f2a0d445a185fb24a61dc45a7525391021e541a88b430bf61284031875b24a31eec26c524b8042117a1a8c3510f2a220439980870f5e2d3c47388f511b623cc3dd8b5f16762d8c5a58b3f0d16492c3d192470fee2d5c3ab8755141a13f430a8107122e2caa927c1cb1add493625084dca497220405380a3010a020c04380630d8e1ca45a586110c261b2c70184a5200e1514336875701822832701c8811c0534b60ac867086a31ebc5a7924b16c60d445a588910f2a220439980a7014a018c3d187bd0f762d4c5978b3f248217ec5a184bd1a5a2d7c92487f510ee20b47848769043a2ccc1bb8b3b084e394e6688e529e1328f465d8e529a5b492c5b187a316a61e54440873311523c243fa8ee10eca138451e8ce51a59492e1a88b4b0f2a220403187af0f762d3c59f92410bf62d0c925846916bd492e3998a7124931a2c9234a71814e02943fa87f714e1491e25e8765248b31ec5468896a4872524065811aa483128426c4e09814a028c704523f89423fca91ec62506a13a8e1248ea2a1fb173c87e523b81e217fa91cc76910f60d2a6f9c21d1be62b8291bc3f91e69386661e8e18a46b2f1c78e8bc0a467006c07b4aa588360c9c5529231a2660e72917c29b0fe148b6198835d24570fd41fb8070a453111442c88d0a44f0a641de82fb0fd948968ad922393aa2a7290ec5cb243948863a68780a43f176c37781550cd9487630f85faa43715cc0c58070a107171484152198662) (ReplayFast.packedGroup 6 0x37327e4c05f1f913ff602f8ffc9f83017c7e04e7980be39e27dfc05f1f7d005602f80148027017c009401780be005a7ebc05f1fad340602f8d009b1b017c6c64c9380be324a7c2c05f1f093b4602f8ed09bdf017c6f74d8180be3602695c05f1a55374602f8dd094ff017c53f4cfd80be33f26e9c05f1ba531ae02f8c6a809b017c026404f80be013a650c05f194101c602f807098cb017c632481980be2062634c05f18d14c5e15c89c09d5b0f0c1de81b11d594c562e085c319094c4e46c8f56a62320343f7530f80be1a9c3518070a61b03c40c18185236a22142ff413b924204ec4964e558e6e3952985c17d02b94c263a9875114dd4c1e3a5874d14dd4c1602f90b511564c0e16683628fa3017c00b87d09e33017c37886f31e314c063fb90e2a5ff22042b885730c054bf665d8c531c6e21ec1b652fb8492303a97cc05f0dc6353446484471942184430b85d7021948ae02f922aa5ef0b2c0c58412a5eb0b3c1668364a5e744a40109262a5e303b41ba8b168e031c0c4b18700a5df1a2c52052ed80be20643f652eb8c221864315810ca23b017c00b911ca5d3166c973c5d30ce60d4433492e582fe48fa971cf870c26172c2eb80f69f0f02ec0864d7783723e1a22bcd7719b50fae27385a70a190ac61248735043a1da451e8a471976314c4bf89a316661e2c1b4836d1bc209941a3834b0b12067c158845702e224a41f552e18bfe180c31784d8a5bf017c35686b100e14b7645f92db9d2e2cca96cc6a30ce14b5e3f887eb05ea0a7296ac05f002a004c00b8a10a5a71fac96987ee926f24dc49f52d38eae4b46179829ca423017c90888a8a01b017c475900ca273220c44081b722714b3e2cb84a30a854b3600e853d053d4b2e19c8337145d4b2642e88d0a47f06bc91f486f8e5621bc39452c78e6e38e43fb8a41106e1d9c7228175056a24244818a2918821b4436a8696a58b05441e152c389e21842960c82f175525d64ba896ea57f077439752bda33e4aee4c0891ca21b44344ec52b98dce4ade42688c8a56b0c3443b52b3847e2cca958c317090d4abe37086e521e14ab60858088a55706d4064458f8b1e4492954ca9718990dc6218832706e14a9e0018b9aa54b225c6dd8db2a5470af418d52a180be1c640ed8f8510ed02de05b8142a53f1fd4289529d84f21f5294dc6291d714a667768dbb24c54a5e31286109dc312f4770529588624a4e4ec8a9711813b167628a4083f307e41425291a4c64a3e6dd893c9bef20bc415458599ca274445e88b90ca20b9c2c28df69f5b1cdc7d6528d864e4a1a945c32717354a262b38544a50f46ec44b527f977a08745c15275836a1122924c6730cd205fc0ad524780d61b1291fc0c102b545f602f88cd22fa232291ecbb701ae2da2833c05f0026419a917cf6717e21a045ff4c5b8b82085c62d5207882219cc334817f0ade1b126cec1cb1b3a381a4d0c0d7134147be0c38416a35f1bd442b88c8a32b2164465518580be005400b801314ed45f60da8ca0a2f7257c5b24e1b85f2017c70d4079867a01e27d7c7c51f5d205e3fd88168d7f017c0bd80708d771aec03686bea21b21ec8d750e38e6a491a6a4c0271a91315e0138c5680f322d403c506d864246120e6c09b03993f6e2e78fdaa0932b4c836502587223c1a7dec5a11f79393e39e8e4e9fab22047ea457d813e15f27e1c03b22f53cd63a98fc29e4b1d5c9174e7590a239d2246c48d23293c363a590249d9f0bc48714eb98b2e49d23bac775247d3aa61008f249cef03048be4e2980be005400980171445389602f80150026005c53c4af380be004c00b801515e5347602f8d1c9c3700548244e17929e287a704c3f3115936561e380cb06bd34be43e91de99c30f7c75b4b63884e09248b34b5f866e221a5adc1c31c492d5e2e5888696a7100c8fb4b4b8d9619ec3814b43868e0d3c19280dc967f3bac3344b3b803203d2597c0451a5e2432595c3d5241d28e63678d96942f03c43cac37906c1081e1ea889881430dcc1ae4097884e459a02fc05f16b5021e1038254810b481c529405f80be285a031c8df2025017e02f8b6316b6236c03140838e6a4922031cb5b012e2cac3168b5b0f462d4c39a927f0f762cfc5af8a39247a2d2c03192491685018e51c8087010a020c59d90f116b61ef459787a316a63abc52389a3043a1eec3ca875b00c602840658d9496772d6c04b8eb1165528e63ca87f516ae28e479a4b37840208e2573c6370bfd2a9e065836494e30a6c3f6435381e20d8a1a8c5d319c1028e6758d610145025e5ab927f16be28e491e8b4b012e31ec5ad8a8d00be2d8c0428083010e29c41e388970cf60d4c803835121e20f7c1ea8e0916750d461a888870f2a2cdc7868eb9167529c65ab927f16be28e488680969473017c5388b6286a748f45a580850106021c345867b14722d0a04bcea916a61cd402f8b631cee025c767835294f7106c8914a0d8662221a1a9cb5f00be2d8c5388766812f02140418087012e43c410e8e1b165d025e73b8b5f00be2d8c04b8b3b11c63aa45a9873514e21d947148b5a812f017c5b18e171cee2d7c1a985cb247a2d2c0e5884106a2025c0428083154e021c9438887166e43c410e821f042e0f7c94491ef0cea1a3c348890313224a144e589c9133a349c5738489141a29ec33651ef87be48f45a5884123dd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b400c815b0ba619c29fac8f910ed4fce9eb8c32a7e328f467288bd18654fb600e84db09ae1d343be806d0aca4fb49f7c1b9036219ba9f6c019002a34740ad82f30ce22214107466582f6056a150c0910cca024c1508452a7cf000c5e242a185421734332809100321bc433491790a62165c0ad817b27ce4fae28c85fea7d30c846d153e78b9a007426c874d0bfe0d445ab86211bcd0a8600e82a10a62165c2cc84d70a324f1207cc133026a060407c53e58e7a1e229f1cbf70e7a2fd297dd2fb17194f162e986108543199404980910542114a3dcc5190a221842150d3e30efa1d3433280930122007400c86f11f5a19a40ad888500da01ac26b85110a2e1e7c3dc85a310ae0a849e253e38cca024c048801d00321374208806d02b63eb422953c1a7822fca7d6c6f10cdd199604983370cca45e41db8fad0e9a1df43d9879b27894f86049809108a14f7e78893db8ed23ebc5d5821d17253eb637593da88e330ac60e8fad186111b6238846d10ed46d61ba91b4a7b719942e686690a62007496184d8a7af30ac60e8c2518622a8c6c58faea7a33c449ef910ba21630aa9e3cc1b105e30629ddc5190c21199600e86650f761ebc26d46658dd6199400e87b109ae15943cd87b30efa1d3419b8093278e19ba332c3370126007425684dd0822136c036806f0ad63c943d287bf1f2e22049ec93bb0db6168433293d1047a08046c883c307da4f529e8c6c7066e0e44049801908324f6c45893d127ad4f6e19b83a927894eee00e841127b212b426d87a50f7e3e5c4408f251e22106433793bb076e20b49ed821118664f7e45d93dd95321f6c3b48c1ca7b70cdc04993c4a7b31bc442693baa7af4f2c61988bd15321f6c6158faf18394f5618d93d391f621da9e8c09301220d8c07b918308a14f3e1248f04a79b0dec1ae53cb983e2c845ae8c27172e2ebc158c31f05614f263a98886a78f0edc9e2c259041d3c467888c1b0e7a30629e1c8bd1b161d929e0c68b18194efe33783ab11614ef6625889717961a2c5e753bb8cd2173426e84db0ad614442d1518782a2061c1e150a3a30e3a1421b90a2a7731bbc9dbc0130fa14ed603885391f7d4ece19887ed101e3e14962d22b25894ec60da81af07894ebe613868118054eb609b87b700a14afe47c92bea4bb176492e53ab885a10bc620511386e60d9253fc8f1222629fa9d4c8810e8e1854309859d24ad4e9e0e08705034204629d2c24710661e229bbc01526ed457e47c915e98b732dc80f85ef18b6179a306c3310c194e8e2e691791dd619c29acd35906c54e86421884520cd4e7e43b82eb057a1ecc18d4de582ae37c20afc5d30bae05fc6f2815f0ae6159c792539d87b2227a9cdc56f239518ee2dc863aa7330cbc742539790a223429cac88706660cd40215393819604da9c8c88306c14e3e2e5862124754e36310938901e217fc2b78d01216a4e2e1178364a71303c43055015827a40529c3c8d526954e163718ef8a7070f54103914da29a0e7a961c61d25854e063008b0b01e94dfe2a087eaa6fb13e4021537b89f21e629bcc2ef10ed4cee454933b22a94dde009801714d143b60e290eca6eb21244259066a6e725c449053718a824b5a9b7d29d07794db627c84fb0026010a9b5caf30f22220430c4d25879e448c69289c880cb142c032850ea6d301c426a85faa6cf1d4c3a8803ea6cb293c07b806b04714d8e6938f52a6c318cc96f85fea6bf08b41b0535d89e2185a127c1eb05ba0aa4127535b9ae21c1a9acc335066629a29abc57311d64d5c241847f030a0e0c03882c307820ef477981a706721a7c0ae53578ae60b24038817f1ffe0efc1758337101a0a7a9aac7ef0fd6083414e51f9906e47e29a9c3f91b220d7c0768d80a6a31a0432b534f90e621a416851cb88020ffc03850a79e7248740c3857100e10ace159866c92eb17346f882b38cd2054429c8070801f0f7c007845d068e00c412f824f849e25d4111402d884e1e1439f802c82df0f7c4e58a8b1532425422f8c4b1c020acc8e5816f214d4d3630f8e149f070fec7c151978e62465c393534b9bde4cec9a4c8ab11521adc85a402d87be0c7c45d8a99152e2a7c4ce8e111a4e24541b4836b1c02312c0188349002205cc2af802c8bbf0ddc2ef5347874a0e84196832f07b20f5c62c4f05905e3c14724534591d640229a1c6b11f09417682e839ca683349c69d533f844e0d7299ec8ad11524cee41190b4a6732b8439a8d38a66f08b43c05201909a00527e3c8e31f8e213c426801508864802999c29700293f1e46488cb03721b9c22080148be317c4204840b1f8d17c64428363266617c462488b0a66b21c43955333910a03cc1b1533187e20fbc038532f91624cb61fe83fb00e14cae45688a907fa3122994c52318c13f1e440807118923f1a993c8d5264637bc992c3fb1a014c8e46a9212947f0d7451f8362a42f23b490b4ca38e6e38e43fb8ca2a4ab0ae492a5321865209048ef531f952e26cc72d531d851e0ef298dc3b725a14c66421884500252b9e0728ae6a437304c33b8c0680bf017c90d522d80be48b290bc05f242d484e02f92129aaf017c6ab400d80be0032875c05f21d5434e02f90d2a16b017c85a4c4980be312240ac05f1029375602f8dd4a013017c8044d3d80be34f2715c05f1c55416e02f905a9e1f017c7874dcd80be) (ReplayFast.packedGroup 6 0x176c7cd8012a8c706c404485db0cd95136a2e944d09ad38663d8945c95f7518c15080c515f6506c22982a1018a2beca0d94630b9a314400b801328ce231c70c945f8f7629ba70cce1928be1362a33c5cd0cd219b475f942f27d5518e15080c515f6173417d8b3f187a386404585190a2217fc05d8cc895f710449f78b3f15f63eb43348fbd0b424934a2fc06f25a52bee2088afb002e19c426e8881289b01bc96b4b3f85f63f7496940c5967e1ebc06254459d2e2a8a062c2a1167e1df40629463289a517ca229461258229bc2ec84cd0ce20edc1d5815100e20c5c168544598fa5114a32cc7d258219a2a2fd45f289a1142a31c09305e60bbca1a8eeb1a5a19c404583ab02a21334a2a546180261664696c5db1a59517e3768445289a31f496094030fa1003e008800ea8b3472c488c335122150863e4839c818b2cfc3d780c4a82330b46138f1d172d373630c86110c5a39da062d459167e0a84062942105422cfca2c80c528b2513422980931dd60a84a1a82fb1b9a2cfc3be941128be11b436c93bea8bf0d94a178670818b513422994350ee2031291acbbf246a2e0aa2ec565093a135aa2ccb3f05421dc42e99458a8b7472c1b154598dda03126e6cdcd0895515e5e18bad06420e7aa2ac2d100e1514e74b8e4e9b9b1bb46e6544d81223bac9f7544b86420f241cf4ff58e7a3fd455151c180062f1a6e6c2a11b9a17642ed9435011211226e6c66d0cd206c48e08eea818b221c3368669018a4b0259fc2a1083212b46e685cd28362cfc9d18159075622c49608669289610ec21f93c38d8e1bac9bb80172785512e6e68b3f05424e8c0ac92c1076a506ca25845101161284a265451905e2302a0bd417153151362e68886a897173433484452806005c44387590f463c62a1bc61f1f714b06775849d01192cfe6e6941b0b9a2cfc45893a3115250bc23582630a323afca1b8668a2670e7c8998a30a4ff49fc5cd4f97a5822ea259fcdcd28363e5c22982fb167e512c1779450a78746145108a610e6e1fdc9e1544ba8a63e5c6e6941b083212b4229809305f60bdc1778b3f277e11b443b88f5289a14642fb86090c42512c02788830f321f0c13b941984225062a26d41b2899514e7cb844aa89b1734a2685fea8a3513c9d1942f2231513e38a871710ed5136a1793a2a82b505449e4b3f9b9a17340498b3ea897106425693bf10ee11b4444846b06be4fec3d393f2a89330b44178c26a87b4efc43b888911f53e5e3768f96a7db0de41af53bf8a2e15ac2dd4f979b9a4e8c0d8942f0b9a19a42b2849d27d937366e684111f2e4efc45488c5287a4fbc4778450a88f08ec1685443952e22f27cbc2a11b9a50f4a21841127de1eec26d85d91f2e005aa21d443083212b4a2386c708e1511e2088c7d0cd251162ec8a6ea88710449f79403002e004c26d94418f761f42a1ecdcd08220a84a1a867102b20ed49f8808aa873384471053f18942221a6fcc6d911f511c69f884709b9b10449f782a11b9a37e4229841127de500c57d94390cdd37e620893ef1e6a114c2089403095a2bec6fc54038de219a47d6c5d90bb602326fccfad0ce219bc00b80131a3a461444085bd118e1b7400f919114c228843cc868b1bf23eba57dc01700262bec26e4dcda80650f46e6846b116150fe4778876a87b104415094350cd2500ca1c844aa8773d444585439918a22a2a01c411054250d433894030cd150be05e8664a807023ca1782ef05f6507420c84ad10ee23143d29402a86f231422554358bb2176c045543398422ff45f68c3518523ed40418c16a8633ec461a542f89b6137c00d8afaa83b145c2b584dea8230bbc17d91cb08d6503e2b58876a81b01b403784129e6b144424d84da85430a8479a941b002a5034a0e940f282150763a6877d28115046a0682a11e6a506c00a844527460eac45885cd1dd619a43638337072210ec17782fb083212b4a0893c9283a50a63de9428a85b1f6c3b2542b97a20f7c5d35429a796509c45e940115321f6c9ef542798422ec45cc8c2917b63ed418f83df1e45507600e941d2845509611482d0a8471eec43b856b09b150764458b1aa823503479a93a3075622c4150941b002a111420c84ad27e650341508f35283600543a99409088a4e8c1d588b10b9a3bac33486c72821504e60e8c33185622f46c58e54a81b0a8479a941b002a0bcc17d85cd281a1d343be84d309aa1fb4a098eeb0cd2187c68e801505e61d341078333283a508636c941f8f664feaa0ec2ef05f6231436e85bb10ed506e0dc81b11be150669e88c32a82f1f6c3b454138b9a0064a095415a07244a2a09c5ff0cca4e8aa08c211083230cc45e8a99183a30ac61887db1ca95036a06940f8eae4fe2a06c08f1e6a173400e80192746056c332806d27db4fac26c4f35854200749f68f350e9a1df4a04801502ae06e43378eeb0a72502e3d884d6a8130cdc17b9407852a083aa02c445088e005279ad3ed0542007425684dd0822136c03785111e6a1e943dd81b9002a111414a8d1d066e50146c89407041e1efc11e5407910222c41d58670a80b106479293f29e6b3c9420c93bf0cde055c00a82fb088a3cd4a01c7bb27e550065c78c1918364ffe55193f79d2e3c729f6c2a127da1ec49fb53fd836a185a9fdc00317854fe617d82f30fd9368e4d98da2a7ef007426e841127de)) (q (ReplayFast.packedGroup 6 0x31aca48949385261fc2a48cafb089e03142b784df0f7e1e94a0e81e3093612746e9941f291f30746198c2b172a3094a44cdf717ad2bee062856f09be1e9422781e3093a126ca0e941f0bb212b457d8673076e317ca444db19b623c72a46d34f05a24de4433948b8b46005aa44c41927e52bee22781e3093a126ca0e941f094212b40dc8afb27f230f44218016a83f111422380170de221342d141e3818a15bc0f193ff8f661efc26c51d38dd6419a79ac1b91e6941e644383391f330cdc7dc41e3818a41e40f1930f089e10647cc877d0f36474c1f7831705a20a4c6198c2b172a4ffc61251d3818a41e43528f990f36134c34d81e3197223eca42941f23a61142a42c093277e4de27ccc0c520f21a940f1930f0bf232e4227856f083212b489a84d90f4a521421d843d07de0c5ca4493f305263e64a235489a61e0fbc1988cc9236a0afc1e1865f290f39dc30b5485818a15bc26c8517226a078c83c86a50d3632e447d9379283d520e19b823aa8d3220c3ab9468a83f11440da81b90c2d078ea0f87b303c551e637693c5194223220f1c44f018a32e483c8447283e1dc426980510d3610fc35381e30bf215bc3be8cc9071204dc2e686ed16ae379c309541f818a32e42b79135278b1bb49e24cc98662332283cc0c51f7b51dc6ec48c7836a419a3d0c38d090d1c3e63583fb20b50e9e1d983a705a11326376870e889f03142b784c90ee21df422793f9118e37443d09079089a114a6e8c01d05423ef40dc80168f43132406287a10b9a51da3d0c0c5118e113c264877127f251e434d87a10372114a65cc5f319711e86463844f09921dc49fc80c51ba2134c2f9945f08a606d490693fb0f424ff627e8616a7bb000c96a4dd19bb632e428893fd08a5231e22784c90ee203146e8865d118e1faa9d6cbc319322eb2150c5d9054148364438b27066a02226e8c44f09921dc49fc80c50ba6221c150870f0be64c3c30981b501863e6401f42a180361504150470f9bb632e428893c4889f13243d7844e88eb1b6c388870f26f2005a227cdd109924f740dc80c50efa15bc23a93dd0db23744264941f018a132422784cf0ade4f7436c86c5031606240dc86eb002e0bec9df8dd10efa0d94236844a88ef1a84038444fa7ba031432d84c90ee251e426985f90be63744227879d03721bac44384fd0c2a379c2258383207a11dc9d6444f9ba20314a3c869b0d4a17e426493dd0efa15bc37593bf03721ecc22793fb28b24834199808b08a5374637693dc88eb31ac22584531ba233f423a82f305a152063758014a8f70ccc19a8fb8a7bb0314a3d801b0bb24f72a3fca8519ca22ec619547d8312062c1b1545f8122517aa3dc0c509921dc4a3c85cd1e6a17cc35384d30f364f142e68eb916ae3c2c339547989920314a3bc7b11bb551d62d080169f330a4400a87571f3151ce1ea83cf173951a60648088a0c72ef469d8bd09cf738445e18b9520c63092264c0c50ade44d42e984c90dda39ea264c4c9018a51a40dc865d167e114aa34c5d3018a15bc89a8e7ba776174c2b784df1d7e1a9c2f99440899351a437581b9018a15bc89a84c90b9a17cca3a861520ce0bec34d93bf1cf64c3ca39844aa8eb51a43638e7b018a13243528419095a11c29bad1350c2a1e949ba92410f31113e22788fb26f30bec9bc547391ea455aa34c0c5099215bc89a85cd0d4e17cc73d94410c2e3bac0da945ea883185c91f86729cf71bb426485cd018a39ec00d93dd893a0a8273dc4c90b9a3cd4062930f0ade136428b8e7b27ba1124471884d22ad4f7679a8eeb00260a8615086729e6b02440d88eeb0ce539ee06284c90d4e1734049808f1dd619cc0ad87a5018d1326062856f095a104479a941d1bb2493426f801b0bb2146415084c90ce606e473d944127b9517e0498452a88318544438de7089650de475903ca7bb39ec0dc8c6b27ba005c22785a128370c5ca1f53dd98d61b1c17d82f70f323c4417782f30832112c67e82d1042230cc9ee88bc9cf7176400e801b118a22ac573d0b51cf51326062856f09be376420884ad09922b9c3dd8afb8d8e10642384ae7818a10446ec801b0542176433944c980360a842ec86ed0ce50a860bf81b102b5031615080c515f62b9c3b8877d27f21324267941b286e51840469440a86f25d46f8829307561fb43dac86705a113260628ae70ee24fe457d82a1286e06e4a30945f0f6a1324537545fa86e06e457d80c515ce1dc49fc82a128ba51b42d0801728831ebca355437818a2b9c57d8e1925a14fbe0218350999348ac1b14ae7a7de506c57d944115ce518406282a11992131ca2f4cc9a83651842e68ebf28da168400b943728d52b9e9f7941b0b9a2bec06282a105f651a4a368ebf0a32144457385ff1f0e3322a38d0c31b6551069f7941b0b9a2bec06282a124ba31f4334808b011a510475f546f90821fb29f7cafb018a0a8420893ef1a5a4b44a34946d0b42005ca2f84daa8db1fac3f78881076e19c2a34c2fb187a022a968c6690cde22041db87f095f72beca34941b018a1dc49fc92d108a551ae0098a6ea5a351a4a0d80c515f61dc49fc82a125a23ef446288c70dba1fb49df829d057a21da968d3f91be23e6c0ad806b25a21fb44208452a8d3031457d877127f20a84a3581b91f7a005ca34546b818a2bec3b882a124ba51a63d8944c9f37) (ReplayFast.packedGroup 6 0x532643188650e59513608587b10ee25174a2687eb0fe2210ca649332a8ab52bc0a587e728a9533e0bc8f0aa99b2c9c53742e98a7e0ba2a65c28d06170c2c16854c98ba60aeaa63c17d1e15531629f86db0cd1530e33686710de23baaa60c04f071609daa5fc3a3073e0b7c142492b87be2eca1c4c3891082031479547b982fa24aa1c4c7b9018a1bb4a5f412d871204b2a5fc5cd04c51ee62e987b89dfb061c77e54bd80d6053c045829ca97711fc241837f1de51ee637686690f725172a5cd373044152de36c8668a95b02ec01f549d88362f2aa48c38f15d552363458c0ea8cf0dcc1b053c3a51614e4a1e87ed051a52a2945c7eb05ea1fc2901cc4d177946e66ef8bbea04b08941074ecf82aa0222131c8d104c619a26c5c22f06b909ce1af827306c51e4e90193a3294617fa131c59b1dd5042e3c9810b2922397c6c5826327fe1efc036856509b6525c33882bb116234ac36381391f660f1c98c87ef04f230cc5e18e7b8862409484e83a09b1722042e6909908222c8a131c793293a144428c810b292242646e988b110c6362c2688263216a061c20690bb295537662138bb29b175244a56410b8ba6042a3f1ce7b1531042e3c980c525161f8c6c5856f197237642fc930f28ce44d49ff831727f6472c767810b10c6120c6e381ad0c2d042e9fd94af2176022419a810b01913b3e2b791cb1bb24c3c18b94670f2603147678863090611fc1ba8ede9d9f15bc26c8dd9261e17e485d8ecf0cba1ee2767cfdd0fde3eec754945a9b171f8c94587931b160aec29c84111d7e4ffc28c8ecf10ce1f9c8dc93fb278617fa8dcc1d523714f0e07980eb239601c4a1280889d9f1e4c6c582bb1d7e146429c93ff08224a2ca578df10bfe1b7c9fd80f301d652326c5c7e325161e4c25693c327fe1efc18c806d00de159426d94970ce252943638fb30bfe006498c92d70fde1ccc13c8ecf0c42013c6c5821104ee0dcc8e98bc3186230cc5d684311bbe0f54a5ad09d073952ce1ea83a29b1730cc5e18c1d0ed2362c6ef54ab8c2a02ec7dc543d8eae483699987ec8fc74a2c3c9943d0ade37642fc930f28ce13649ff8517295652cca5a87e3241a4feaa5ad4b50112055433981b727f60cd406454b58eae0a443f854b391f621dc15e82c5058e1fb4441836327f552ae47d94ab108a4c6442194b1802a29baa55c877057a0c343f7853f276d50f6945879329564ffc3df806d00de159426d94970ce2529415d8fb300324c643f7829d0bfe024c187944f287952be0a58155291b523403854ab8f265274288851927860aec20885ff0dde19b40bd923f0c2d4f0e3c993c3108a4c6442187d0a7871e4ca4e87a50a22146406294ad09a217fca52853f29561d5c3f493c3276e095c038830d05f952b626e841100da19c491f8614a9571fb499994a9051a4edaa54c071053a03a404554a58cd2528c338549d9d7e1f0c41f8e8ea91b42ec044528ba91a4a2a9e1c06d09ba17fc0748a6ea5171bb4a4b51d3863e4a2a3c9c5d327865244a4e87930a32529426e806f082219c40368fb300320a8c3d287bf018a095c0d986eb290622a443191d2a94f40e451854a5a746098ca51c1b3285d1e4e9e19491293a1b1c3c98ebf09b619c44588d2b02720f1c6198f07152e26cc72d8bc2a7874f0c3c994a18d8e12b4a4fcc33178610c423853c38f264f0ca4b87a5294223e4a33949ea94312b490392030cea4fcca18cc21185e30d4a188c3f1481527e28c85170e4d41965e28c2720ca30b29e1d3c328ce527633492030821526e5de8bc124fe1cdc3b45499977a10845e853c38f26481ca4b87a50f7e30c425692030cea078c5458a850fb63a546729431246a4f0c9e38c4ca92f3afc26c856f0cd152565e0842117a94fce5e1843127e51e4e2e98792a9231a946ec47938f26523628c8511278952161888876a907004c0ad54759de6120aa33c69b1bb14f0e7d78c2aa40719a4a3380911dd5474e43982fc8f2703143c98ebf09b2136c036856f25b2480c063815a8f271e944238ebf09b2136c46588d100da01bc96c88730de61bc40ad8f0b0032004c15182fd0f26221a79ac41b17a1078e831889b14822872062c1e30f5e0312227c37706bd03160629475261e113c0f191d30bb212849e18f350936520c2f98afaa9071ef41778887074f11d41d3547583c603142b794198f76137a928c6db0b45474e0f180c50ade0eaa57dc5cd269a474c30a44758662520a1d5c7af24a1078e0f1844f0bb24f0c79a8afb0efa03141d58c6b07f611d46e98e6108a111d617982ef05a10eae57d877d089e078c2ec93c31e6a126c24e80c50ade5064350807108ea176433983b707560b4443a948ca8332bec062856f089e078c24e849b0bb24f0c79a84cf28321b140a88673290a10eca0fc6eb002d50662ec8445283e005c2c985b30ce605fc36253c3894212742ec87f127f230f41db8673037251d29bac5d90c212bee0f184a1093a113c0628afb261e524c0f18afb098e031498785f3093612742ec801d0036113c2568f35278a4dd43e1831529224c3c1f7843b08321a949e18673076e50641685491818a2bec0f1849b0d3617cc35285d91e6a4f14a425375818a2bec352844f03c6126c34d85f30bb23cd49e2801d0ade1e9ca42843b04aa4dd2a42c8fb290a114257dc1e30942127422780c515f6))) (q (q (ReplayFast.packedGroup 6 0x3148699525066e0a6c7aa820eaa4b548c333951b077d434e3b887b504c6174c08580c521a6199c7de8dab2a370ce453750d38ce20ec43f84fbd866e3ef23dac5d30cd215949ff90d304c6042c2e982b3052619b40ab86690a7e0314a8d83bd1b4211d43da551b98fa32541658a6f0eae39e47e28014a1a7042c13185d305660a4c3b887ed0efa1ed4131810b0ba619a429f866d02ae0acc14987710fda386c3be8c7d192a546c5374e9b863621da131d5252a5a174c08580c52a62413433882bb2a6a098c3df84db1162434c1d8886310e65204128c25105f9098ea9a953104a6098ca968f4f11621b1c25683c718662eb46158b95183a3a6c6125537972220bc5c955358ba6042ca98904d0576549419b80c527b254b41299533895a541aa98c25304c6042ca9283372a5a174c1c88f4f018a12b4a4b95290f7e0a3c1de83c707f60fbc61994012796540c61553d9877a0a54a404263aa4a54b42e9810b018a530c0ab82630f7e3afc9ec8015109e0a54128830f05f9098e08585d32a4a54b41298f4f018a1f0c28b82631cbe530c0a883371e32213c14a83bd2a5e105c18682fd0412221aa97c84f11c65212131c5d3018a098aa96c7712a4a042ca95c5d316bd54a6334866d0aca05440385527884e2f52a92c5d30216519482695239a5a29baa90c339110d547e363946121e24ddc8c2911d28e23892129c5d30f36042c3d294971d7e0aec7a787a71a5a29bc26c806f047a094aa8ec59d0b421e62129c6eb066e1d4ca0382530029546e147820eaa332d845928c2117320ac45d84e9b843a20bc8cc8e9a84db09b417e550d884e2f4a984ca570fa93ef614d83c49e9f042c06283311f7a4c242b785f9261e48ac7a78cc8a6133ef42e6810b06624c24a8695190a3217dc44784d906c2221c03782030f7a08e2a8cd3090f463ef42e6923b02164c24a8687bb1d7e1364a4b92d90dd613f473b8614a8032f442139400aa1b0cc4a33c771110d4c260858d911f7a173425693090a3217dca868ebf292e34b4a338a6f06621d4c78f54f986620fb48da546786621f0ca7c9467044e29baa33c7c328ce1bb4a8bd4fd18655456213951397a21fdc5ea550d8efa53de26a8cc8a613042c7de85cd0bfe03aca7b930920f153de7de85cd0bfe03ac537810b1f7a1734062923b0bfe03cc07594f72a1a159433484d1009e1f0c15d86eb2a1d54466d98bd4aa1b0cc4a8654f786621dc43be84d51f9248aca7b550f8662089c00a829504a20c3c1de835704ed5436915807129ef0ef41478a6e9f7b3ef4085833129ee146426d87711e3d53ee1b1812b06b953dea7d84db0f7653daa85c68b17ed53dea7d84db0f4a53ec0858d91018a53dc6968331095a29bc79285d30cd20aec3758015052a54261de9507878e541660e8c2b1862540e7d78c3f1c71540642f93d4a9ff2fd45c48bcb1bee2fdaa7ecbd7084e4f5aa7dc10b0ee2174c83c5407a80e0052a7ccf2514dd498619883ed23064982a7bc3310aca1044915877d077a352c66481590d7e0a4c14792c0a9e32be459a8bbd17060ac45df410b821653c4a4687bb07563afc2b7861f29eb1734a5285fea9e73afca5254f1821652343dd84daa9df10c4a004dc1a1863702a76ce4d170153ae8328c34a9d31734a5293a31dd6539e048942ea9cb18f48ed54e3843a2b92a70cc1917222f4c5708ba8a9bf30fc3b250b3a16634eaa46c7af021551de5fa8ddba91a309a264c36306ba0df407b429d910a19c415d8f0a8217042c14e84c90d4a51da264c10b0f36132414e856f0cea042c3be87b10f66376c2fc869b178630945ca8c310006535c5eb94dd9a76536e54594d99c2252f2a6bd45928b60ccc537528fa51e34eaa6ac4e11c9d24ae69d8dbb1dd91326062829d1972042c26484d3125552f61248a48a8e7226ca398b9b1c022eca495d3c51e56167c27e4389a8e624ac5cd429d82161e6c1c494bd02160a7461994d3985630944178bc30f66374c5ca8bd727ee3bb2a66ce951e3952f60858389053a22a445887b1078e1df43b88dd310c62c8c3f6856528ba09e416090b50b9a3f240be866d0d8e2f0c6198bad17ae108419094b512794196a088e9720c90a7608587b30f360a741c48c33296f2f0c6158b95184a20bca58cf1d29533a5c62654838ba652daa2acbb508422f22a27c63324755136337944d02b5103e45e840f292951362ed8668881f20bc20753fb8b3a13f29e1cc4d1bb222ea050d1cb0141346e1e380cb06c53436060803e90cf174c6864715978a2eec3458bb6881f2efc2108bd2853b0e24085877d0ee203143d9944d0b9a1354174840f0e2a1c5c3f6943d290637c414e93fb0b9a5164a66429d91f20a7238bc845263252c238ac40f02161dc4a2685cd05d20e243be8715277e1c5a207c10b0ee251342e682e909aa0e243cd87b30f621df406294d1277e103c43394af2785219e2e682bb05d213f44338863278606bc0d39455090a472c68d838c881f1ecc3cd808f04b253442e682bb11f6534c43387e7081e4f0e3778df0881f0554a2a8089081e0ccc1074717a9aa23eca69429d853a455c16083170e32120a14ec29d29520c44a2785fe8e2b173417494d50fda50f4a418df10e2a17fc9e1946a8e2b1c5c38a94d2a90752f47e4828d2905535642293190fa1534e9cf87eca9a31b7c6f894af034e) (ReplayFast.packedGroup 6 0x197c3638675018a12b4376949b09be50c43d287bf281e19d41c88d4b279630ac6128c1d105e3b12a4dc4a10f661e6c37686c7185630cc61293cf17290bb617680870d4a17cc12984cf0942126c9e294a0a81730fc72a4cb9975a30c45e183d52a090bb606280870cbe4c3c2b7869b0d4a17cc12984cf0942126c25693c528760a2c1e083c72662541447d82ec8943094c25080870cba4a2ca1d4253810e0314085856f04a6502c26e42538cbe32e432d930f2936094c8d0549b866e0a3c1e24f999f32519a129c3391f71021e12985d9093a021c3344fb39f662ebaa1dc6eb0dde005aa14c6db0dbe005a7d9cbeb17f62e5c60f8c151b362df2779d50b18213bbe19883ed06ee38b61de82eb08fd09b6998826d00e1103e1458070810f021c716840e8f270c44241440f84a6127425082631de61b6404387bb0f7a1e8c3d786c70bb2007400d80c5095a3bbc3c984df00da01bca06829d1f6608e4a6194330992103c0018a990fb6526a3c9c0870c3e1e4a9edc6f10de6232c42780168f27021c12985d9093a12841318ef30f5e1e4a777c7bb0f5e23d49ed84df00da3bba9edd4f5111e19c43dc8fb29de7021c71686d9010e1e8c3de87bb0f5e1b1c12984a1093a176406284ad072219c415d8263293e50eca14888706620ebc4478889286618b4779848128024f6ca7f5429810e1ebc3dd943b04a6176424e82bb293e128413186d90f461ef436384ad286653f41c8940129fe28349edd4011e2250a49e5950d27b6547c51e8c7b0d1633945468a412a2153f60438253093a176415d849b003623d40528614a877021c30f8253093a17643388151099601c4250808705761ef43d7849b2875527e37884db002d50ee57d8887061a0a2ca0fc3af08ea0b4299ac8b9105e5442043c253093a1764043866888e34cd4394408784a612742ec801b010e11c433882bb2875504e065945a85db128424d86eb0dde4efc176801688e31bb42384f359e6a2ef2238c4ad018a094c043849d0942098c238940f8d8e527a9f8c4830622005a238c4cf003a006c24e85d90ce23ecc03582a302f20aec7a886c70dd6005c238948318662f0c6188bf917ae304c345928e881f103c45c44718f661e6c188848310c611c2043c253093a17643388087094222c41d78f1e8a2f2e8410e8b88810f1bb404342e985d24d3a185d22b07790ba623a83bc84db0a2c185408784a6127425082630bb20aec338808704da12742ec8671075e4fc2136c26d0f4e1e943cd887310c60544250849b003a031428b8331077a0ba4037829f05e21e626fcc42717ad2ad66d98bd08a2f1b1c28b854b099630cc56d8b1d16b22eb46188c2b183a2fa45fc8b95043a0c7c39b8e5528263a4c51e843907ca0f9c672891d23f222e228bc01d047601c428b82d084db0544062826d076254cc4398863003a1ecc375801708e3095c17e426d818a09b46198331077a09e42388f11095a30c46158c25183a3ebc3fb882f147a29543ea42e98a2e01c2136c47110e6218c06282e90f7e1bac00b826d00e2132c55a8df8a7b33e5c4178c2707be2f4a55ac8f91efa30c46158be9184a304c60e87f7010513165d38baf2a062eaa136c28b04da0b42174c471003a1f0c11d84c505d1145e145941e88e31df426682e98dd601c400b828b269d021e129849d0942098c2ec867102a20aec36380c5095a0ba428b87a727b20cc404383ed18662f5c2138470810f12841de808705d62ad2043c01d010e0a7a9ecc51704a6176424e82bb0ce2054425082e90f4e03149ec83af110d4f6600e823b0942126c9ec80710ad6503c176c84b10ee0bb43cc540f803a005c9ffc2552a394f662508087061a2ad41684087802e4c7415e83bd010e547228bc253093a176433882bb0942098c1748151018a145c19893d9098a01c491583bd05160af498e8016a7b30cc406284ad0f861bac00b830f156a542228bc253093a176433882bb0942098c1748151095a4f6428b84c50f7e01c46199507003a08ec9ff801705160c3416853ff8b42455ca7e53d98db2094c24e85d90ce20aec250826305d212b4a8384ad05d230cc3e180c50dd6005c18794bb29f94c762c985a110ed2ad614582f5281e01c2174c1510d8e1df43d984cd00e21bac00b828b061a0b4491583ef0db24efc43b882d186622e46188bad172a430c5eb42638bb20aec174928b002d094e12985d3156a094c71682629e9f39345c744db91b63d6a131c26302163d3c2e98253263a413433881511a5a1ebc3dd83ab09b601bc20b88f5202603d479c531d84c6094c2e9810b018a4f64a329529066e4c729ecc6ed209a0aec36393ff066e4f62a8fcc11182e508e97d8f04a7ff1e8c3de8d2d21d729845348a23279e284a131c2530ba6098c55ac6690aca0eaa131c0c50216199c55a82530ba6042c3d787bb1d7e136c33883b10fde210443190eb04c5434e1dc87f0956b03140858f3b04a622c413187b591b62ad2131c2530f5e042c3dd8ebf1a5a28843de8a130f46288c2568f4f145e087466d8a4712fe28f4672808d0116174ca4b86c7057629a445c882d2a3e092447a826505fe508a129c0c50216098c3da82530ccf3c943338fbc84a7094c9ff85652a453cee19b8f3a8a230564537425384a6434c3e185110a32174c0859523082252ac2ff50d38efa1dc43da82630216)) (q (ReplayFast.packedGroup 6 0x30ac5d68c130d1620bc78288b904862a6454b8a9d14323a546938edd203e042c71f8f7b211e13943ff8c58816b02d4619415b907624a205ac15b0b9a021c05a926112d237c433484110c05498619885cd0032056463e80eb15f61a8c7fdc235199125a619885cd0d464c3c915823506c61e042fa9260816b1ec40ad8ffb0bba1ecc3208b1d16b230945ca8be918562eb4609873d063e092478e8f051496294452986cf0da227644f789af24fa0da405a8437125a25044b48105091e243a930c2e90c25491e8d0930ea10b24a44c783089ff7056c2e68087165f1a6c9294411a60e1e0411a822d08221afa0adcb2f02b61ecc7fd8c3307da0cc419e84550722190456d8b1d16b230945fc8b95186230ac609868b0e7a20bc1248f1d1e0a292c64386cf0da233ac6938a57153638fc44d8aa30ffa106421b9317077a31040b8827913ea17bc90587d89ff730cc0ad87b31edb2b6c58e8b59184a2fe45ca8c3118562eb4609831f04923c747828a4b14a61b3c3688d27135e3dec71f83690ffa1ffc7b64f898a76023276bc06f248d37065c68f1d182135b66b6939e965f056c3d887b3010e174c5978c7d0cd219b475c81511b3e37043c08ebb85d218626e0c235045a01c429885350ac6022ca804d9f986630945ca8c3118562f5c5d6882f1b812cbe2e9815b0f662cbc19888870e961d343b9947d0d8a01bc57d815905d2010c30c4b2f986619d46128b95186230aca188f1c95f719cc2b3922b14fb352c1e182f3053d1e8673b861889bb30945fc8b9517d22eb45bd831f04922cba208c53514dd056e0ad85d30cda055c3d894831d7231f430c86110c4e0432129c159189d056e0ad869d0d4201c42e98253066208d4a2d926102b23b5c05d8ffb0ce5094e2e9869d0d4201c43d887b304a618446b18eb90ce605641748887076a4f6a129c69d0d4201c418b88f926621c8431387a082b730c43d8869d0d4201c42e9815b24560cc411a888706c61d2c3a694ad0c323ae46cf804282b7021c3d987b10d3a1a8403886750822138475c84dd15162a6444d925102b61064129415b8e3e138426e8a8b11360f1c9288a990ba619cc0ac83bd11060cdc3c0804304ae50c416284f5018a0bf4416815b1d7630a20adce4f2a1a056a38fc5d30ce60564147828b008613d406244dd9d2a042c61944118ba61a7435080710f66021c30886190e3e1c743138411036a4de422844118822220c3c08e771512135e16583c0882339dc8d042e98e961d3401f425382b62ec47008bda82b74f6445d410b984a393c61540c58bb2005c0ab8672810f021c17480c50216126c35585d904a61274339923f0036056a062c08705d21a9463582530ade03148428411226a4eec26f44118f3604aa174c0870ade0ba489a8253082217342f9861088230ba4043856f226a094c26f84dd0a324dd2174c0870ee20ba42e685f3099e41e408542e982561e7c12980870ade517426b801b0bb2126c339817f0d8a0ba491f815b90ce056a174c5d90ce6055c308862714f904ae57d812b0822021c2b784dd0bb2094c7c486ab09be146489a944115f604ac20880870ade13742ec82531f1219cc0ab8c6b07f6137ca0e9135018a1efc17488aaa49b2c745ac8c25172a0ac460e4fdb984a2e5460e8eb317590ba64318fdb05d13e2657d80870ade222c57d812b010e15bc26e85d9226a094c06292071f12021c2b78afb025613742ec8253240e1a8420884df0a3244d49269440a8cf2f5c1ef8baca49b021c2b78afb0256493420884dd0bb2094c90386a100e2524c26f8519283a44d425686170bb219cc73b92bf2a2d506621891a2825b014409653c584924f92095c12b291a12742ec8253010e126c9e2541198662f0c4958bd6a78b19cc0bf923f0c314216442866123413e266a6871f278904ae12980c50f5e07c43be8afb04a6021c2b787b128ba135c00d85d9093619cc0bf815700e204ac7c483fb20b621c44318fdb269d04ae3be8cc9245a03dc095811f0c2d3e2657d80870ade1ec4a2e825309ae1764339817f0d8a1dc40389493093600743d98675018a095c9ed8f89105a506461a94111d2e4212a0cd46728322f4c7008ba8a8cf2a146728c331bf222eaa0cd4192863292c6938bad1c022f5aa0ccc33172a3c74615540f84922e22928cbab1c022f527c4c5d90ce6055ca0792511f12005a928c5b324a1503e43a830d29154f6e47c83172662120c23f81dd07190c2e6648331057e0c2a9dfc41b1789466639e878a95f7021c2f985cd04a615bc57d91350c2142165ec8c271c3a30b27edc28b29152bee04385f30b9a133c57d810a9f33010c01f861684774cc41498f3b047639fe18b933105a12bee7cc833928cd222e3d794188cb70b043f844c584922e4a250d331078111d6241888b08f9094e12980870cbe197432d856f0cea031425687af0f761ef43d183ab226a490426f8051003600742f986a70bf24c3c352869b09421bbc57d8fdb110e4a2c23a833b1e5204348428e7e88eb0e44145833108ea4f2c1e0826d284e0f1ca00889b2a0613145458b93043a4662250c8db27b50bb65da8b8717ca52f45e442538942094c043940f05da15bca4d84df0f4a1efc6e9948ea56b3074a448b9484a7021ca07869f18d6094c37886f311aa4efc00b884f2569503e043856f05da1b64362818b0942) (ReplayFast.packedGroup 6 0x4a842415523a4560cc4a8fc3bf077a0544a69551d901e021ca61510990064422a8bc0fd02292a863aa8aa0aa171b3c3688c4112061a441f1889aaa13091c41d8b32aa0f157c3b25505849209a2a7ec5b911f253f4a80c81122ad53f603881db0259534e1498070a987203c29c869d0ae952de01d80390f155286a5e8bd0a93f31ac1594e418d3e390292fc5390ae90c16182925ea4df0f9c9374e038d1e380a9bac5cd0c5e4dd2752c4ad1d4a04aa59bc2bf166d15ee938857aa937002412184eb0f15523e25f88010ec94cee34f88ed267552362c1920aa08b22e454b8a571a4e2a643ed8ec51caa3ebc71c8ca70ab60ad40ba8581208a482aa45c9a9110a461a4d4cd611a4e26a2249c587092613aa31dc8f903ba18eaa40c3dd08bd51860d3817903bd50c62dc86230e4d500e47c85b90c461b648ab84770e4d40a641c9028a60f087472a518794ae349c5209187194d04962e68d050b7218bc34d91ff08e221a40d38179010e077c28f81250bf9449e0758ac8816b02d4619505b864e512c72181990166321240fc5210fa5104652d8a9a816b10443bc881d016a207c82d87490f0208d41168c6b25ae449c29c90b4a0b7104440e80b529a53e26a6c8a98903f104440e80b50f661de440f881d0e921e0498388a920b60b2c6354c398c6e1b5e2e68c388a2b186428a8612882330cc7c4880b0e921ec43d984110ef21b5c3c08211046a08b496b85390a8201c45ca8be9178629bc2ed8335029e039c06480fd184a0c9c124810716f64f6e0228060945b173407993da8e2f053c33646d788223e2440587490f621ecc36b8be88a17242c505850a8daf2f0c00186fb175a0c8461883d5172a309458e8adb2776190412484311fbe269c4d58e11133626cc6438a9919820d24a2b839d042602b413c8c5f0fda20b438b878d1182063c27384e50dae241c51641978342065a2aac3d506420e72286c10f0209065e0cb81188a17142c28685550b593e267c48c32a2e307146304f8988221ecca5b4f6d8a9601c26cfc9f50df91de63bc812a98bb04e4a2b481fa3a630946158b9517863c74124843118b91f861e187e1103d35de998881f0fc215041e18f09066e29ba6b6c42717b1207e6968671110a17641e1829b14dd1dee159866f110a1f841e14411816a1dec40587b30f62208440f8d8d10d221b40a88d9f266235b42088331189e29f46bb843b2901104699881511f1206e421d84110b9a4c3c3389179002e1512208c6d9082135b60a88d6d02a22a2479f84771eda30ca7c4c47f0906075c1c64d9f9b3e332491680ed071d37e66fc8c3288231b1c2088c329adb0cc4a3e8f3e95134c3c6f846618cc22faa378c74d0e9622043d89201083210fc6b686f1151135b622384450026522a544c08d02b231f4339867518623ae41a880fd17ae3c6c5d6466197ba1a2c5f044d789ae02d40438781151208b43308445088e35b4a308c7c9adb3e249f74661810e1e04544822d046a0cc426b80b5280648ac1f68d6d10e215d48b88661078945c69158531045a05640ab83b122e135b605a9431078a0a7c6b694350ac619c2a18c15902ae0ec47c491718f66095c9f7884f01160bf429a887522e14fbe00b906727dd500e198866107792a26043878109ae1ecc544952b046d2a263d98a89016a0b2c1158f091f12522c9004f899f12500a900c6ed03e11dce37892b689af02d404387810ee6135c1988f1e8cc30a7ca1a888689af238c47087b31512135c11b930f066e3e7c33083c289af1ecc54488e1059608ac76b84d71e1217344628445088e29bc4438d3f802e0ed429d86728ee7021c3c087b3016a34fc11a822d286248ac1f6856d1ada1dcc222844706364edc786c84d10ed1dce3b980b49a7f1ecc05a8a891a7e08dc9878477240134fe3d98a89016a0b14165822b1e1a34fc26b8f092917111422387d08ee70cc43b983c4a8630cc453e86618cc2221a900c3372862062c7cf8071087e15b41e2952f0cbe055c90088cea8630cdc1e183bd02a2111421f940500e20c6c42685af10ed3c363d98a89016a0b14165822b1dae3c2426b8445088e29bc00b884d0a7621dc2c88f0c89af135c3b9c65f03e102d604380b50ee61d243c094310e1e4c1e3a487b310c62a243f6470f8e1e22a23b9cc33291a1dcc3a6874b016a485c6e987b10f664c1ca458d910c1a1a94a5680e30c7e4ea2a46cc33016a021c3c094311ba61ecca45cc2518562e545eb8bad2913092478e9441863e32248ef4f0986723c22a18cd91046a31aaa0ed3f903724eda6decdbd11754f6e987860295f70cc40ac8afb18f94ee627784aaa76319b433481510a6a01c28c3c6750a4219a226ec15918fa46841df8673261e11dc0c585670d8904b623b872d0a3a1caa05ac0b50e9247849dd93b90259135e54484d7046d04b605a87b10f66021c09683310ba636aa096c749277647849db878102ae1d241088a8918be1fc49ed8539046e01c4a0e83371f7a461c4ba93b1087a06ac09684dca83b2a249ed823700e20cdc0c583c2a7b70b2c115951b0785478642291e088ef1a7423b52bf8c4e4afa9ecceb90c312b0600b906715814eee29f88430fd502d605a8c328f2710ec3c953758d3617ea870c3e521c102d63d980b50d8e30945ca93cf185525a61f2889a88232b6c58e8b59184a2fe45ca8be91862)))) (q (q (q (ReplayFast.packedGroup 6 0x2eb40c38fe300e20fec5e140698476374c05a87c3184a08ec4f18b9517ae01a47c445e59d422dea034c23b016a1f0c04395351e762eb41c88c2513c6224c27f8e4118262e5460e821d17ae2fe46128b5915b637e49268249063e20ac8b384bf1072269c4d6899b1dba0d2c03485e50e013cee85a952d115631ac43182932176317caa449e3810e278c352864493c730745fc8dd30d8e39042e980872772304c36886cf172a2d6458e84ff17ae3cec5e18735049252f44158327134e26ac41d89d9190e24b42e08d7913c613aa79dd49f07f60a4c7848a6f1e760cdc85d83c302ae43fa11dcb95016a3074618823b150318bc2e68a809fb730ac3228675148253345454a818c82199c3638c25185620bc8c387d194963c72333cc25185620bc5ac8adb208a22e474b810a8c5f2fe405a8c1d18622e5456d8b1d16b2309461585fd8fee1cd478e8a4b1ac2349c0338faf291e290425b8695150116d661f8c4a874f37dc615423b986202d40438b95183a1f0c2da8bad043a4c6c2e683a7217e08ec5e1800307aa0c84317869b0cce17f454c80cb133a0d3211dd0bf016a1f0c2da8b95183a2eb410e931b074e17746188087184a1cd45ac8adb09fe1f44609823b15322a5c3ed8d271fb644b47bd8ea700ba2774260848f26eb0c7c4c650bf816a16d485f492b9cf229bc3aa937e8fa3021c9ba43a7874e30c404386c7024a000c5e1892b0fa24cc47c68f3b29511f463e88baca63716d405a80870f865094a01800317864c6c9ea94a98ba64ee4537946d8ba6056419c84dd1a6e0f143778299002539e63ab83371cf150a662085ab03ea1c1aa01c5b5016a1f0ca0194248ccf22f433384311785199e2dc951d266222e445e882d08324fd4a7e86672a3e0c44a14951aa80723e42dc86d90c46500c495872f108a07549db5425816a42fe5ca90bf18394f567928f3b0a724cc2904c33909b942fe5d6821d18621f46a3387d09f332a2c0b78c39885215ea3e8cbd716b22c7456d8df91d6e26740b745b5986202d40438c1d184a2e543e185b518724dd45bd8c130fa22f0c7cc941517ae0e9c8e585cd0c3a4ee43228601261e03ac18b954514dd3e662e686c70c3a4ee4322947b0c024c3c0758f990eae0a4411490bb041e211412c47d1874e0cc4915952308321f4445e8a9f122a42fc5eb8f8d0a7e210ca9c946ca17f4dd46098c3916f642fc17f85cd0c3a4ee43228601261e03ac149942514dd1f461d3953f241220b44158bd68b6b30c405a8c1d184a1cd45ca87c317f216d43e893d5178652a439a84ff2a6620e46cb8a4d949a2a62a99cc1329361cd4aa6868b16b22b6ca998a97153a349c76e910300ba282caa555338e6a304caa6868b16b22c7456d88b9117a20eca958a8b151e1f6c76e9532aa97304c2d58702a953309405a8c1d172a30c45fc87c30e6a16d43e88c1329364f545e1954d16b22c7456d84ff0d8e1b3c36885d30862521403685390ce648fc28a54858e6a521441d8cd12a115216620892d13c65212a4dd12d1006552aa42c9830f8a240c0b0910307b21b145458a850cda3a544d8813929360a141d053d586620fb498d9523189e0ef429c851102ae0a643aa93bb002d4c6e7c6853f10863c94a3687ef1dae4c6c69b52098d8e174c9dc892b1f1a548c62785390a213e3621d843d276d24ae42185b109e23e323e8c5b90fa223e45e1892b0dbe1b6c9db8845290924ae2dc951d29fa20b4a548e4c8b6b2fe45ca8bd7125616d47c4cbc31f1224f22dacb9518622f5caa3873509fe0cc43e88c130d165534aa7952300de14e42da93d5105a210c42288b9276e2a5c0ab8d2724114f5647d93d4aa9f1a2c5ac8b1d15b6106445e8a99152e2a7474a8d271dba5424938805d1206282ca0e88391055507662085ab03861c1a3e8c5b92a3a48aca9187d10dbe1b6c9db941d05321d5c3aa95499e1229ba495cc31010e1b1caa485390b6a15d433a85d3277219cc09c8511178610841e78d3b12562a1441689b10fde09e41d045119e4a1442aa4c6c71862551c5fc80870e6a2d6458e8adb2a92304c34586cf0da2174c9dc954d2aa24b44939d5232a9e49caaa8d54715322a5c74a8d272a12542aaa7cb59163a2b6c416883b1882240c0b080710d8a42ec63e8a6eaa9b2004a47954b987e38faaa4c6c70fa22f0c96886950d263e240fcc3cf08421f145ac8b1d15b6354445d883b03f2269ca5e5547a25a30fc88441f99ac226cc896892512062624620819d074207e41cf52d1a9ba2f0a3e8d22b2a460cc4aa38c7d24ba4b44537853f0eae0a6c8f083c302ae1f42aa3c4770526317c78483c314de198c7924975a61e25d2aa2c29128494ee63aa8541277135de0a88d76a7d74c3c2e68a2d01e64faa11dc8b9105a08eaaa1ca2d00e108ee1d3823b0c890e9e40785390b6a1344351857484774cc4987953904760c5c1d355418136027423146659be249748938ac9295e1992a9fd22b06621914a9cd30f052654e43f741258b9a18bc34d8d0523fe11c4a62925d10d2218c47c8179034e021c09281df287a17f40728042aa7b543445e553b80062ef288ec013223954e633183c2aa6b203429c85b50d5215d2a99c7050e0607d44948a030b5612fc2ac8764aa6316d42ba552da16a22c2a95d1032041440634a9100a7ab4f5443b82eb0fdd549642283110876) (ReplayFast.packedGroup 6 0x3b747228e71132a071c79f86910e1620b42d28a809e7f10c4a3f4a8180de42ec9e9945914dd265648e9021125220eca3f495d9c06440c36886cf16b22c7456d815b123a2a644948e9510760934599477b824a25d2096cc31016a3074612873500d21efc5f48bf9097a04b43bd8bad12ba463440194de92bb2b6c58e8b5917860c8439a895d15161f6c50c898d1c8a32dc2e185c1042e2414490869501b243124aecbc306420f5425e873511361a4c4ae8769147a291c74289a30bc20d324aecb5924de2b6c48e898112a20c841ea84bd0f8a1cd458e864112ba085c50a9091131a26d4a5f819d132a05123bdc12d17862fe461880690f7e2fa405a8c1d184a2d6458e8adb0d8e0974320833d0ef6304c663864100d2097405a8adb163a2d646128c1d0f7e2fa46188bf9025a2f0c19e877b18261b1c5408717a17e1c5a3bdc4bd0e6a5534345808310063cfc0ad8a8b150a1f6c50c8e9513621dea79fc4bd0e6a2a6454b87db14323a544d9877b996e1dec2f34717810e11dc38b4a81825a30c436380690f7e01ac5408ed70ba619b43348e33a47e4f62540c2a5067a2f0c03487bf17d202d460e8bf9097a309439a8b59163a2b6c363825d0c8209bc5458a850fb6286474a89b11c8a32dc3bd85e7131a1a5419694b88ef747642e081eb03da2ccc45b858b268e067487c426f845e0c5403582a5067a2f0c3df8be917f212f45ac8adb04ba3e2492e8a8117ae09bc931927114de200449281e9217625cc4168221282e3bb2096cbf9186201a43df8be9016a30746128b59163a2b6c363812d175a316c609877b198f21a443588111e7e3e123bdc77b04e1316e25e87350d9e1b44aa6868b0106331c4018a8b0fb6286462d4cc78e6a4634937891d125220ec68d8a4b152e331a68dc4bd1ac233ac62d42718c5e021c138847700e20acc63e8151110229bc7de829b1fb606aca6487ec8ef718bc5d680690f7e2fa405a8c1d097a309439a8b59163a2b6c1528315044a0fbc5eb877b1c022a2c3ed8a191c8a316a64ac5ef0bce0364719477b8c5e19d43458c7d192a304c53790bb1fb6218c43281570e5a06ac8d0412d97f230c403487bf17d202d460e8c250d8e049409687f510d221ac7c280830ef6304a096c33100d21efc5f480b5183a2fe425e8c31184a1cd4363812d182655343458083100649cc54c8a970fb628646938cb70bde226c1088d1a824b2044092415b8d9e1b44881952b123a056c45d422585263c241128a6e8e2f09c4038924d0e2e29ba4aec4bd0e6a49bc10b891d212227cc742832511fa13944ae85830a5d49ce363862f025a304c36786d10ba649cc29c85118a2219ca7c4c6751d0234ec7c48bd6a1eb200c87a4b2f8b9a2cba948cd271ac217342ee86c70fee461c8d9882f106a2d4458a92c717c93cfe23b872d02f23cfa87cc87d0b8647640f581ed166622dc41d83a5073a248c0b390f8a49b3f6c0a58f3e9fb71d5c9dd8fdb00292a9e1088aa6a17f00743aa93708e2f176c38b5025897a2f2a7edc84528793e6e47c8d089f130dcc47c8d091e760d947c480f69ce31d542a084ab1ce23efa682c5cd00de1a6c682925d29a250bc9704041845e3a04112808b00810896112829105a12a06117831500d601bc1b988f923962a0479d94cb06ca3e6c07b426f845e0c542ed866d298a02f40aa801326320a343f6939104de112c17e4f8983aa1c8c98c93f49e770dfc0ee84869c831d542a08a949aef2efc69d8bd2950323e40ea8d0880832844044808d007a010469d827706e638923bdc15108ee1dec439c1830e591f8e29c8f2483f314e40c48070825b021c13881f910e623e4096470188320f1226ec33909ba4aac009462f8eaa15049dd91e1018916d60a88672874f0cc4962807084eb42ec812882d256507e60438271024a48ac03881f903b63422138c5b7298507e6096827104ea48b2092c3f5062a0492096c3312a4648ac092807108ee054492e83c305360bcca318450824b0a4c11782d080d30494034880d016a0e9a092cb95016a307461287c3186204b4092862f1fb612b49f94125825a2f0c61880b500d2218443688690fea2e5460e8c2516b22b6c3e184ff10223e144078161024a4a445eb85b51826000c0fc81bd0e024fac5fc47018e6a38fc345954d29362a14547890319ca3b7450287071b2e16aa2dacbc325222f5c5ca8c2503b607e45d683d51e6507e65e18401090610643f18dde824b05845e18b950d8e07e49f58125000507e63638bc318621cd45ac8b1d15b613fc5fc81f918261b3c368954d2936174c810948483f31b1c5e194fd17ae498c9688a850d2633940fc412d986202d45ca8c1d150230c403488690fea2e5405a8c1d184a1f0c4088f85101e04b498793eb175a35dc75785b517ad04b605a87c3184a30745ca8c310e0205843fa873516b22c7456d84ff17f204b46098e3f0d165534a4d8a8b150a2a3c4818e9519ca3b7450295091b2e50a24f1c1950e0d04b605a87c30db204b23f0c33124561f82380c15102c21fd439a8b59163a2b6c3638a8917f204b460986cf0da238fcaa6949b1516240c74a9509188104b60a88477025a060c3bd43a7972a307486883a7184908ee502941c80d308ec6e980b5184a01a495a8c2a80d308ec0438b95016a307461287c32a6a278c03486a51a5622c4a968bd71592)) (q (ReplayFast.packedGroup 6 0x224c33a8c6b0d3e0a946098ddf15322a5c54e8a1901463b742f7908f0e0a05ac83e4225901a18bc1128c6b293e31f4440827114dd14be635865d0cbe0d1224cc5390aea21c4454434587f60a4ca498883078509c6454829b10c61fb2060c0b5183a309402086c7101a01a43df85d304e2497433686690a723ae484c8863295e3f6c53780c10c3109c63df8be90d8e09bc5fc84bd16b22c7456d825d0c8219d4635869f054a304c36786d1044a2f0c13884310e6a22ec54c8a970fb6286474a89b30ed217bc2f38b33016221f42e090f903d6241c1a280d912ae435a138c6c718d609bc5fc87bf17d21a7c60986d10d9e0a9435486750e6a12f45ac8b1d15b620343e2889304ba20b445b883b2176248c48580811882255c49d8a671312265c1838dd317ae09c44da89b90fb6286476e87690eca17bc2f388070162439c02d8e6b042e0c3e0e580da84e308945e182a50f7e2fa41378bf9097a2c7456d87c50c8209c45d68321079209d41ce89c9050a00141e4944b08c207240a242759ac227648f2876884e308945e185d30c8242d46d7822f1ba64d3c5eb8279051a0c9c1d2839d02720f3469b8673028a4edc2a080a90111089618a880d0c5e0fec112426f901a021c2e686a51be219a4458925d11522b2429c88630d7e52bc1fd942e81432eec1908ba4813f027c04d870a808302d432080a1008230743338c3084a72afc59e8be7105e22e48229452808309bc5e1857b182601a43df8be9014230c461280b5183a1cd475e8b59163a2b6c12985cd0bba1f1432080411bbe2a6454b87db1d2a349c4d982711d4a391487a9103124a24244c4830f175a2b2489380f3294a39c429c80711f0a29bc1488757066609d2187c95706424fa42aa898d017205142e4807b00120a12138cd611a4e39140d140419786173433a930f0d461a9c9478811062a2f5c0438ddf15322a5c74a8d271ce24eb41179459008109be1298c25016a307439a87e115323a543ed8ea504e209bca368a6f0a5e1c5a137c069016a094c61887e1152e349c6128c1d0e6a2a6474a87db1d4a09c4430826f108621149db81b91bc909be03480b504a630c43f08a971a4e309460e873515323a543ed8ea504e221842bd87bf093229bc0ac921f1a5a34dca3585390b763e34187826f17ae4f4c5d687f51895218633a930f1136204418a83c704491f8612980a1117222f4416841928da1c5e73c85cd125629bc4088f850a824c3c8d5457b84a602d403487bf0d36520c75f8b2e8a5f3ef443081571fb512663ab829b19560cdc7e087ed0a7e01ac3fa8975196a1bbc1088d1d280d09c62e685411ce20544353867084df04949879523074e01c41db8a2d0fc204aa129c7c5014202d403487bf0c822b6c58e8b59184a30745f48c3117f21cd475e8253175a09bc54b88b9117a20b41388ddf178509c620c8bf918622fa424c8c1301061fd41384499883251b436c8cc7125509be25e87351ac2349c65b948f231a49bc10b891d124227cc848852f13b20c9448284e50931094e6188bf904a62f0c7f78bf90e6a2f0c3df8be9097a35846758d27196e1d9410887f504de304c345928f113617bc5eb83c70196444a137c6d904de1c5a129cc3104a62a5c45c88bd105a1064a91880f04e351b44954253824a0e4419e87bf17d21cd475e84bd16b22b6c6b08ceb1a4e32dca47876504220adc3fa8253153a3b741388c130d16226c38285ef078e05b4065931706ca072c1bc8b7a84e31b64138425396b22c7456d88b9117a20b441d84190af624ac1298bd68ef7085ca5f42979c8a21e425c4251868617aa0d1d0f52a5504b618c837311f2472c23f40a1816a01a43df8641163a2d646128c1d17d230c439a812d18561fdc417825117f202845d681a3178632e410384bb09622a2c5468a851d2a296c672810b0fa622ec2c38d9f0a55068e6158531184a20bc39a8be916b22c7456d83912522292c54b810b1c9222ec2c382e3034602044948989052d14c640b8c3f23190a5e3fb919f19461f541f38a59123a1f6c72240a1984a20bc61887f70d8e02845e1929917ae0dcca4592a881431734612882f18621b1c9488a971176106490480a1261e2a249d895290cd22b240ab8a6f27121afc02785312a1d0286198806f045e02846fc4251984a30ac4178c1d18621fdc5ac8b1d097a020c77093d71f5e161c0d18a3d0a3632ec1718e48825b30c43638069025a17343bd8bad12ba2f0c1908995261e2a2492e8669027214e429f80710296053c9db8a6f108a0c3c14b82511fb610643fa9382932b2f0c5d680b5183a309439a80690f7e2fa45ac8b1d15b61b1c15288111a0a304c36786d115022a2c3ed8e451b461a444ca4da3950a26c4545899d18261b4436782a50f8a30945ac8b1d15b6265419083d5086237ac72d855510760594040834d1312454a540c6cf175a2f0c1908b59163a2b6c36393ad0cea1a3c6f8952b02b604e46d18a9692bb2eb46188b59163a2b6c36387bf12ea204418a80870c5e08941e383ef05960c7c5eb8df902de2674708834922ce032c11f860b29811dee09685cd0d8e01a43df80b50ef64c3c92e8669292e14e4aa1477b80d21b1c096877b1786173461880b5183a309439a87bf17d22d6458e8adb054a01ac40883151a0a08bc0438c130d9e1b449c48b7b12ba2a2c54787db1d2a) (ReplayFast.packedGroup 6 0x22042884f9590d2021c0208665088a111c9db8419186230742e68511185617342bb8c2525862fa47ca86750d4e1a8c5208a8b15221f6c4ce8e11122a39547d782110962435c5d6831f23c9435e664938921ad47965eb8b5915b62eb4a338f1b22ce117c1a480ab032632127cac5cd18fa3e5433445118a7e18bc288466580821994822c8d5118d33ce46a88411191199602091ab0cc931767c293ba8ccb010433288e1208919966128c1d0082199446388631e5630c45fc8bc317ae0f3c609868b11362a2c7088b59163a2b6c20c88b717d21efc8f248b78e6a1a2c44d8a8b0fb6523c54289b1143212f465b80830bce17bc401887d0b820e7c1ce816503da22da332c041118e01044318f2b0cca30c460e8bc317ae0f3c71c8a91122a349ca8184ad1826010446284190b9a2f5c6188c5d1785199602088c700821bb40208c2b0cca21a46098c3119e62f5a8f2d4bd172933ce4e48087008221042e68bc31e56106462ecc5d175a4e248918b7a98bb27244d3914506422dec3108cf28ccb21a4043887110822f0c6188bd7079e349c4d98d3b0cea497c3768f2b1be2199420c8c5ca357238c4635191905a233a893c015002e2882810d32318d620941fd8e60918f1bb446390208cbf197c92351258ba631fc7958515088a419c27892eb0032444e63e90f99dae2bea779cef318593e5675c8f9523e6184286bc5f525c5231e2e98f510a2a1dcc0f8884f118d43460488093109a112446750218ba61bb47a8877303e2213c8108ac0a08b1b742e98d4d1ea24084a3c8773109e188c560503f971e2f44a5e8bbca0431bb40da81b11f2a19ca7f7c1e30e2a4f0477987f724c62f2c9778bce9fb752845c74f958a2a4f627c6c1db0e59098e3aa854104c53e264438f21910205647908f089d4b1c147524f518dda2322550c5d915413cfe083803e9d4b2f3c69d8bba9d07238442086dd119139c672c8aa29c6b21f481b4e2f8e6a38ba719c8190d5631a44564e2f996a315c3b24e2b8d524cb44554dfb85e2081412d4deb9d2a39226f2c8191161368e11780709b3f2a544ba4d2da5ea4c3a682c62b27123414263947a9a0b4e24495939b2369331e14d820e997306040c1835e965f2da45b58d3b16f90d16412834495033b444544a2d816203724cac877224a1fba4aecc871b4d0a7614e8e330cd924ae31b923a916f21cc48e48af8486415c6bc858909d521ce848939911f92186311872e900f13846bc47e3901e1f8a3f0c8ad10d222c2020c04118651c5e19b83c28ccf0bac43b457b90d621cc6c0452f8ed2339c75b4505863e1cd410e8f1d016a292a24cc2f3077d09d61908e8484df0c4442292a0844b269c1b4412b8d4a37bc84c88a91b023b440be93a31591042e00b919081eb3e144228fdc818f4cc421d8482816b35844cd903f13b1028e00c80f680d30dcc1178276808302d403487bf0082028c6128be9185608943528d2b17ae09bc3638f4115322a744a48e951dba042c37780f504ea04ac9d18869018e3d446f742758db2304c36385cd0bf62b2431080cb16f6072c3848505023503d635285cd242621a404388b11b2217ec56483fd0c4203d4138ce832a4109be02082250d4a17340518c2b184a01a43df80b51be219a471581391d7e21a445883c704de2f0c98f849884df1a946f88ac90b9a17ec6c88621225d08960518c2b184a20bc03487bf17d202d460e8b59163a2b6c788804104ba19045fc84bd04de09c43638f411e0a3af454c8a970fb6286474a8a571c5e32dc769810b03d61fd43fd84e50db2304c13a8225178509d65ac8b1d15b60e446c88bad192a1a3448e898113e60302138c0b500d21efc02080a304de2fa460e8bf9097a30ac6128b59163a2b6c788825d04e22f0c13a8c1309322a6454b87db1d2a38bc65b8ed3021639240f587fb09ca0896112822123b225bc7ca89d8893312645e1427597d22fe425e8c2b184a2d6458e8adb11da4cec5d6832109322a6454b87db1d2a26344d982751da6042c2de87f509ce1bf44574499905e3bb48684271816a01a43df8041014609bc5f48c1d17f212f46158c25105e2d6458e8adb1e220e4424c8c1304e23d047828a99152e1f6c50c8a571c5e32dc76981eb0fea1fec6c885d3175a19a464a85210d1a4af43ec42dd9302467a138cbf917d2304c1378c1d097a30ac612882f16b22c7456d8f1104ba1b3c36885d30cda19a40a885211b0236445d6852f15464f4454c8a97043e3a5452b82711c921f6484682dd188114be20c8df911de0fcc18c94ba8933485c020426f97f230ac5f48c1d184a2d6458e8adb04ba19d463582a504de09c625e8f1115464f4454c8a970fb6286474a8e2f0bce392468d81eb23b109be6e98df8844b0c8410b8d1b1c6a2762060d19f1c3d028e020889300d21efc05a87c5101a021c0608c25183a2fa439a822504de2f0c051827115322a744ce8edd0a5e2eb419084991bf62fe224cc7db097a32dc24c87648a5f2034043952d242221c492f4499856e2c7456d8321042e26348488a5f100e1b648478c1284e309bc13840a38d4a028c5fc426f901a021c2978499101a14bc997422580d21efc5f480b5183a0304020880d04de2fe41128bc3014609c454b89b30ba619b433481390a7254b484c8bad11de2f5c210944a84e32f0c49e90d0814712f45ac8adb0f8a))) (q (q (ReplayFast.packedGroup 6 0x19b43348eb91b9937ce17b825a9b1f0ddc7964d638b9a1a6c31885fa8a9b12f45f644138026449a14ec0410f76363c2a68041053a36e45df87bd0f76104c6b18002882701043dd8d63053a01043de87af0f76104a2a6c0410f76363c02087bb1ac601043d7829d1b72153461087bb17da2ff439a8c35178e1ef45cc8df317620c841ea8e929be7010414e8db90a9a2ff461a8c170d162f1c3de8df317b63fbc5458d3a9fdf53645cc454d80821eec6c780410f76358c2a680410f5e1eec5e2829d1b721ef400184139be6395c44784129be701043d7829d0f7a1eec6f9454d80821eec6c7854c9b0b3564a5e4d1b9d320dba2a6c0410f76358c2a64ce3949638da55ec4bd1f612a9e25e8abd063a3a1451e8a15196e2a9c2f54abd897a0d7c1ae80cb042236122a6c0410f7615344448e568a9b153402087af053a36e43de87bb1a36395c447862d0826000c55b8b3515f22ed438a8bb3173649fc5b4947322e62a2a209c5d3164e2af475c86730cd205fc76b8f85082608e467192d69caf174c97486129a3701043d7829d1b721ef43dd84551be6000c55b8b3517062edc57c8bbb0e2a2e6c93f8bb518b7526c39a954d097a316c68d8cb718ce3af451a8a4b152e1f6c43e87052a1222f46fe8d9b032a07326f9c5d306ee2c9c55e8eb90ce619a40bf8ed71f0a08e485f92d7008602f49c84abd8ba62c9c90386191b9a2a84955866d295a14e476b86c503162c5a0adc15b1fe1153602087af0f7a1eec5f18c0d27822e3c5de80410a9a2f44a6d90628a9b2e3c5de8b4d16221154864804508620c9c1248fdf134e26ac4d68e111a4e26cc4be89ed129a3b7454c8a8304d20fac9d3908505b6480a14ec0410f7a1ebc3dd8f11257a0a7444488f510d223cc043854d177e2e4460c8c0f1852308c5f28c2717a61fdc1e78df324c6540c5d48a91097a24545fa91290dae2dda2a6c041257a1ef4a75829d10d2021c02088f311ea222495e87af1e221ef43dd854d0b9a17ec300867501963fbc5cc8bed178e30846178fb5182e2f6c5208abd15162ec44a486d71cae2dfa7f7d34d09c2078c5458e951c9e4d3a14ec29d00821eec6c7c5cd19624b949a6429da63601043d787bb053a30646078c2317ea2f9461387f7097a28769778c3f1da50a7602087af26364af43de87bb053a50cc832854d80821ebc95e87bb28664dc478887bd1fde174c5458a850fb63a546728d8f296e4e0c2a68be728aa2a8a2a6c54d17822d5450e8c11292a22da9c1cc1b29322a8a14ed2bd00821ebc3de87bb053a2f145fd8beb183e12f45cb8c351f6240f45be429d80821ebc95e87bd053a30849bfd4ef17790a7602087af0f7a4af498d87bb26fe0a745c38abf16022cf45f385fd17d90a7602087af0f7a4af498d937f0ba63c4425e829d097a15345e08b930d123ec6022843123a1153625e87f7105e3ebc7708a3d148a31ec01d84e109ce139465d8a5513de2a343088e49194e1f5471f862d03e62e345658bbb0a9a2dca14ec5d300821ebc95e87bd0f762f1c7da8fb1182e291463d868b12262a342f7889f01960f1c1ea8bb106ee2c5c1af806b1dae0a729bfcbb717ee2fcc5c48bfd258a000c1bb948b0fa14dc65fd8bcb176e2fdc5f98bfd258a1fdc94c534f97822e4c8898bd48a9b40c4439854d140616b29a3c1b52677006c086531b80821eec6b152f588622eda6b1c6250ba6358c974c61125cb3ae495552e19f2e2ec2968cbe7105e2fb2963d3c718414b165fb882f17f94af602088c791b6231a95ac2c50596120a959cc91276d4aae33492e50ce541de20d9076a54326d41cf52918882110c9db514d864e0f3c931841b229908ae414822b0f0149ce11a8780a4c3166c2a24d439a8622c292fcc2317aa52f45c9524d9822072c5bc4cc388ba117c16a81911985156e2ad9506a4532e9c39a8ba8a3cf23948f350458b3e4ba263ac4ef25d5218e29f8a949043319416084128e1f06ac0da81348de314e463a466589ae2342288c06d0ae6513226bc09301221122020c0410dda19940208821118e0104387886910c6144426b8749245218bc3f693b7053647ca288c86900821c3c28886f0904301043768041208a0104463882118622fe45e186650f662e5402088e111c6304c5eb868b248f34ec545921f9c224826a5e8c2490430104410920191aa04aa410c041118e2f0c618804111c62f5c1e78863184a19943bc882118561cf43d98b951e5610645648675064e52f44d389ab1a4e26cc643889d073a1f247265113a97a322471b482190824084795470f903a1c3a26bc04110d2135c3a5874d240247cc222801327dd1bc6410804110d2238426b88810e961d343789113011947ce223808923cb176c9044821808220848f2870f91aa1c3a8f2c0411042479426b874d0de248048f99261088a111c9f74821904236340a88a88a3e701048f2874b0e9a1bc4930808ca3cb1d24420880b0fda0a4c4ba51ab8e924eea6edcbf51bb635da892cbb7281e3f7a810c84110163e52564cdf1159206c4a174f958e924fe43f68ea90f011996020866520423e5286bcc6b104a48527cac0410dda01048d5804103e201047ca88c69b3f14fc6cf4f95808219942228447276e21346188c25183a21a44708c131f2a2fe42888c2b0fee4bbc0418a8b17d21f6c3df8b951d5e44945d64511a776) (ReplayFast.packedGroup 6 0x54ac9d086c72a6a54cc5e58b8928e22e82a9acbcf171a51c45d255338d1654cc5e98abb15fa2ce45e48b8517a22e7462dc21d18b554ce34584271b664a9454c8a97153e1f6c74a8d27122a3804938954115ea2ea45c08ba724522e7c40080671c6e32dc2728d48a74318b42e98f2d0c22184c76b8eb9020e04249d0803f0ce61d540a893b4aa572fec60f8beb097a4f2a715c8e71c5554a63fb8baaaa432a146729334a783226c44c8ef30fee4f02a8fc5d31b9a19caa41c33124d6174c59388871e42520c04580891581515618f83df084e41ac693899b13b2515444d551da4a24bbca878bd09f1344fc9658f89145d44fe19b913e91a7234c700551b96ea257c5d3520397a21a2c901550f912e380492887f7174d541e5b68b7926022dd299ad3352a79532e2e986110c263ae4a654f7f97e22b2c5868b49179e30545b98ba5084e0c7c7bf495f863e257aa7ecbb3170620ac5de54ef97762fc45e78b73174a0f246ff54eb80062eca87cc5d321f23cb2a74cc2d175e309ca448b96a9b70a7c1e052898ce64a2433654d9a8761d62a68cbf7299f511472754cd984620ac5c953cf97a62e149e78bd4a99739dc3394e338ba6184475c866889bf15c426f4e2b9c6638aa8bdd17b170940be817889aa993450c7035375a6ea2a62a62d40f1e093eb629f8fad0ce14f3611993cc939f109c7b98db31882542c4818a9103920f8c4e74fcf943226342f3832b06523f3aa1acc352892531a9eac29f076250d433893d5110d4ece19589048fc70cc43ab829b298a4ecc421801502ae0f0c3f1922a9e4305644408f21297619caa63cc2717b2307c61a882b172d531642282992765530e59b823905963c22378c6f100e152ee29c922aa3e71bcc8f94cc78e920cc41168cc6a45b0cc4915922d06be08d40768070a967468414f436786ce30d2a3dc31f28f64b92a54c6f3294b111c46654a1a81e025aa4ec68d2933071c3824e2b9c5622a2a4ac44702ae3ef404786f323e652362a080c4a91715043f950d791ce435c90954858e6a4b92a41c53f108649ac655808ca8ff22f445c8419105a39e2972c31f084e4b92935c75524d516d629f85b518b951662a0829b01113fde1938ff69e33269c1b6477391c651fc3b98f1925225162a3fc8e3119a1dcc9484e81943217a2641cceb1a4e27647408c82a8f700b48ef519588824652a35cdbb1bbd51a62209462a89b004c00b944ca8c7236ca2cc84f119551562f08348a8a7004c00b80151475513600a801ea03b3adc1a482172039501e3a4880b27f14f7e52d898aa6d7247447e80d106914d4620f944aa5cf036434685e8a57b03642f44f7f87be4af248fc837123d229e4538fa6880310047bf50a78eaa501a805c37925cd35d62df935095e7017c8534ad990a23d443a78ad91aea232437b8af305e61fcc9fc85691a3a4b3c3cc4de391da36bc649933c94ff23c453f8de319f93fc68058ff0a103162c840504fa016413a04ac88301292b9e9968ae689bb056426e402d807200b29abc75b27bd421604e9084a3b3009c8ec4e2d887638b253ec33114f94d4e833936aa60b0cc49a948a7914e4d5a97ec06f26094bc612492fc9eff01ac978471b86623dfa137c71b04dd434646a90d09ddf10ec7774e7f80de39fa185c06f061537463aa8dd0a80f2204a3453a5866e501a9c6c73d27494b9e2e5938ca3cf1bb49734b2b86422caa721c31f1c8503d603580f49a0b172c68243138dd2479a034c31300d13aee4408ebaa8372094a0d5429864252ca150c2a124b9429e16790a6a587172c96152d98b9a4b627e0c7571f8150661c8941884571d3411554258a9e52329afc33326bd4b3604992cca417153c905541d875e531aa0bc1a7299d4b2e19892ca9ebb12747ae405f859e017aa01c09b013a11929f9c1c30e094fbe214883b117d4fae419824d27c94f661838460a357202c8d5509d88423bb484e944aa7af3c444ec529b8c264a6c30c53d589521d629e9ca991432320a8a3d147184139a67348c0ea7a30d2413a8998a77712f45da53b998362f9c7498b92a76325440a253a399121e32010cd3b004244a2832d06517e14e6e5ed8c1716fe468c5cc8d8522454e66a5e8b96a72352f45c653838e7a3a123cac2330f293aa69458ea90fe14dc69748d3aa69f106c5b5531b897a540a974ca91122a29ea8d3c327234e52f20adc68b02b634ec5458a911c22245489494bd16c9056e218868b17a22aec59c8afd170a1cd4a4d82492a9a3f7c4d389ad1c22349c76e8a992206056a832d065176d4b964c6816ea57b035c37fc6ff02dd480e5e4930117a903de05e817b01ed42fe1e788b699070c7443e8c8306bd234e6be88d2a0cb2fec5fe949d16de2f2c8928d592251395e39a8e569e1f303460b8b8d179e37dc6084e69981a2fc460b8ba5171a14146084889a17e2ef22bdc041053a15ec2e68f0f0d4a22242ff8df10bf605ec043881929d1143e4f6850e9caf12f4893457b853a010423480410f5e010414e8e5711d21a7c734857b1151395e02087bd00821eec02090651e5a395c33a862d24064aae0018bbea40742fca9d514797622fb45cc8d9b16fd40e681c9146a24f450c2f350bf8e6a000c9538bb717062ed493f8bbb16d212f46cd887d18cd4196020829d20b7239c6d78c6b26793fbe20d905a9987085c6614f2d8ba6)) (q (ReplayFast.packedGroup 6 0xe44a95820904ae43aca1d843b0622083417e84a51dbe031c2b98f30894b10ec2e984a5075a0ee423f8671111e3ae430a44a58516174c138888727aa3f544478e2c841b10ec41682f5041a0f1ca3a83c084130cdc00a888708760c4414a820905fa0ef441683c7041b50cc4d288b884072fd4a628bf6818b2b5c58c8b5518c102565678b11169a3182021c15b11ea29a47968ed70cea0cec3de839108aa174c81e87af04e2010c19b8887040608347d2952b012a106421e810d0c3213840628bf529a22ff2062ce69018a30645c88ba917ca366c5bb40c59cd250cca678ad716322d5460d8bab1726316c5f34095872254ac1de83c5078e373427080c517ea2fdc962940f17e61fdc04a40c5818a3064611931b17c90316788943327822a2c74a878b1c9e1312021c8f5207a174c01f84a5110e010c21e843b1a7d010e2e9803f11ea031476f810d2536186433984f5283a4fc201fc043007e186219dc7bb14d21ef40ad85d30f5e23d419d85fd114e44fc81e801f142628ec5108a23144e18bc12484bd008a3e941088456914f1bbc375946d0876004a317c01f142628ec5108a75144e366c517433b8ba618bc89f833a8c5f174c453433b867614e4407951f0c5e010a19dc5d306763cb2534cdd302b50316048808f02ae0224062829f0ace1282453d46d02b210f421d8d3715810cee36281510ce64a6c2a0803e852f23ac4538e0882b70a5c2bd86c70676416c3de87af02b50bb661a8b5f1d323c1a0adc7bb00a229a47838a99152e384469382ed1b82056c316837d16c537066ed8c2696c73c1c54e8edd152e349c54c8e1114322d7c6168b630d16418c75284bd037a4e4c2f74d2fa7362f1a0adc15b20c930b65dd9391179d2d8e97a912482b73c1c54c8e1116be2a7476e8a971a4e2d8c5d9815b179d2d8e5af8c2d0d162d8c5974c2da7222eea5b1c1cb1d492d7e5e2939917b129a65e391a318522ff45ed8c1715c62c945b08bed186a42fc6104a4f984e307c39a8cb686770a5c2bd86eb0d8e29a43d788e7149e1eec19d86a90d5631ac2dd8d810f7a22ac1638877105a470400194fd177d0cee2e988ad1152322c6c0817d0ce2151400d801d09520cec78f4a698f7a4f9c8e08003254e53ac5c190c31e0d293e14b857b0dde1bac47390990f7a31ac32e80f527b90a5e3dd8296934b36ec9e0460f8ba60cc4443913f0086056479086ef0c1e004c06483570931245e345951c91a71d345af449989320f0a330cc27175e2f645b18b9685d3184c308810709de0ba45af8fb88bfb1d542a0943b108a46da14bc7bd0ba6435c4698331110e17f414b866118522ff45ed8c1717322fb461a8b7f28661a2c0e580450e96269412486c70e0a28dc51a894912f6349c08d82671136032c10883c726b1198686b82970bfa1ef446985d30662221c399866114d2293c363933515322a7474a8edd122e2f2c5e99203179d293e2e982710662221ca6584a50eb2080c4478a4e894b12a4252951e94f33dfc5f14a698e6619844d286c7266a2a6454e8e951dba4f3c48bc9eb122e2fd45fb8f1d171127ae6e08c0e922f1a2c48b87050396493478e8b76934b1d343a590f900863aea330cc2717b22e5ca248c2d1c9a109ca2242978bfa1ef446985d30662221c39990d70f5e44fc93594830d8e1bac3778d2f052e30a45fe8c1717da29a46108e2b26ed0a5e14b8bf117962dbca26801f0396109c6d98299153e26947844297852e2f4c5e78bc917a229e47158e24852f198414b8c0f2a1a2ddca3b924f11790a5e7878b0d16922dcc97d8b8d181a29d46d98045097a02a454c84570fb628644a489eb052e43b44878d489e1f1a2c48b8db304922a6454e8a191c223a5476e91df1c6e21f468a85e69c57020c98c82990fea3c24a5d87ee922f245c5b2466197c2198448b8b6c9a5f531c53b9185105a0a64784922b101e14e43f745fd8f7a234c2e98331110e1ccc86b862d06fa1ebc715943528665004a7f94011a5e2f4c55d8afd16722e142fe8bd49a5f50047bf84bd1a5e303c61192ef187e3eba697d4011efe3c3c34580832a9a1fdc4018ad716322d545c994cd049220e441d89cf15322a5c7088d2f19053dfe5f292d110562e1a715c3310ba644fc9358aeb01c63ee2469d0d70f7a234c5ed8b99176230d41ef8c2917da2ff418f8f45212d234e86b87bd1c5649447bf8f8911a62fd49d08bca91a71ef446987af22f5234e21388d317522e049708bab04923a5e45d8e971c91234e34588d316ee2d94a448b78a4a338ac3de85d30c5a4bc49288bf527432fdc5c4948917414bc65e98b8517aa2e74417873d063e092472693cf14a61b1c4d78f650c2549463de90d71c563e2431685d324a2303c5d28c110e7a5152928c7bd21ae38ac7c4868b25e21b1c99a8a99152e3a5469392511c022ea478e8b80a5e31ef486b8e2b1f121a2c31685d30c22184c27080fd0f5e3c44a879455150a2ea49788b809f1353a45ec4e2b8f7a1ebc71593a11f663e245618b41160a2f2c5f98b6f17ba2e8428b842722e605ba7c4c7af1c563dfc7d985d322f654cc3638f2d1f3e3e228bdcbc916d62e145e88b9d1b370c7c6cd4f89aa3645ec5d48b9f1f12020c3fa862ea2f70c7c4af83df22f62ddc7a28b6c9f672fec5be8fb3175e307c5cb8beb10fa2bda9d0ce2b0f5e174c89f87bd0722) (ReplayFast.packedGroup 6 0x1b7426485119a9a0bec46444f78e8e4e52264c8e1007d09163d885ba807f1bb4122803f1a5a056a1e5d47d09910916376853b0de60f2c27b8245276e1dcc1a881b515f509162e9803f0122091442b853f1a6e3144764814f1dae1b1428892d295f72104795477387964edc57d86f3182600fc5fc853b18621a2c27b8bc30ba61bb43b988411c562f5c7bf8dd11a7613f45488f9d122a29ec5bd4afb8de6304c01f8bf90a7630c434584f717861bb49cb88510e9e2b6427d841925222f5c69d83cf064e2a144d8839d04f221a43f64a6fa05a036a379c4f70dda1bcc3b98f9e8de70f2c9db8c13007e2fe429d8c310d1613dc5e186f306a204245bd877326e22f5a379c4f717860c9c3768c13007e2fe429d8c310d16174c3b98bd71a760f3c20d8a8513620e7c09c8eba8a771bb467986ed19221bb41e593b71f12107227bc3cb18d613dc29d91ab1c6514ee27b8c6b0ee614ec37944f798d60f2c27b8e3310ae14fc69b8245195605440ac83b71e1229ba27bcc1d182600fc5fc8c6b18621a2c2e986ed1c5a1dcc37980911e5a13dc61290e317d231d4975801915f513de37683cb007e2fe46358c1d0ee61bcc79680910ba6481c27b8afb00324bac7794f2d983a13c477946f38ba60f2c376803f0de64eda635c3cb0dda2354796471f82ae4a2229dcc6b0ba61bb438f88d30a762bea784cf8518bd31ae4268f2a95f70f2c376803f011a31f476b829f15f631ac7844f9fa08a135c7954f9d821247a2616cc2d181d3e262e981b503623aec1a84a2f802628ba379c1570de600749444f7f908223427a8c20504a92bae3a98aea9e630afc14f4f2da9524aca785c23306f20d72623c41b178121765f484bd183915ee5f88c4718190f2e376803f0796056c42e8c9e87971dcc5eb803f07962fe46098c310d161bb47988445178634ec54289b1079e0bec4648419064e0e7c09c8f0b1e5a15ea785c5d3088a0bdc17d808f01264a24785857a9e63213c4684c75803631d2796c74f10d24fe21e5c6ed07953c8611783629e3f2eec20d8bce9e270c9c3ae43cb909e323a1cdc3cb08ba0a9c1cd4f0f8796240a785c01b0ea21e642ec84a32491105623f84852662472c167818308293bce6098be9186238b425e8a1d1855222e17f888a93bf277c27542038906049c23f403f84063bbc01f4ebb9d7619ca777c7a500813b7e02f93029d93024429f92489d77165c25192889d4b08b49104e698e8e221a719d495276d38ae92e86690cda14e40a58f85295d367e11a9032959321f41cf46658c6645022a2ceb90f4100fe101803f00810a860788364807f1e6c2a2874f0b9a1bb467993970cca0a844288203292e2b2433a86a7261e3e1485d803f160e1e9c60e8c31172a2f0ca718bac95932b249cb466590a21d3c3768d9b1b3e31fc9a945458f361bb42e688471e56151404787a71c65151671588471cd23d4447185450dda19922a2c6a31d4a1d443c8854523cd3a967958d1d0d4e1bb42e6879909f24a247858b569cd338ac4238f2b0dda17343348ebf159138ae423820324021bb42e68d9b18fe4d4c27d86190c22188473b8f870cda2a2433a86a31b9a1e9c715415582aa4a22719c09103624a24339801d0ea2128c90244f78ea213dc00b4e2b985630746188b951c5a1cdc5208e2b151538b66158c1d0fee30c2715c7db0ece08745d64dffa69e2da2101c6ed1962080c9a64ddb8392117a6e6c33119920fd415f83c28ccb216c3324d2d908e327a209c3df08251b5e31c85cd247603c41be8d2d0c72021c36b4a87879e2a1c4d347759d7e1fbc75f87750fe5370631c91c29b7753845df4a79a6ca2baa42ac8550fe51bce0ab84470de6023c04891f316361764198866d14f23b5ca6d4d9b888a4b2269fc4110fb131ae6358f9e98b7023c04483391635311676488b896c72cdc1e14b1ba9660f12560c29310221fb2550c7a302b529e67cf8f1314eb01b47ce4a698fa6104445d44f789ee311251dc8eb1c1128be00b8015007d289e18f8ba6914f2ff45f68bb117322dfc57b8c208e3f19cc0ac83b5114e221a23bd2d117c9056e0ad86d90af61b642e986250c264a5c47987bb112238cc75c87af0f7a11dc339871f2996048439785b310d621d492b941f110d288e07b83c294271cf43ea49a58fb63b4a463c4991e120cdc04548a78e961d34046488b84f20bf2444ca7917911c56405874923c118be0c084868c131d2414988150fe117f64cc8eb6898b0c7c6ff44a583ea117a209c31f205d09c6129815723ca3ef40444253811e0244a46420d846a0d8a101c8db22f9056e46380438f760834021857b0d8e056c32088f51ba61ef481e87af04e250cc101825328ee3bcc345942284a74dfc1298c23237236ec5204253a6fe541c1299301097a2f047d88b92841b1eec0ad900d008615ec37786eb0ba61ebc47a87bd207a08341bb8b271e52182419d841311060cd4045854115424a2c2b8888a882749ac2098aea86770ceca264413908a0c4404580e71f0a3f2c4ca82f309090cee96a945326ee44748b68e29157a104a138cbfb184e30d45e28b97183e2fac55e8b7c841b4aac00187151111010e3dd804284134b145fa404382b60cec02188f50ba61ebc104833107da0ddc777888716365362104c15b0f7a29a419d80430d8e23d481e86ef0ba61ebc138810d0dd6)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x150c00d801d094e2b9a510c8e9101a426435986b50d3e22ac64982c705823194421884510ca00f41e38a21019634e41a44a218eaa1d5c5108d5722723bdc0e994610352429a632c7ef18ca21dc25485b30a853896708898d0e6a40fa2b8c5710bf518a6309862924ad33ee25e8b6c94470d7c59b8a228797239c1e54a798baa184a53bc5fb0bfe15c435f43cb87f222b453b83cb0d4a2a8253bc3f9115622b42b98a110662006453b8dd500e21c6c05e92fc94ef01ac0c48e4687970fe445588ad0ae628441988ead0586340403883cb031208047234a21811a022c044801294230cc41fc88ab115a334c624882902fe51f41168a7c9413237c8ca91af138b3c9c00945118dc6144240dc7fd112d142e022850a8993365c41c85870f190cee1fc8ee480ff204c3a4807e821733ac83d89d8803f007c715403d80264eda019c31f1219007e634881a802f0c8499c4015943240ea009c0130f76514a009c017002a004c9488017002a004c4e28033003e1ebc51084bd0f461ef4714815b223a1cd480385bf007a042c340851318ce179c72b87f7100207bc50a832b099232ec4e88db91c6e1b1c27384e51fce1942085c03d002e0054009846914ed00f600a80170026007c3d1815b200e16fc3d78a211c521cd43de911d007a38949bb833b14ee239c08586752426469c508410b8b7e12f400b8015002603e472b810b064e45ea19dd3770b7e389439a84bd002e00540098a09138a00cc340882b0a26179c72b88391002285450d8a190656339465d8c7b12fa2a2c6d98e3724e21b542728cfa81f316fc7489276807b00f43d18e29002e005400987af14421cd43dd9453007e401c2349291230a007c2df8681097a449c633831f064e08448788fa5142100f600b801500261ef447a803d21e20ddc3d187bb0f5e3ac4948833b259629e201ec7bb28a6005400b80132566007c55090070b7e447419e803d20ce1ebc5108af722da0e0c31680f8a567005c00a80132523187c94852ab8d5e426294dc427063e1bfa948c5cb1f714a2635785fea4a316e428f524d903a397a7c8c8ef1f2145ee90b8a1085db0bb45508911982a3a0c8bd42ed8f7a1e8c17646618b3a13c4a6542ed984e2df461a8b9704920bb45d7866113561eec3d7897d17d6307c02290a885db1ebc613861f0b96307ca1a82ed066244fc58f891114ee03ac403c6010ade3ce2176cb9704920bb45af86c713564d3464388069223187c2e5922b227e244453b524b83161b0a2b5c56b0ade1cb2924cbfd0d1630d2910d0c318e63022903cbed173e2f242ee8b6d15422f7c2df86770d963672902c0d50bd1480e1e38aaaa37f187c1be8a6101e21b5c099813711d646fa8fbc403103a47da900c56f06c651f42fc86bc83bf1c9c397818503bd374629388310fa5196e02f818b0eaa196a3a1c05f03161d543c0865b8ade127432d80708987173c267860300be1e02003cd2719d616fc55588970bce0ae40b8855d123a242402e893b13ba299c900800701b60d046e8874313b1001e00380af0985480667585bf0bce15744eb84bd095e20146e880db015e02b44ec87cb1ae9374667585e70aba407c6e888fc8daf172c31c8a610dae4e2491d856f0d8146a68cd91a892230cc400c80eb0ba2244430085ff1c8e15bc8f9c06b0d8147be3a78a0c9223530c48851e98d964a3a44ed2e91139479e13f839c9e1f0f3478751e5a496226a8e0cc350d9630228dcca2515162a6432886531fe241128dbca0b00c9468e6729276a2f72df45ec8c35181245c60e591658d9635bc93b514197e215ec2f350f98662239c90983f911563604a3e8b6382fe2d8a875c3c3077a06c487f4dd9a34650646ec4fb59f6a30d286bcc0118121fdc60245eb825e17ac861cbeb097a307a85fc427179942eea0c8fde913b0f3c44e50b78dca189430950979c2e046a832cf9d1b3202447c3505ba34247bc1df5045912e226c2a9903382ce4c5a816cdb3084e50e454c500d9f123e1a7eac49908a13f2e0db8f869eff187c7bf80ba9f3f19d490e4f7f9efe3e726c5cd8b00e13e7630f85cb22ca32c27bfc61f0b963dfc7c4c091036e36649a64f7f9f0e04342ff801b0d6e136205dc5cb0c024e0405d801b1e5b32c49fd86149e5713e426c481b915a206c6494f0989ca139c6214ef3863e28f45238c5312fe268c93e826702260d2a764c67d29313a0e9178c09182a19dc5fd4e338dc24d72715c8ab11520fec6494743a20a1d0c4024dd1a3160c8c4028cf38e8a276237fc3df0dfd328602f934898d7117422f830322e131664418885095531460348070902f358472a8217102e349c39b8a411c72156c19f83e713b2248484191169657084475487330ed116562ca85a10e5d2bee057817118b12986079837d0c724c3409b4a2f8b7e302a40ac40311d622aa083c10726ce4df43cc479d8c260424517477997fa48743ce87788ee70f7c2138e0102de42dc54846f39c2205ba376cbc316562eb236ec749102a1e0411a822d25ae159c0384195832a064c1b5454d97fa1534610435190ba2fe201fc3511d0600fa164c2c9059e120a112c6752681073e539822482c706440b181ce8a771ff43ff89208993005c009801514c10d4629d803f0dba13242e98d4d11923e245178ca10b3651e41a886730d8b189c73b40c1930a27dc060453b807e) (ReplayFast.packedGroup 6 0x189400f8890a5f726ac643897d134e358439a9289849238dc10e90a90a06336a739cbe3173e2e1c5e48be517da0c7c10e8249084e477c6da89a70fea266c73988aa802f2f8c5cf8bb5170e2f2400b8be482571e8c473812b02b52a066f786af15024a227e6c8e71f9a37ba533c7a326a64bec5338bbca5f71e8c9a98dd925f62fb45e38b7f0a9a2e646149359808a474297dca672776299c5d98bbb01f319dc07c4a678b7e3c446ec8c5d064e4bec33b8a66a6a7302c6008bdf17162dc45dc8bef157a300a9a7cc0117be2e2c5d18b7115522fba9a4cba30b7e2e829a0cb9b176e2ef45c18af717694ce6048808f10bd4c6e5e68421177103260648088a633232c0dc88c8a61b110c2415147982e451c5fe4a2f945e2ff2533cf111bb2274c43f8913135e450438b930d0d96299c601530d9e22263443f8a99135e32e2981c43128a138968e9899d1c4a36ea088c6770e0a070438185a708aa3b242df8ab315ea2cc44d38a97117a0b9c20c8c41052e2ebc8dc8a190bd2179c0678111095e0db41948900a6032e947508b9ca503237c94049fb8b060a0c4c489fb01021b54a1252fd919a110c01e52f183ba23e424352ef97261fdc5c752b1899e1e02911cc93080a4ac2900c1dd11de0dd42018d09090e100418b8d81192645ea780cb890a2e3c0267dccfb16dd38f63578e3c93730e944dc8656a2f7100c47888b295db03b457644f789f213da58bd2230ca5299e63b8b8a8c5f100c6c0882510da18bc58b433586660cd40444a119c2245ea46bcc9311ad1ba690088b08dbb299c404400d9422204c9088cd3001a062c36e40e781ce0222373c6e70dd14baea0791dea5d3106446552d1a426283203fc56f00fd1ba6374803c937327544dc48c7918e1264105833986720222965c7770c054b2608c811b0156037a95cc843108a00f2959d2131cd14a4648084b5120536d618f8eaf1b6a31da7dcc33107853a2e6448e4c999b3abc1248ef298bb0c9c7454661910218a63f6859b0fe1183e4298ccc859b198419882cd0c521d3c44385cb24261c5414d80f725220d7a166c33101260a6424c83bd05f639dc62e836306be15a489f88870c1e08e416687550c3e01bc7ee8aa10a8515a644085d50ba61fb43f985690a85183e0498331227e221c30a8239059a1d54307806f0a863f7262ec331093202f407b85cb0c3e2c7c89f8fb88c530cc4314835d06be2cdc1de83c30362317401e46298cc20cc49488b3705360d8c90988870eaa0224a5680bd077e4acc01e81b90c52022a959c09108a21bd48d7888d0c254a461de83c3230a06c473b803d0dea215c8d7888d0c26185c44085970fe5317605e817b01ee057430f86eb25c519861988fa507da0ddc59b835f077a40041e1843b007a02f40bd80f71cee05742e5861f0c2a3174330525d91ea40f45b987bd171a1eec5f08ba524ba2a845f88bff0b7e2bda92ec8f5207a2dcc3de8b8d174a08743dd8be1008a303c30f80bb25f612b422b5221a6ea36ca909c5d70baa02228e7c881235748ac1ab85ff0ade1802819c0ef031617fa7e6d32d11ce1adc90947798cea1de47e64d9597e22eec60783271cad17ae51b8a351432349c2f58d951555332e2df8a37146a286469389d724423d1c66584b9112e2aac3298b4d20650d0e3ed8a19131a32dc1a185eca30b0f0c1de81b108a145ee54c9276a2db2e8c5e68bff1b3a2dc2763c447088a00f2683c6cb1d8d03a6074808898fb497463e808899733c1c38bcc2917b62e64a5e8bc683c332e40f0402b8b7e04bc2f384b901aa033c01545d98bb2341a38ac29b0e2d13763a491ab10161c5456087eb0fda00f49da94590bb631f4a4f818909b9417e33d914f1ea53e3647c8f8c8e7f1cfc82f51398886110401e511d91c24ae2878d41118610eee037828f24560eea85bd2df26d141ee07986b10bfd419e9ff803c859b0b3411c503f8d962fc2808cbe10d962fb2803cc21181a1b2c6004e5d825e1a0472e5001887a0ef278bc43d0079362e2ed85d9011113ce30c861309e618fa045c1b91e2d0226044808a811b0dcc7e891cb1b15022e046808b00792a1e54390ba9b93052c3384ce7a66210f42414aa981ae087418f890d19ce2aa2021c8f5207a30a447a8b7f00862ff46e487bb0f7a35943d78bed17322ec405d8c21008a0924256821d08ad010e1938c29182e17740218c0b0b7e19dc3dd87af17da395c610484b97f21a0460348499096212401e4c5d9a6e14fc37585d30cd205fc3a78c5c83f726d45128a8b073e0e74328889f03f6125c2a982ad20293f9e6188c4518653c9e47291ce9e33238437188ce9def0ca419589050a524002688cd111db13bd607e8f189d5b16fc9434e918ade062c3604e29842e001467b834702e24042694c9d115092b9e37b86f50079288601b803924f90b9e45c82e7117923a61bf8d28911f260c4808141297d0ff67158c490d6a0ff445644a7915a1ad46ea40fb979a2e2c5708c00803f23a484c880d0d661ad4649869f11560b1c1608c65108a210c01e84a7003e21946f188e921321a7c357880d0d661ad44558c93058e0b046328843108a223c01e8d57255e3bdc0e99461035203ec8538a791de9129e2de86250dca42dc43281a91ded007e4748de3003e474c474880d21321acc35a869f1156324c16382c118ca210c4478a210fe2)) (q (ReplayFast.packedGroup 6 0x149c99443cb80062e0a095c9490231007e38683cb0e1a1ad4095801f0f761ef43d788e717e62f745c48bcb08d23ac45fe8ba125f65282386d43702551ad600f87a317ea34ac00f87a317ea0f2e09585cb1fc504ae00f87a311ce04ac1e5934b17e90f2e09588e726960f2a317c43118b90f2e09583cb003e20543de87af17e62edca07873518ba11a4632412b803e20543dd87a30f7a04ac3178fcd17ba2e245fa8b6f1742145ca078735008a0c7c386462f803e1eec3d187af0c5e3dfc5fa462fa3a604ac00f88150f761ef439a86b517ba2e245b78517281e18ba35ac7a30f761ebc7bf462f808a1c32095c01f0f761e8c3d78f7f17e5007e40a87bb0f461ef43d785dd003e11a4317812b242e355c8e98f1127ae274c4d38a4b122648d435a88a7056228ec9638f4e947710c463b8b87170228468138b648d6b50dc00f412b803e50dc09542979cae2e7a095c2970c5e007c40a87bb0f461ef43d782b10256474c18f8a3b1f4e2e7c33a929e82571ebc3de87a30f76205431782b1052e1cd423485dd114e04ac9a7801f11ce276435a8a4b0cea19dc7fe89ea852f18bc234812b0f5e401c14b46b58f5e1eec40a862f08d21ef42ee88a702564d3c4e99127122615ec35a86cb052d18be00f87bd0f5e239c31742b198320ac45f247178d6633f235ac5dd097a33ec5ef903b173d007e234801e8a1b106c62e401f82561eec00f8bc917be2fb42868b6d0d6a2f8480886770396481c38283cb14662ed46728d128d6b1ef43dd801f0f461ebc40a92171bc6005a286c7bb003e1e8c3d787bd102a239c28690f91ce514367588016803f239c00f850d1d6204ac1e587a30f7a17743dd87af11ce4d4a286c01f1bc6007c1e58dd90d6a143425e87a30f7a239c38b8b9918522f1c9ac8b7e8e2f1ad4473801f0a1a12f41e587a30f7a1c5c5c28bd317663ec45b54717803e0f2c09585dd0d6a239c3d1850d097a20543dd87bd0f5e299c908867501f2365235ac01f11ce3ac2286c3cb02561e8c3de87af184230645de8c0117a23f6c7088a9924ee378c60642b197522e4457b8b76803f1ebc3de87a30256284438b881511ce224c00f8ad31752306458a8bd3172230a4a86831f097a409410e86d50d9653c47128dbb079226d44cc852f073e314c39c81410a19007e3de87af1126007c5e88afd16722e145ce84bd04924a2485d82b0803f1ebc3de87a30256284438b86c7102a239c00f8ba7144e2e3c8038c210492485c3128427291238945de8891183626d41e48c5d070e42641ce87330d6a09e497688652572074c778401f8e6a20543de801f17622e04365842704922e9462e92171735007e3de8735097a1e8c40a87bb0f5e239c449831f19122abc5968b990da61b2c213887f13a62e344d789bb242e18941b494f111220f247f7801f27721394294896499130c7c12492fb297a477ca8c4a1198022e2c6018c0b179a2e8c18f824920e1205609587bb0f461ef43d788e710fa32242348a2f25ea4d749b39369102a16fc1248a11286e3ac45e6934920e34bec8ef4a11902a16fc3dd812b191211a43d187bd0f5e239c9a783cb26a520563d1812b19124da43dd93670f5e4d7423487bd11ce28445e588150a2e18be1bb84030c5e22aa508cbef25ea28bc43e92eb14224bec5f88de32691205664487bd0f4604ac9b4940f15861eec9b387af26ba4bd4473903d2192011413389791ac241c485588152691284650892eaa0e304ac6448bef160a2d043de92f50f5e4d7410e87a326d21eec9b3887d10f2224c6b0899b1d5e1da41a3834b097642ac15c80d31f4e2edc43e887920fa2484841824320e140fe81f8beea6d3300c2df8bf4a6cf2f7c2df8bdca6bb30042df8bf2a5eb2e2c2df8b88a1932dbc2df8b70991316f46958c891fc718e43d788e71d62224438b86c71962385408f85ff0c021adc89a4c8991ce1eec3d187af26963dfa632d2f517f90a5e38b87af174e289c14b846918410a5e3d787a318321ef45c7824918ca0da420c8431052e2ef2632c7af0f4630643de8b8f04923194606812b1802239c4d389ab19d6321c78e8c1b2192402481d8bf298cb485c6ab8bbd183610c47ef8c891c911c5e09587a30f7a1ebc47384690e2e2e9c5c78bd11802306461082492912109c8b38c1b1c2242644068a99115649dc460818b181a20b464986b305820b1c632471791ce1ebc3de87a30f7611a4739871717522f4c5c88c29204a3f8c5df450d884e4c847108c2d0c4a2244483838712861432812c7a30256300c90b8fcd181e4d945fa471791ce1ebc3de87a30f7611a4739889326ba4d9c38b8afd16722e1412490bb17660ac47e690248e2f11a49ae93670e6a1ef43d184690f761ebc449936917321c5ca5e8fcd0a9a54629b4c31f08d21ef447384271c4231dc07e93690c4a485c4488b83003e2e4c417930325262a642de8e9529aa18529b4c12b0f7a2e2c0019221170616fc7e68b88a6cf239c3d787bd0f461eec739812b17622e045d18b9d297a2e6c90b8fcd174a2e849b2c4bd01f14d7639a87a308d204ac3de88e7135638446438a9926ca2ec45d18b9d29da49dc7cb935d17494d9647387af0f7a1e8c3dd84691ce64d94944c9ab190e25f44d38d610e6a4a245c253659c222a6439a846902561ef447392fb17162e642139277118220bc5c68b9326bb) (ReplayFast.packedGroup 6 0x2d21e8c3d10ece1d9410b9290a04b1d443a994aca0474b7c2fd5017864e2414480892d2756479a808c4e10d8e3852803c0eb110d3ff684b85e89fdf42e48404ad581aa2b52444c8b511112bee0128afa9faf17547eb40a5814a4a5a6e8c73d1ba131d62ea8c7498b7054c62d4f01a42652aa747cd8b28c9083e199820e8ba3173478043bb866e0eea0afc15f242505764288e8e81d7173c0ae408981d602220a6c14d0111054e0a9808881c3038404440e581ca0222071c0e3011105660ac80888187030c04440bf817e02220aec5d1011102f605e8088815302a4044401b8036057200cc01902b9043600c810c9fcb185c30a86f70dea299a7f1c67727e5060e19c8daa82f3060c0bc87149adb35b461a4fd79fae18427e6c29905f9215e57394a50025110e46f91951192233442b844300253f1660a8bd903962df27d9c41b1a49083e116820e960f2c1c58f808882270924708897b04ce044c1b64fa7a75e2fd27cbd249182d053e0a780889eff184c30c862309f90ce619b83389eef188c7194f4581fa49f2671c73d14e6338a780c0ef0d4e17fa778c0510e4b172c3928eb09a0f19ec6834ecd863e1cd478144c9849225e44d38a4b152e09948f6950909924212761c24921513a6e4c992848b131cd4124889b15162a443ed8e95122a44b47268d7908be11742c481c91fc91bce37991669ce7023c8c24e25863e38926eac8ad07f631a468088a8915b22b435c8dd49c4b08744534d9599ea408a6c4c31f043a17f674285fc9a5b0c7c10e90da99f710fc2404ccf8c722242659c3df063e3b32392c37d0c5a48ec8df87251d95245e6c48346914f05bc1ef8f76905319dc65945db81e2471a2c8cf411c9e1b1c288c4e126990d9e5ce8427176105562e681550ce64b049c042f79c220da20aac5db003602440aa41d9888e00f20e9c3c309320a7a090d32b1a0220a490a411185ee096200bc11115621ef400f83670b96229c3c181110c5a16f447987af1122144400b8b99155e2bc45c08b2d172e2e14a428b8e802f172c2de801717962f245ce8bd1063e12f439a821d1d0a28f466d40178492174c3c185110baa484c2de801717622e9c9148427105631744168f9717363f0473c8cab00da4f842a140178f0614442e585bd063e076400b92b910ca074c66740178b7a172c3c18511063e07642ea801709fa299c08486e50c2d005e2de85cb0f06144418f81d924261b849f081211cf2005a0ecc2490f063c444ec89a7297a477ca13952a82431e0c28885cb0ba61754090861709fa1644049859f0e5e1c9c0ec86c300de15cc74d4121849203f4090927d08e24bec33a8c21183e2b3c5888b4d0bad14462ea911d0dc6144427e803d0212185a453cbf117c22e945e78c15171a0c7c1ef8f45213d0d9e3de801f21360d9c80b90750b96174c47987a30f5e2fd45e98be5184e30645698b51162a4ebc1ef84bd043a175c2978c291e221eae42086078dc623222ebc31f0ee50d9e5588110847b48bc9338e00822308f430385cb242607a42e985bd003e3a0c08885d706ce2f3c5b98bf117fe305470080d724cd0d9e0f4801f0bae3a0c1b38bcb16de2ff481f8ec317f50d9e0f4801f0bae3a0c1b387ab17b22df48e08d9c86cf2dfc5ed83671afa381a3d5c1e9003e175c3d586cb179a257c5b847ab803e07a42eb8e8322da1eac3d78cca8f57007c7418a1514322744545865128e64ef429087f51e4a1ebc48b45d79d062cc457a8ab3173a2d9c5d18ba517422e7c5d88baf0d964c0451b8a351432349c01583e1113511ee5c68af7181904463de823d0ba6172c00f8e830c0e484c2de87a30f5e229c9a78d2d022211ec3d586cb0bae2a6450c897b19962dbc5ee940f1e022fca665ce070bce33ec5ba45d79a5a229ca3f85d7117104469a784551d062d9c5d28ba1173e2e045d392a70d963d1c001824919d6332c088447b9f6611ec1ea934116d134b61588bf48f571ebc3d1925d1819175e4538477258e20bc9628b9315522de223dd1d3254e000c91e902e847b181c2e585d30bae175490988850b7a189464488f711220e0400f87a30f5e229c3d5847b09fa029436386e5007a34b48e98d95042208f4037854301ea3c449eb887f134e292c4d1923519822ea481a8b809b2b474c01e9213110a16f44408fc514ce4f5c7888a4b152e263491a89b508623174460823f25c2083c13c8554814b007c47b86250b96174c2eb8617014a06a4238872f0b6e21d49258dc688f7172c2e985d701221b842d9810d0c2e1cbc393859f08f6076c361857310ed1eae5be8bfb0f562faa696c29508760f1498583bc99131894638c7bd070e23cc4484ad5a1da1a0c63889468f572ebc5cb8af7183d181e2ea88e70f562b5446d86070c4a144437192f924ea135c9fe4607803e181a35acb7116da3cdc5ba46078b7a484c2e985cb11ce1eac56a88db18ca50143b786071b72322435a8b7718062fd45d4906d177d319637a92b695ab319437a8ad48d6b3a0c8e98c8928e62a2c5428a19133a53bc9c186b498cb319456a4c8997b22df45d78c1517f641dc5e24c658dee518c01e4a67a4264ccc2b44a3b90ae216401e47ab91b6239c3d583871122181c69648e791ce1bdc37a94690079239e46f8815919a110c22092b700791ad635a8bf68e1b1b2c7a046b596f2301481d8baa88d3))) (q (q (ReplayFast.packedGroup 6 0xe164498e2d070a187c87d8be71996340c4498e2d070a23d484f916d1e22370c86487f50f7a4bbc124831f207a337405d8045010e3e7486b80fd24fa01844d3821d1336276439f8b11169a3dbc2e3908a9997224c71683850d13187c7944385814a224c716909f22da432481d815b21ae1a046b48c1121f62f9c3448c1b070a33743de92ef008a332c4a389e9146a292c9d383eb1d924fac8384ccb912638b4665903b06ee45b40ad90d70b7e1a047888c82a1f7224c3dd8e2c8d131fdc5aa88031ad230444498e2d207645b40ad90d70b7e1a0405288f5213e370c86484bd1e8e1a2450a8a1b19d628644e889ed146a43ec3de86510e0627cc97785a7121e14b26b4c8931c5a4774665c8931c5a332c4738fb49997340c81d88931c5a45b40ad90d70b7e1a04052909f1e221ef497787bb17ce3d2c60d82131e8235a46654af78f762f9a052c8931c5a23d48b691c11f6a46e481d815b21ae1b2c34085bf182202943dd91dd17ce340c3de919525de2bdc66e51b9912647047da8e2d08aa427c8b68f1123fa304405286310fee200c3de8b1925de46e4903c31f043a13244ec85bd1d9947f64498e2d23823ed447a916d0fea1b2c86b903d0f76187c04391e79e5202ea8e0c89311ce38b28c4c7ff1e822a8c8c48e4e9ef31a1c7bc509fa2da427a8dfd15725bd3c362d98f0c9a8335044d551b9a3ba340a8cac4bd0f760e0c2df87bd00a247f406585ed143631ec7589356938b51a463289c49a730c7c69c84c4a2db224c3d18e2ca23b23847ad86e7119143e648a9254a1db211c63f50db82ae313a864c8010ffa306a855c6e10dca00f2786c8e31e1942a637786eb0079427e60c87f71845426e46d8002814b1e8c4498f1104263374052903b02b6435c9ae91dd1a06035c51385df9d0a285409740a5a3ba224c0528fb504261ef49778c191836289c12486310f7602ec7ce8f1d01fa0212052c6310426177c3dd86e3014a02ec83291350d5a3ce27a7c0451ff939be50c898d065200aa1c2c7a304271ef49778c190492224c716862d18322d345678b1118363d3c4cd8e6f07060e141be8bd128564bbc6818a2719c20d24a008a730426032c7da85bd007e435c9ae90830a7618042ff81610ade44d436090978dc638527a7c8931c5a3d3c737c8931c5a1ef47374f4f9496269c60c8f11070a0df47a78d03105a4b1c8b388db25d1001e34080069cdf224c71690971f6a236c73750979832224c716909702b64d7478892ef278e500447a8e4d14963ac451389d8a12f1e8c4498ccf11b623d43de94011f6941de18b92de99e70ca4679507584fa387a608cc11181941c68388c1b10060312838c7ff0fee0252608c7f7182140ee5fb87f717e52f9e5f387f717c5353e47a8eb09a0754a45d34cdd96f21fdc5ba4ccd999a06bc00c4ccd9a1a06bc00d4cad8c3613ec3084ca183aa4c325adc7030e0a15645ad4bc7816232b25e0c56f09b12efe6cb88391a9d2ef647692aa9773085c3b44bb7907233725dac6d5085622f2474c1dd11f223a25d9c28703f92e6e1088916970723d48094b69a5be1812574cb27011103d63d180f4956f18f46df429d83b648fa0f1cc7710f6393207ac7af01e904ae3a5808881eb1ef407a812b17762adc46e86e31a1e45f49a6412b970603d401f8bb9156e2ef414e8bb3003e236c5e2867b025618e46df8cb3173504ae07a803f1772007c5e2867b156e1eec5da829d17662e0c5b481cb008a172c30f812b0d8e1c1451b89490232046c07e80cb1f3a1802095cdb91962078c07e812b151522b64568ca124210a765df80f5156e018c5b488df177a2e0c00f8bc50c3e28246b28bc1173649fc3fb8ccc81eb1ef45c180f517722adc30f85cb177e2f1c5de8249053a1b1c365934d19622eec27080fd1af2292c5298ecd135e2e6c1b791db1bb10a765df8249156e187c2e58bc7177a0a7407e861509c235e45258c871d9a2a6c5cd8f291e0d0a765df8ab704921eec5da825d0c3e0a7447a903d1aca2da48e9927f27b50a765df8249178e37645db40f5956e187c00f8bc7177e1ef45c182490f760a7436386eb0dde4b547828bc115d253d407a930e976f346c7834ab7977e056c5dc903b178e41d45de8bb716d241c42df8735156e2cd457c9097003e47745e28bb30d0241dc44b92712212200449089031f9e2a648b48f0727861b546815097977e16fc39a90970d02007c5e25097a13e2e6a838cbbb0cee1b2c84b8455177e16fc39a8ab7166a2be484d8f7322d20b9c496801f1f9e2f1451b8a8b1bfa41c48dc909fa3a6532284dc6cb0cee16fc54c8a97153a3f3c4eb80671dba25548ad949d206a050a84bcbbb1766493c783507582b640ec5e38bb7177216fc5de8ab1176618b484b8bbb0cee49dc54c8a191e8e41d284bcbb3177e1cd455b8b3515f2007c4798bc51b7e4b945cd503b8f762ef40ad8bb9176e007c5e2868111b62ed425e85bf177e144c2f387f50fee28545e089d11b72210436388cb0ca2148459f903aa04f085c813918aa103162c16d8928a0fb0cd41b15077976e1a042df8a8b1432179c25e90758f762ed2838c4550d0216fc19e8ab7166a226c44b8a4110022f0498b817102ce17a450a89d122b61b1c6dc8bc70d9647745dd503b8dea1bdc96a45f18be208b407550358da24962003cceb000e04ba813c87910fa) (ReplayFast.packedGroup 6 0x14ba1abc35700a2010c4ae8bfd0e4a2e64614824917622ac45ed877908252a9e90e8f39145f047c7ce4413863e104c70080cb1516182c7088dc292bb1ebc5cc8c210bba0d5c00f8f97186a2fb402187a31852056c39a8c0b145e3d2c7a38bb114320df4545889b078e2a9a2a6cced2061010e4ae8043067a0d5c18f87af228d010e2a6895d17fa0d5c5d88aa1145e0ddc5f687af0f46308461480430e6a03d41f68aa68a9b25741ab8b99003e3e5c61a8b7f17b6305c5fe8bed008a1e8c614815b181628bc56a87af17fa2fb45b08ae3164a30842a680830e6a2f9a617c1cb023125763d7895c8757133c1d5495d8b96187c617895d269a18540db8f87100d25766178b9916fe172c30f8bed008a0d5c60b84e11a5e18040658e0d17b6072c08d894b0f462572706c61f0f46479a697c56f1e721e8c8324c2f99ba30bc33a911f243933762e5861f269a18540db8cdc985f1384617861f0f4644d405d4c2f803e30d461083570d121e8c6148da71a5e292c9158d27059a2904617435797321eec00f88f3186a38343d1863118523a1c77886890b961ebc4488bdb20f6308439a8f3519f213846818da722260d5c52580f5059a084c57b4f358b6e3cd2743cb99176238343d78c21043a1e8c61486310f762fb47438b7f01760114256824908ad3a1e70685cb0f4630a43d78c210e6a2e6410e87bb17da18c400f8c3511e6404c5ed83df1d9a14bc4bc8a4b1d86140c6d34e0d8f4638345d8815b145e30a43dd8b990f5e30842a6821d0e6a3a1c66d4e0d97fa007c61a815b18161a045178c2911e61eec5f68b9916c22b8c5928eb123ba1ebc5bf8bdb1842153402287350a262b545f3cbe7100238327cfc0e50bfd3dc66418a4a9edf0b043f74f6583aa339a79ac6ad232d3b260d880189d170cc43ab91cf01120d8a737c01f1869166e3f687f10b36150a6e1cf651f39364e044835e870b172c30f8f39070a180247fc0d711fd35a62df8a729ac740e46894d438ea21d4c0444a618c62476a2edc37d0c7229842ed4d3d8ee21802624c2630fc610646c98c7c96a32f4c58a8b5115a6543471248a38c4a175494b86150dca4cea413c3d509891dfe30f8625154248ba374c83f0fd917c626182351a7a18041af84cf0669130e1b084c306c9098e2e695230fc614e440786a30ce2098c0ac44c39106130c19a44098be208ae6808409045517c62f886e9189203cc20586030efe133c83e46e9904e1ba46a1812b8e9a04aa413c5f10c061ba626a952c84571ae46808c49046a08ac1b1888325620cd2115cd01046a1ae462485f9045504860908331104e340435288a3046a1ba41b1822b8f0208ac0954827866217c46c88c49104e03cc66492cb110d25a633d89689a9b2324465844515cd076637381d89677392c59d8f009a07172c31291368f231e4427c8335110d33e62e58625252e18543728cdd9f0e4cec26c8600999748ac1664cbf863e109c8258c4a988f1d3c83c4c1b830e0f0246bc40511ad23765ec8c27172e1cd474594bc8c0f237431286070dc6213c4268865007a1cbc0d58d4c8c0f23743034c11a67613f25bcc1d500792d566028bf716f241b45d5402b8d0200aa48fca8b15323dcc48f41d983b2233257bcd611a4e1d9444b84ad1f3d084e4498e2d04262bda42bc46505fe21da252c42b1ee10e162b792408427224c0438e2c818b10ac2524087810e187c3de8cbe810f224c1c295130426021c86b84ff213e1ef49778cbf0b963044062887d16aa0f8c42b8fb509b603d4a5e841b027a446a42bc3852a2a412c44d40c589fe224c04390d7042632fc608909f25de09241c2951319ba45b478880c510ae0f8c0e28c4709b63ed4a8a91e49823172c8b686750cf63ce490e8c1120ca3e747e5929696ab32fc1098cdd25de01148b68893070a544c04390d7213e3c4443e85c50b8e2d547da84db01ea106c8898d2509c2425c6084b55a13e4bbc12483852a2645b4864940123be1fdc4d58b1916aa25f46a48266818b224c84f92ef04920e14a89821319ba021c86b916d1e22432442b8c1b1006311c26d8fb51056545441d8839018a1b540808d1b1b65311e07a8c4718b9215e65f916d25de224c04390d7070a544c84f8f111b861fdc5888b4d28023ed426d80f51e6a52f41e7832722263844808904289b7236c26d8c6510ad32fe1098cdd25de011444983852a26427c04390d722da3c446e190c9207616fc3408ad5197e306c5888b4d0ffe14ec48e8be7095e332c8868a4a9997224c04390d720761a0484f8dc30b7e084c66e90c925de01141c2951315aa32fc5a6916d1e222c4460d87ff1cde289471b8e4d271a139c3e390710ca2067432b4be797ce449a65fc7f7100612f472b8b1916aa24745f3c5e706520cac50d88fd13da243a109c893010e435c27f83852a2645b4109862d17ce340c3de8dbf1de2236c479903b1f6a4d946084be7a13e45b4109862d070a544c7888be7095a12f43b1903b19c2172c3de8601133e4bbc065897d197e140c7614be7870a544c1ef916d04263c44297821d0f7a4bba043c7f522da056c0438c11112600fc7da83852a26427c6658a391b864324a8a8be7154622ec4e58b1916aa20ec92a89ce810f021c6b14ccb95322f9e3de8385112600fc7da95151d2a384484f916d02b6187c2e98f1125de092471b8cf906dd)) (q (ReplayFast.packedGroup 6 0x54bc64b935483b308740ec801f11de40245fc8dd3013e16fc1f98bc306420f1c2fe41d9803e1cd43d28c24813f007c603409d8d263fa2011c053004600d4630405380a62cb43de8b588137207467e8e3c81331ab48af409591c244747ad884d03b101de095860280eb0534038405580ae0152039c6750ae63b8c0534057942e089c075405581e2285c117936080a72d645ae809d167223d468c809b00a62cc43dd8b3d00aa458c256903d1c1a2ca45a0815b01ae2d146e58e17025d01564f8897f0131014e039807500aa01dc02980571a32412404e8b390f762cf447a87af012a027c19889c5166a3ac43448b6116522af45a0409f9a32027459c88f51aca0ddc44991dd0d121dfc5a48b4102b6027c5a285bf0bd5027604e94032a820f3c59a842709b62d8204ec9cb12f60266039807500aa01dc02980571a32412404e80992a093a3e26385fa9b8703f40644b5d803e2d7268cc7a316b1340e1608c9299bf131c3004b2b8c0612b45954cc1866a0232017c02f0e091c8e0ea872325724fd25a6c37525e1212e14983c28dd30dcc6d240fb909603ec61980fb163a1ba40138b4d1366349c1ea820711360adc2af8e8f086215540f68cc104ba08748d687cd0dd2009c693820707aa226c2af82b7169a24744258321067a337c4ec800321223462660cd27040e0f5444d855f0dd20adc0138b4d124203ec58e83211982340c6e189d89d1f266c7b54dc38dd2349c10382b707aa226c2af8b4d004e24944c4892112e224244ab89b30642088c71c94bf0172051403d819b1b853a1e68686189a331bec88b4d039a4e0f5444d8687040e157c5a689b3064234646814dc3a2a61552681ccc113b1337e5a68d2707aa081c44d86870a76157c5a689b307aa0c846818d1913b1212e69383d5113619d466f803f01f6266c1908dc31095340e3a287ff1a0539be5f98681180137267e380ea9b77238442786e71199369e109889e98872c7456d8c4288e7238446791391e1a16cc18b847325be1cb2220c8cb119211043734d3d8e9251ba681c9b320c21f346814d198c92420c0f694289a0740541d14cdf807e03ec69383d519af3f6444d4a2b94122f4207dc0fb0f5e349c103821313660f2c1ea889b0cea28aa660c2b726e6369a515c8db0f76210446584190aaa09e43ba921c81f703ec021496f910234f21a6cc7704924e8a07dc0fb069a431c07d834d13361ef45778b84869b0d341e587a311e618c45a689b313360f5419087bd202633041a480cb223225bc57787af1802335c5888a2b1cb5335e39f87af183128ae4cd8349015a05940658cd72116152c3d788f320261eec6818cdc92df266c1ea83210692330466b8b4d1366349c5b28af117222e2c72d8431019a1cfc2aa82a903da405447e868512de227c4008222869b266c1ea834d0f5e303464e821d0f7a2e321a6c7af069925ce3de8078869b349c1ea889b040e157c7bd8b4d13660c8410987c5069a2b3c8d6843115050d3669383d519be0d34374821d0f7a2e2a374c99b19810d36693820704260f5444d86750796266c19086e9220e0d32374cd27040e0f5444d8675079617348c687c50abe3dec66f8b4d13660c8401382170ebe2494484898912ae52fc09c866d0d8e10c47fb85550172454c03d814487972a841e5469787aa0c841a48cc1067a2bbc844851687971e8c1e59093079641fc69383d515550f2e69383d511260f2c5698bf5162a300c7d39369113e1fdc4008803169a26cc4cd83d5064240148c587390ebe4054a5f866b25750f2e1ea83210e6a27641e58bef0d2e1ef497a46979336358410e8d1906990f2e2df899b07aa0cf43de8517193903ee1908d271c02312c3fa89b30842155413c86970eb6084c4b9899b15c24fa40b4855f150622d45a6833d072203ec32087bd155e445c37d83ca81f7349c7008c4b0fea26cc210855504f21a5c3ad82130dd24fa422a87bd0eb6266c190833d072203ec6e48dba92e7115469383d50bba2aac4b9815b0dd31d3c374497393361ef407d46979a4e38044d9842127d205a4625855f06422a0c5a6899b07aa224c66b8349124a299440287c504261e6c34b85dd0bc2056c7fa8fa68d2f349c6258321136610845418e010abe2d349f481691336335c4928a65100a33042aa87cd12e607b4111825d00ba28ac6938e01136610849f481691896157c190807913b21bec3248696969b2d644cd8cc10f7a2cb410e87af1699372639a864913b1370e1a480cb1dcd369e3af9150890b0c4447c81dd25e2121402f93789a5f01bc03586c280871ef40214ced86720f0a668cd8b1d1e413433840418f4e0102640c88524d2484a610c3d3297d305e76d8cd5036e0432184c0eb0c3a4e24322860116160134044807109de0c22605cd2724dd2ff63668fe28b0f13ac2c085870ca12fb6441831d19012f9e6c5818b030e37242a080c897b705b40b8811a976303943004b99803a1d5c2cd4b7f8ffa46224aec2cb030e01c23bcd509107610a4668472590024914a47456d838a0f8c8f2452f8672221a281c5cb23560b32021c7bb00850c262b6851e85af0b5c4008803124224944cb830907be45d400889048827133c0c1435781e217c2021ce6f0f460144021895d17fa1c945d88b990b9618b45f68c2906ae308410e87351d9a2ac44bc8a4b17b63b0c6d383df0a06) (ReplayFast.packedGroup 6 0x6e40db865f17ce0aea38fc5cd01221bbc38f4e39986238e460e4be782ae0efc8d085391f7a2f9c038429f803a023c2e6930f053e0aec30191d50a6a4cb40c39331082d316e469818318b540566c581590ce140465108e84a0131ffc3fe891c9ff3196432a8b5d0cfa24827f8c03d1a3a0bcc1074fef845a460a7f4c1c903864ec448e4fe3a21249c448e4d5f9abe34227e7c31f15322a5c54e8e111a4e3b748b5896911362d6421b8f75049a389a7e5c29100e13b3676689a69f8f2cdc3f64ddb87ba376a7b1cf6317e9078e65d8c5303c50abe1578cde82db05b406a8ffc9beb28945458a990ca619446ef8df49a3305bc7088d189f8723f448e4fb5803e2faa7d3c4bd196e1d9415b8dd29f33001c54b4f979496321c6938a9b24e22ed4753c929123939be737877296032c0460c4c43a44e46122f5c21d1ac2349c4cd8ea7069624840668904806b00d42f5405380a6310a7b5c0532359001e01a8053000d2dfe0298b7e95ff00d40298afe96b700d40298b5a85af00d402982d69e6b00d4903491f806a014c48f4f0f806a014c80b446980a600d423443d180a600d41e84f0980a600d484044c9806a1322712c053006a3892379c03500a61bca453c053006a229a2ebc03500a6175a2c4c053006a16224fdc03500a627ea77bc053006a3bda771c0531e1d3ace0298035252138a60298e289c7b00d40298f0883f700d402981fa805700d4029802a95f700d40298afa9c5f00d402991bc9c2f00d4029929a8dff00d402986fe98d700d40298c6a9beb014c822481780a600d440b450b806a014c2854163806a014c0b14dd380a652e229dc0530a75372e01a805326d5359601a901c939f00d402989ce9a9300d47e74d19806a014ca3d4873806a21ca0d1c053006a068a67dc053006a38ba4e0c053138122de0298035116d337e01a9084999b00d40298f98998b00d48ec423b806a014c11d451b80a600d428d4c39806a014c61c4cb980a600d4a854c9580a600d464a402d80a600b264bc053006a4eaa642c03500a640520b7c053006a05ba630c0352209315e01a805323f1312601a8053214504ee029803502753106029931696c3014c98a4585806a014c2c24b5d806a420a5acc035209d2d4601a80531a912d2601a805318ad15f601a857c968b00d402991729683014c01a919c967b014c7e14b39806a439a59ac03521212cc6029908c965b014c01a8fee9653014c01a9028964b014c01a90c08dfb00d402986fc839b00d40e64301806a014c1804b21806a3fc258ec03500a63fe2005c0350015241e01a8906920300d44804b1980a600d48214b15806a014c8234905806a241247ec03511f92c4601a8053188124b601a8053125924a602980351251242e01a80531215248e01a80531245020601a8053010124260298908924b014c492405d80a60172490c0531241240e0298902923b014c48e4b0d806a014c6fa4b0980a63212582c053006a2e7c5f58abf170e175c5e4477380a600d45d38a27159e2f445c78773183d2c065d48b9116a2309a57ec3ed20012be660e8c250e6a2af246ec8dd183d2af655e8c2495eb21b417e4af1a5be3b9a55ecbc317ae469c5ca4a21864e2f0a4f8cbd11caa2f52447cc331786309460e87351fed1f066728c5319710dee19a837a8263074408481308f7310ec1e0443f999a1852131c8e3007e0dd41f683311a2e10fc13187b903a2006c00c837b81c60d7a131c3ed19f500e631b803880770e741d2816721c900e68da8335110a03c466f4035963a00d43d18b14806b2c7401a873520a500de46588c927f22b9a01ac035111e52da01ad4b714422c4452889ef163a098c01a803b15ea00dc3e0837b160234848748b04806f2bd4a5b8a5315e22c744d7897f007200d401b89f09443294c4d7897f163a00e401a8037111e2bd43db8af113e3099c108836d06de0c9c07a8fa515fa109c26d8b24810b02143c549c58c3a41ca131cb1d04c6236c3d78b1111ea2bf45928039007651046bc426391b62c943d78b11007200ec57a88f511e62bf45868263105e2c646bc8b25007200dc5298c87135e2a6c4e2837115f127164e292130ba651fc3658b08938b0cc43c1913f110e1d544e29277161127160ad8c4902b202243518dcd261d098e00f8b210e6a1e0c01c803b0f1e292c6438a9b1dda22ec45c80f508321b1c3658b090ba6056c8c382631631223e52989af14411dfe029867b1ea6226c32886530572154c0b391ac8bfb1d343a58bb08bd70ca49d9414f9b16053c06443f3984e3e9c6bb41d985360a4c0a981490a6e01c203fc80d003e23bc6628bad00fe17ac1f981d9115517ae40688ef115620fc406874f0fd623bc64b8cfc80ff20344778cc5003e30744548cd319fa1ecc2b3807e87e7007c40688ef17d222ac00f88ef20122fe425e8c250e6a20346628bad07e62f0c6e98321013e16fc2fe85eb06323a145ca8a3d1d6517f600f83f3178633f46e9809f11de40245fc85bf101a33145d68321097a309439a85b72436449a2f5c053003e0fcc5e18cfd1ba6027c477900917f216fc4068cc5175a0c842a583c7184a12f439a87c515b62c742f5943f186620b48028e8510fe292c51e89bb176e1e1c3c4876909ca07ac10f9015111e1bf41cf41d9803e1ec460e81d90f7e2e522f5c40519fa0fcc477880d1082)))) (q (q (q (ReplayFast.packedGroup 6 0x111c07a87bd0f5e23722f1c8e70f46309c5ec88db17d6181c64f88cb1a9a1bdc20c80f50f7a1ebc5cb8b5f183e26b497d8735129a2ebc8898eb109c22df47e29017008a046c8d38bfb0bc647425d1c74b0baa2832199c33324d12e664c18b10971716942ba4b7181a203647e14ac792524022326d263229a2a2c326898c94c33c4494342a186ea0a82511d2cf09fa167c3f544f589ea3ad2507c2bf1a01273e35c8d808bfb22042fe47b5910217fa2c4c0eb0bfd096e12d8dfb108a1fb20d7c1a7035e04d216bcc0704cb1ef45c587af1802007c604826517460b5c5e6858921ae2a4a2c4c7bd171609945d182d7179a1ebc600821d003e302418f8ce10f4626646018c530f690b5e473807284cb01cc4738bcd04ca03d43d18c03003e302403988db0c0e2ffc3de8b8b013e3ac45b8426589b601ca04fcd8514f501ce03980f500861ef45c587af18022b1c04f8c0904ca2f3498d82d71746087419088a685af0b5c5ff87bd04ca1eec5e688f300e603d45c587af18022adc3d18c030e6a16245f79113201a13843568cf88b130b5c5ff87a311e62adc3de87bb00e61ebc2ee935284cb0b5c5ff826523ba2e8a132d06f00e603d404f8c0907aa1ef45c587af1802115418d804280e7010c04f8c0900e62e8c6fb826508aa0f1c0398ba3013e302402187bd17161ebc60087a318060c6e10e831f068e3c8c4cd8803099109960398ba30f7a2e2c3d78c0104ca1fd418d84191b6a41ba18dc043013e30240398ba31bee0b5c5ff88f30b1209947c281db10da120a132c043013e30240398ba31bee16243de87af063609944e7843b05323682132c043013e30240398ba31bee0b5c5ff88f30b124ae441f843d03aa300c24182ff04c9273e3d787bd0b1201cc021809f18122e8c6fb831b05ae2ffc479876905fe41bc132c07317461ef45c5831f05ae2ffc3d78c01043a1cd4124826512f2358405a89d919b62fbc2de84ad0c62408a3b4d3f50b6616dc7b2803c863701bc18b82931732511a039c5890f5e1ef43b4837d059a010c3b487af0f7a0b5c5ff85890bb642fc1be809f18122f346008b8b078e0fd41fb922b11e61e8c7c285b7180618948cb882b00e6159c416831b05321fba3b4c2d717fe23cc7d145eb86620d7c1ae8b371f7239cc07b817b0032006c07145db86620ddc1f68fa529ca2984511458985ae2ffc2c48ba30bb647745e645db980a010c4e7906e8b1330143d78c01013e30243de8b8b260e28f465d80430f463c7460142d78df61ef416b80f50006021c5f786fb0f7a16245b886390bb5162602187af1802027c60487a318060b5c07a87bd17162b1c2c48bcd282a551c3bc80210d9e1b4434786911d4d1626043868917dd0b5e0438bef0b120b5c3448ba285af021c5f787bb17be1ef45c588f520262dc402287af1802027c6048ac7043a17ac3ed897b133a283c133826b155a0b5c757906e8bd7021c5f788f520262dc43de8b8b0f5e300410e87bb17be011422a809f18122b1c545918d1ef6380c481899119fe25e46b08a0f0bd61da42568e0c8bd721ec39d85ea8b13010c04f8c090b122e8c6fbcbcd0f5e30043de8b8b158e42fc7124589979a1eec02187a31806273c2c48c04939f1ef45c587af1bee30022c4c3310f5e021c5f78b1f0b9614bc59380890709021e04f80431812177437d8e830f5e30043de8b8b158e021c5e690bf0bae2e8c3d18c030e6a526c3bc882b2a9a20bc41c8589180a273c1e383cf07c62a6454b80f5124228647088067059a24e463b93211c5e043c06d887d0bd9021e60485dd0f7a1ebc60087bb11ea2f7c81e934f0f46300c9a9808307da0b34043500da43a403479c5045a5b622ea2bec9030af92dfe9c68b7e98b3316419c440b866247d20c4c18908160d7a411c823116511a613f827b08d123ae4759012a01b40347ce50438122023c27e801d04b53e267c48f9ca07715bc81cd13519b940a679c921d0196545c7ce501d8d221c1280bc5cb0c3e337426d861500de50340868f871bce391a3dac24918ee477c20c87b500852a961e78aa48bb73ca43dd80510bb53dbe4f9891c9e373dbc9694ebb81e234044528b1a9d331bd49614e6d8492197a219c5cb086537c649490a499a301bc8f94be786664f2258dc37927152b8e04485fe86af03c41ab935f01d52b5e771839e95a7133c19c4a898d6e208c268953080af221402b488d98261b1c3658e6d180d219e07883790466130a32fd2771d32477a0b1c16308bd11f6079812b24e601c2167c881266e03aa15dc1b71bcd0a7e5718ad3105e2b5a0aac2270dd101062e6808f02ae197c00e815500820cc458d81b9036a37c45448ebb0d4637342fa86168083055432f801d02ae173402086a5057637c46688535053e4cb4858404182aa055c04780410b9a42a475d934c808305540208157011e17348548df11d7619d401f886701fa30c45eb8bad1bf23c6a0aac65f0b9a094c2a0875505764c3c1499493059e4752020c1570b9a2f9c3778ebb008206a430c4041887a436c0ab86ef1be21a8c2508a89057a2f9c04885cd0ce63bac1f7865f003a06ec673847d0246055444680410719048e091811f0c012f9e21e865f02ae17342a082bb25b24c3c14984a08e3f084c44b465f82ae197c6f883391512468438f81b50b9a44fc06485f50c25197e38f83390b9a) (ReplayFast.packedGroup 6 0x23cc303804306ce1ebc45d8a991d2a1ad437ec6250edd1ad6479863d0f46470c5d4922929d915ee3d7802d0c0e010c17c863d0af62e9c5ce88f30f46470c5d492e110562e022bdc02d05f218f43d782130f76224c2ee8607008623cc3d191c302b63c444448e6f04ca0c7c79b42f9991200b214bc63d2005096618f8ee88223095c12c811105f239e20f3c80b0e924b4414d8cc70fda0be412c4087805200942f6402d8f76021c14b87bd11b61e8c01f8265005a136c75880f50d6a28246dc8841235e2b9c4658419280e0bbc17989950fea14b40f3857b16ed079e19385bf0bba09240f38c5d1a4a1cd45e846b5810e136c07a87a3007e09942df802d0d161ebc7888213251915ee6928bd28a5b2d947d98b8489730c9c4bc897714e6314c92f42978f5e0a5a1c4c4db01e90a5e14b87a3010e00fc13285bf005a1a2c1c4831f09710e2646d803f04ca1ccc7888a091b7221043638ae71a9a00dc46582f307121fd43f9889f0a42453a25cc087007e09942df802d0d1626347428a8b142a380426d80f507aa227c10984b91e8e28aa25cc21314121eec5e442978f46021c01f82650b7e00b43458ba9174e136c3dd91d3052d11ee3458a99152e2a7450c8edd1a6211ea043c7af010d11de05681650285021e3dd80870f5209943d1802d00861b2c2df84550d1611dc54c8a971432349c4eb88970e3e226c32886530aa61f140b382b90dfa3d1c55f8be5124a1cd44e1898d1fee0c7c1f44477805a010c36585bf0d1622f445c8ddf083220b407a8477142a28644e88a8b0ca2194c44b852d0e3d11de021802d0d96377c07a88b9105a22f420c85bf0d1611dc25c8a251516194432988970a5b226c29081390fea0f1c62a44b9805a1a2c02186cb117211dc3e28f7305ce16fc2bd8be3183212e451c85e7162212bc4fa89ff0a5a194482f89d5100a2a3c15c889a8af73dcc36582e70b7e3d1c55f8be50e6a28e42bd447788ee3d1c9e3445992a62c42043c02d0f7611643d4808688b31ad4021868b0b7e1b2c55a88731e8e28546758a1913a228d454586530e0a225c44d8191057222f4173845915762d62439d27717911ad63d486b504c91ea62ee8aa08d6b1a2c0218a971a4e1c7c3e2889b112e0ae44eb8a99143216fc36586510ca6154c0b386fd1e8e2f2494786b501e91bf65678f6a8d6b17743458043152e349c365864111360f1c54e8edd153228647a38bc907be3a845cf8b6d0f7a17aa1c9ca971a4e226c54c8391072635dc71890628bd70df42f5457b9a9224b223dc7050396001a1e5cce513a21ea211ec73507be0f945c2831f043a27642644065aa421c7a016c7bb00ca2ac40164065805a08f45d285dd16e62f8456587af0f461ef4606857b02b6303c5c68265245e1cd402285bf2282319c2898a151436084410a880113da3e94032890f01ea21cc501423d847a17745508264847b16fc3d78b7317c21ef423d402d8bba2f3c35a8ba5005a323455085dd047a0992016c6b5174a177401688db0f4618b48e184db01ea30b41e589a6805b010c31686b5002e2e945e78acb084e0c7ca2a86f3114e32fc016875f181e1e6c60646b58f5e0cf45e785dd0f46056c6078265245e1ad40218c0d17c21cd439285bf0bba15ec56591410a26319c72b8a151432200c0f78ce5151645a45da92711fc6374c3bc89288d6b2f8460685bf0bba15ec56588db0f7a2e347588b73228201142898a1b15aa200440189ed00ba46da317c6cb1ade377a0f3cb6f16ea1cd435a41818302079a2f1ca11170d143e3e987d50a4e14a4291827f050209ec1cb8e85142a143c48186832409143e37e8b110daa4a4a1cbc32f072e240446086d51621140e2df88fe88af007c0394377920a2612039c7bb00e50bb60a983be81f32a5c4eb8a9914321a0c2f481650ca501ce07c862d01f218941768aa10f5e307c5f582ed17f61ef45cb8b7d15522ebc86185e3186a01cc4888e8306ee3d1c50d8c7b0f4623d46138a4f1f6208446d28bc481f31e8c5e682ed17f6178c0ad80730b7e1ebc60f8c270e6a115c61a90c304ba092407c862f279503e62f182ed02b601cc3d78bfb218630d46df88f511e62f6407c8c1488af1ebc1768bfb21862fac60f85e316fa140c5ec8d6d0f46309c0ad873500e616fc56f832b179a0114124845713ce2b545a8867f0bce144c50d85590a1d279e48784e513ce32ec71b4bcd8f7a2e5a56fc7af05da2fec8618beb17be178c0ad80730b7e307c6138735186a2b7c5e689d91cae3a1406a89a70cfe28f48ef8c7704963e9a5efc2ed17f6035c18f8bcc8a07140c5f54bcd8bc60bb45fd87af183e309c0ad873518de01ca281c2ed17f61ebc60f87bd1e522e5c5548bae85db1eec3de87af17be187c2f187a3201a356417686ad19f2138447988911ada309c60f8735186a2e5c1248c2f179a0c9c5e285031c6e512452992dd135e1b1c807836e9ab340ec7064c2f8f46309c1248bdf201a1ebc60f87350bc630d45ec82ed23be1ab44d58cf9190e30262708e36980f315c48e4c058afe37c2600cbe701112ffe02e8a0a97bf1ef45c187a3179a1eec7784bcd97b22e5c61382490bc630d43d78c1f175e025c3dd92fb17d52d7e18f8ecd18ed239e7098d5924b523761788f508bc71eec2f148cd808a30ba2f1c8db11ce1e8c2f1882d109a213c01e8ae7119a)) (q (ReplayFast.packedGroup 6 0x30c30c476f866a2c1a3accad317d91c066ac900c8dfb28dc5458a991bfa1c0c44b889b1642156462046b99a4e275c93645f3849231dc02289a7135626cc4be8c87073e0e74134938d027e09ec66f455595b62eb41ea889f15162a144c689b10b8a171c1cf8555027e0a04787451d931a2c621c5c38b0a3916ee98e90d08a3b383c4278ae7083912a667492088717340416582c1058e273c35c934b0dfa322c01f84d70716210478d92ed095237721c5cc2b0832273c5e18bd709ae147401e927503723be41c58c250e7a2f0c62e8abd047e1efca6086210b96184a1c5c5bd0c32184c310861d0be60e2c027925720861e0413b87c28a3b10645d693790b761efc3d887a50a3a2e5460e9149184a2d7c2de91a68dfb4c9499146b5888e111401e884d101a32442cc87ef075222aa33fcc651eb600f457394a48c7b35a45fc45e3849a108c1b441ab8b6616dc47c812d239634240d581db1a3a314212cc25908ad175642c8ae686fb306400b8bf5199e37041be8b9119662ea22c8c31f22ed15ee3f18c7c8a9b148c33f865086ff0dfc7c744fd8c4e457a25ed41b19250fce18c8f3a87af07247604393864a050a1c4c03d0df2184c7c38e770bfe1804748849886cf1a3c40d4343802e2f2c30f801717961ef45c283430f5e2f4410e836713e2291c4d18aef07110d9e46d87af17a22f4c42088cb0832172c5af43438f7a0d0a1aaca4b152e16421a1cbd300862e1400b8bcb0f5e2f4439a831b07ca3cd212cc7bb03be18c447988910c0e010c19e8c710b96096433a8aa684b33804693825885f306fc2158e7085b7109c70b8d19019616f42ff41df8c0e010c00b8bcb15862fd40ef87b7281e0b1621386f283bf1ef400b860717e6056c5f781df0d0a1a1c0218bf517960f7c561833d1712145c3dd87792a8e2f74484891d12760ac454c899d168a2d0a158cbb522d224a20efc01717ea2f2c30380431c022a2c70880170f7a5282086c90513ed024601a8a0680cb1d4c3a880e315d500b6055836a802f1ebc016801711e62adc3d187bb00ca2204312826503be043404886e524ae4a5a132c8810c2a184c370925683bf005c01687a30c0e23cc31281df00ca220c44085dd02b6099455b87bd0f76224c0218e77058a0ac4049808f24ae3e1c99d861106c61d6436383c715562a1467287c1117a0a6438042b18c4a23cc0d485b305610b164798625156e39dc3d187bd04ae2244441815b0c0e0d5459b8239078601ac1628d2f0896465c43285b305fa0ac692b803d11464ab20efc01723ba00b2032c017005a477403286250059019603287bb002e00b447987bd0f462adc303804303be16dc2d9803d031e0ac43ed82db05f2332c78894011c0a222217cc02d0c0e010c2ee87a302b609940ef85b700ca16cc01e818f05620b6c22d8d271c221b9443586810b7e1eec07a8dd9064e2984193836b20d603f42ea8a230c2d0b6e00b802d0f4617740ad82650d0216fc4798ab70f7a084c66580f505b62a5c6938f1320c50b6e01686071bb2010c6a893c301ea00b43d1860700860be441d82db05c22a945e942f984261f1415887bd0f46242c536883d1c2217740ad82650b7e03d47ed873520350ac600b802d0f46181c2ee815b04ca1a044798ab70f7a224c0218a8b1532116c555871f078e0ae416680f51bb20fcc83193c3079e0f646a8880110762aec75341df80ca005c01687a311e62adc3dd81a983be0244372872f035229e49fe41df807a1b840ef4065802e00b447987a30bba056c1328681156e181c021808f00ca20b495c871f150a339445c86c70c4a477443281de80cb005c01691dd011e024c2ee8017005a1e8c0ad82650d0223cc55b87bb0c0e010c312806524260ac436392971822184a158c02d0c0e005c02182b1141a3c1a158c5dd02b6099434085bf002e2a5c4eb8653141a0e4c07a4065811e024c00e810d09fa185430b8a670d8e019211ec7ed254621da0b6c03d0b661b8495f4087897a3b4a00bc02d002e23dc14b87a904ca1a042df87bb0f5e1ef40b68a8b0fb6286417c8087047a381c5ba423d8b7e1cd411e40878d0216fc0438ba7173e2d9c5c0873b0562433a17cc6810b7e286404387db131a289c18f8329173e2d9c5c08cb70563086c015416d8f5e005c22a87bb005a1ef43d482f90722099434085bf0c0e010c22d8aab05720d0c3d182b115662e9c5cf8b6717022004022816d13810ac638f87c524de0d9c18f898d1d0a262c43f8a99147a285464389af23da178c1588d83165239321b3cacf144e3dac2ae912686871ea4132845b15560ae43d786810e3e1f142df87bb0f7a1e8c91482b124de1cd43a08acf17c62dd45c78f6b005615742ac854c85f3099434085bf0f7603d48e982f91932226c22d8ab3174e2e7c5b38b8107b20f5c40084bd008a2494893875d132e1d7c4bc8cfe85f3474c07a87bb005a181c0218a8b1bd238444c690410f0a08f63d182b0802f00b447986fd005a23cc00b87af0f76224c2ee8607008618f43d191c302b62c0473782650e6a16fc340823d11362c1454584bd0685005e016860700862e743dd87af174e2acc2bd85dd0df623cc1b3882d05f218f43d191c302b62ea49148b8104ca4d24aa3877910721a048d380170e4a03d47cb8e37227e138494b86150d8e4abc79f92a505321d547324367805a) (ReplayFast.packedGroup 6 0x18b46f340138082004c2e5913f017e047c091814d0309048e2e5861f161601ac0368755098e133c24e849b19ba4a2c30a86110ba203bc9b08fd70212168437c411f817e172c89f80410026047c038859d0246060c0c2c3390fca14ba0c1c5cb227e02fc08f80710b3a187c020882d163e1d5426585370662487462c84f518da4a2c72586751a02138427784f9007a042465886c70baa06b402188b90f7a2a640288e95026a0e0c3b98d7b1601048e05e8b1f0eaa14dc869411f817e172c89f861f00260a4c08f85fb1e720e144418339093a524a08fc0130b96187c05f818507f60a4c037811f2342220c19c949318be196c25186c10c2a184445181230e22224208fc0130b96187c05f818507de0fec1fa829300de44fc1d78b1f1b56060c08f418585260ef41e088830672524c62f84a3087d02fe2e5861f0082004c3ee8af307823e140358fff14ed01060098e7901d602fc149829900820b5c1c4888306620ce41d6861f07521fd41d980711616131c267849b0c2a18447eb8cdd036e42ac02180ef0866061433a8d01215612b403987bd1562419c5808a8b0ee61cd4a1643b38ae615c21d4c7eb187a14dc5858070830b4d141d984cb187a0ea403885ff030a21b423a43b38bf62c3c2b985670fd50ea62658c3d00e223d44368efc8713004c73c80bf05262c7c803874f07122ad430f878520190e260098389077e39e407580bf0526062c038859d017e004c73c829307120efc0c580710ade401c3a780eb163e2ba407285f50f7602ea1c4c0bf002639e40758b1f0526053405e859d00e1010614c8293008225d4987803d0b3245e480a83b924d502fe0098e79017e060c441948b0671060e58f8159078902fe0098e79017e060c1c2cb1f017a0f120c1c183017e004c73c80eb11060cc419c87f3093a17ec31c8e4b225e306a0c1c0bf00263ffc1a28f851cf236843f6922b265a4cc44418755017a416a05fc183017e0d162b985670fdd02fe00981831ffe02fc9988f851b41060e0098e7901d617fc301863508261dd205fc0711582004c038830b1cf203ac44187550e923e0c05f811f8b261b0205fc7b50c0618d43ba4013823e004c1db83b5163e02fc0758159017a05340d888c71f0a1fbc0c181d98a863d742b3860283074f842cc8c9e823f004c1da80bf200e2c7c0ac80eb1b56053468680bd268a216c30f8f39070a167471986c08027004c05fc5cb227d004e05f81d901d6119c0c18b1f0eaa0ecc30f844d118e1fcc24e84a30a7a48745858601269a185459d80130df21c4408f88908027111c222801283070ce4075852f03061fa41e183451baa4cb4452856524390d1630f833901d614bc0c187e90786119c05f81d9071229d42228ae7259e18420c1c0eb0a5e060c1a28447088a00f41d488c508d652b4658446b9d320e121d4c34508d635321a2c46b01d614bc19c846727c20e241a28d010bee00f40da90a701d220646f283a90fdd17de179849918d21fba1c4c46727c203ac0c18339017e07642c985f70c3e11341c445f7867203ac0728ab5019233440da84171fa9164e075863118e21eec55a9111176111ae233844d118d119e2fb859308d6119c69045f790b62c7c3aa853d0766210c3f9459390b603ac19c81830a5e0f0c14987df0fd2164c3dd83848b3b187c403459381d252b40388cb10b2616742fb85f51e0117de2ba85f71e0102fe1988b1f10c60fb42278715017e2ba2431c5cb06622c7c89f8a0d1df62ba406481b510c6231c51d82930752391a51dcfb90fde4bfc91548c7947643fa431c7e91f7248ac2b385650c0507662e6913f118e173442d8fad0a7e1a8c987867326620a4c0ec83c31106218a463c5cd227e010401f845121fe231c33885410a5e2ad43a787bb2019231e2e6930f1c8214bc463874f00be3f7432e861f0c221eec75c44178316105a55ac0eb0c723e7a559c95112392ac67a98899174a0f7c5e7435595ee0d52553cf8100e12a96190813f131a4a8253cc1c30856117a538c0f5178529b60218c3294c314a42918fc2862b0c5416843498aae1c1448e817307ba0d22527c903169d292640587490fda1ec43f5858f273d02be3ab8a70805b02bc016477782561ddca7b4a2b99d635842f385ef10f2170c06d893b12120ad415c876a944f03c49f6496b801625aa511c74b25610436086852a9423235433f49ff916236841498d008d6b210446a86b51195279e1928904939f478c57348d991b2478c6b992fc93870fb4198836306be0dcc11c49118eae1d543f485990b2e3a1c7dc48e398ae313240ac8e3102a2b9c42791cc902b238c40a440391de100c6af488b8cea1c7a444c4031f211986909829b0cc121ce10992628f0b03ac747878490d703ac747820a8de70c9c1e78a491fa60e7411f888a801f0f7c379831f001d166ea69859a83b30bec0dc85a1007901d614c829303b200f429992cd00e9216e21d8f1690b30c641b9847e88832004481431391ca3c9c189844110b600f22c4c0eb1a6a082a1adc22706b6162201cc1dd0c66026476591cb1f3600e4028483d86324bc240dc425162120167b4832906d105c60b889c08f83186c3718d0f22fa18423b0c4b70ec200d474247a9985200fc601478581d617ec2ff84d101d201c2105c0eb15c5030e5ab88d10fda0ecc2e587ed0fd63e541058eb9099e))) (q (q (ReplayFast.packedGroup 6 0x40ea00bc2010f762f7400b8fb484031eec10087a3010a2f92100c09f00861a2404f88f5002603d45cf8201013e34841c080788403027c00980f508ae477447b91d3173e348421880fb0702269c5c38c770f462f920f3c7350792106c71088e7134e07244cd89d90e7e171c6b241e1990a06da0efc03f05ad06de7fc86790ca9048e30882bb0c2902fe3ea84690fa501964418064813f1e8c3de87bb0f5e007c0398017017e004c07a809f17962fc45c4815b17ea3d9ca6e409f803e01cc02880bf002603d409186d7013e2f4c6078b77036e3ecc3d441b78396004c07a91290042272c33a8949205106b63678ebc813f02fc042809e824702fc0098123175202149534123817e004c07a812321363482091c01301ea007c03980fb152e269c1a18387017244ac33a8a6d010a236c1be40bf8f7a115c00b80bf1796048c5d087a304b1048e05f8457002e2e245e5812316de004c07a83cf0c0e010c2108ac30f461ebc0ad8bf517e60b5c892882b0492551c7088839150e272c54c8801176a31aa091c8f3156d02fe4798d210f7a1ebc3dd87a30b96004c07a84570c0e010c3128327086241ac05c8d270cea1ab4a398ef119f213846bb801301ea0c9c69d9063170a1cd41248d4118ed027e00980f50086027c7788002813f007c00980f5064e172c30f843120d6349c8068675165e004c07a8431064e027c5e78bc9170a092463b80451c4e26ac4d6883b107225f476e826704d240d4157409f803e01cc0098d3b01e902160428a0903590216042809e8173187c2e585ff243a28bc806409f802603d401f82d70c0e0c9c2ee801f11b61ebc0398f110246084c3de8b8517262e345578b87171e106c1e78fb30a5a19ec69d91e50c9a540c8a68ef10a3a2a2c0e484b101722e044ce8d64810b02fc04f86c719624d3407e84e10492004c07a83270f5e3c4404240bf813e1b1c22181ac813f027c05f81ad8c0e36e446d8841235e292446585cb0c3e2b9c17982ef0eea26545858f84817f282404fc45704ba181c00980f5013e02fc5b980631de230b45d280fb134d02fe00980f5021e403433a80bf297a0f3c4d387af1a4e369a05fc607021e2f3c3d78700813f027c12e80bf0f5e236c091834316d63bc45ce40bf802603d401f82d7297a269c9b187af0425027e30f8249007e0b5c00980f5021e027c0d281ad008a02fc5ea8d8f175602ec07d8f9d134e3d120d6c61f002603d41938bc91b1e02ec5cf8f9d01f63bd205fc1ad201a092412e803f05ae004c07a80bf10621ebc494892d1ab2263c55d8bd121e625e425c8d6116ba08544f840bf8c0e224c01f900d19a2092412e801301ea0c9c9f28a5312fe26bc134836d18ee0bfc07e8419196202fc573801d04ae0a8c42782fc835b004c07a832705a620cc2168ae70a220d320d2c32703820404217813f06da38440d241a9808a43ca0c2c2011e6104a609481e082f72e6414140138f46004c3d787bd09b6010c0bd94010f7a004c26d80430f4606b4a9b817b036e2f4c6118835106e543400f87af16020a7c03981a90c3e172c1098f1115ee269c4e48a9720d64c84182933506561b1c658934d01fa0dbc0c28c7b151a225c33a8f39243a48ec079906525c639dc268886b089a0eec03841858ece1d9412f846323d607d40c241b78f7a004c26d80430f4606b4a9b817b03521ebc00f807304263c4441782492a4e2bdc4d38a9706de4064a8841ad82f606a400987af003e01cc10984db00861e8c78881ad036e0d545ea41b7835a007c03981a90c3e004c3d782130f46136c02187bd1e22109c41594cd1b7a22ec5348aaf0cea2a6454b8551243a0b6c3ed8d2714ae12b444c91090faa1dac0ba81ed1ba506b600f807302f606a400987af04261e8c26d80431e22543445d8af7152d05ee0d488f502f506a600987af003e01cc10980170f46136c02187bd1e222a841048bef15862fdc5fa8b8917e6341c72694ff17e2292c8ee8817174105ee3dd87af0f46048e81e8700817f187c2e58f2c80c3187c2e5859d20721802020c01708ad004e3d787bd08ae005c00990870082115c00b801317122fcc30380430f0623cc03081df17961eec5d0882b156e20b4166862519960fdc40785b7232e21dc0d482eb068901860208457002e181c021801311e62fcc5c4940f158611542ed87bb17420a5c28b8bdd063e0c6c5b783e707ca01147798ec300c225dc0808cbb16522cca020c01315420b5c3e28391003e01cc741801715862fc409184551efa2e24020940f0f5e2fcc0bd87351742145c18f9283008640fc18d83e707ca13246b08d2713361cfc4ec8cdb1c06171c48e805d130223f44ee895b1c5213041438fcf05cd01060098aa1003e01cc00b812317ea02fc021903f17e20b5c41f8041015e51fc3fa9363152d02fe42892808083004c00f8073002e2fd47be8041011e09543a792130a5e20fc9bd40418e9e007c03980170026048c7be8aa11412484c443852f09f202fc020809320cd05ee00f8073002e004c0918f7d15420cc41f68fa5089e2cdc7dc83bd15fa03dc0bd801b1d92038a0c2ceb31621048e26d8122830724dc0824123803e01cc00b801315423a0c5e58043207e36cc54b8d271c022e8444d83c70f46048c3de8013154217ac166412386624f340f3411f91ba3a241e040bf910a1be4020c6110c32) (ReplayFast.packedGroup 6 0x1c0c6a48a3685831cd472b8f490652374a15dc013066200fc7ec8c1305ae2a2c5478a191dba06d41e381d917f23d1c7508be916f6095e278862b0c2107660098c13144e17920dac01315162864198845523ca072c5bd83790f7e2fa47a38bf9142e010c90c862106b5022e01f82d715ce095c14c90d9078e1fbc09c889b0a4234a432a40418026097c10481a3108200fc16b808b0126023c533943d0082234436381b5053236843f687ef078e220c3aa852121b204e405e81d91d0619544ea8a8f113630c20dac15d043208240d1803f002630c47ec80c380262f0c9238b948083004c045809304be2104047943d14ce057410c84550412068c01b803f083211149fc8b3f0eaa150c2b19379118a1f0c28a8f3f0081022e009815d0432115401b884115ce234404580c31d8e00f40da87c30a2a16f4157c01315f1030e009815d006e13c43e1408b8026210457388c902ba097c10481a30432115401b88710f86022c0578ae711a2106401f92751fca18ac020408b80261f0c57388d10832115401f92130a2a1844045862b0c3a079401e8e830d76168c29e8d0d295a1124009853d0a66304c6188c1d172a2dec0e58cb323ca2eb41e389110185057612f884102ba02bc56e8c7f26da1e9c12a8e74853f2acc0a1415d84be21043a787ed02ba0bc410291c882bb004c12f815d0e9e08240d18219006e00fc16b87a51cea1e9c2518c31183a2f0c7ec8be9172a34ec5458a19133a3d1c5708bf9175a0cd45ab425f84be21a456c425f8026097c7c281610fea08240d18219006e210401f82d7053e304c6188c1d178630947ec8297079e1cd45458a851522267470889b1122a2884904901108362e542df8259073a2fe49c487bf04f21dd214fc25f0fea08240d182190026115401f82d7053e3c7c6ff93bf26c6272453d8bc2854717fc301861d1fe50a7e0098c1318622f0c6928b7a852f498c7a98bba84bf21a433f4259802617142e385bf10fa2b6c22a9467175a32cc6708d65042e087c0e58b5d1d35095e57388c51ebd0866009881517ad082642086b511aa203484c8e61043210141048cfc8433235484c8219101a1ad4420803f0316103416382c10b764bb43aa8ddd2621086640688d50d6a21046d788ab242242d4104c8cb0ace4b4a100c5210ca90696021938e806f00dc0d1c8e10f55030e0c6859a806f004c3a488411016068c01f8c13034a2dec40a803717ae23540e58c311fb21e6c3d98b9501861b1c5738705053228dc90f8bc28187004c42081a510161d243f587b10f363ae446880c328ba18fc8108611088e198453341f987be079e8f291f11d8106963d880130e9221044058c13034609e401f8815006e2f5c46a8c311fb206945738299178628843cd841b079e0e743d989b5243e2e520d2c7491082202c3f588d1034a501c5388447015e00f4909853d0b2e3cfc30c41a58026210446888150722135c6478c3117ae0f3c1938419007e0b5c5f4810f15b6226c5458a85143226c41ce82790ad2068c60e87751e8e2fe431093890c262eb407e81e7196630943d38b948347202c69e415b802600fc69380fb14e2025466b4121898e12aa07acd270e3d03860098c3118563074a33950281770c9453040b986720bb203ac7ed00ea1faa052c0e1019102863aa8e410de1027e6c581b9036a19cc0fc80c8810b362c8548d370b6a1d540ac407380262b6c5e18c2b028204f4530406187ea0a2c7dc4043a71215bc5138a17201648ac97b404194e20b5c0098c1317ae2dec6928c30803f0fe40904017864e46c2009c09f00c21a2404f80611a9e010400b8085013e018419e8455002603d45618bf116de007c3d787bd0f4601cc7b18bf31712056c5fa922f0142010c81f8ebd0dfa1f6c74a8e45225a5424a35801301ea440c0d18903117a2c4454e8edd2069028640a809e810b027c8ee80618f460182031c9cf11b101863d78061007e056c3de801301ea0214031869b00050216030815b0f7a00fc00980f50c62000a031c06102b6173400b84ff002617fca7985fa80c30b5c02080610df6018c5d080850d8e1b2c3648a6d01422fcc04f8a09002603d400f80731d060f5405291810f7a227c6bf86968143027c50493e317ee237c00980f506422fd400b84550f6e46045c48b6f003e01cca0780fb07aa17cc525878908324642042c04100c21bec0318ba117ea027c00980f501422fcc00f80731d060f540428a090426227c54587db1d5e1ef45c440858082018c5d0808500c10286020806100c62fd422b8ba105ae005c04f8455002603d407d897913d2292c0428a0923021edc5aa8b6f171201141f5940f27d6069413482670432337a042c01301ea1bec4b9804280c7018437d806300860b5c04f801301ea02144758073221e1ef495340858026018437d806300860b5c30f801709fe03d405d900d1f3a3e242b7933b09b21edc00f8073221e4a9a031c61f002e13fc04f8063017640343d7903a80c3010400b84ff01722fc46078061010a29b2030c0611706027a030c01301ea10c430f80a1174a005c27f809f017640347ce85f901fa01841b587b7134e26ac07d8c8700e64d144f540b98082080405c8bf4840302e4020801301ea115c5d083d50c0e010c04f84550f5e1ef45f9831b171102e6312809f11ee005c27f8d21202602e405d86ad0756)) (q (ReplayFast.packedGroup 6 0x762224c421089215ce54b8d1288930c844d989d7073a512c58682810b8a321220ec75b05761fd446a841d01ce34ac6f783551cbd10760ec81df0cee1d6c2df81a3057623543fd87f90e6e3554224882d109e211c426809f007a1bdc40a867f083a06d453882ff08322764893887f131a395c52584b7137628946bd8f4d0b0e321456b89e08893235422486c7119111260ec81df0cee16fc46a87fb0ff21cdc6aa87f5102a3534465931914e211242b49379146a41622b8ca71065a01ca2b4c9d70ad214a4328456993ae27648ad832d190908c611883148ac7275c6798a730656298404545558d0216fc35c454d8b7e46ec555454986424f42032c74700c9110e193844283f721ec0fd43a98eaa0ea2000c3230001022e43e808a8a8f1d547454075815e01d21f5c88307d50eb637083ac8a8701ac30445418c821b0229fc6410d8514e632086bc8033190400c401b8c82006a29bc6410d7514d632085468a6719042a1452d8c82152216bc67105ad147633682d68a2f3b3c16b415982b20b5a28ac65d05ad144635182d689eb1a9c16b44f38d560b5a26ec66305ad052e0a582d682a3054416b415782ae0b5a26dc6a505ad135e29a82d689a31aa416b44c98dde0b5a25cc6df05ad12a636d82d6893b1b6416b449b8d420b5a23dc69f05ad11d634e82d688d71a6c16b44698a7e0b5a233c6eb05ad115e2a082d6889f14e416b444d9b160b5a223c5d305ad11162e682d6888721f477b43a98b9e0ea221fc4271a3110be00488ae8003000471442e98c560ba21e8d1b307a110b633d91e881f316fc07c441791da2a02209c7f71439029690980a4881b16fc2a64025804a2dc2202d0011ce50fee4789222805300a471743eb8e8e2baa013c0271ba50f5e0378dcc80730dd401c43bb8e9a3fc21dcc75126f50ed61988afc875f239465043ad8b9632b21d5c74f0c1d0e9e3a78854871f172c4e2438d8d6e45ba107c74d041d0e2e33482d6871319bc16b4193832607321c3c67305ad0e1679f8c62814b3cfc052438384962cd21c0c3c92969004e009910a86fb004c254436d802615521aac01307150d46009863c869b004c4464345802638e21a1c01320210cde009949085ff004c51042fd802613ca029c01300a50bc6009888e85df004c8a442ed802643c2175c0131fcd0b3600986ec858f004c1a842c18026217215dc0131c590ace009920884e7004c6fc42718026519a12fc01329ad0966009945684af004c9d64253802628fa10cc0131bd90826009838e83cb004c5ca41d98026304a0dac01317ad068e0098c2a831b004c1c6415d802623ea0adc0131861053e0098be8822b004c31f40e780262fe206fc013175902860098b7a813f004c61240858026307202fc0130f8501060098c1318622fe4345803714da115402086c70d960b5c2e9805f105a4ae4878827102ae1064339866d014e14e43f38ed7074e519a02fc013006e11546098c3117f2010453686cb05ae174c36886cf0d8e1a2c56d808515162a145488a19133a38444d8891500be2f0c8788421079e027c06f81390ce619b405085391dae07a4038816101ce2c441708a210739039e4a98b39028a02b42f440df80262f0c510839e8143004c5368bc30842174c61884551a6e19cc2ec866d0a720cd476b807101ce053c956803d08961bca04fc01318622f0c1e7803714da108460986cb165a2eb202fc5d301be017c63e80a1013e3b5c20b85d906720efa02fc757015e3f0414d8337158205441e1805f0565027e63e80a11dae105c2ec8339013d037e2e983310af61f8c76b80a10ce614e4a91922b013d02860a880a102b1027e69b84990bb2027c01e40858026304c01b8a6d0d960b5c3638c3117f21a2c56d8e011a76226c5d68a7107c20cc42bd87e309ba3b5c60e8e0319720b4c042803d04e2055c129809e808300dc5368db300262fe4345804115b61f1454b8a9d08f6349c76e82d71c02225c44d8ea10e060f842ac8f6b14561d6c7778350816f129417389288117194432b819d016d01061f183d6807f03ac044820b1782180201bc013008209740ae82090346086422a8037007e0b5c6098c31183a3f640459467175a056c4e4801308aa519c44d8a8b133a2eb4612873515b60c7c75b898d042e087c12c8b5d03923a6a045c013007e068c1048c311fb200dc60e8c130082086442082d701162f0c69d83cf15162a145488a19136224543df8be91e8e2fe4510841b14f60e745bd82790eea4e22045c0130082097c10c84550412068c420803f015e31fc092921301161b1c4688ec701be2fa427892c30b6231d412b86190d76168c0f294ad1a1a14cc038922b0319037e009884101161b1c0ae88d108320cf401f81a3041230c47ec8c25006e30746098adb0082097410c82d701be0f8c1f0811517f216fc04188010581045600982091862086401f82d7006e068c0208c13183a3f64420825f015e484c04586c711a2106406f83c706622c7c574827281bf06d444d408b8026210410480370346086412f8c31007e3f6433f83310116057405788d11d8e1064909833d184a30746098adb0082097416b82bb1136225c45083c707c620044908939058e17745838b1f15d2289c0ec891101522dec51b87ef01be072c4a483b71b860452163c01315b624842bb873518262fe42df82c1149e) (ReplayFast.packedGroup 6 0x956244873707721e9c11f825503ca31741698b130b86014a230c44717ce06d421085dd03b23554443875108c20bf486a861901c60b1c06481390a2e4db41698b1112520e847718b31131e396c89389b513662ce470889c926424f62230c447110e1d445f38f3f1a1a409428e833709e6134485a8f2100e104ee0d1875b0576107403d8449027611822c9c4c908ce00f22c3c421036a15ce4778535915622a42688cfc8a33036450c899d0bda1d8c335413b94da1fec3fc87371aaa10c409d80df0a3214d43e4929311822cd454c891d133a42e229ac51901be10c439b8d550a6a230441a88370f4e079410e857307a633643354573920624745888b35131a21fc4da89af21960e9229aca99152e30dc4d9806711fa0e741e9891c870310c41c881b507023c1a28cc0df08621cdc14082170f4e07941208b031fbd04ee3fd87f90e6e1fd409d82811fee001421881d91aaa16fc5a98ddf036a2a5c54e89b31dba0e741d283c7116219d47f48704827710c43fa8519106a20dc3e48ff71aaa170c2e08b35120a24745a9813b036a0f3473d451983b2355494988c1166a2a745a9891d1dba44840da44618fea068c3fc87fb0eb60aec20e807b089229b439b81d91aaa027c009930308622a6454b8a9f25263a544d989150a6a0cf45a981b5105615cc28c8b39166a264448e83cd039211841ce4519850214622b9cf4d198914d639b9303153230dc4ce843125262a7c3fd87f91aaa037c29a8b35004a24741e983928a6b1cdc14082170a33092c49844cb8d1a4812224c39105fd01ee3ad82bb01ce34ac03d439993760e9203ec2ff252901ee3ad82bb01ce068c20e8a6d0ff61fe43fa81b500f6111426d88b1078e01f453884210996146430185ff08920e6228cca6d036a29c421081a3013e2a8c54f8915078e11140ec84ef09c617ec31085188997136c45884450eb6132c0c384ef09c617ec29a851d247e15c63108619225e13e4600453594e20f1c0da8a6d03b21b1c31080a1294e3c1a28cca31014113be1c594a305ad138e8268eeb29ce1472265ca6d036a136c45883c7088a180c2ff844914e210841cc44498a323afa1ccc4db088a0b5c1a68139263e22f203ec4db11620f1c0d18d91265a01f407280a0872b348c1c9ce7d01bd0d4e31b8d5a81cb136c22281b514da1cdc3ad81d91aaa18841c684330bf6053c75f84cb07160d340728467099200f416981e1013e3d0454f8ebd04e624541d0845e83c31d4c83c407d836a09cc0ec810f09b611145368fa1138e339445e86c7069a14742b2912f1d4501ee0da875b0576039c0d1841d14da1fec3fc81d90fea1b2c0f0839500fa10a445f8a9d1dba01ec1c98ea105a600f453686cb036a10a445f80e7153e245454c899d14e2068c39b80a1053e36441fc833106a6340415f84048727076453686cb036a10a445f8a9f122a2a7476e8a99133a29c439b81210142039c53693e1053e36441fc833106a6283c91b429f8d9606d46aa80df244200046ed827d96ba2482090c1b51d42076203dca6d0d9610a445f8a9714ae275c54c8a710346355433a867d1b22242449080df12ae19f439b807b0c8e463c05d898c80f701ec3ec827d16ba06dc1c9898c80fb0e543ad82bb01ce078453881d9083a29b436581b503461fec3fc87371aaa1fd41cc852711722a6454b899d14ae1f6403e86750cfa22c46c88925078e037c4c48283064607b41a3407d83461b2c45c8a9713ae149c03e8a711aaa194432a81210b8e072414f41218346149c2bb86cb11724d6c54b85a713ae295c0a786510caa1f642de813904f20e3499685350786220c19c84ef02410e661ca8398874307240e18ea687331d6c15d81d9083a29b436581b503461fec3fc8d550fea0e646b88b5a87331b2c0da8d550cea19f44588903078e2c4421581c31cb222fa1cac75b0576076420e8a6d0d9606d40d187fb0ff235543fa8835106e1f1c1ca83990742195433a867d117a22c44818a9f078e2c4448a8a788743076436589d728850e663e38a6d106e20d40ec86cb036a35542158c57123a19f432a89d7146a2d6a1cac1a30f8e10745368837106a1d6c15d80e703c229c43fd87f904e6076453686cb036a35543fa88bd15322a5c54e8a9f129226744eb8edd122a0e546c8867516b50e5636581b51aaa037c6ed8395124a240c0e58fa1132e2c4423183c703320c1c45888cd0cea08ea1cac6cb0002376c481892116222d7453c8e630ca107860ec841d14da06d42b9841d14da06d4210839103b21b2c3ad82bb03461fec3fc87371aaa1fd44d989d70b0e07843e785970ae219d432588b1078e0e820f0c41d14da06d421081d90d9635540d187f90ff6161c45f8a9914ae275c4d983910eb60aec39b87f50fb2164c13f82810cea19f40f081b71162240c244813f07320e54588844909c615dc85a814f0a5a2a222c3c9d713661b2c41a88370f921f1c2c3867d12062c4409f865910fa0e922b8c6530ae24a4a2cbc87d0c9e0e922c9c7d90ca20a042e281e08b0f20d441b87c70caa04fc09e8ea688c3118413f83068af7275c4d9913d027a2b22271c7f90ff624844818737073a0e7c3e7827f050204fc6428b5d162212c42718966889329b40da8a7108421fec3fc873703b2355406f8321089215ec4d9839d28961f2432492928af729b40da8a710ae6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6120bbc31f01be0064042807b06ea3cbc0f2817701ce21f443d81d90346056c345826314da3dc417b417785fe01eca7c813b863e037a03dc31d003202143fa82ff063e037c1f6813b00f619d41348359045a0614075817686b31fd400c808505fe0c7c06f813b00f608ac134831d28fa15043fa8019010a0bfc18f80df027601ec134867507da01bc2b782cf1d4a05dc53e42698a2213d403882351cfe0a3c66481c79446022203dc13b0032021417f831f01be3cbc0f283ed06560ca40508455063a07640d18d550fea36440ad87ff00f6077c2228a6d04d2071c348900911fa12241ac83bf05ae14742cc885a86b305440ac874d045a3f241478e7e84d3077c536844503b21b443678e69013e09243d882f7029e294c643804512fe2a6c1348aa305b2337a0e3c1a30ffa006418f8327063a02140ec8d551cd2027c0098f41188a2a746208edd038e407203dc81503460064042845505fe0c7c06f813b0fea36440ad81d90cf61ff4193831d1aaa29b436585cb1cd201ec0098c4502ce310217bc79b05ed04ee07381d9063e037c17f87f506b236440ad868b0032021479781e507da115418e8461027611641b1818502ef04e403dc31d03b220547348a6d002601ea09dc0e703b20c7c06f87f51b22056c34581a30ffa1ffc00c832b06520c9c050831d010a35540ef8a6d1cd2027c00982490276051c36386d10d9e2a8c28e843702ed1186223831f01be0fb4640845981ce07640ad868b01be115443e8d55019603dc2f48d17143229b420ec6cb0df90d6618f80df0fea0d645a98537088d0d6600c808505fe0c7c06f8f2f03ca0fb422a87f506b22d4c0ad43598cea039c00c831f01be0cac194832701420c7404281d90346355444987ff0ffa14dc0ef8a6d1cd2027c009824902761b4436781471546106421b8d4b02ef014c07b8489066605620a3c87d15322a5c50c8e951a4e17a42f38d5d1136122c57d413b8ffa3d046228a9d18823b74a4e40ad8a420e2a03dc87d0d962c5c45c40198fea1d6c15d813b14e21184056831f0031006e19e81b51aaa22ec2528d51117a145c0c4883707421b2c48e89531662146406c83dd028e05dc4e440198fea068c3fc87fb0eb60aec20e807b027602b413981b514e229b406f8d910036006430680cb0fea364433a887d0bba07647408a99154649dc030809e831322ec41b8142803329c406f83f9063a068c39b8359011e061400c817f027219d40da8a6d03b2062403884d10d96489493b4189836a29b4185822f08a20b4c0c4401982fe0064114823989a201c20c4c32b065205fc10886750eb617740ec8d55047201bc29c8159091200d44808a071242050c0e48a99153a1f6c76e8cb7005d006e09d8a710eb60aec3fa8d910cea0fe420e807b015a09cc2ee831d06ba0d7c0c4808f030a03dc22c807109a2006c00c80e2830b3ee424c818488b30cac194831d06be0d740da8a6d03b2355415f8229230a038c169848912024f4c0a142f79e3a027a0a1c4a51aa22c42047c08f030a1012060c01b09a1008e21584291b3a008c36586cf08b2051a011c0d7039610ac2148d9d1c0e3ff43678a1f00460f7449340ad8eb60aec03d81a3083a29b43fa80ad013e050c2b9807b0b2e107453680ad0026027c09d81a30eb60aec3fd87f903b21fd406086cf11822a6454b8e1114ae0da453681d90d9e17042e18013013e29c40d18d5504962cd4482891d130a1a348cf8c9b0af211840da81c926b503062e085c30e6e050c3fd81d91aaa166c36888c1152e295c17b824b120a030217bc1d90da2230417b8a988b3735545b094451c91165e20e8a6d015a027c3ad82bb0276068c39b87f5131a2a645518a6d14e211842c3c427036911864778f568287076436585bf205502b609d807b0346107423081d90b7e1cdc8a186770b7e29b436587fb0ff21cdc6aa85e9131a28948ad81651212255c2df898d144a2a64328915b0f8e02b40a1819b118111863ad82bb027629c403d85dd083a1fd403084610ae715cc1394061888e36441988be7110e13cc268875100e205641eb806101c640942c982fc88c31d6c03d82bb083a29b40d187fb0ff207643fa80df08c2272c54c85730a3306d406f8d551176354428b88370742520448e4517894a315c45d44618ff61fe439b81d91aaa1e94230868d123a26744c685e119ee2cd2230c75b0bba0b1c0a78a190fb6355464a8217219d0f4e3d381e4873317740ec80a105fa03f44d0413b8eb601ec0d1841d14da0aec3fd87f90e6e07646aa87f5089204ec36386cb0da21b3c23080df0b0e165c4ce85170a322c4413f898d0e6e170c2e083d300ba24244fe89571c3e05141cc8a5c87a717042e1873707a619ac1ce8217136e002c52d89fd1c3d14664ce8b311206146433582171671145e4ce8737106e263461b85c30a2d165e06f8447034635544da8a590b360e742cb83d3180d166e06f81d90346355413f828116222ce4598890301b20f4c6784597874a1f6409c8521070d145e6aa8b1100a6240c10b866a88c329b40ec86cf0da21b2c22481a30e6e35545a981b50842095404f801315462a6454b898d186e26cc52b85c308c209fc140805288c30e7470f83cd1edd095653681b50842076436584470d9e1b4436387370eb62f9c230833509f2186407e8255105a22ec54c8e1124b5) (ReplayFast.packedGroup 6 0x1f6470f852113fa0e2c02e82691ef6037a0bdc2df02f505a639e85c912d625b44fc824320ae3c1452586d10d9e295c83a8b108047027c39e81d90e1a2a6474a81771c9a079200fcd2b003700640d180070036008c03d809f002606d470e8a9f122a2a7454b8a5713662a64708801f014103062e59054803f06d404288b503b23554139801f14e252f40f2886701be42748b38e211bb60f242f19255217a02cc125845d073a1f3c3d880c1060e053c2ac898f1c7a24a4367858c803f22d4139873d02b606d404281d91aaa1fd400f80df1bb6495463b80c103ca152c856932d04f222c41188d0080f700643cd80848047006c0ad8019010a001c0ec81a300f6037c00f8a71061206d421081cb1ce22a8c1e68a9d00463b74735407b836a076445a816900f609cc7d0407b8036056c00c808500f606d40ec81cb1aaa1fd413182e90ab2136c36580c926b505a60b48a7103460064042801b036a07640e58d550fea272c4e6899d1dba161c1158e6b04c508ae0e58e71013e172c3ac8e6882d3068c00c8085036a07640e58421079239c4184407b836a0064003801b00f6037c2af80851aaa098c115407b8abe056c0da808503b2007c5388421004605a40ba91328047355401182b90181008e0da84211aaa030451882ad2461006e0da8019010a22d400381d9034635543ff87fd0036225434889211272008c0e5807a845706d40ec81cb116a068c03dc79b0602027a011c1b50bba068c0428d550142008c06f879b013e1cf470e8a99131a28b470b401b80320214003801b0142008c06f8173036a35542eb4023916a068c433879b03ca027c00982731875006e0d187fd0ffe06d400c80850bba001c0ec8d550396006c19e879b013e008c1f1814700f605ce3d981e4828f1ec40a7407b8ffe1ff44908939008a4b244a58945190e33945bf40238f36027c0da81d90396161c738401b836a072c6aa80df04e23b048f2902f0da21b3c21480d31d4d001e00c81a300f6001c050814714da08ac0f2801b027605cc0da8427067a17740da81d9039621f40428d55089229c400f802302b61ffc8f283e31242247402e89390a2e282c54c8a9d12923b749648045005d05ce09d833d0036177400380a100f606d411581e5028e29b400c808503b2068c6aa855f060629c4210830b138e05cc67280451546053c3cf809e8617072c755912308be0f3406041738396272c4e3894919ca046c28b8173126a4b22181c019010a001c09d801b014201ec0a381d90346007c0ad889506060c263cd809e860729b40da81cb060309cc73842e9878e0f7c458815a84c70f6c1ee80c080471fd42a585590abe154c3fe815b265a22c426d86cb0e0e3fb4328401b800e028403d81b50456051c0ec81cb0032068c073826301be000c06b8023003615642af855d1ad5008e15b82b91b0e3aaa00dca6d03b206d44af832510fa3554060868d0046006a131c019010a098c11682e9063a4aca174c00701ce028403d81b5045607940a38a6d03b2072c43e80190346355404f82e91ce22a8c15c8a99152e2a7454f8a191a4e3b7448a8e6b08c60c0c18084cb01810c063458cb91d410ba60a38a6d00f6161a131c019010a001c050807b036a08ac0f2814714da07640e5831d03461e6c04f87b1029e01141398e7115460f1c54c924306c508ae00c81778f6602120a6c4f30471051e00c80850f66006418f80df05fe0cac194832700f6001c0ef80a1036a0c7404281d903461fd40f28209029a056c33d879b013e09240bb8b57028e04ac0a784c306be011410883c704ce36dc44d417783b219ec3fe87ff0142072c43e887b1aaa039c1318c83025e00ac51a80d517fe00ba0a6c01f07f20d7c1ae80f70309051e2e5861d09a619147528b0b04560c240378540800f001c073831d0032021417f831f01be03c45ab87770c15001e03d831d003202140ec81a31aaa001c5368147029a157c33b868d088e39a404f80c104e60ba40da414d8032051c0ad800714da01ec0da8085034605dc0a682730f36027c174caa321f22a7a0bbc07b036a21f443d831d003202140ec81a30a9615642a9855d0bce28546758ce514aa28d438186cb088e39a404f801315463bb43ec841914e209e499683bc829b29b40da81d904e621f46aa88090182297c5328a630392145c5008a99153a286476e85e7005e12bc01a401b94da21f40ec8d5506420c9400d80c1153228649734147800e29b403d81b510fa00640ec81a31aaa224c3ff87fd0d1605341c8814706460c947008a8b150a2a3c50c8ce51dba4b9c252801b096610a4180414783b21a2c536831d010a068c06f879b013e004c1398147014e07941e38f0a828f29b413983290492051c551414d94da021417680c98f36004a003c2ff0032076403d81b502ee0c7c06f81df021e35540d18007149628d42ee88930a6e19dc43e887b063a02143fa839106520cac131812f0bce032c25687951d4a2e8c79f921301920534443867f03ca1e6c04f82e9118a302430c42e99d4a484c5d18f3f03be0c2c03882e90d8e1bd4381852d17150ba6468861905d2213492b42638ffe285450c89d1151649c48048a6112a2022a0bbc019010a056c09d833b05fd030602e86dc80f70bfc03d831d003202143fa831f01be460c1f683751fde48b41bd806d02ee4c4c458808f0182)) (q (ReplayFast.packedGroup 6 0x3fd404f400fa39616dc95f4009800a00640738a6d02ce056c15d800f05fe1fd40be849d0b7a23e400483870a3a11d424d807103da0c5c30c86111b8e189c38e933b24c2455a004c49d0b7a23e417f800900da076c24d872b0716189c0f687a0801329c421881a302ee48fc06f861909ee1ecc04f8013001207920bec0e7093a16f4538843102b60f1c105813902fa48fc1cf89b51c2218640bb80df09ee08ce3d9809f18ee0792105c49d14e210c40ad83870a3a11d48e581ed01be03ec4d3820a84630bdc0f2420b9daa18620f6c4a3168d05de5388139247e4fa430989b50c4e267441380a082cf003c00288f905fe29c400c80e703461fd40f6808505de14d43fa81770b7e059a0bbc43114da235c7304167931a2a6443f89bb0ff61fe46aa87f502ee0e941ce8167027e0f1c48e8e6111c629b20bbc177102a29b20bbc98d153205da0f6c00514fe003a0bbc7c91899026e2df8c37131a1d143e687cb190a26e203bc9b5153207b2007c07701be29c40da841b0032039c0d181770576056c3ad80fb13922a5c00781df0b7e03ec4d387ff0eb60f2420d8d5522ce1e6c04f82b30e7a092c13a85491332036404d8ce0801f056c0da8d5514da05bc551899d001d05de00287f511da05dc23d88a882ef29c40da807701be0f2420d82ff0032039c0d18d550b7e082c118809f0e7a0d441a18aa50a92263462e8a4b133203644da824d04963adc1ce82b70f9205dc3fc8025123a1e1c27489288463082c12e801901ce16fc53881b500ee037c1e4841b05fe00140d18d550f064e145368231200a09d44c68c5d152e26644da8eb7073a0adc12787f903d908c63cd82ee8417006407385bf14e206d403b80df03460794105830904471cf48d3420b83ca039c2df8a71036a0f2404282ef1b1101de00280771bc60aea0f6c39f073a04fc09e87c904fe247446086d3125101de538801901ce068c3cd807702e501ee09c851c80ef06d420d809f05661cf48d38e110b7e2a640ef8aa314d9006600c879b03da01ec00c80050fea088c18e82ff00ee08d411692df0c3643f410540778f66094c91583f507ee1ab426a8fc9059e01da111c1a30fea001400c807b1e7a056c0da822314e20f3c3d9841b013e07941598249134e290c4d994208447027c3d981e50492025404f81a314da09cc0fcc013148507b60d187f5000a006403d8f3d02b606d406f827103da29b404a8a7101f6269c3cd81f1856605ca0f6c31f0ffe1d6c6aa8427058a385c453816f03d638443cd809f1ce231dc0b5809b844625c429d407b803200143fa88f9013607b403d806d00de16dc35690b70e4e15d487e84450b3214b203dc1ed0fea006404d807b000a07c40fc8a230f021d344b794ad275107e6165895d16d107c63cd809f11f207c405085fd00720fcc3c080df03ca0c7c10881dd0182182c96f80cb256a0d2c20c91d7133107c63cd809f0346043c2e586011616032c23e915901be343c9d4831f14da1e043d9821103ca0d2c65e8f1c83db186c002409b800a186c00c84d5000a1fd404d81ed14da07c447c831706224b7c03886e703b61caa0f8c8f91e1a0ebc89c803d1b76120c46787192a5d07b626a879b013e133c47c81a300261df43d981e504923c745298c87135e2a6c3b881ed03f201c416881f10bf2097c06f831f18ee08ae20c848308fe07740c641f191f207c40ea904114e20a2c3b4803d10ca4c7439341f983b61ac40f8c4830e56106470541ed91f20c5c43a92df1f92076c398409b800a006403d809a81873bac1c4409b8fea026c53686e30f3637243088d99109a11ca04dc4d50136056c8e580df266229c407d8a97134e377c36385cb1db203f43094019800a1fd400c407b800a1fd43d880199e7a0aea003c13d027e2b1a002c00514da20540028a6d0032008c003807b0fea030a0f3c6511fda1c12052d389099e0cd42e58621271248ec2b7854128fa05fc11680a48187077c0ec8085039e056c33d81b503ce1ec40f687b3018507b631085cb11a607b419c8f3f27522d5a0f3c1df03b2073c0ad867b036a02847d98a7103ce07b65d18a2301be09c45cd41e783be06d40508fb314e2172c469867f039619ec19c81ed03f2037c04481f1078e079a0f8c35f06c608cc10441ed909e21344618c5b0079073e46a924d06aa3b92011c019000e0014536807b034607640ef80e70cee16fc04f873d010a1ecc3d8802303ca053c3638ce31d0a449c5198d148047077c07385bf013e068c3d981e50492073c20c81f0803f127c78a400580f6006404287b30026027c00380050037079445a82730035001600f8a7103ca068c04f873d00260014073800703b209240118419087210dc74e8f051c9216fc2e185c10d9e292c5298b11125a014c4cd8a57135e27d44a08e1f04f207b420580df24fa00cc082402383ca027c12480131c4d007e0f2809f0026001c00f4005800e0064042800514e21e6c009809f0f66008a0b4c0fb2551008e0f2801f8862006e1248e26801310c461d4005803202143cd801f00360064042800703b2068c0098023013e056c3fe87ff0fea1ecc0f2873d02b64f14643898b0bba35541158005001205a2115cc87153622e43688a391546292c52b873d072208ac0bd84950fb108ae222873d072235545258c871a4e295c54d88b9154628e436386d102f6) (ReplayFast.packedGroup 6 0x816003844d03d711a4254838a83a342dc0778af0835f0fbc1f890b6831b113c1c5417d905a4bb20b5c10903a21c3c0d784c90375049e42d83be81ab022483d820f051242da063c905140d028e2de85bf0715026e0ac851c806716fc21088c1152e275c2068568803301bc035853e802300743a884f9242612aa004c0e715322a5c50c898d200a17a418e80df019642d4106400788ea126c0384005800a1fd400c80070012004403b80331e5e07941f6833103be29b40d1879b0f6205dc04f814f14a609244bf809b018e01b403780d501420114133821106c603dc0518a7c81ab0fb447c81dd06ea049c42d8480818f1e6c04d81a303be29b40bb8a51129a1ec447c80c7062e0c4403880d503b6049c01e40c7829e3cbc0f283ed06622d340be80a1037a076c0228071023608d4a09409b87da0cc447c81df08ea126c0388317046a2d34a2d826d01ee48cc051876924c2113442f931d070d00ce0088005000e002403b8a7f02b623e40ef8a6d02d6068c06f831f006611d424d933100e20c5c3cd87b3013e0794124822b148500ce06f800903be29b40088005000e01dc0d1801901ce00cc20c809b018e0284262899f190e05de3d9823081ab055c25c84470a39031e47c81dd024e031c01e84b901aa1cb42db9330818f077447c831109fa031a093c5b309521cb204dc00903be29b40198439086e106406f8011000a001c03b8a7f02b623e40d18d55078e0f9c80489290aee026c0ee8793007a03560ab84b9077e221428e409b91f2026c01e87b303aa030e0c6848081370c4423f87b3031900ce0028007002201dc0048a7f02b6037c18f81df14da05ac0d187ff0032039c6aa809b01860f1c1f388bb1c4e402454c8e111d2a30dc1b580d5014200cc07f81eb11f9035647c81df14da068c1f9823081870c7c47c8a7f02b61ffc04d84c501420774313849d0e55026e0ef8a6d072235544cf899914b6339462988c106d21b1c04d8e850e7a0c2204dc5bd10f2170c2e0838b0a421f648cf81f306ed01de0088009000e00143fa82bb08f638ea008c0770012077c13981a314da001c00c80e7000a004490b815a8023037c18f81b51aaa1ffc3fe827102de0b1470b899d186e004406c8dca80ef00240ef8273036a068c53680070032039c0028d550fea0cc404d82bb02b6030c33a8475093648ac03882350f360d8c04f80130196029c03b83e310fa40241c18e2681871fd400280070012026c15d81df02b60cc413981b5034629b400c80e71aaa030c2de8e69013e004c5518a99152e3a54693927120123d3459a40c38fea0014003800901360aec19880d50186032c1b18333046a05dc0c240d583461fd400280070012026c0ad87ff0576077c198827314da0e4400c80e71aaa0f1c91585b7024e08143cd8ea50aea035404f8013089a135c7fa80a702b20ca434a83c50a3a40246a9898104170b4c141420583be09cc53681a30aca13341028159041e1e6c11f809f00263a5a102c33103be0f1416b8389110211346a9822d2811049e91585b703be29b413c83b101aa159416b83891102113425c84a9045a08149d240d583461e6c2ba809f0026148439e8d3f1545030e3fa8005000e002404d815b0576077c13981a314da00640738d5501aa1a5429d824304f2030c3cd8ea5013e004c226873d1fea2a8c01a8a970912295c09387d90a420b5a061c1a303be090c19882730416049c24c8d4b27c2354c061412786620edc0a8815902ae1d34116833301463d5414793a506ba53ec09380710b5e12a4394420b83be29b46aa820a84870cc40ef827314da35541de840507864f841dd81590417122401a8ff5061103563fa8005000e002404d82bb0662077c03b80d5077a10141e193e1077605de0a8815900e2135c2db84cd0ae903563fa8005000e002404d82bb04f21e6c00481df02b609cc0da81a314da00640738d5501a901de3fa8005000e002404d815b03be0aec1988273036a068c536801901ce355403b823505a21e6c13c80d5813e004c39e8ff51546029c194832b15322a5c1f18a1914ae40242f687d913e623f4292920a813711ec6c84009800e00240ad9217000901de15e830d2309002600c80e70b7e001c1c881a31aaa084c3ff8681001229b404d81e500ee40244a880d482c3188c2ca40d59aaa1e6c17b809f0ac6292a03bc00914da01dc0b5800511f2026c0f2801901ce1a040d187ff0426224c2df80071aaa1fd40b08177013e1cf410580710b6e03543d882f71d3a053c525831f065233ac06f802b07da02843c990ab257d03560f280d501cd082e0b080e70b7e01bc18b853f02fa03560de81dd014203543d880a101ce3d3c0a7417d91f2031c6738769007a219498e872c82ef1e6c109416b8192084a03bc00914da006407381a30426001c1c880c900ed059e93883e31516479450c816b0bd901de34085bf00ee0c2204dc7b3042501de53687ff1aaa06d413980a711760f8c54b900912a2158a004c007012a0012003c01901ce068c6aa8a7105fe059c15d815b0012077c3cd85bf013e1cf44e989d5000e1ecc07381df0b7e3a740f24007906220cc3e380071ae900260d1816702b61ff43ff82ff14e200640738d5514da10c4004868101362a6403b83d9189a377c6a89009106e1b54494400982ce0aec3cd800914e229b421881a305fe))) (q (q (ReplayFast.packedGroup 6 0x19141bd85fe81df18dc1a985ff265a03bc1bb429f810229aa0c1c4db101a22c41d7932c8183172c53680c1053e1774100837f03b202ae36581b514e2108406f83c91e0e0ec46b18a99152e2a7c8168e110af6245405580dd217a060a14fc20109b60e0c36380c123a637640da80df14e20f2449e8caf153202844ce8f5908650306536820101820c2404283010c42043c1bf81d901be06d4406827324ee0c7c54b829f0a964cb40c38293057a0c567818e8d03ca084418a429f836a037c93b8a9f122a376c18f8a99133a00c46aa85dd053e2474399821918c22b0405783a901510c26060820106fe17740a78085000a068c17781d90612043c06f81b504e649dc18f8a9915362a7c4ce891500620a7c25d85230b5219e42b0430981820c061bf81d90402037c0a780a1036a072c3658d5504e649dc18f902d020232bc54c8a9d153e0f6c4ce8e111dba2454729834908c63d8449441e18c22184c27c81e11e7d03969b68618818329b41bf820109b60e0c264859306121b1c4498d55036a053c06f8085000a068c17781d9076e2a6454e87db12923b7406083010141030610080df09b610cc06080ef095a0ddc3b583c7265a087c2a580e4860317740e587090776046c06589630c060c04256821f0ed50eee2838ed2876f09cc45e430989b60a64184880d089e4cba180c7050aae0c021c1c3830a3a0e2c310912f1d7e3a8a1d8c1b50726468c4cc43af889e0b5c145c28b02ae4ae21d3c6031d7e0b5a1cfc5cb0f810e5e75f92410fe10e2624e8383888a3eac1c5437ba25e0dea1bfc5cb0c36105a1a6c445069a17fa1bdc2d7209a14721bbcd8111610d666c08d90869b111427784e30bf50cee1b1822906c608bc19b430d8b1201c2151c5cb05450c2e58f8ae906c5080618588ad081206d45de9387101a0764536830d01e24e3c33a84db1a02229475d92770d96079454c8a971c22275c1008a7105661d3c41f87eb0f4a3afc9c4420186620a4c1eb90eb02720804988430da70e09cc536830b177a076440681b50142072c186867522ca136a186c5cb1b2254b445882ff14e20f1c51889c9138e26cc672839f24ee04e422782d686170c2c9c38a6c8617378c0ec830b09b606d493b8a990fb6102400281a3010a0c349c48333895a3b4a186c1b503b20c2c26d9277153a3b7436586751d420282185c30d036a10249c785cb03b2109c0d1830b117a49dc551834d0a3a027c73b8cd50c263afc2b88602861b06d421386c7117a0764185ca9f122a4e3c05081cb08be0f1c3f04309a5724c42181c1dd0c66026206ec02d01b90bee3668b1085eb108c40d418780e234042ff81871161058682b805280fb01f453840a381ce144c0a740338066027c3cd8033013e11ec3578c93104a23b405180e70b7e1f141778085000a01ce3d38d2d03c900ce3c18009036a20bc39e847b0d5e039c2df8c93054a19d43e280051aaa05844c689b514b21f4c5098529242e29c4210803305021b540394161992620944768e2b192629c419080a39b5a037a004c09f105e1f14002873d1aaa0c0c0508161029e028c33a847b0d5e1acc64980e70b7e144c042921714e200242878a5905a70bfc4c640a391da028c70482fe814729fc0a78085105e1f14002873d05a634ac07382c71e6e3b4c51e849d14aa207c05142d3810a1f14002873d232612b416385cb24a5058604f81610f8a00141698d81080e4552169c7bf03ca23b48bd88b31c7629fc06f83c714e23ccc0424161813e0c0c3df804d03ca16e4476882f116a1f14002873d1aaa11ec3578c930e2e12f40738317104a4ce42df8a7f010a0584390830910be0b4c17d82f505a2084465a8a3d19ca32ec52a8e851c9e415c3e98a131ba20c74248839723f629c2184c0850f8a00142cf851f095a36c476941618b72120c9bc816100790c0e476873d060633f41f981e51a56039c41783091166207404292010a0a037a184cd2b01ce077423d83fb0b7e0dd474f80de8607077435984fc86031a644848a2885ef11a41c541798b66007419c8fc119560a6c0bc83f10b324694396406d803a3f04655806d0a6501ce53881a3000a1f5413f87d31aaa02fc2938073079a437402942e98426076404281a3281638fa167c475000e472c18b88110e46121a15ec73304321fb213bc2770f7e013a15dc335267e022215bc8830eae1d546c942ad8d023ab2147c075189d0a2e0a882891f820562144c4570eaa1faa13ec4371076093482240598e6a06b40ad831f1aaa19ec365910f04fa01641f38f7905d62a2c542883b131a33942e385c51ee6014c5888b09042e24bc4c1828684fb1b2c39a8283035a09f45458a9912d23dcc1738ea684fb1cd414187db04fa200c10f876684fb0c7c39a898d221e2494490827d13122d7441d8287042e092c4ac42839c0630fc722427d8d96341c45c8a991d2a1cd4400898d1e9a09f2121c8830eaa05641e141b3841e113c96b82d7071606cc12142758526524c42d84dd0941093e313824e840b11a42a18f25040909b656e874f015e1fac2348457089e216c01e9331017109a67bd86911a8d083e3a78853041d097e12f87ea84c71fac560825f889e01c2127d0ab0f3901ee03d8e5a84570c646c088ef0455090e01e9333074d08c610b89fa845b0734383422b880e0dfa107c4690fd5083603881510a39) (ReplayFast.packedGroup 6 0x32601d80df063e09cc042801f01ce29b400b81d9036a355400d86c70d9e1b440648447028a027c39a818114e20df41e4820f136a272c54c839d08ba3bb417082a71e123f820c0c80d05164cb40e483870526115c6764145802e0604071ca710f4e000a064c6c7088e07b201dca6d0036038c53880850192027c39a82ff04e6007c073801703b206d46aa87c5028a22f47fb8a99152e2a7454f85c10b8638444d98edd122a42ec76c85e32242092c4828955130a00ec872839b05090516536801b01c629c404280c9013e1cd417f833d04e6007c073801703b206d46aa880d0f8a1b1c36786d1088e07b4a96867509e601c4152820f136a272c51b8a990312051441d8eec828b1cd44948b11126a254c4c1891d097e449c2e18b61028a41041d289a722a63584675876b164a0c3c735420f9c2226345b090ba8403134422783af1e4a11320e4c1ed0a3a070e2798070831307241e6845e8303006c406883f0e9e1fac227828905162b74057826306724cb41df8d5309e6026a07bc6cf0da20962071c80d05160fe46c88fb909e61344a6940c98036203400b883f0e9e083c8e282890fda113c19a90b52a5a13cc28a84dd0402098c14882bf051a112c1b1803d01c652b40c081ba8037006c0d18a6d01922a6474a8176819329b400d80c9012d01862df8ceb0595006e00d82ef003e005c0ec80e7010a19dc2df8a6d0d9606d46aa8273117a3fdc54c8a97153a28646a489d71dba17a44aa915b17fa11da00dca6d00c2004c04f80850346005c00f802301ee007c07385c310fa29b400b81d9036a35541398097003620ac54c8a97153e1f6c7088a57122a284c0c4810f0472037c71091670bc6092c59c893f132204140e1829a84730cf41a48a7104f60a046628cb4831321f40da8d550142072c71385e30536092c59c899081ef29b4030801305de03dc06f8a6d26ea025a07bc01f002e29b401181a305de018404f801314da02140da801f012e20ac54c8a9703ca263452b831d05fe284c1fc834904f20f0c0a880f706b20cec11c418781be039c43e8a6d010a07640da8d5504e6062445e8a99153a2a7c3ed8a19133a3b7448a818700621e940a782c1211e1dac48e82171669062613980e70b8621f42de808514da07640da86c70d9e1b4412a810f0f4a0b040c482170ed628f46728c53163a025a0c4c5c30b82355459c8053127e06240828a991c22164212ac0e707320bf44a280fd18a63882030c01f00c2068c00b802304e6007c0738a6d002e07640da8d5504aa269c54b818916724c841e94255803e039c0428d610f4a0b047694061810a0bbc0d18017003e039c0ec834d002e007c177825514da06d46d9806105a62a6212ac017010a0bbc0d1801f01ce076412a834d81be29b40da8273063e276474289c9152e28544cc80311fd6146212ac01714da068c04282ef003e039c0ec81b51aaa0d340308a9704e60bfc53881891d0a263450a89b51fd60954771827b07390d3603082ff13b10d2619883f906f24fb4982835d01da13446d142cb93ae17a423b915a84b302041d08997053501862238be700c20fe46c081510e3507b6268818c830f38d4973409784e622ea019c5bf0d064af200bc8ed04e600cc4068017115207b423d40179bc6037c18f87c5003e039c0da8085069a027c39a921714e20f241a485bf131a21fc28680171a722a944da89a3049a09641ce8c9d028204148a98987128500ce53688ed034600cc8b082ef14da068c0028273003e039c0da8d55242e29c417f81870b7e2764742887f131a269c4cc89bb14b2378c06f83c92172512c04b84c5017e050441a8b1c83db378c40688ed242e1d2466988a903da322c1658c92869b203441f874f0fda07b647690991a06129a0c3c8ed1bc611ec223849d030e14741a981ed069a18421a9cc8b10450d36362861885970b2c31487f10e8614ca1a4c8ed08f6426218ac7a704790c260ab84b90a390c0636985810ca10a8e223849d0c210a6e2318e6708bd0986223826084a3358467589d904a232da12fc5bf2141080640c825e839f0a6c05c4187893a11ec055c4470715026e226809a803f0dfc00f81cf0402037c0da80ab14e20f24190801f030e1d244098a6d0f361ecc0f2809f036a1084159801b0307269c41689b320b902ae1bf801f030e29b40ec820101be06d4055809f03060c7c7368172830711140c1418794da02ac00f809f0346080406f81b50f6652240f2417d930224720a5c32313cd02ae3cd801e812f04fc9a8401f812e02ac1bf820111aa37bc1aa8c8b1cbe3b442e582a30bfe180c30e9241003d03be1908b5d190a261461089208183085c5ae8907132624ec94281c9178d02f61d0870b0e1219f448182fa81574c9c04bca6d0b96025c1bf82010bba076405580c10c3a080406f81b5012e29c41e4842109b617fc06580bd0d8e0e5205ec4db0c8a131c30e85ff069a0e3428e8139285e02f435f814b213a1d5c148817c812f172c53680c104020dfc04281d9071a1874996809703061b2c3d2880d013e061c14980ef152e1cd430e80df063e0c52077c8bd1172106441689fe812f03041bf81d9040206d417780ef0d9636cc54c8a9f133a384448a86cb0346001406f81b51aaa09cc6ed831f205a025c910803101fa171c66a809f0026092c5308a6881df187410084db01de)) (q (ReplayFast.packedGroup 6 0x37c08d8d55009206d4138816f0b8617044908905204e085c5258a97068e2efc4ce8ccc83331a4c392416f8e6a2764742898d14962a5c51e8a8502de2efca478c3882370f9c34a80d9205d012600488f90c4616e427f873502b635540cc85bf0b86170424e94310c761cbc33a80a1037a1c9406b8903124224644f08905204e251c525811b085e01220ccc0090e6a056c6aa89d91d0a269c5258a97147a2efc68f948f120647b4588418187ce1a540c085e8832b200c0c5c3e5043e46a20c4cd7d192906161f3869501b233c20c0ca1f1432268c545834f0ec6227a0abc05d123a282c47e85ad09621394284415182a23e14145414d888e127431185b928621ca428e88f928c1050631185b928621cc413790aa80ff039c06f807f0f4a0b1c18f8140827f0024536815b1aaa04fa0a0c3d300121e940a7862701be02140ad809d0b7a21e42df8e93093a0f540f08a70813b050410e8ac5029a1cec39c809c829b437c65b409d804a20046ca809c8283087440183e51dfd04fe1398e250369048624e84470c2501fe05080e7010a037c3d2814f15520f4a008c26d0a5e137c22b801080e71274130400d87e20482004c009001a29fc0048de3001a34ac039406390b600f40ea8480803703fc5a84017906a149c6b384110fa5002600b8009001a47dc0ab4009801a01fc03182ef0346021453680e703b200240f28d5502ae053400d86770b7e1b2c17f8a7100fa26344c58837106a2894206913d161a19443298529028204fc0298b51048207f200dc00d111223bc00d4157802e018c0048157000629c20abc073001a23bc40e815680e7018c006807f14da02140d182ef000a053407380df00120794282809f0b7e01ca01dc5c50b8e240458a8a61007606da0abcf57001904364928045132e33fa00ac0151449005e695800c8013005c3d98008802f100c0064009801a34ac00b810d0f7e002400281a303b2039c042800d045623bc0a782c71da629144898c790a6904363df806314da1e9c00b81571e22355404280df029e039c16380050346028404f80131da623fc06b8ee1147a29142e185c109ce32ec52a89131c921f543e990c503e615440864157802e1e9c788808501be053c07380050a06028200bc07f00190026004801680c72054006401780c629b2004c7a7002e003400481a2829b00344778535104a36040a68dce8243216c2414063801a23c406f81df00c629fc00b917f073e021400281a3083244e40738121063e3ea44d3814f06d603f47bb414592f6099a09bc37503ae03b409b41238e9209d4234854280c3111c2c98060819f16fc33b83ca8167172c6a1888680c30bdc28e81570079008e223838b0a3a3ae4a43401f910e13e409140179aae0036011800d002e077c00f8ee5249a062c030800d03be00dc0d1802311aa007c07385bf036a0ff4538879b0166027a05ed3df0fa9018629c8a111915012e36681950e0900ce3aa84e10709008e01981d9010a007c07381b5001a005c06f81df019e00dc01181a3028a269c51a809f0cee16fc28987351aaa0c7c2f1898b10fe012c8938a5b134612fc6e88061149e02f20a2c00d006e068c067801701be077c00f8121813e0c7c1a8410384960a1c4ad40cf801a00dc0d1801f01ce02140da801701be0c7c5088a710f4e1e941e481e5222a053a064c7a5029d012e06c83dd19e100ce0068037001a077c0d182ef000a005c06f831f003e039c2df8085036a3554025809f06a23a144e9898b134e28544cc89d514b6178c019825f1ba2018448e8903168224a417a8199020606841b4865904962982030c21f07b63ada025d3850019005e006803700c2027c00681df002e29c400f80e7009616fc0da81a30167088c0b940618f36012e0068037010a018404f8735001a077c00f80e71bc6076433b85bf036a00140d18513029e005c53882ff055e0d0c4c59127142a28cc52d84b70bd22ff46e880cb11aa4cf4059862b00960de457691c6816706d46aa80a1019e2c242864061801a00dc6f181d9010a007c073800d03be001417787a51052053a01dc6c905f500c673b94ad07ae29f200dd33d07f20cc46858d8128fa05fc0c24017942200360068017003e006c6aa81b503b229b407380df0d9619dc93b85bf063e36748169221152e197c0fb89d70ca2456c24b80b30332241c4a181048037006c01d8749001a005c00f833d0f6606d40ec8a6d01ce09cc0f286cb0cee49dc2df8a99152e2a7470889d71dba19440908521238a20fc95c82b3006100ee006801b101a005c00f80c9007606d40ec8a6d01ce021436586771a2616fc7fb8061152d03260da81d914da039c04280df24ee1b2c33b85bf152e4884030c9d70e66086489886508077003400b801f067a06d40ec8a6d01ce09cc53886cb0cee16fc93b83f906622a5c54e89d71dba194c09081391a8a12642288031831e2a647088a19152e16fc07c85e900c200b4537400d803600c400b801f028a003406f8a6d14e21ecc03c400d8e92203400687b11646113ca2e952d1b3e070a018c085003e039c53681b5003620343e282730076037c18f80c9028a29c41e488bd07022a6454b8a9f04f226744d98915057a3adc81b80311cb6019c661414580362034100801b101a0a2c9968715089a06040a28d530532090c9fc4145a65a0f0414981c31161) (ReplayFast.packedGroup 6 0x425205bc1b514da056c6aa8803100202dc36386cb0382054428e83870cea13d422b8e0100e20ce45458a9123423a5448a84191a3e04fc07b40b79002200c3fa84a514724fbc45c80b707422c44416891d019a09a454885a5122a215a066d18d1c063dec481405d81be056c53880cd105e05a2017cc571f1624a200cca6d03b20214008802f013e006400281a305de037c042815b00ba2a2c3ed930707a5017604280df02b614c46aa8e031ef63d4c02e89fd0336395451e87db19ca295418f891f1d0a22e465386cf092a14aa00cc011010a00bc04f8a6d03b2037c0ad801902ca19ec36580e31ea64d8c5458a85152e1f6c04f87c5117a047c43c8767033708741e9411f93a216140cd865281c707640ad867b107e1d3c04287f50f4e02bc56e80750fd60794290821d01720f1c48b889b10fa453a05cc74f023e1e641d583b926da216c05c40198022021401780e3013d00260048018814b002405241f7801215020f9c0090a7d0106004804081c3002407041ed80120d120ebc00905d9070e00482ea836f002420a41a1801220820afc00902bd0576004815c82b700240ad402f8012172c53681d901be056c6aa87830e6a00bc00281a3002614c40b481a115162a3454287db1d2a296c6728faf0ece329c5098d1f046222e20d0cd070a621cd47018a411ef619d449289031312016436386cf0da20e2c588852114d2329c1718deb14b101667a08f05152e467c984402f801229b439a81d901be056c2ee87c5019a059436581a126c63d4c6838a35152e2a2c41c883b117a1f6c01787670eca085c02c800902b63d4c54289d11aaa153c25a905f036e171c0cd8052834300240ec8a6d0f8a056c40081a115162a145478e9519ca3b7468f80599ee60164004815b180a2d2a0d0c00902b6200440181d90cf60e443e28a6d1aaa3dec44d81e100b224244ab89210d961cd40d08a3514962a5c5df8d1f117a293c4f18b108343276c39a8d6103421cfc4ec84c117722d720d0c9d7133635840458341067e123491c41658b96070c0a8885b08ce0682066c0090e6a037c0ad8d5514e20c8407d83d514962a5c5df8d1f086a24b40408b111272262406681d711320b348d48a8b150a454c4c689b12852059451641d787aa0c8440181e11ef61a44542902f122e26c40b2877a819b00240ad80df14e20f546aa81d703c2226416691a91516033410f87db07a10786401844083af0f54190869101a640ba0e4c44508d60e2a0cac8f90329060647c8180838707040a8933109420efc149833900e2115c27a82d682070c7c39a8921124a2d744c4821702050706288880f075d06f60a883bf0932216c2c981a188d20e1a0cfc593070d06569fa87690b6e0a649988da08313200c44c82b50ecd061e30d8f850d62076c1f8804910dd061647c83f306064cc20c0c61b08d6127433291ff004505be47c816e82af050496f86ad10220c5c0ab872319ce4ae20b7c1412686055e2dc91bf028104ee3718eda823b23841cf410598a633942188d11117903663fa82130e9e20fc3f687eb0f4a163c333823c81a3047423840b588ae1fca04ec7270cca1cac27c85b703b613648ac860480f302e401e405b91f207743c9824e809323e4a9290aa808f31343ea82ab138100360ed800c805f0f9410f919a804b085c02940118012056c073804901be00440da8041000a0bbc01281df063e0ab2012c009036a01240ec815b01be039c3458e01150a33940208a6d004a004c04b4025801206d402481d902b6037c073868b1c022a2c50c804105de068c00287a5058e061c2f340118012056c073804903b21a2c06f8085005e053c00881df006e03642df82ef013e3d2c1e94011801201240ec80e7005e053c0ad868b01be02146aa8011013e020c18f8e570b86170401280468023012401780df0f4e0024073815b063e046c536814f058e02140f28079013a29c406885bd0b7e1d3c41f8010805f039c02480df010a1e9404f8735005e077c01b85bf000a0c7c7428a3d1d5e016a017c0090f4a027c27f845502b6076406f80851aaa29b4017805b8f7e0792023c00902b60764345831f205e0f941ea811b14da021439a8d552a9a09f4068816f123a1f1410b8cf7049626045d9899e805f1cd4345949b043a553402d811b016a24844818979146a292c54b891b132228146f084b319fe00bc58881c1008d016e43e8323064a016c0148c6681a300240ad81d90d16021400281a305de0ba420992870b862d2203fc3bd0942379c7a14049810a01fc04f80e701be01240a782c7063e034406cc00902b6077c01b85bf0d02001428940d18012027c39a815b1aaa1bec53680d10b86170406c8105042e241409d821f02de1a4c490413b87ce1a54677410592c232da06cc0090df635540ad8a6d01a217042e185e121c6009606b80d9100620044818025127e409c12589a724fa0da40cf810481a31cd41288e57030a3a148c9914b13d2292c3498a3d100603445db8cb7042e055a024c08500fe039c06f8049001200dc18f800502b6077c2df809f0e6a061409d8009063e077c2df85df02b504ee0ef85bf013e1cd406890df19f5012603f804901cd016e191887d00b649bc34a80d903020622024ca6d013e021409d804882df170c59a8029123a17bc67a948e8093002406f815b032a00240ad87350332)))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c33a80ac814f202c0a88749093a111c28e83870cea126c003845704c60a4c19c882d18860f141e38419014e056a03cc74910160544102885b00f23ef495c844d061211d40918006817b127447c81dd257e189c39585b70b66001c998885b22b9008e0118a6c816f160c28d402381be29c40ad80fb134e0c84218823300010056108890c8023000c000846b0f62111430d8ee7093a00441c58eb901a2185a008c46b0c361274011400380021e6c0008011019a000c0ad8d5501be29b404f81e5016e039c0ec815b0d16079404f8015034600140098e3f1b7a2a2c5468a8514323a5452d8ce5203e284c51c8f4105be1b440b0831f186d00560ec815b0d1629c46aa875b002a2a6454b8a9d1432349c6058edd1c7e226c1e383e501810056538880b0e9211540ec815b0d16027c51c831f1ee6046c05e85bf0d9622e4173882d0fd614840f38651002a073205ec44702a202f41f8933104c6113c422819e817b111c06e80bd0622164a06ec44702a202f438a84670b26096c42d88451f9903363d9800081831f147b585590aba1c0c2f386c70b7a16fc05e407982a23ef43f687eb04c60a2414c846907e201e205ec151070e115c2348339024d0046000815b1aaa037c536809f0f66079400880b7836a01fe12482c4802300043d9800314da29c404f81d901be35540ad807f03460014009873d016e2a6454b8e951a4e295c9f290e100220b743ea40b783b2056c06f8d550bba02da03fc1e500021ec40a7845501be35540ad875b0f8a0594365867b063e01fc54c8a97153a3f3c7088e951a4e275c9b18edd18ee3dec4b4877f087210dc7b588790ab22edc116407f90161d2445c807f117902de683873d063e28e47b98aa3005e10dc491801115162a344ce898d14b643dc3ea817b05520f941a340119ef60d9c00840b189ea01c203fd47f083220b45608075046e288c7e4833907e20efa00cc4f50a2201c2008d0e112390006000801911c202c40ad807f036a000406f8019002203ec4d389bd1c8502c633f8a7080ff2054000c00101be021403f813f07a502765608aa681271d54299407f813e056c04280df000209c400c8011036a29b40ad8d5504e604fc18f827d058a385c21f88a7049602c410f807f0b8a2d7447e8993060e42544e48d2711323de4400891c80ff186c23582da80db0b0c1f782c90e2601fa02dc3c1225e3b9a012c09310861da2000ca6d000200442ee80df1aaa006437d808502b6068c40b8979000a062c17785cb08aa00941d6806d013a29c43d381e50f4a0874983814f235231ec1e383e7151a016c52080a10d0a043204ec0110032186c2e580df02b6081c0828a8480db23e4008861b08d6127403982a3013a0482012c5dd01be355437d815b0346205c54b8a4b000a027c0c08013154639245df8e4f1a3e3d0436a8b3d125a260c18f84311e9a467c5ae80bc800329b400080110032186c06f808511f2030405b8a71030e00941d687a70e9e20fc0364025810a02dc0ad818b013e1cd418f827d019a225c9438a8b150a171c2e287db1c223a54672876723da2efc01240cd94e21f140ad8d550cea1a1434380cd01ba028205bc7c502b635541ea80b72352066c04f40cd91f20c0c3329331009102de39a832101f60f541038a4b152e46a45458a85177e347c10f82170fb626344d880b70ab6038a000c0110032186c06f808502b635543fa88f9018200041d687a70e9e20fc0f280cd14e201b656e806d00ea2b04855876901724b7c23c872a819b087407d8ae5086225e454b8687117a22ec6a881e10daa43345884001802200640ad80850182200440187c501be35542ee809f0e6a0334077831f04fa03845458a85133a384474a898d19ca2efc2e385c523da24a4029891d042e2ab400040e191f2055c1c8809f0f8a02140ad8d551ef20374050818500bd037648e827d063e1cd40708103134e292c06e40ef81be056c6aa8a7104ae0c845728a8b150a085c4c689b101c7171407740cd810a027c39a815b1002200c3e284551aaa225434381e1123a0334538831f04fa0c6c0f28185014203840818643134e2a5c6cb916b1621038643f898b13b226bc64380dd952e45ac5df8928819b1cd407d8a4b152e2efc68f843115722c42060c8f90c36172c235849d02ca1cac28e829d0c2502de190928716ba2c544c294be803307640ad801903be19ec06f80851aaa00442ee8037000a0bbc18f871f250e2a442e385c5122a20540da8271241e245c10e821f018101763fa8005005b1e9405b4019803205740ad827103b2037c02e80cd152e00b2066c08502b6349c07d81ed14e203340d1402d83b200640ae805d036a29b406f808502b600440168a71019a00140d182ef189614c454889151b661b1c76d814f050609cc28c40cd836a056c3d280b70fea2a4c1e940b7907e1d3c56e87eb0b1e0c52016c4a502b6355419080fb1dda108449e89a71392162c8a286ff005a2c7202ec15b04e206d453680df010a00442ee809f00ba0e4405b80050346004c0708c4b235214c46528ca315162a1410b8e9519ca347c4fd8f40816f056c13881b501be35542ee80b715322a5c54f899d1c22349c48a918d1c063dec484893b04e60e4c7d080dc816f172c0da8a6d02b628e425280b71526312c8d48a8b1522087c74a89151a3e24a44c7830704e6) (ReplayFast.packedGroup 6 0x7d63c8800083d70a84000405580aa00020f3c6e9000107561da800080af015c000412b825600020e9c547000107462f880008113022400041cd866a00020e4d07b0001071e7dc8000811b023400041bd87d60002013c05b004d06ee506800083733b7c00041b787ae00020d9ccc7000106be6828000834b016c4e0406980d200020cfc9a9000104960928000833753e40004197a89e00020caccc9000106461298000831f472c000418da71200020c5d22b0001061e7e88000830b2c9c000417f926600020bdcd09000103ce079800081e303c400040ed81da00020bccc4f000105de1ae800082e7016c1f4417180b608820b5c365000105a61af800082cb0d8400041618662000206dc05b01b5057e1fa800082a70fb4000414b846a00020a4c373000104fe1ba800081730004223815d06621d240a891e10172310c2c987e7070d04d6000862701e24e242e581d109aa3fea096c00108d61114a274127800203c422286371256180427a8511098e01c4664822902b20f5a055c49d0155048e000844707da0cc40de411f838e000208dc5cb0c3642da08bce1106e1043694781b481731fac3f6844f08d209149cf40b7834a000204cc001001e0c6447c85cb0c3641ec05c80b704ee517c6f98d1d003a075404c8cc0801f000431381dd11d220f400781b908a6472c2db848522bd003e000800f1079040e00088f9059e07aa07dc001088e0144066862124764e24200816b0cea144475f924100e21c7c95c8a9481ef0e1c1c5817f1f7d02d6000833508ae220c18c8fbb016a1fac179880f10d206da077c045032e0b9457f40e98d0e4e72071c43511c62472037c0010e9e01bc3f68289166e0cd4a2d80f31f960222070c001088e20fc3a78b270ede0ee422b87a711ba32a2037c4450e9e01bc28881b281bf0a5c7a98bce81bb0c9c7ef836b02022c2206bc41f21dd0356000880b0e920a243f58335110e113470c8ea481a700040ee83750c4e04d2068c0010b96186c83d90b700de0ffc11a88f91b1a0c5c51182d1066a37eca2d80d508fa42ac2fc8dc516f211c2035c05b00d5033600083750c420d5a065c001088a144422784ef16560d82063c05b155605c409740c5842a243c0638acc8187000424e88f903ba0dd431382cf0e5502ee24d8f8481730004117822725be0c3205bc001063200e41b9861b0b9604b442c8da90b6e1ab41d9835b03aa37149fa8e1b04ed02a600085cb0c3611ac2fd944f093a07240a68ebe80ff00041b982b70632221c593833504b6115c75482a104ed000e2888593000501ae33d841c80b70cf40004023888e127400380030419005605c82990f7100460fa927a801b3d4c22d8bf08007111c0c6400180021e6c001800103be037c0088037063e00140d1809f0e7a0054011809500b60032011c0a102b609c40da8d5503b22ac42a6920f0cf6072c5478a9101ce032c069891723ca3b7448a838f08ca388c0a782d91bae1c142d4857c802b000c0ad801104e206d401b80050346037c18f81df00460254538801501f6106c34089a71c4226f40734023800600dc0d1809f0e7a056c0088271000a037c18f81df000207642a6920f0cf6039c06585cb0c4210cc30084d5099e07dc035903302fe008c00a405b823a000a011c33911a6074a00ac15b113e2a144d88a8d14b629c46aa809f0e7a37441a1836d0b8e171464b890105020e8c32787d680232054001400d81be0054538400380021e6c00080df14da000c0da809f1aaa056c03f81728007000c47c809f14da037c0ad802300221bec00087b1029e0034073868100b6028406b812f142a286c50f8cbb13a225f44f6894f016e1d2440591e1015242ac0c781d50f6610f4061872d03ca0024022811701fa06ec09c814902be456c6ba80710da614842b580cd1e4a13842558152816f056c0978a1514aa16fc04f8d5503460014009873d1cba3a143e983e507ce0c8c05d40a993a216fc47c8d5502b61d2440580b725721ecc2bb81790fd60794290853d1a6635d40548191063e312202dc0e70b7e0c7c02d835113b2068c399880b23c205b421e80c480b7292c4d3831f0f66079463b8f1d0832068c0628749101647840b6400d8002000c0088023013e29b406f8d5502b6172c30d80bd035e03440d180050026003433a86b125be363418b805b149605da02dc2a50e7a349c4cd8a57113e284c3e983e704f2148c29482d11242052c108877d20d20d2a006c61b0b9606bc05e88f91dce37142fd803d10b613541888203001a103c02d40d18c36172c40592b901a202bc57890b7075203a2068c74925722b02066c50b008a091c172878c818710f40ea88f90b6e4cc406140c58dca075447c862702124afc39581bb0b6e05fc0f940bd8dca075447c861b01321cac83b8ce6816f4ae447c803d10b60c440068d8d0329029e47c863b03ba1e4c855407983aa23e42dc86e510c10056073815b20da0282008c0010f36056c0088271036a027c53680df0046000c37d8001093a111c05381a3000a004c39e8c4b015a2a344e48a9714b6031445d88b90fa610a405b40118022027c53680df0046000c000807900261ecc0f28079000a068c073849d088e02f405087d101ae1cf4675899b14ae284c3e982790a420e2c33a849b000e17a46c68e7f10fa0052060c73d0fa202b66938a57112e)) (q (ReplayFast.packedGroup 6 0x1b1c07b400382b6000c03480e70b7e1a0404f8085001e013c0128a6d0012013400280a2809b056c6aa82c7029e039c2df8681013e02140f286fb0e6a012405080a300be3d2463988010656023450d404982a601240c488f9027e4afc2d980628013056c6aa80e70b7e027c04281e502a60e4439a85b900f2029c311804d0012068c00280131e3a3a7452583291ac2295c8968faf0faa12b425b851f006a13c44c2820b0079002631180790b72054c47c81890092050401e872f001213c40ed80710ade4942034c0850006003c027802514da056c01c809f010a07940a9816111f21cd40ab861b017a172c0d180050026072478e8a4b1ac2295c72a8faf0faa0844256827902ee17ec96f86ad1cfe01b442d846f0b663e4a012c15b013e0094002806901ce1a042df87bf014501a630d81d4809f01a40f28003009e039c2df8a71013e021439a8a6d0862092462e408d93da0312034c003009e027c0ad80e70b7e1a0404282ff0f7e017e0738e57029d013e0078a71013e021439a8a6d05fe10c402781e518ee26ac6438f1d1c9a068c416816f00bd013e0a48098801f056c6aa800308aa0214536809f03b219ec365800b001e0e440b08153009e039c0678a15150a38fc7018803018d013e0ec86cb010a1cd402781e50492023c416815b1aaa023402781e5033602840a9816108aa172c034861d00d6053c115897b008a4992047ca4d117102360ad86cb0fea3e14408936301e62a5ca3f821280d3172c02781530312071c3aa822703a6073c59b803d043e1fba027c153029205541138159257210f40bc81a702fd011e0ad8d55010a31e450c806a801f056c6aa8a71010a000c0ec8a6d0d96027c17884311bbe171c2e28a99152e38446938e03220643d448e88fd04963f7a005c15b14da068c0098ec48007056c6aa809f010a1cd45368003008e039c007802303460014009804f03ca3c745258c871ac2295c0338a9b1caa3ebc3e987d5042a12dc13c800b040227f420c94251181013e0118013000a068c0a988f907e6056c04f80850e6a1efc163804f1f5e28f465d8a551c921f4c11f852100d2001c055400f808e000c5368a7105fe003c0f2809f049210c404681f903450236042843111f21cd406180a118ee26ac6438e4d105a02340a782c71f61023647c85b902825404003400f82b63554536808d002600140d1814905fe011c0738003013e021439a800f093a1efc0a782c7009e3b840d591931f5e139c27285c3147a32ec52a8e491e9a1f4c11f890500d227dc003852b1f1a3db2046c00311f20524116800f088e127405581030a3a115c73b8f7e808f0604001c15b14da0764001804701ce1a2c0468a971a4e048c38f408d82a6048c0ad8161013e068c00280130e3e2a8c546841914b60ef413c8a12808f000c0ec845514da027c04681e50162068c78e8e95153235540ad80851516380c52c809f0e6a068c00280130e3e07b43488046811b000c222815302c205240aa81e7011a05a428881c1043a088c0478129045e02e2001c1d9013e021439a8a6d14e20bfc00180e701b613fc3df81e5049202d454c8a971d2a26346938e4d0f161704065883913bd036e0ad8d5501ce1a2c21880850e6a053c1638083035a0a0c72b88b704fa200c2e183d91206248458889391ee62a6454e8a191dba17bc81a80da8197056c0428e03004d02d60ad8d55010a1cd40cc827d086210d451c88bd1252242c4f2802715163a544c68b61092635e2013c15b1aaa021488090f51239000e17f8a7103b229b404f8003004e079203fc15b01e204fc53881af0c4203ec0288133151603f408b402782b63554042827d049210c463b8e27134e384441c8d611a4e2a648968e03220610d4753400382b6355412e85dd14da29c4218809f010a1cd400181a3000a004c5518dbd004e2a5a001c149088a01fc0e6818508ae02d495c88450992000c1c3818f282e06c40bf407f829211145388085011a1444227880f05ae01fc0658139078e28f44d88e5a8173144426b838a80c3202c3a491e102a2008c05c80610b260e1c2b3818a8137111402d88d30e96026a08dc5cb0c36072408d411f8b96186c0e481d1023e052c08d40238046057c0f7402591f206240a98149004907be0b081511096008a0eac16102aa0234356821c82b32b040e3821301e63e1203ac295040100563a7815300ea02bc00a40198b96058402d80b3040a1d440ac8018838f2b0411480af10b6084c079809c829b05341c440b18b9605840e08151031612640e38061052602c20e7c15303aa10f40e7415780be23e40ab417b843a085c0388293072d00960bd831900c6076c7c28024831310ec14c8200804f349c44c81751ac21d9c0c4855b004e242487b81ef13b108be0bf846710b504d609a80a4836f1d84496413781e210cc2e5820f111500660db8019088a0e9a02dc161088a221a000c137000100c60188000808f016c02340b381660002116c2cf000108ae185800084530a3c0004227856e0002111c2bb000108869c78000814b0294000406580ca000201fc03f0001010e0218000825304a4000421f9222000210ec589000106ae0d58000842f21ac000421393860002107d1ef0001083677d8000807300e4000420780b637d20aac155000108165f3800084072c6c0004201881600020fec3370001) (ReplayFast.packedGroup 6 0xf3c001809f0e92202c3d981e505fe0acc12481831c4d00260ad800900061ecc0f2844714da027c01081530246068c00280130e7a00a40ec849d018100a60ad816101ce1a2c71f8dbd151a106452d936e8043000c3d981e514da027c53880210346004ca58402194e2000c3d981e514da027c17f82490862389c0018009105a0352004c003030203340ec80090141002e00187b303ca027c124845514da10c47ef8e271356384441c883b12fa2a6421a87b10102053c4cb81a88013056c0018a6d013e002409181a3000a004c39e800b1b7a225c20c8a8d0402296c94e400b82b6355439e839108aa19d4348868f00162a5c6938a5711321f5415581a480173d04363809a8013056c00187b303ca027c124845514da29c417f84311fbe389c4d389ab1c2220e441d8d27136625f454c8a83086a1ec466f90af029d000e0ad8d55000606d404f80850e6a29b401080a1006600a40f295470ef2002407385bf0d020664005842704920134481891d16220ac40808d1a801745a441c8a99152e3a544eb83010f0d00260428a6d000606d404f802903ca002c010800902c2186c2e581c9105620b40098fc1008607f40448755158100a60ad8d550066002c0108009000606d404f80850e6a29b40148273009e068c0028013154636f45348a99152e1a1c323898d1a4e33cc195910914c1013e09280428053056c6aa80a1036a021439a8a6d01ce16fc340827300521b54369804d009e20ec6de88bb1006200454c8d491241013e0ad8d550d0201342df892d1622078402b845a809b15b40ad402982b61a042df8db3254a2a6454b8803143226346938067065249c40148c728087186c2e592df039217ec7c280710aca3c940bd40338086002e0ad80210142000c0da8a6d03b2002c33d91708017056c01080a1000606d401981e5010a29b404f87792a8e07640048391009a056c6aa809f010a1cd453681a3000a004c005842b05f21b446de817500b21a3c0be400b82b629b400980050346027c0428735009e1c7c0058a8b151a1b3c3ed8a5b16223ebc3e989f52415013e0ad8d550d221a3c492890313122c4436780588067056c00181b5004202840ec81cb14da00cc33d91648067097400181b5004202840ec81cb0012027c042873504e600cc026c0b1008100ce0ad8d5514da027c0d18005002639c45518dbd02ea0f8454b8a9f0d1e249452b8915132e1f5423182d5053500866aa815b0012000c0da809f010a1cd453680210c4e01340f295470ef2013c073819900aa16fc3408273049220ac4168013107200cc163805f0daa2c440b3890280bf056c5368db315322a5c708855506de03f4132403382b6355434085bf0e6a066401986d5125a2c44481927100af3524545403382b61a046d992a515322a5c3fa8e950aaa02bc3c588810065015601080438012000c04f80850e6a29b41398042809f07940b081b5010a29b404f812d01e2172c11093610d5a057c0dc819510562cdc41680131b42310c3f793e101250136010800902c2000c0da809f010a1cd4536825d00aa09cc021804d0daa1b4c3df815b01ce021439a814f058e09f44968b1112e2013ca6f845a809f35540ad880303c249c41f18a8b0a9a1f6c1948171196d01366aa815b01ce043c7cc8db28087056c04f849d088e008c0d1800500262a8c0568a968043056c0048161000606d40428a6d03b2008433d86cb001601040788221031a02dc2b7818b03ee2d8c0ca40218012000c0da808514da027c01081e5009a0104021404d83ca027c0588043802620aa010c15b03b200240b08003036a29b413980b701ce01043458005002636f2004c15b0042079400181b5008602840428a6d013e1de400486fb14e210841e782b3055e269c7088d271366272c54c8d3b1cb6035c3248afe8087008400486fb14e2000c0428a6d021e056c0da809f03ca1de421083cf056620ac4d38e11107226cc4e581631cb500860ad8003009a06d4538809f010a0084050804f00121bec5368421079e127422380430f7e09f402b867503ae479441c81bf0a35015e223849d0156151428e404f82b6039c53681b514e20f3c39a854d0d0216fc555832f065a075c9478a8b107220ec36a8a1915a2014a026c15b0042039c00486fb000606d453883cf013e021439a8a6d05fe1534223849d0f7e09f4021804d0cea075c69d8839150a146c4d8819d1cb5013631380ab1d720a8a021c15b036a29c41e78f07251e2a5c33a89b300f500866aa815b0086000c0da8a71001e002401080a114da10841e7809f010a1cd417f87bf029e09f4026864d0daa1b4c58881e10d0e07148f2404d9aaa027c0428a6d036a29c421087351e0e0bc475e8a990b8e171470880dc8087000c0da8a71001e0024010846b0c360532010c0f100ae0154319819726c20734300865b040500266aa815b000606d4538800f14da10841e7809f010a1cd40ec804100120794aa387790042028489494150396272c4e491e50fb6349c2ad8cb88043008453840259c220aca010c15b03ca088415986752165003e0ad8a6d000a004c94c400994da0764042800902b6355405081b514e2108417f8a7b25e600844e589c70abe200c3488e1119ca240c2f181428013056c53881b514da0764216815b0f7e11145388a6d0442063433a80431d7e075c0868883105a))) (q (q (ReplayFast.packedGroup 6 0x172c30d8205007e1d4400f400982b629c4536800b014200040ec8003001206d40ae80d925e5002600181e503b229c4536800b0142021417f800902b6355421886cb1bbe2a6454b8e111a4e0da47288e0321ea440c12080ff123a24845ae8c611fed00260ad8d55001602840f28a7108620bfc04285dd0002002407081a305de003c0a7828300262a2c3ed8e11131a3b4c7288805091e03fc4b5401382b610c487a910300262a643ed8e11131a39547698e51091e006a009cd5501c5003e0ad85cb0c3a305c10b906b0cea03d2005c00b02c200043d28221031a2d5c2b7875109b1002e007800100161e9431986e30b9608840c686110d5a3caa005c15b001e00dc00281a303be002c04280df15161f6c199818c801f056c00780850002172c0c68137041e12b454581a3000a2692007c00f0c66002c53681b514e20bfc0ad84210b960884112906a801f056c536800b036a00040ec815d001e004c33d86cb254a1fd401680768027003c00081270031003e0ad81d914da002c0da8a71085a056c001800b14da06d4538815d0002111406c9263150a1884082400b902a056c0cd8a710072076409f80f1000229b400181bd001619ec3658ddf152e349c9b1889b0e3e1fd41e3883f1f8e07aa005c00314da11140788001027e066c3d28621026201fc0288133040a212411f8106801300043fa8077107e01ba001c7a70003056c000800911c2000c0da809f006e068c39e800503be19fc53883cf0016039c44c85bf06862a12005c001023a00260ad800103be076400181b5013e00dc0d1873d000a002c073800d15162a3c74a8edd055a0ca4195800f03ca00246aa873d1c6e4fac5fe8e3c8013051c004400f8f660022005c15b000200240ef81d90cf6000c0da8037000a027c2e580a50142002c53881610f6606ec0f28209025609240b28169071e08441e3814f113e01140a28a8a801722740ad400982b635540008037000a027c04281d900060024073808303be16fc0d1867b112e2a3452d8dd115163a543ed8a85036a002c3668e5527d606dc7d7400b82b6355439e82ad06560ca42df867b112e2a3452d8dd1151e3b7454289d115163a5482f840d0a5224044f0823b09d620cc126878e8013056c00081df006e068c0028003036a07640048161013e19ec44b8a8d14b637445458e950fb6021400781e51caa09249f58faf042208548cc84ad0322122c0c683c70142002c0e585c723ca1094029400f82b6355400081df006e068c0028003036a07640048161013e19ec44b8a8d14b637445478edd15163a5470887db010a02dc050800b10fa171c2e287bf029e375c0258faf161214048cc400b82b6076405081cb03be002404f867b112e2a3452d8dd1151e3b745458e950fb6021439e898d06520cac005814f0e0a4fac7d786cd0962014a005c15b0142172c0b081df0cf6225c5468a5b09fe187474c8ec700161b1c30988d11cee20b494e83c48017056c6aa867b112e2a3c76e905f1f6e148c29480910b5500260ad8d55013e19ec44b8a8d14b6374454289d113621cf453882ff06860f3c20d914d073a04f413d828104fe00ea001c8150003056c536800900020014009809f03461cf400187b303ca002c07386810b7e3a7478e8329149633ac6938a57113e1f543e982ab0a4614a457d812e8003000c00087b3022206cc909820c8017056c0018a6d0012003c00280131a0e076400580010f66058408d815f02960642007c09f0002000c3d981e51016002c0da800914da04d408882090366047c0ec800f0d9639b4416887b011d002e0ad8003001229b400580050026341c06881d88017000400187b303ca066c050874910161ec40a78045013e002453680d103b21b2c124800b105a4ae445c81cf1532288c4bd9264801705843f582290b1e216c2368187013900060ad8009000629c400580e70d0200040da8d3b0f662a2c01281e48003056c6aa80090016039c2df8a7114da027c00081a3000a004c39e82ff068601f44c68a850daa296407480be8003056c00187b303ca002400580e70d0216fc5388a6d013e202c010802b0f620bfc0a780510862092400080a1008a31dc0f189a712ee4994085400182b623e407386810b7e0774313800100661b1c39592bf0b6e07ca015c15b1aaa1f1407386810eb629b40ec86cb1a0e1ec445c81c30572053c54e83d91ed63b74828402180061ecc0f280090016039c5388a6d013e00843d882ff029e0144015403382b6355421888f9027e077406980fd02120dc40b689a71c220c444ec8487078e07ea015cd5502b6092421885bf0052028463b8c5d134e1d046758d2713662a0c015402982b623e409f81dd01a603f4084837102da269c1888d272406121a010cd5502b6027c536883b1072000c40587490f66079422a80090016039c34085bf14e20764365806b1432384409785e7095a1e0410882ff0492377c1b8862f022603e40c9400b94e229b4010800b036a3bb454c8e11036a07c4001402194da004c00581b500061ecc4058749105a29c400485cb0042186c08d81c90296288c0e681a1032100860ad81d9014a1b2ca0a80a0801729c400180d1019a0bfc0ec800b0141003e0ae8a48801329b400184470012003c03080130346027c3d981e527ee025a007c009036a29c4007815b14da00240da8a710842) (ReplayFast.packedGroup 5 0x29c43d28051006e29b43a780070012039c0698029021208fc1d5920d020d004e03b803714da002407380070002076402380c88023056c07381d9001b00346be8c78801f0b1c63940078012000400b80a100221bec0ef8007036a29b404280e700e6053c139800303ca003c0d18005010e28f45228a4719ca25344bf809701de36ca007c001088e1d3c00784f9002500661778a7105fe46ec439401782b6355400881df000e06d453680850012039c00087a5088e1e9c31382c704e60794151812109c213ec27c81091e7e093c3cb8017034600141778ed3033229145238c7b1ac22454546906b060a49c438f887d124219d401a80ab0a42259200bc0011092077c011943d2666112c57a401182b6001c0da80090082039c0ec81a3010a00043d282c70825003e000883f0e9e111c24e86190f3239dc46e851d01761fb2003c15b001e00043d2814f000e028400181e5008a021400482c70df6077c53680e7002e068c00282ef010e066451e8a4519ca25344f7801120622b342bf802f1405005e0008447093a1d3c41f80f708ae004e0e68886800f127447c813f03ba189c95f872b0b6e001c0c7831725e1003e0ad8d5500160024007811503b2039c0a782c70d16077c5368085088e000c0f284130346048c53882ff086204148358a3d142a2a143ae90cf019617042e1821511f9003e0ad813f0012002c16381d9010a039c00084470006019420981a3107e003c0fa8798801f000441f813f00ca23743f987ed089e3e14408818f01da07fc0b5400b8f4a0002004c0090f360002004c001001200743a981cd16ad00260048001108e002c007813b0c36343c78c9347007d003e0ad800b001e06d40758009006e00140d1800103be028404281d90cf63ecc0e58f5314e22a2c54781610fb6252476e90ed016607f43d6814f1bae1c141dd86c70232366c07e80e4801f2054004c15b002607a400e801904e6002c00d81b5001e00240b08a6d010a00042e5861b0f4a000c623814f0412068c00282ef002e067c54b906b012e36cc5da887d065620dc36380530c2214a425884e11da62594522401381d6003c00580010c361e9401f84f900261b9470a401b8152003a00cc00f00021e94004800b075a172c30d80bd10b600f40098075007d004e27c933b0c29003e0ad800914da00040ec800f036a057402e92790f4a0062007cd5502b600240a981d914da002c04280010b96083c0d1800505de003c3658f531a0e4d8c5458a85152220d441b8a9713a23dcc45e892d0832110c4c68b5d0006079410a8241126209e4100400f8b96083c00c805b040a33543a880308013002400087a50016)) (q (ReplayFast.packedGroup 3 0x39c0038681000200343d282c718e6286c63d8013029e2864545889f078e000c0f287650e720864399876d0436021c0d18a1f129e27b450a89d118a611542df878314da0054050804522762f6c27083010f3213b411f89e1208226fc0b9401580021e94001805111f204fc97881dd01a6012418884810212114a006c15b0026001c042800901ce0764005800d029d004e6aa815b010a000403b883f0fea11543d2814f0f4e079400482c7006e29b440080e7000e1a042df801514e20bfc00980a1008a31cc893875d14321d7c4bc89a7152e2a2c103826b22d631347848026802701dc000845500261e9c41f87f5002a) (q (ReplayFast.packedGroup 2 0x4001827314da06d400480e7000e1a0404287830fea01dc3fb880310021d3c41f87a500160b1c36986d518e6285450c8ce518a6274454588bb1a7649c414f891d12a21fac290808b1ee9002e0ad80e71b66155454b4005800e002400181b50082001404280110016053a001c001001a0c4c0ad80850012) (ReplayFast.packedGroup 1 0x10f36056c00480e7000e16fc00181b5000a002c01b80950031002e0ad800901ce001c34080010016225c54587a51432003a005c15b1aaa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h44 h56 h58 h59 h61 h64 h91 h107 h116 h120 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2770,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3686,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1519,Z4133,Z1519,Z1519⟩,(R Z2167 u122 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2942 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3866,Z1022,Z1022⟩,Z1636,Z2335⟩,⟨⟨(R u27 Z480 27),Z3319,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1164,Z3955,Z1164,Z1164⟩,Z1800,Z2450⟩,⟨⟨(R u70 Z670 70),Z3517,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1419,Z4032,Z1419,Z1419⟩,(R u7 Z1971 7),(R Z2592 u122 122)⟩⟩,⟨⟨⟨Z35,(R u120 Z2792 120),Z35,Z35⟩,⟨Z866,Z3733,Z866,Z866⟩,⟨Z1538,Z4152,Z1538,Z1538⟩,(R u107 Z2253 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3184 u58 58) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z3896,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1676 65),Z2359⟩,⟨⟨Z559,Z3375,Z559,Z559⟩,⟨(R u57 Z1223 57),Z3975,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,Z2474⟩,⟨⟨(R u7 Z704 7),Z3569,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1452 u61 61),Z4052,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u71 Z2004 71),(R u116 Z2677 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2834 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z900 27),Z3778,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1569,Z2276⟩,⟨⟨(R u65 Z405 65),(R (R Z3237 u59 59) u61 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z3916,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1715,Z2379⟩,⟨⟨Z599,Z3425,Z599,Z599⟩,⟨Z1275,Z3993,Z1275,Z1275⟩,Z1895,(R u57 Z2503 57)⟩,⟨⟨Z746,Z3602,Z746,Z746⟩,⟨(R Z1478 u125 125),Z4085,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2072 57),(R u116 Z2693 116)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 (R u116 Z2886 116) 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z3811,Z957,Z957⟩,(R Z1611 u64 64),Z2309⟩,⟨⟨Z448,(R u120 Z3298 120),Z448,Z448⟩,⟨(R u7 Z1126 7),Z3936,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1746,(R u107 Z2413 107)⟩,⟨⟨Z633,Z3470,Z633,Z633⟩,⟨(R Z1319 u122 122),Z4013,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1926,Z2551⟩,⟨⟨Z787,Z3644,Z787,Z787⟩,⟨Z1496,Z4105,Z1496,Z1496⟩,Z2124,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2779 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z834 65),Z3694,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1525,Z4138,Z1525,Z1525⟩,(R u107 Z2201 107)⟩,⟨⟨(R u71 Z308 71),(R u116 Z3095 116),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z3875,Z1031,Z1031⟩,Z1640,Z2340⟩,⟨⟨(R u107 Z507 107),Z3327,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R Z1187 u56 56),Z3961,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z677 70),Z3524,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1423 u91 91),Z4037,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u7 Z1977 7),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2797,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3746,Z876,Z876⟩,⟨Z1543,Z4157,Z1543,Z1543⟩,(R u107 Z2257 107)⟩,⟨⟨Z368,(R (R Z3205 u122 122) u125 125),Z368,Z368⟩,⟨(R u6 Z1063 6),Z3901,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1685 65),Z2363⟩,⟨⟨Z566,Z3382,Z566,Z566⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3979,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1869,Z2483⟩,⟨⟨(R u71 Z717 71),Z3575,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1456,Z4057,Z1456,Z1456⟩,Z2022,(R u116 Z2681 116)⟩⟩,⟨⟨⟨Z164,(R u120 Z2838 120),Z164,Z164⟩,⟨(R u27 Z907 27),Z3784,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1581 u91 91),Z2283⟩,⟨⟨Z417,(R (R Z3258 u123 123) u125 125),Z417,Z417⟩,⟨(R u70 Z1099 70),Z3922,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1722,Z2384⟩,⟨⟨Z609,Z3434,Z609,Z609⟩,⟨(R (R Z1292 u28 28) u58 58),Z3999,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R Z1904 u69 69),(R u121 Z2519 121)⟩,⟨⟨Z755,Z3615,Z755,Z755⟩,⟨Z1482,Z4090,Z1482,Z1482⟩,(R Z2086 u43 43),Z2704⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 (R u116 Z2896 116) 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z3823,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1615,(R Z2323 u125 125)⟩,⟨⟨Z454,Z3302,Z454,Z454⟩,⟨Z1132,Z3941,Z1132,Z1132⟩,Z1758,Z2418⟩,⟨⟨(R u6 Z642 6),Z3481,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4018,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R u70 Z1941 70),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z792,Z3653,Z792,Z792⟩,⟨Z1502,(R Z4110 u60 60),Z1502,Z1502⟩,(R (R Z2140 u44 44) u58 58),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2783 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3703,Z845,Z845⟩,⟨Z1530,Z4142,Z1530,Z1530⟩,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨(R u71 Z312 71),(R (R Z3101 u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3879,Z1037,Z1037⟩,(R u1 Z1653 1),Z2345⟩,⟨⟨Z528,Z3335,Z528,Z528⟩,⟨(R u120 Z1198 120),Z3965,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u116 Z1828 116),Z2464⟩,⟨⟨(R u7 Z688 7),Z3546,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1428,Z4042,Z1428,Z1428⟩,(R u71 Z1991 71),(R u116 Z2623 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2818,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3757,Z884,Z884⟩,⟨(R u27 Z1547 27),(R Z4165 u60 60),(R u27 Z1547 27),(R u27 Z1547 27)⟩,Z2261⟩,⟨⟨(R u1 Z377 1),(R (R Z3209 u122 122) u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z3906,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1696,Z2368⟩,⟨⟨Z576,Z3388,Z576,Z576⟩,⟨(R u121 Z1249 121),Z3983,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1880,Z2487⟩,⟨⟨(R u71 Z726 71),Z3589,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1462,Z4062,Z1462,Z1462⟩,(R u120 Z2043 120),(R u120 (R u116 Z2685 116) 120)⟩⟩,⟨⟨⟨Z190,Z2843,Z190,Z190⟩,⟨Z925,Z3791,Z925,Z925⟩,(R Z1585 u91 91),(R Z2297 u61 61)⟩,⟨⟨Z431,(R (R Z3263 u123 123) u125 125),Z431,Z431⟩,⟨Z1105,Z3926,Z1105,Z1105⟩,Z1730,Z2392⟩,⟨⟨Z616,Z3441,Z616,Z616⟩,⟨Z1296,Z4003,Z1296,Z1296⟩,(R u6 Z1914 6),(R u121 Z2528 121)⟩,⟨⟨Z771,Z3620,Z771,Z771⟩,⟨Z1486,Z4095,Z1486,Z1486⟩,(R u121 Z2100 121),Z2713⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 (R u116 Z2902 116) 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u116 Z990 116),Z3833,(R u116 Z990 116),(R u116 Z990 116)⟩,Z1620,(R Z2327 u125 125)⟩,⟨⟨Z463,Z3306,Z463,Z463⟩,⟨(R u71 Z1148 71),Z3945,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u107 Z1777 107),Z2422⟩,⟨⟨(R u6 Z650 6),Z3491,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4023,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u70 Z1950 70),(R u116 Z2570 116)⟩,⟨⟨(R u1 Z802 1),Z3660,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1510,Z4115,Z1510,Z1510⟩,Z2150,(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3710,Z856,Z856⟩,⟨Z1534,Z4147,Z1534,Z1534⟩,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z3883,Z1045,Z1045⟩,Z1661,Z2354⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3352,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u120 Z1207 120),Z3969,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u116 Z1839 116),Z2470⟩,⟨⟨(R u7 Z697 7),Z3563,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1445,Z4047,Z1445,Z1445⟩,(R u71 Z1999 71),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3762,Z894,Z894⟩,(R u27 Z1553 27),Z2265⟩,⟨⟨(R u1 Z386 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z3912,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1704,Z2374⟩,⟨⟨Z580,Z3415,Z580,Z580⟩,⟨(R u121 Z1261 121),Z3989,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1886,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z732 71),Z3595,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1471,Z4081,Z1471,Z1471⟩,(R u120 Z2054 120),(R u116 Z2689 116)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2847,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z949 u91 91),Z3805,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1590,(R Z2302 u61 61)⟩,⟨⟨Z440,Z3294,Z440,Z440⟩,⟨(R u7 Z1118 7),Z3930,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,(R u107 Z2409 107)⟩,⟨⟨Z625,Z3452,Z625,Z625⟩,⟨Z1309,(R Z4009 u60 60),Z1309,Z1309⟩,(R u6 Z1921 6),Z2537⟩,⟨⟨Z778,Z3629,Z778,Z778⟩,⟨Z1491,Z4100,Z1491,Z1491⟩,(R u121 Z2107 121),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z2926 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1004,Z3840,Z1004,Z1004⟩,Z1627,Z2331⟩,⟨⟨Z472,(R u120 Z3310 120),Z472,Z472⟩,⟨(R u71 Z1155 71),Z3951,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u107 Z1786 107),Z2432⟩,⟨⟨(R u70 Z661 70),Z3509,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1415,Z4027,Z1415,Z1415⟩,(R u7 Z1962 7),(R u116 Z2579 116)⟩,⟨⟨(R u1 Z809 1),Z3666,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1514,(R Z4120 u60 60),Z1514,Z1514⟩,Z2161,Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2771,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z828 65),Z3689,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1520,Z4134,Z1520,Z1520⟩,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z301 71),(R u121 Z2943 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3868,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1637,Z2336⟩,⟨⟨(R u27 Z486 27),Z3320,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1168,Z3956,Z1168,Z1168⟩,Z1803,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3519,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1420,Z4034,Z1420,Z1420⟩,(R u7 Z1973 7),Z2594⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2793 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3735,Z868,Z868⟩,⟨(R u27 Z1539 27),Z4153,(R u27 Z1539 27),(R u27 Z1539 27)⟩,(R u107 Z2254 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3198,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z3897,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1679 65),Z2360⟩,⟨⟨Z563,Z3376,Z563,Z563⟩,⟨(R u57 Z1225 57),Z3976,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1860,Z2476⟩,⟨⟨(R u7 Z706 7),Z3570,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1453 u61 61),Z4054,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2005,(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2835 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3780,Z902,Z902⟩,Z1570,Z2277⟩,⟨⟨(R u65 Z408 65),Z3246,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1093 70),Z3917,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1716,Z2380⟩,⟨⟨(R Z601 u5 5),Z3427,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1277,Z3994,Z1277,Z1277⟩,(R Z1900 u69 69),(R u57 Z2505 57)⟩,⟨⟨Z749,Z3603,Z749,Z749⟩,⟨(R Z1479 u125 125),(R Z4087 u60 60),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u57 Z2074 57),(R u116 Z2697 116)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 (R u116 Z2890 116) 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z3813,Z963,Z963⟩,(R (R Z1612 u28 28) u64 64),Z2311⟩,⟨⟨Z450,(R u120 Z3299 120),Z450,Z450⟩,⟨(R u7 Z1127 7),Z3937,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1747,(R u107 Z2414 107)⟩,⟨⟨(R u6 Z635 6),Z3472,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1320 u122 122),Z4014,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1935 70),Z2560⟩,⟨⟨Z789,Z3645,Z789,Z789⟩,⟨Z1497,Z4106,Z1497,Z1497⟩,Z2126,Z2738⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2780 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z835 65),Z3696,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1526,Z4139,Z1526,Z1526⟩,(R u107 Z2209 107)⟩,⟨⟨(R u71 Z309 71),(R u116 Z3096 116),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3876,Z1032,Z1032⟩,(R u1 Z1644 1),Z2341⟩,⟨⟨(R u107 Z513 107),Z3328,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1191,Z3962,Z1191,Z1191⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3534,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1424 u91 91),Z4039,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u7 Z1978 7),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2804,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3749,Z878,Z878⟩,⟨Z1544,(R Z4159 u60 60),Z1544,Z1544⟩,(R u107 Z2258 107)⟩,⟨⟨(R u1 Z370 1),(R (R Z3206 u122 122) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z3902,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1687,Z2365⟩,⟨⟨Z569,Z3384,Z569,Z569⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3980,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1874 u5 5),Z2484⟩,⟨⟨(R u71 Z720 71),Z3577,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1457,Z4058,Z1457,Z1457⟩,(R Z2034 u56 56),(R u116 Z2682 116)⟩⟩,⟨⟨⟨Z187,(R u120 Z2839 120),Z187,Z187⟩,⟨(R u27 Z913 27),Z3786,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1582 u91 91),Z2285⟩,⟨⟨Z421,(R (R Z3259 u123 123) u125 125),Z421,Z421⟩,⟨(R u70 Z1100 70),Z3923,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1724,Z2385⟩,⟨⟨Z610,Z3436,Z610,Z610⟩,⟨(R (R Z1293 u28 28) u58 58),Z4000,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z1905,(R u121 Z2522 121)⟩,⟨⟨Z758,Z3616,Z758,Z758⟩,⟨Z1483,Z4091,Z1483,Z1483⟩,(R u121 (R u107 Z2093 107) 121),Z2706⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 (R u116 Z2897 116) 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z3824,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1617,Z2324⟩,⟨⟨Z457,Z3303,Z457,Z457⟩,⟨(R u71 Z1139 71),Z3942,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1768 u43 43),(R u107 Z2419 107)⟩,⟨⟨(R u6 Z644 6),Z3483,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z4019,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u70 Z1944 70),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3654,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1505,Z4111,Z1505,Z1505⟩,(R (R Z2141 u44 44) u58 58),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3706,Z847,Z847⟩,⟨Z1531,(R Z4144 u60 60),Z1531,Z1531⟩,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨(R u71 Z313 71),Z3158,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z3880,Z1039,Z1039⟩,(R u1 Z1655 1),Z2346⟩,⟨⟨Z529,Z3337,Z529,Z529⟩,⟨Z1200,Z3966,Z1200,Z1200⟩,(R u116 Z1831 116),Z2465⟩,⟨⟨(R u7 Z691 7),Z3547,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1434,Z4043,Z1434,Z1434⟩,(R u71 Z1993 71),(R u116 Z2624 116)⟩⟩,⟨⟨⟨Z88,Z2819,Z88,Z88⟩,⟨Z886,Z3758,Z886,Z886⟩,⟨Z1549,(R Z4166 u60 60),Z1549,Z1549⟩,Z2262⟩,⟨⟨(R u1 Z379 1),(R Z3210 u122 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z3907,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1698,Z2369⟩,⟨⟨Z577,Z3390,Z577,Z577⟩,⟨(R u121 Z1251 121),Z3984,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1881,Z2488⟩,⟨⟨(R u71 Z727 71),Z3591,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1465,Z4077,Z1465,Z1465⟩,(R u120 Z2045 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2844,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3792,Z937,Z937⟩,(R Z1586 u91 91),(R Z2299 u61 61)⟩,⟨⟨Z433,Z3291,Z433,Z433⟩,⟨Z1110,Z3927,Z1110,Z1110⟩,Z1733,Z2396⟩,⟨⟨Z618,Z3443,Z618,Z618⟩,⟨Z1301,Z4004,Z1301,Z1301⟩,(R u6 Z1915 6),(R u121 Z2529 121)⟩,⟨⟨Z772,Z3621,Z772,Z772⟩,⟨Z1487,Z4096,Z1487,Z1487⟩,(R u121 (R u107 Z2102 107) 121),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 (R u116 Z2903 116) 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u116 Z992 116),Z3835,(R u116 Z992 116),(R u116 Z992 116)⟩,Z1621,(R Z2328 u125 125)⟩,⟨⟨Z466,(R u120 Z3307 120),Z466,Z466⟩,⟨(R u71 Z1150 71),Z3946,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u107 Z1780 107),Z2424⟩,⟨⟨(R u6 Z651 6),Z3495,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1412,Z4024,Z1412,Z1412⟩,(R u70 Z1951 70),(R u116 Z2571 116)⟩,⟨⟨(R u1 Z804 1),Z3661,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1511,Z4116,Z1511,Z1511⟩,Z2154,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2788,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3712,Z858,Z858⟩,⟨(R u27 Z1535 27),Z4148,(R u27 Z1535 27),(R u27 Z1535 27)⟩,(R u107 Z2250 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z3884,Z1048,Z1048⟩,(R u65 Z1670 65),Z2356⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3353,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1210,Z3970,Z1210,Z1210⟩,(R u116 Z1841 116),Z2471⟩,⟨⟨(R u7 Z700 7),Z3564,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1449,Z4049,Z1449,Z1449⟩,(R u71 Z2000 71),(R u120 (R u116 Z2674 116) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3763,Z895,Z895⟩,Z1562,Z2267⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,Z3913,Z1079,Z1079⟩,Z1705,Z2376⟩,⟨⟨Z583,Z3417,Z583,Z583⟩,⟨(R Z1263 u91 91),Z3990,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1889,(R u57 Z2497 57)⟩,⟨⟨Z735,Z3596,Z735,Z735⟩,⟨Z1475,Z4082,Z1475,Z1475⟩,Z2059,(R u120 (R u116 Z2690 116) 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2849,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z950 u91 91),Z3806,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1608 u28 28),Z2303⟩,⟨⟨Z442,(R u120 Z3295 120),Z442,Z442⟩,⟨(R u7 Z1120 7),(R Z3933 u60 60),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1743,Z2410⟩,⟨⟨(R Z627 u69 69),Z3458,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,(R Z4010 u60 60),Z1312,Z1312⟩,(R u6 Z1923 6),Z2541⟩,⟨⟨Z781,Z3635,Z781,Z781⟩,⟨Z1492,Z4101,Z1492,Z1492⟩,(R u121 Z2109 121),Z2727⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z2927 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z3841,Z1013,Z1013⟩,Z1630,Z2332⟩,⟨⟨Z473,Z3313,Z473,Z473⟩,⟨(R u71 Z1156 71),Z3952,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u107 Z1789 107),Z2435⟩,⟨⟨(R u70 Z664 70),Z3510,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1416,(R Z4029 u60 60),Z1416,Z1416⟩,(R u7 Z1965 7),(R u116 Z2580 116)⟩,⟨⟨(R u1 Z811 1),Z3668,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1516,Z4121,Z1516,Z1516⟩,(R Z2164 u122 122),Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2776 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3690,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1522,Z4135,Z1522,Z1522⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z302 71),(R u121 Z2944 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3873,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1638,Z2337⟩,⟨⟨(R Z496 u43 43),Z3321,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1174,Z3957,Z1174,Z1174⟩,Z1806,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z674 70),Z3521,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1421,Z4035,Z1421,Z1421⟩,(R u7 Z1974 7),Z2607⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2794 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3737,Z872,Z872⟩,⟨(R u27 Z1540 27),(R Z4155 u60 60),(R u27 Z1540 27),(R u27 Z1540 27)⟩,(R u107 Z2255 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3200,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3898,Z1057,Z1057⟩,(R u65 Z1682 65),Z2361⟩,⟨⟨Z564,Z3378,Z564,Z564⟩,⟨(R u57 Z1226 57),Z3977,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1864,Z2477⟩,⟨⟨Z709,Z3572,Z709,Z709⟩,⟨(R Z1454 u61 61),Z4055,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2011,(R u120 (R u116 Z2679 116) 120)⟩⟩,⟨⟨⟨Z161,(R u120 Z2836 120),Z161,Z161⟩,⟨(R u27 Z903 27),Z3782,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1575,Z2280⟩,⟨⟨(R u65 Z411 65),Z3247,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1095 70),Z3918,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1720,Z2381⟩,⟨⟨(R Z602 u5 5),Z3432,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1286,Z3997,Z1286,Z1286⟩,(R Z1901 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z751,Z3613,Z751,Z751⟩,⟨(R Z1480 u125 125),Z4088,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u57 Z2081 57),Z2700⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 (R u116 Z2891 116) 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z3816,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R (R Z1613 u28 28) u64 64),Z2315⟩,⟨⟨Z451,Z3300,Z451,Z451⟩,⟨(R u7 Z1129 7),Z3938,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1749,(R u107 Z2415 107)⟩,⟨⟨(R u6 Z638 6),Z3477,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1321 u122 122),Z4015,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1938 70),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z790,Z3651,Z790,Z790⟩,⟨Z1499,Z4107,Z1499,Z1499⟩,Z2135,Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2781 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z837 65),Z3699,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1528,Z4140,Z1528,Z1528⟩,(R u107 Z2211 107)⟩,⟨⟨(R u71 Z310 71),Z3097,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3877,Z1034,Z1034⟩,(R u1 Z1647 1),Z2342⟩,⟨⟨(R Z521 u91 91),Z3331,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u120 Z1193 120),Z3963,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R (R Z1824 u44 44) u52 52),Z2462⟩,⟨⟨Z682,Z3536,Z682,Z682⟩,⟨(R Z1425 u91 91),Z4040,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z1979,(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2806,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3754,Z880,Z880⟩,⟨(R u27 Z1545 27),Z4160,(R u27 Z1545 27),(R u27 Z1545 27)⟩,(R u107 Z2259 107)⟩,⟨⟨(R u1 Z373 1),(R (R Z3207 u122 122) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3904,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2366⟩,⟨⟨Z574,Z3385,Z574,Z574⟩,⟨(R u57 Z1234 57),Z3981,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1875 u5 5),Z2485⟩,⟨⟨(R u71 Z721 71),Z3578,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1459,(R Z4060 u60 60),Z1459,Z1459⟩,(R Z2035 u56 56),(R u116 Z2683 116)⟩⟩,⟨⟨⟨Z188,(R u120 Z2840 120),Z188,Z188⟩,⟨(R u27 Z916 27),Z3787,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1583 u91 91),Z2289⟩,⟨⟨Z424,(R (R Z3260 u123 123) u125 125),Z424,Z424⟩,⟨(R u70 Z1102 70),Z3924,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,Z2386⟩,⟨⟨Z612,Z3437,Z612,Z612⟩,⟨(R Z1294 u58 58),Z4001,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1909 6),(R u121 Z2523 121)⟩,⟨⟨Z760,Z3618,Z760,Z760⟩,⟨Z1484,Z4093,Z1484,Z1484⟩,(R u121 Z2096 121),Z2707⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 (R u116 Z2898 116) 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u116 Z981 116),Z3825,(R u116 Z981 116),(R u116 Z981 116)⟩,Z1618,(R Z2325 u125 125)⟩,⟨⟨Z459,(R u120 Z3304 120),Z459,Z459⟩,⟨(R u71 Z1142 71),Z3943,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1772 u43 43),(R u107 Z2420 107)⟩,⟨⟨(R u6 Z647 6),Z3486,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4020,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u70 Z1946 70),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3656,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1508,Z4112,Z1508,Z1508⟩,(R Z2142 u58 58),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2785,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3707,Z849,Z849⟩,⟨Z1532,Z4145,Z1532,Z1532⟩,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3178,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z3881,Z1041,Z1041⟩,(R u1 Z1658 1),Z2348⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3339,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u120 Z1202 120),Z3967,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u116 Z1833 116),Z2466⟩,⟨⟨(R u7 Z694 7),Z3548,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1436,(R Z4045 u60 60),Z1436,Z1436⟩,(R u71 Z1994 71),(R u116 Z2626 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2820,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3759,Z889,Z889⟩,⟨Z1550,Z4167,Z1550,Z1550⟩,Z2263⟩,⟨⟨(R u1 Z383 1),Z3211,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z3908,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1699,Z2371⟩,⟨⟨Z578,Z3412,Z578,Z578⟩,⟨(R u121 Z1252 121),Z3987,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1883,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z729 71),Z3593,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1466,Z4078,Z1466,Z1466⟩,(R u120 Z2049 120),(R u116 Z2687 116)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2845,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z945 u91 91),Z3801,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1587,(R Z2300 u61 61)⟩,⟨⟨Z434,(R u120 Z3292 120),Z434,Z434⟩,⟨(R u7 Z1113 7),Z3928,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1736,Z2398⟩,⟨⟨Z619,Z3445,Z619,Z619⟩,⟨Z1306,Z4005,Z1306,Z1306⟩,(R u6 Z1918 6),(R u121 Z2531 121)⟩,⟨⟨Z775,Z3623,Z775,Z775⟩,⟨Z1488,Z4097,Z1488,Z1488⟩,(R u121 (R u107 Z2104 107) 121),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 (R u116 Z2904 116) 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u116 Z995 116),Z3837,(R u116 Z995 116),(R u116 Z995 116)⟩,Z1622,Z2329⟩,⟨⟨Z468,(R u120 Z3308 120),Z468,Z468⟩,⟨(R u71 Z1152 71),Z3947,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u107 Z1783 107),(R u107 Z2425 107)⟩,⟨⟨(R u6 Z653 6),Z3498,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1413,Z4025,Z1413,Z1413⟩,Z1952,Z2573⟩,⟨⟨(R u1 Z806 1),Z3663,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1512,Z4117,Z1512,Z1512⟩,Z2156,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2790 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3713,Z860,Z860⟩,⟨Z1536,(R Z4150 u60 60),Z1536,Z1536⟩,(R u107 Z2251 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3182 u61 61) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z3885,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),Z2357⟩,⟨⟨Z554,Z3372,Z554,Z554⟩,⟨Z1216,(R Z3973 u60 60),Z1216,Z1216⟩,(R u116 Z1842 116),Z2472⟩,⟨⟨(R u7 Z701 7),Z3566,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1450 u61 61),Z4050,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z2002 71),(R u116 Z2675 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2829 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3775,Z897,Z897⟩,Z1563,Z2268⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z3914,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1707,Z2377⟩,⟨⟨Z590,Z3418,Z590,Z590⟩,⟨Z1269,Z3991,Z1269,Z1269⟩,Z1890,(R u57 Z2499 57)⟩,⟨⟨Z739,Z3598,Z739,Z739⟩,⟨(R Z1476 u125 125),Z4083,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2064,(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2850,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3809,Z951,Z951⟩,(R (R Z1609 u28 28) u64 64),Z2304⟩,⟨⟨Z443,Z3296,Z443,Z443⟩,⟨(R u7 Z1122 7),(R Z3934 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1744,Z2411⟩,⟨⟨(R Z628 u69 69),Z3463,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1317 u122 122),Z4011,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1924 6),Z2547⟩,⟨⟨Z784,Z3641,Z784,Z784⟩,⟨Z1493,Z4102,Z1493,Z1493⟩,Z2117,Z2730⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z2928 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1017,Z3854,Z1017,Z1017⟩,Z1634,Z2333⟩,⟨⟨Z474,Z3317,Z474,Z474⟩,⟨Z1158,Z3953,Z1158,Z1158⟩,Z1795,Z2437⟩,⟨⟨(R u70 Z667 70),Z3512,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1417,Z4030,Z1417,Z1417⟩,(R u7 Z1967 7),(R u116 Z2583 116)⟩,⟨⟨Z814,Z3670,Z814,Z814⟩,⟨Z1517,Z4122,Z1517,Z1517⟩,Z2165,Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2777 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z832 65),Z3691,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1523,(R Z4137 u60 60),Z1523,Z1523⟩,(R u107 Z2197 107)⟩,⟨⟨(R u71 Z303 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1028 u5 5),Z3874,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1639,Z2339⟩,⟨⟨(R u107 Z504 107),Z3323,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R Z1186 u56 56),Z3958,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1812,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z676 70),Z3522,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1422 u91 91),Z4036,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u7 Z1976 7),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2796,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3739,Z873,Z873⟩,⟨(R u27 Z1541 27),Z4156,(R u27 Z1541 27),(R u27 Z1541 27)⟩,(R u107 Z2256 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3204,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z3900,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1684 65),Z2362⟩,⟨⟨Z565,Z3380,Z565,Z565⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3978,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1866,Z2482⟩,⟨⟨(R u71 Z714 71),Z3574,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1455,Z4056,Z1455,Z1455⟩,Z2016,(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨⟨Z163,(R u120 Z2837 120),Z163,Z163⟩,⟨Z905,Z3783,Z905,Z905⟩,Z1576,Z2281⟩,⟨⟨(R u65 Z412 65),Z3257,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1097 70),Z3921,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,Z2382⟩,⟨⟨(R Z606 u5 5),Z3433,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R (R Z1291 u28 28) u58 58),Z3998,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R Z1902 u69 69),(R u121 Z2516 121)⟩,⟨⟨Z752,Z3614,Z752,Z752⟩,⟨Z1481,Z4089,Z1481,Z1481⟩,(R u57 Z2083 57),Z2703⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 (R u116 Z2892 116) 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z3817,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1614,Z2317⟩,⟨⟨Z453,(R u120 Z3301 120),Z453,Z453⟩,⟨(R u7 Z1130 7),Z3940,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,Z2416⟩,⟨⟨(R u6 Z641 6),Z3479,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u27 Z1343 27) u28 28),Z4016,(R (R u27 Z1343 27) u28 28),(R (R u27 Z1343 27) u28 28)⟩,(R u70 Z1940 70),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z791,Z3652,Z791,Z791⟩,⟨Z1500,Z4108,Z1500,Z1500⟩,(R (R Z2138 u44 44) u58 58),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2782 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z840,Z3701,Z840,Z840⟩,⟨Z1529,Z4141,Z1529,Z1529⟩,(R u107 Z2214 107)⟩,⟨⟨(R u71 Z311 71),(R u116 Z3098 116),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3878,Z1035,Z1035⟩,(R u1 Z1649 1),Z2343⟩,⟨⟨Z527,Z3333,Z527,Z527⟩,⟨(R u120 Z1196 120),Z3964,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R (R Z1825 u44 44) u52 52),Z2463⟩,⟨⟨Z686,Z3545,Z686,Z686⟩,⟨(R Z1426 u91 91),Z4041,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u71 Z1988 71),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2817,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3756,Z882,Z882⟩,⟨(R u27 Z1546 27),Z4161,(R u27 Z1546 27),(R u27 Z1546 27)⟩,Z2260⟩,⟨⟨(R u1 Z376 1),(R Z3208 u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z3905,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1695,Z2367⟩,⟨⟨Z575,Z3386,Z575,Z575⟩,⟨(R u57 Z1235 57),Z3982,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1876 u5 5),Z2486⟩,⟨⟨(R u71 Z723 71),Z3579,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1460,Z4061,Z1460,Z1460⟩,(R u120 Z2040 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨⟨Z189,(R u120 Z2841 120),Z189,Z189⟩,⟨Z921,Z3789,Z921,Z921⟩,Z1584,Z2294⟩,⟨⟨Z425,(R Z3261 u125 125),Z425,Z425⟩,⟨(R u70 Z1103 70),Z3925,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,Z2390⟩,⟨⟨Z613,Z3439,Z613,Z613⟩,⟨(R (R Z1295 u28 28) u58 58),Z4002,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u6 Z1912 6),(R u121 Z2525 121)⟩,⟨⟨Z761,Z3619,Z761,Z761⟩,⟨Z1485,Z4094,Z1485,Z1485⟩,(R u121 Z2098 121),Z2710⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2899 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u116 Z986 116),Z3830,(R u116 Z986 116),(R u116 Z986 116)⟩,Z1619,(R Z2326 u125 125)⟩,⟨⟨Z460,(R u120 Z3305 120),Z460,Z460⟩,⟨(R u71 Z1144 71),Z3944,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u107 Z1774 107),(R u107 Z2421 107)⟩,⟨⟨(R u6 Z648 6),Z3488,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4021,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u70 Z1949 70),(R u116 Z2568 116)⟩,⟨⟨(R u1 Z800 1),Z3658,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1509,Z4114,Z1509,Z1509⟩,(R (R Z2143 u44 44) u58 58),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2786,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3708,Z854,Z854⟩,⟨Z1533,Z4146,Z1533,Z1533⟩,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨Z315,(R (R (R Z3179 u58 58) u61 61) u64 64),Z315,Z315⟩,⟨Z1043,Z3882,Z1043,Z1043⟩,(R u1 Z1659 1),Z2351⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3341,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u120 Z1204 120),Z3968,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u116 Z1837 116),Z2467⟩,⟨⟨(R u7 Z695 7),Z3550,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1439,Z4046,Z1439,Z1439⟩,(R u71 Z1997 71),(R u116 Z2630 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2821,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3760,Z892,Z892⟩,(R u27 Z1552 27),Z2264⟩,⟨⟨(R u1 Z385 1),Z3231,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z3911,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1701,Z2372⟩,⟨⟨Z579,Z3413,Z579,Z579⟩,⟨(R u121 Z1260 121),Z3988,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1884,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z730 71),Z3594,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1468,Z4079,Z1468,Z1468⟩,(R u120 Z2051 120),(R u116 Z2688 116)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2846,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z948 u91 91),Z3803,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1589,(R Z2301 u61 61)⟩,⟨⟨Z437,Z3293,Z437,Z437⟩,⟨(R u7 Z1116 7),Z3929,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1741,(R Z2404 u43 43)⟩,⟨⟨Z622,Z3446,Z622,Z622⟩,⟨Z1307,Z4006,Z1307,Z1307⟩,(R u6 Z1920 6),(R u121 Z2532 121)⟩,⟨⟨Z777,Z3625,Z777,Z777⟩,⟨Z1490,(R Z4099 u60 60),Z1490,Z1490⟩,(R u121 (R u107 Z2106 107) 121),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z2909 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3839,Z998,Z998⟩,Z1623,Z2330⟩,⟨⟨Z469,Z3309,Z469,Z469⟩,⟨(R u71 Z1153 71),Z3948,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,(R u107 Z2427 107)⟩,⟨⟨Z656,Z3508,Z656,Z656⟩,⟨Z1414,Z4026,Z1414,Z1414⟩,Z1958,Z2577⟩,⟨⟨(R u1 Z808 1),Z3665,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1513,Z4118,Z1513,Z1513⟩,Z2158,Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2791 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3715,Z863,Z863⟩,⟨Z1537,Z4151,Z1537,Z1537⟩,(R u107 Z2252 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z3886,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1675 65),Z2358⟩,⟨⟨Z556,Z3373,Z556,Z556⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z3974 u60 60),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1847,Z2473⟩,⟨⟨(R u7 Z703 7),Z3568,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1451 u61 61),Z4051,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z2003 71),(R u116 Z2676 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2833 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3776,Z898,Z898⟩,Z1564,Z2275⟩,⟨⟨(R u65 Z403 65),(R (R Z3236 u59 59) u64 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1089 70),Z3915,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,Z2378⟩,⟨⟨Z596,Z3424,Z596,Z596⟩,⟨Z1274,Z3992,Z1274,Z1274⟩,Z1892,(R u57 Z2502 57)⟩,⟨⟨Z745,Z3599,Z745,Z745⟩,⟨(R Z1477 u125 125),Z4084,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u57 Z2070 57),(R u120 (R u116 Z2692 116) 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2858,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3810,Z952,Z952⟩,(R (R Z1610 u28 28) u64 64),Z2306⟩,⟨⟨Z446,Z3297,Z446,Z446⟩,⟨(R u7 Z1124 7),Z3935,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1745,Z2412⟩,⟨⟨(R Z631 u69 69),Z3469,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1318 u122 122),Z4012,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1925 6),Z2548⟩,⟨⟨Z786,Z3642,Z786,Z786⟩,⟨Z1494,Z4104,Z1494,Z1494⟩,Z2122,Z2733⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z3861,Z1019,Z1019⟩,Z1635,Z2334⟩,⟨⟨(R u27 Z477 27),Z3318,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1163,Z3954,Z1163,Z1163⟩,Z1799,Z2439⟩,⟨⟨(R u70 Z668 70),Z3515,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1418,Z4031,Z1418,Z1418⟩,(R u7 Z1968 7),Z2586⟩,⟨⟨(R u65 Z821 65),Z3675,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1518,Z4132,Z1518,Z1518⟩,(R Z2166 u122 122),Z2762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
