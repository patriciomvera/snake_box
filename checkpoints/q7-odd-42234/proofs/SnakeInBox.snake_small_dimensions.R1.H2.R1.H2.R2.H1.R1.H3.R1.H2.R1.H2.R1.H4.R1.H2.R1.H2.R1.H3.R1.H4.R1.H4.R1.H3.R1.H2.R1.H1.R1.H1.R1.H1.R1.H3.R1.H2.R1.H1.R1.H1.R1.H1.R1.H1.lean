import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3539287) (lf 548883) (lf 548883)) (lf 3288703019) (lf 1035945575865450695) (lf 61029808365607)) (node (node (lf 954862087519273109) (lf 109961363914776) (lf 954862087519273109) (lf 954862087519273109)) (lf 1387141674136125460) (lf 5436465227) (lf 130307900350669)) (node (node (lf 981871590655615122) (lf 125358687682646) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 119311441649815) (lf 1720444884026638398)) (node (lf 15235080355) (lf 1597507) (lf 69825364418639) (lf 3457321))) (node (node (node (lf 1679533) (lf 3539301) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 128107668906181) (lf 1071984270166999238)) (node (node (lf 118208171548823) (lf 119858847760436) (lf 118208171548823) (lf 118208171548823)) (lf 30239992635415) (lf 14966972615) (lf 69826438324271)) (node (node (lf 12684861589) (lf 139653278580836) (lf 12684861589) (lf 12684861589)) (lf 68723570810909) (lf 136903761928345) (lf 3227907)) (node (lf 98967590576290) (lf 46734143692867) (lf 193520355377184) (lf 3424567))) (node (node (node (lf 82814444134824463330082835) (lf 3391859) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 12175328519692063703115) (lf 61030211084331)) (node (node (lf 1261025489527685128) (lf 1490998) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 855785096552431766) (lf 5704933395) (lf 811091)) (node (lf 10805829783) (lf 4228341807) (lf 122610245001371) (lf 3260685)) (node (lf 127005875364007) (lf 117111747322053) (lf 15369789603) (lf 3391811))) (node (node (node (lf 10182836931263069331474) (lf 3391869) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3959840787) (lf 5167996997) (lf 129207851638955)) (node (node (lf 50029859659795) (lf 125357748158536) (lf 50029859659795) (lf 50029859659795)) (lf 11584834534455804051498) (lf 121510330671253) (lf 136904768684216)) (node (lf 270361) (lf 140200551866543) (lf 1135028616763637916) (lf 3326231)) (node (lf 10994736874783114616866) (lf 56630687948871) (lf 128108474425541) (lf 3211601)))) (node (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (lf 7315365933) (lf 44535120453641) (lf 1612345298024710182)) (node (node (lf 30238650343447) (lf 125354526933016) (lf 30238650343447) (lf 30238650343447)) (lf 101716973740197) (lf 5302214727) (lf 139104127590605)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 4094124085) (lf 118761685827734) (lf 17114587327)) (node (lf 1351717) (lf 5033746499) (lf 140202699612367) (lf 3260715))) (node (node (node (lf 1695903) (lf 3457383) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 7969930299079227113608) (lf 1071983720075411622)) (node (node (lf 118209782145171) (lf 1474612) (lf 118209782145171) (lf 118209782145171)) (lf 1396149973036613654) (lf 1712209) (lf 140203773485287)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 1117012018962432152) (lf 3416479)) (node (lf 1368103) (lf 46734412161093) (lf 6913040483) (lf 3359035))) (node (node (node (lf 10403111059) (lf 3539315) (lf 10403111059) (lf 10403111059)) (lf 401453) (lf 129206375243971) (lf 13355938164705535475754)) (node (node (lf 101715094462601) (lf 109963645616186) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297241) (lf 6107586627) (lf 1859763)) (node (lf 12819095707) (lf 4228309023) (lf 120960977551514) (lf 3244303)) (node (lf 126456052433063) (lf 954875284611965122) (lf 15772442819) (lf 3342661))) (node (node (node (lf 117108257235091) (lf 3506557) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 14027432139) (lf 1062978719843958954)) (node (node (lf 10404368998033204142098) (lf 138551887888456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559987) (lf 120960574849172) (lf 25502392380)) (node (lf 1335331) (lf 860289795624386718) (lf 6376087631) (lf 3490073)) (node (lf 129204227498147) (lf 118210990497987) (lf 125909316706469) (lf 3162451)))) (node (node (node (node (lf 145140366901257) (lf 3440993) (lf 145140366901257) (lf 145140366901257)) (lf 15906218155) (lf 1477224663142154248) (lf 128108608643271)) (node (node (lf 47832447049751) (lf 136349643374616) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447573) (lf 7449862223) (lf 1067481769849749676)) (node (node (lf 4093878293) (lf 126458467762266) (lf 4093878293) (lf 4093878293)) (lf 33539064504365) (lf 136903762043093) (lf 17047716088)) (node (lf 3557138469) (lf 13356277955) (lf 1144036915530088654) (lf 3375413))) (node (node (node (lf 1543675923) (lf 3391851) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 8560262142083443753096) (lf 136904835899593)) (node (node (lf 963870386017198226) (lf 102266795671606) (lf 963870386017198226) (lf 963870386017198226)) (lf 105015777091751) (lf 1513254010252525640) (lf 140203773485231)) (node (node (lf 2080595991) (lf 138554169589866) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 1558297154224275530) (lf 3547567)) (node (lf 6912598055) (lf 11953868503918762827842) (lf 7181492323) (lf 3277117))) (node (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 6789122479188201341064) (lf 126456320278586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136351858475160) (lf 46734814781461) (lf 3080313)) (node (lf 14966841503) (lf 34638576148527) (lf 121510733455517) (lf 3522835)) (node (lf 162730942447652) (lf 1026937276964864197) (lf 59930162520133) (lf 3408201))) (node (node (node (lf 99516339658901) (lf 3408255) (lf 99516339658901) (lf 99516339658901)) (lf 12282388627) (lf 14027432133) (lf 59930565189709)) (node (node (lf 102814874558611) (lf 125358553464916) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648923) (lf 47834326425623) (lf 16980484317)) (node (lf 6644129827) (lf 1144019320927797406) (lf 8523604055) (lf 3244315)) (node (lf 129205167055019) (lf 127008023060679) (lf 130307497435301) (lf 3473749)))) (node (node (node (node (lf 630829) (lf 3391845) (lf 630829) (lf 630829)) (lf 12684992677) (lf 110514274869385) (lf 131407143526599)) (node (node (lf 87421443301523) (lf 102266661453876) (lf 87421443301523) (lf 87421443301523)) (lf 828761849185206420) (lf 16040730831) (lf 69826438324327)) (node (node (lf 14832345243) (lf 128658162139236) (lf 14832345243) (lf 14832345243)) (lf 4094074909) (lf 136903762043033) (lf 3162371)) (node (lf 99517413499043) (lf 15235342531) (lf 1144036915261587614) (lf 3506485))) (node (node (node (lf 1812127763) (lf 3309935) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 58829979639883) (lf 136355080093896)) (node (node (lf 18143619768341) (lf 119858981978166) (lf 18143619768341) (lf 18143619768341)) (lf 105015642742935) (lf 14027423944) (lf 1144045712696983726)) (node (node (lf 6375596055) (lf 2080894) (lf 6375596055) (lf 6375596055)) (lf 1135011022429847708) (lf 12765570287405265141786) (lf 3326217)) (node (lf 10847144912193109418018) (lf 125907571876035) (lf 7181459491) (lf 3440961))) (node (node (node (lf 29139004497941) (lf 3539321) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 1053962173398221003) (lf 130307900137643)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064487963) (lf 186922681532436) (lf 16712016089)) (node (lf 270367) (lf 69823216672799) (lf 139103053717661) (lf 3277077)) (node (lf 1400875) (lf 47834058006599) (lf 1603336999258325028) (lf 3244363))) (node (node (node (lf 810733705035423890) (lf 3539327) (lf 810733705035423890) (lf 810733705035423890)) (lf 1482805) (lf 15906480325) (lf 68726792429645)) (node (node (lf 120407194820755) (lf 136353669906516) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 1540278906820018198) (lf 2089087)) (node (lf 12013838499) (lf 175926021685296) (lf 52232909938767) (lf 3309863)) (node (lf 1053944579064430763) (lf 127008023109831) (lf 1062975421309026468) (lf 3408215))))) (node (node (node (node (node (lf 141841429446674) (lf 3359067) (lf 141841429446674) (lf 141841429446674)) (lf 3288703013) (lf 1035945575865442498) (lf 61029808136231)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 5436465223) (lf 130307900350637)) (node (node (lf 981886983952629915) (lf 126458199326806) (lf 981886983952629915) (lf 981886983952629915)) (lf 846779546229620890) (lf 122609976533143) (lf 1720444884026638398)) (node (lf 12013887651) (lf 4765294659) (lf 122610245099727) (lf 3506473))) (node (node (node (lf 13691617436) (lf 3359079) (lf 13691617436) (lf 13691617436)) (lf 3288719403) (lf 128106595131529) (lf 1071984270166999206)) (node (node (lf 118209782161559) (lf 125356405981236) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036711974) (lf 16040714439) (lf 69826438291535)) (node (node (lf 14832345237) (lf 128658296356966) (lf 14832345237) (lf 14832345237)) (lf 95509714816837451367415836) (lf 1117012018962530504) (lf 3260675)) (node (lf 125355869642914) (lf 55530236715075) (lf 193520355377184) (lf 3473719))) (node (node (node (lf 10134659219) (lf 3424627) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 120410416455883) (lf 59930565173323)) (node (node (lf 1261025489527668744) (lf 136351656640566) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 855784546461073558) (lf 6107619411) (lf 811059)) (node (lf 12819112095) (lf 4228341791) (lf 122060556427466) (lf 3326221)) (node (lf 100067236438178) (lf 125907840344261) (lf 15772475619) (lf 3490115))) (node (node (node (lf 10182981046451145187346) (lf 3416479) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 92484965266054652776169490) (lf 5436448837) (lf 1071986469458690250)) (node (node (lf 50031738740763) (lf 126457259802696) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051482) (lf 120960776315076) (lf 2072701)) (node (lf 10805821596) (lf 140200551866527) (lf 1135028616360984732) (lf 3375385)) (node (lf 102816082665643) (lf 12027664488512367419458) (lf 128108474425509) (lf 3244369)))) (node (node (node (node (lf 13020446866) (lf 3318163) (lf 13020446866) (lf 13020446866)) (lf 90673421238059478307651620) (lf 44535120437257) (lf 1612349146650951718)) (node (node (lf 47830836387863) (lf 126454038577176) (lf 47830836387863) (lf 47830836387863)) (lf 101716973740181) (lf 7449731147) (lf 139104127590573)) (node (node (lf 2214830107) (lf 138552827412566) (lf 2214830107) (lf 2214830107)) (lf 4094124077) (lf 999917878962077846) (lf 140203773386943)) (node (lf 3557072931) (lf 6644359235) (lf 140202699612319) (lf 3309867))) (node (node (node (lf 1695919) (lf 3506535) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 8560226109437932765320) (lf 136904835916005)) (node (node (lf 118209782210711) (lf 136351522422836) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579116744491030) (lf 5436465229) (lf 131407411994831)) (node (node (lf 2214846491) (lf 139653412798566) (lf 2214846491) (lf 2214846491)) (lf 139100906021037) (lf 1117012018828214424) (lf 3449251)) (node (lf 3691307043) (lf 55530505183301) (lf 7181475939) (lf 3391803))) (node (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (lf 1450158) (lf 129207314784459) (lf 13355929156955920744490)) (node (node (lf 119309428007063) (lf 116560715481146) (lf 119309428007063) (lf 119309428007063)) (lf 136901614280857) (lf 6107586579) (lf 1851570)) (node (lf 14966579355) (lf 8523341879) (lf 122060489179290) (lf 3260687)) (node (lf 3288653861) (lf 1026932878649893058) (lf 15772442787) (lf 3162439))) (node (node (node (lf 99516339626131) (lf 3539325) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 13758980293) (lf 1071985919098699946)) (node (node (lf 10404369013426501156891) (lf 139651399532616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105016045559979) (lf 990910679573102740) (lf 208915598770236)) (node (lf 2617548835) (lf 1144019321196298414) (lf 8523604059) (lf 3522841)) (node (lf 129205167038635) (lf 127007083520195) (lf 130307766132933) (lf 3375445)))) (node (node (node (node (lf 1245321) (lf 3490145) (lf 1245321) (lf 1245321)) (lf 11879686309) (lf 1477224663142137864) (lf 128108608643239)) (node (node (lf 10256632915856673923090) (lf 138548666662936) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 103915996881045) (lf 14027448523) (lf 1135037413930401964)) (node (node (lf 10805813403) (lf 1785946) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 119311441764505) (lf 2081020)) (node (lf 6778363941) (lf 13624713411) (lf 1004422578034032798) (lf 3391797))) (node (node (node (lf 1812111379) (lf 3342701) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 1663051) (lf 1117020816129425608)) (node (node (lf 963870386419859607) (lf 109963377180726) (lf 963870386419859607) (lf 963870386419859607)) (lf 105015777091735) (lf 114912858317001) (lf 140203773452495)) (node (node (lf 4228112411) (lf 139653681234026) (lf 4228112411) (lf 4228112411)) (lf 851282596235411612) (lf 1558297154224275482) (lf 3383707)) (node (lf 6912663591) (lf 11953940561512800755778) (lf 6913024067) (lf 3350935))) (node (node (node (lf 29138736029715) (lf 3449251) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 129207314768067) (lf 131407546245291)) (node (node (lf 7969714099905612644488) (lf 128655343566906) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136351858458776) (lf 186922681647172) (lf 3080313)) (node (lf 8191210140627843104918) (lf 34638576148511) (lf 139103053766861) (lf 3178773)) (node (lf 162730271342600) (lf 1630279) (lf 55531981545509) (lf 3424585))) (node (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (lf 12550824099) (lf 14832771277) (lf 59930565189677)) (node (node (lf 120407060603027) (lf 126458065109076) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 52232641372183) (lf 16980484285)) (node (lf 87650737709102135901454371) (lf 9371806279240076607646) (lf 6376054815) (lf 3277083)) (node (lf 129205167022243) (lf 118211393151171) (lf 1062977070778040516) (lf 3490133)))) (node (node (node (node (lf 147339658756124) (lf 3424613) (lf 147339658756124) (lf 147339658756124)) (lf 15906218149) (lf 128107668906183) (lf 131407143526567)) (node (node (lf 100615582834835) (lf 109963242962996) (lf 100615582834835) (lf 100615582834835)) (lf 846776247694688404) (lf 13893198023) (lf 61030076833871)) (node (node (lf 10805813397) (lf 1867876) (lf 10805813397) (lf 10805813397)) (lf 8389107765) (lf 136903762026697) (lf 3187075)) (node (lf 125905692565667) (lf 15235375299) (lf 6376005665) (lf 3522869))) (node (node (node (lf 3422740499) (lf 3342703) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 58829979607107) (lf 136355080077512)) (node (node (lf 10330320810210796666888) (lf 125356540198966) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 855785096552530086) (lf 5839167571) (lf 1076488969238724782)) (node (node (lf 6375858207) (lf 138555109113976) (lf 6375858207) (lf 6375858207)) (lf 1135011022027194524) (lf 122610379350219) (lf 3178765)) (node (lf 100617059360931) (lf 117111747289283) (lf 15504023779) (lf 3473729))) (node (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 1053962173263995074) (lf 131407411962059)) (node (node (lf 7969822190145161560200) (lf 139650460008506) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638576115755) (lf 121510599237829) (lf 16712016057)) (node (lf 2214830105) (lf 105015911309487) (lf 1135028616763703500) (lf 3211543)) (node (lf 58827831877675) (lf 56630151028807) (lf 13134568224772871192612) (lf 3260747))) (node (node (node (lf 954848893111279762) (lf 98966247473176) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661834773) (lf 15906611405) (lf 68726792429613)) (node (node (lf 120409073901723) (lf 138552693194836) (lf 120409073901723) (lf 120409073901723)) (lf 102816351084699) (lf 1540282755446259734) (lf 210015244632158)) (node (lf 15235063971) (lf 175926021685280) (lf 69825364451415) (lf 3375401)) (node (lf 1053944578930204834) (lf 963883583378350274) (lf 1062977070777794724) (lf 3424599))))) (node (node (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 1646665) (lf 1612349146651181126)) (node (node (lf 30238247673875) (lf 117657945423896) (lf 30238247673875) (lf 30238247673875)) (lf 11363464594523139899412) (lf 6376005711) (lf 139104127639757)) (node (node (lf 981886983818403986) (lf 128657222615126) (lf 981886983818403986) (lf 981886983818403986)) (lf 855786745484361882) (lf 122060287959238) (lf 17114718431)) (node (lf 15235113123) (lf 5033730115) (lf 140202699612375) (lf 3522857))) (node (node (node (lf 148439304618014) (lf 3408231) (lf 148439304618014) (lf 148439304618014)) (lf 3288719399) (lf 128107668906121) (lf 1044962122311188646)) (node (node (lf 100615985488019) (lf 126455917625396) (lf 100615985488019) (lf 100615985488019)) (lf 1396149973036711958) (lf 16040845519) (lf 13503584176538449985582)) (node (node (lf 14832607389) (lf 1884262) (lf 14832607389) (lf 14832607389)) (lf 103916399665325) (lf 977398781112287384) (lf 3326211)) (node (lf 125356406513826) (lf 46734412128323) (lf 23622975520) (lf 3506487))) (node (node (node (lf 10403094675) (lf 3473779) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 129206509478091) (lf 61030076801067)) (node (node (lf 101715094462613) (lf 138550679928886) (lf 101715094462613) (lf 101715094462613)) (lf 101717107974297) (lf 5839151171) (lf 679987)) (node (lf 14966595743) (lf 8523341883) (lf 122060556427418) (lf 3162383)) (node (lf 126455515504802) (lf 125908377215173) (lf 15504007363) (lf 3178821))) (node (node (node (lf 10182981059645553156114) (lf 3441021) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12282405043) (lf 7315529805) (lf 1071986469458690218)) (node (node (lf 50031738707987) (lf 128656283091016) (lf 50031738707987) (lf 50031738707987)) (lf 11584825526706189451290) (lf 120960776315028) (lf 25502392428)) (node (lf 10805821592) (lf 140200551833775) (lf 1826911) (lf 3408153)) (node (lf 129204361732267) (lf 12027736546106405347394) (lf 130307497681093) (lf 3260753)))) (node (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 1477224663142154308) (lf 13208364209366475784230)) (node (node (lf 47832447000599) (lf 128653061865496) (lf 47832447000599) (lf 47832447000599)) (lf 103915996995749) (lf 6375989319) (lf 1135037413930598604)) (node (node (lf 1946378261) (lf 139652339056726) (lf 1946378261) (lf 1946378261)) (lf 4094124061) (lf 122060220711062) (lf 140203706269886)) (node (lf 6778298403) (lf 6644392003) (lf 140202699579599) (lf 3457325))) (node (node (node (lf 13825851550) (lf 3539303) (lf 13825851550) (lf 13825851550)) (lf 7449468967) (lf 8560262138234951729288) (lf 128108608659657)) (node (node (lf 819742003801809042) (lf 138550545711156) (lf 819742003801809042) (lf 819742003801809042)) (lf 101717107957927) (lf 5436465225) (lf 131407411994799)) (node (node (lf 2214846487) (lf 1917034) (lf 2214846487) (lf 2214846487)) (lf 139100906021021) (lf 1794139) (lf 3482023)) (node (lf 6912532515) (lf 55531042054213) (lf 6778806339) (lf 3440955))) (node (node (node (lf 12013756563) (lf 3375481) (lf 12013756563) (lf 12013756563)) (lf 1450156) (lf 120410416439491) (lf 13355938164155175485482)) (node (node (lf 101715094446217) (lf 117660227125306) (lf 101715094446217) (lf 101715094446217)) (lf 101717040857240) (lf 102157552558725185994768402) (lf 2039929)) (node (lf 12819095703) (lf 8523341871) (lf 121510733455565) (lf 3293455)) (node (lf 3288653833) (lf 1026937276696404162) (lf 8634112179769926238370) (lf 3211591))) (node (node (node (lf 117108525670547) (lf 3359103) (lf 117108525670547) (lf 117108525670547)) (lf 12550856883) (lf 14832738507) (lf 1941613)) (node (node (lf 102815008792731) (lf 117661971955796) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 1761367) (lf 208915598770236)) (node (lf 2885984291) (lf 1144019321196298398) (lf 6376087583) (lf 3162395)) (node (lf 102816082649251) (lf 118211393167559) (lf 130307766132901) (lf 3391829)))) (node (node (node (node (lf 1638537) (lf 3514795) (lf 1638537) (lf 1638537)) (lf 12685025453) (lf 119310502125765) (lf 131407277777095)) (node (node (lf 10256777031044749778962) (lf 139648178307096) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 846777897163571364) (lf 14027448519) (lf 1135037413527748780)) (node (node (lf 10537361557) (lf 139652607492186) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 136903762043081) (lf 2081016)) (node (lf 6778429477) (lf 15235326147) (lf 1144036915530088606) (lf 3424565))) (node (node (node (lf 3422724115) (lf 3244399) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 50033081294923) (lf 136355080093924)) (node (node (lf 963870386419851410) (lf 116560447045686) (lf 963870386419851410) (lf 963870386419851410)) (lf 101717107859607) (lf 14027440332) (lf 140203773452463)) (node (node (lf 6375596059) (lf 2031736) (lf 6375596059) (lf 6375596059)) (lf 1135011022429913260) (lf 1558297154224209946) (lf 3211529)) (node (lf 56628540137507) (lf 112713432342723) (lf 6913024035) (lf 3375425))) (node (node (node (lf 46730922074131) (lf 3473785) (lf 46730922074131) (lf 46730922074131)) (lf 3557187619) (lf 981897982156300482) (lf 130307900334283)) (node (node (lf 7969822190145161576596) (lf 1523770) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 186922681647124) (lf 3080313)) (node (lf 1318945) (lf 69823216705591) (lf 139103053766813) (lf 3195157)) (node (lf 162730942447624) (lf 47833655337027) (lf 1603340847750594628) (lf 3457353))) (node (node (node (lf 117110136316053) (lf 3473791) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 15906513101) (lf 68726792478797)) (node (node (lf 120409073885339) (lf 128657088397396) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276715) (lf 1540282755446358086) (lf 16980353213)) (node (lf 11208532131) (lf 4228358193) (lf 8523604047) (lf 3522847)) (node (lf 837765199746654370) (lf 127007486173379) (lf 1062977070778040484) (lf 3539285)))) (node (node (node (node (lf 1417373) (lf 3457381) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 128106595147913) (lf 127008828350631)) (node (node (lf 118207768879251) (lf 116560312827956) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163456660) (lf 14966972619) (lf 61030076833839)) (node (node (lf 12684894365) (lf 136354743648356) (lf 12684894365) (lf 12684894365)) (lf 8389107757) (lf 119311307448473) (lf 3195139)) (node (lf 125906229436579) (lf 1017924579749298371) (lf 23623090256) (lf 3359031))) (node (node (node (lf 5570224147) (lf 3482023) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 1261025489527685140) (lf 126456051843126) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 855785096552530070) (lf 6107603027) (lf 1144045712696787118)) (node (node (lf 86441664369572614550798358) (lf 139654620758136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1564735) (lf 122610379350171) (lf 3195149)) (node (lf 127005338427555) (lf 125907840311491) (lf 15772459235) (lf 3522881))) (node (node (node (lf 46732801155093) (lf 3219847) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 1679437) (lf 131407411962027)) (node (node (lf 1269787) (lf 116561655005256) (lf 1269787) (lf 1269787)) (lf 32439015923739) (lf 121510599237781) (lf 16711884985)) (node (lf 2214830105) (lf 105015911309471) (lf 995415378645057692) (lf 3227927)) (node (lf 58827831894059) (lf 56630687899719) (lf 1603340847750348836) (lf 3342667))) (node (node (node (lf 954862087250813074) (lf 100065759117336) (lf 954862087250813074) (lf 954862087250813074)) (lf 29140480991253) (lf 8707854109071898132676) (lf 13429720636300764741676)) (node (node (lf 120409073868947) (lf 139652204838996) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221098) (lf 122610110881991) (lf 210015244632126)) (node (lf 11476983971) (lf 175926021586976) (lf 69825364451407) (lf 3408169)) (node (lf 1053944579064422562) (lf 1035941177416278210) (lf 1892455) (lf 3473751))))) (node (node (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 44535120453701) (lf 1612349146651181094)) (node (node (lf 47830433718291) (lf 119856968712216) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136010772) (lf 7449747535) (lf 139104127639725)) (node (node (lf 981886983952621714) (lf 1753174) (lf 981886983952621714) (lf 981886983952621714)) (lf 1548349) (lf 122060287959190) (lf 17114718399)) (node (lf 8338730055520019054755) (lf 6644342851) (lf 122610245099679) (lf 3162411))) (node (node (node (lf 1433759) (lf 3424615) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 118208171532435) (lf 128654940913716) (lf 118208171532435) (lf 118208171532435)) (lf 1396146124410372118) (lf 8781650092566125297862) (lf 13503584176538181550126)) (node (node (lf 8117414157133615939732) (lf 136354877866086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665309) (lf 1117012018962530456) (lf 3350935)) (node (lf 125356406571173) (lf 55531042021443) (lf 1859683) (lf 3522871))) (node (node (node (lf 12013707411) (lf 3506547) (lf 12013707411) (lf 12013707411)) (lf 401455) (lf 120410282221763) (lf 13355938164705535475786)) (node (node (lf 119307280507029) (lf 139650191573046) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297269) (lf 5839151123) (lf 203416228479026)) (node (lf 10671579287) (lf 4228309039) (lf 999920078253801626) (lf 3211535)) (node (lf 126456052375714) (lf 125908377247941) (lf 15504007331) (lf 3195205))) (node (node (node (lf 99516071190675) (lf 3473789) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 10404224882845128286226) (lf 1638472) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834533905444192282) (lf 118761551593620) (lf 208915598770236)) (node (lf 10805805208) (lf 140200551833759) (lf 6376087639) (lf 3424537)) (node (lf 102815948431523) (lf 113812943986883) (lf 130307497681061) (lf 3342673)))) (node (node (node (node (lf 4899151881) (lf 3408225) (lf 4899151881) (lf 4899151881)) (lf 12684992683) (lf 1477220814650114056) (lf 131407277777123)) (node (node (lf 47832446984211) (lf 1245208) (lf 47832446984211) (lf 47832446984211)) (lf 103915996995733) (lf 7449731143) (lf 1135037413930598572)) (node (node (lf 2214830101) (lf 125358956118106) (lf 2214830101) (lf 2214830101)) (lf 8389107771) (lf 119311441764553) (lf 17114833145)) (node (lf 55528894275619) (lf 97322144410151951708749891) (lf 140202699579551) (lf 3277107))) (node (node (node (lf 1204243) (lf 3359083) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 963857191877664914) (lf 139650057355316) (lf 963857191877664914) (lf 963857191877664914)) (lf 101717107957911) (lf 5436448841) (lf 140203773485263)) (node (node (lf 4228128799) (lf 136355146301546) (lf 4228128799) (lf 4228128799)) (lf 139100905971885) (lf 52232909905947) (lf 3514795)) (node (lf 3691372583) (lf 55531042086981) (lf 6778806307) (lf 3522875))) (node (node (node (lf 801725406134829203) (lf 3408249) (lf 801725406134829203) (lf 801725406134829203)) (lf 1466419) (lf 129206509461699) (lf 131407546245347)) (node (node (lf 119309428007061) (lf 125356808634426) (lf 119309428007061) (lf 119309428007061)) (lf 136351858475188) (lf 1744981) (lf 3080313)) (node (lf 14966579351) (lf 8523341855) (lf 139103053766869) (lf 3326223)) (node (lf 3288637449) (lf 1026937276964839618) (lf 1876069) (lf 3342663))) (node (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (lf 12282388643) (lf 15906480331) (lf 68726792478821)) (node (node (lf 120407194837147) (lf 119860995244116) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648939) (lf 52232641470487) (lf 208915598770236)) (node (lf 6644097059) (lf 1144019321196232862) (lf 6376054863) (lf 3195163)) (node (lf 129204361715875) (lf 127007486189767) (lf 128108474179749) (lf 3424597)))) (node (node (node (node (lf 368669) (lf 3375461) (lf 368669) (lf 368669)) (lf 15906250925) (lf 128106595147973) (lf 131407277777063)) (node (node (lf 10256777044239291965458) (lf 100067638165556) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 846777897163571348) (lf 14966989007) (lf 1957999)) (node (node (lf 12684861595) (lf 126459138850916) (lf 12684861595) (lf 12684861595)) (lf 4094074925) (lf 119311441666201) (lf 2064632)) (node (lf 55528894341157) (lf 13624729795) (lf 1144036915530023070) (lf 3473717))) (node (node (node (lf 5570207763) (lf 3285391) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 58829979623499) (lf 128108541542600)) (node (node (lf 1253401) (lf 117659958689846) (lf 1253401) (lf 1253401)) (lf 105015642841239) (lf 14027440328) (lf 1144045712696983758)) (node (node (lf 4228112407) (lf 2064508) (lf 4228112407) (lf 4228112407)) (lf 1135011022429913244) (lf 1558295504352788506) (lf 3227913)) (node (lf 56628540203047) (lf 117111478853827) (lf 7181459523) (lf 3408193))) (node (node (node (lf 46732801122323) (lf 3506553) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 1053955576194228418) (lf 130307900334251)) (node (node (lf 7969822186296669536392) (lf 136351925076026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638710399019) (lf 1531270608053633044) (lf 3080313)) (node (lf 2214846489) (lf 69823216705567) (lf 139103053717709) (lf 3227925)) (node (lf 162730942431240) (lf 56629748359235) (lf 1603340847750594596) (lf 3195211))) (node (node (node (lf 117110136348821) (lf 3506559) (lf 117110136348821) (lf 117110136348821)) (lf 6863008549520194945170) (lf 14832738501) (lf 68726792478765)) (node (node (lf 102815008776339) (lf 1736788) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276699) (lf 1540282755446358038) (lf 139104060407996)) (node (lf 11476967587) (lf 4228259873) (lf 8523603999) (lf 3391779)) (node (lf 1053937981860438178) (lf 127008023044291) (lf 1044961022799544484) (lf 3359063)))) (node (node (node (node (lf 1679517) (lf 3506533) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 128107132035269) (lf 131407143297191)) (node (node (lf 100615985504407) (lf 117659824472116) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 16040714443) (lf 69826438324303)) (node (node (lf 14832378013) (lf 138553766936676) (lf 14832378013) (lf 14832378013)) (lf 8389107741) (lf 136903762026649) (lf 3219847)) (node (lf 125906229502117) (lf 1613893) (lf 23623090208) (lf 3408183))) (node (node (node (lf 3422773267) (lf 3359091) (lf 3422773267) (lf 3422773267)) (lf 16040452263) (lf 12175328513094859710530) (lf 61030211084363)) (node (node (lf 1261021641035644936) (lf 128655075131446) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 828762948696850582) (lf 5704933443) (lf 1144045712428351662)) (node (node (lf 10805829787) (lf 139654889193596) (lf 10805829787) (lf 10805829787)) (lf 4228341815) (lf 121510733373595) (lf 3244301)) (node (lf 127005875298467) (lf 125908377182403) (lf 15369789635) (lf 3547567))) (node (node (node (lf 46732801187861) (lf 3375485) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 5436448843) (lf 131407411765419)) (node (node (lf 50031738724379) (lf 119860189937736) (lf 50031738724379) (lf 50031738724379)) (lf 94902964506261946789871642) (lf 119311307415701) (lf 136904835801273)) (node (lf 270365) (lf 140200551866551) (lf 1135028616763703452) (lf 3277079)) (node (lf 58827831861283) (lf 56630687883331) (lf 130307766132963) (lf 3178833))) (node (node (node (lf 954862087519248530) (lf 102264782405656) (lf 954862087519248530) (lf 954862087519248530)) (lf 1387141674136125476) (lf 1695823) (lf 139104127639781)) (node (node (lf 837756402579759250) (lf 119861129461846) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221082) (lf 122610110881943) (lf 210015244501054)) (node (lf 12013854883) (lf 175925887369248) (lf 69825364451359) (lf 3424553)) (node (lf 1417261) (lf 1035945575462789314) (lf 61029808365639) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cf60ca89ba96771974182472b904e1cac43986fa90db19b42ea47338e6621b45384b3987e218bc28a842e966f14543704b3582c2167a599c05d05052cc60d98606965f0d2c53882a3165b21cc3d0c8530f412cae4398b2990a6209a593c19504fe278c4de4b2590ee1cbc2694ab395661b52591c5c30cc52c8618482e2963f1ffc40a87a4963b001400385cc96371fe44318840963312ec1ee83ad09ea25fc2694a2d87320e54215485182c21b4c2cf8a2d10a1299e5338b08962f06541434b15832a27424c0c4bb13012c4e3fb884c9623023427b4b0f8976134a586c3d308552c2e4ec89bc961312ec26a494b9296206a583c1bf0c512c162d585d69607115c2a54b01868a27f257fc34515fb05841bd4afb933a0a1a57cc9d90bad1ef62e686ca8e631cc43de4af790da1ccc57ac8170bad2bce34c860495e32194395881b0bad2bbe2b886fa8ddb12ec26a8a3f0dd92bb60b08a969293252440d4aeb858e099414a4ae98d32181a573c4c50e312b960b080bc95c70234570c33f05492b7e33786e695bb06cc3044adb8cde1b924b2c96505491e762d58671075e17523b1c79d10de1d8a56cc2590d8d1c7642e871c95af05841bf4ad580b2057405e4ad382be1cf639e8024840f081c568c20306f12b3e1e984f8959b023427c4acb840e080c1bf4ac984a20a92563c15906920df2562c0590501285602e8a149587020c2864ac182c2030255fc6970352181a55ec253061209fa39dc73b00352aee50486d295731ca44308a72956f12ec38dc05d09a91c6638d8718956b0f7427a4ab390ae1cbc26a4ab180ba0a02557c3ad155b175440e84d29557076c0ef85330a622aa606f80e5154f10ec21b896a954b278c2eb4337872611ac1e74335866e007419a4aa3809602b2550c1bd0c492a7e0de8622953b11dc1e44a9b88ee0f3a54cc5bb0bed2a5e00780c2952b243428888fc9527152c2a1850d0092155407f49758aaa25d2548c3ef0c412a3e2898508951b0cfc1bd4a8b94461b3a3eac83d0fa92a262d381a90c512a1e2b3859e950b0f4c3144a8386aa28da540c9e7109d29fe1e284e694fb06a415f4a7b8dca29e64ef885e94ef14643704a758ae229c2539c31b0dd129c61a586fe94df0f742b88a6d946e29ae4e584f494d3214c3fd4a6792fe13d23fbc86f0fed2996411881694c716c4530c3dd0c09297e2de86ca944f01bc07e804e8e9f12145134727804a1c9c3a74a5d862a0b8a52dc4c30ace14ca52cc6c90cc9295e07e854a8fdb1fb4431880e94ab0e441fe4a538d461bea528c2c70dc1293e07e83048f0b1cc43c2477f90a61dfa526c9df102d292e0a88a49847a0dba523ca410dd129164f689bc94870f142f94a4192921e5251fc9490fdd28f62d48604947716a43044a3984da0d7c17f4a378ae21bfa51ac3f10c4128ce2cf86fb1463277c4064a2f847a00b2516c72b102125e64bc886c94571e4c3db4a2983522712513c4870df51e4e43187929033218c40c4769902a1da2512c79d10de1ed2511c72b10a11db642d876c94431bfc24886fc8edf099c17f4747804a03a43a3885d0edd287e229854893c31b4c4f086fe943b1ccc43686fe94370ca417f4a19852617e250bc3c70045285625d84d69427099416382bc94230c3c37447818f2e074c396c72d0f01283e2c18a0d88a2152a505c68b004528264278a0790c62182502c72910c21ba2501c9df0f21280628886e08ef7074c3bd886c93ff258c3c849fd8ad61bfa4fdc5650a0d27e62c3850c93ef267413f479b8e621e6a4fac7ed0e5227ce42786d293e31b5442788630f260a0a397c72f0fe527be1e9850893db135c40ec81d107a1fc24f5c7f313d320543cc47d18fa2279e43187ec93cb17644f1c9890f2d278642689df90de21b24eec8231099276e2ec89d9933e1b524ebc6c9052927562c2850c93a70f6c30249d18b5217623d4c7330f51273e1f889c6939b0f8427a84910c09272e3fd885310e515e6261857907c213d24e4c3d30c09271e2878508933b1b544ce8792938b099416382be93871dcc3c4c8370f112706129831504fd26fe12881b3050618243c8882390de208a4dec3ad0bb126ee2d485d6937304942b0846d08f619a24dbc5110a0d26d62fb85f508f20f224d9c4a3135526c6251802c935f07cc33549ad8b5619bc323482f90be21bc41749ab848200b24d4c5ab0c99269e237821100451dee437877a934b0bc42a249a383c60c024d0c5c10d95267e40c899d90c6213a4cdc091011e25424ccc7a3105320f4414499780a213524cac27f031217e24c9c3630b1e1c324c8c12505fd263e17f898d82a215124c5c0fd0a892626396881c930f02341524985875a134a4c1c1b30545260627b84d512ff25e43fb497d8b861b2a4bdc7290fda13524bcc7330fd525de0d085f892d3000c0cb896892eb154c0114973865a257a4b8c6650cd608744b7c46f00451cf63a3871f80361c7c39e47198e32000a4b6c5c908a619a24b5c00312d3006c38c885b0e75259e36a82a312cb21344b1c86f0f39258642686ce92bf1a1c342802292bb11444adc5890a8525661aa86fc92af0c6c373495587e214121f3c3e712a711341ce4951836a06dc4a7c003004a1c7442e8746929b1d1c012494b8dca25263958864928f0e541c98662928b028c284494380ea139a4a0c1150045) (ReplayFast.packedGroup 6 0x19bc4904c71829603fa637c93318d22482636cb1b0cde1752635ca71116131a62d585d498cf24b4337891a989f16f44248c4e98cb0d5437f4c638b2212942cb8027029e1afc30a850898c3129435f8c5f804e166262ec5cb0b2b09a436545918b2a00a42c84c5b8b921b2a62cc14f015d315e0a780b498ab17143104c5384d21b2c0bd829498a303fc2a44c4f8b7a0efc22984e90cc6200c2a486811281313645d884b112d312e004818308aa19aa624c5c9188f172c0054c45988615842714c4389ce048c27148498a9a2122546c0a9057921be1c983bb10b5211e002826b108d218e52086e690bb007c07f44f18f82182427882a690b7198c40186948fff05dc3ff485385960b1c44788c102c22a32425c1951381212629d85511006008a423c06f108b0a6414b82190345210e229844b0a760f2c27148418a3620fe31786e0907b094c0ca827e906f09bc138800a902b16f41df880b88a60e72404c51b100b18c437048038cc6084433547ff841a06823f4c259067e06cc15187e5944a0de23d9c1931375006e3d9801a80071ecc00147618f661d8239cc7b30e71009640580248e8320dc3a04725906e1c92391c8370e451f6e41b87e48faf20dc3ed472190961c823aec84b0eb91d5e42587568e6f212c39b47c390ba1f5a3aac85d0ea9133642d84cc8f0f216c3c3475190a61d423e0c86310810e3e431838e82e7218c0b947bf90c620123d5c8630f551d36437874c8f5f21bc401413d8f7e04f2020c7bf00811e3e3df87ae8ed71efc3b54743902a1d0a3c6c81510111dde40a87fe841720f410546c790921b1a3bac8470d8d1d4642186c68e9b20fc363474b908a1b1a266c7e909990e3e3e0838e8e871f0c1c742638f1e098a105c78d041505ce3bb8172827b1dd409e40418ea20102012c74d00491d063a5802480371d0c00d473f8e7e006a392c7410035000e39280028e471c8c00147218e42000a532c5a914c92dd62e28b74967f013459f4c418b522f82612c5bd18492fce1378bf29437099c50d4aa18b8e2a8261fc631166d2f262358bc8959f0aa415281a90d8a2b3c3134c3d824a158c61dc021067530e62288542986f11443344c3587f218a2619c4510cc530c61518c2f965a1bf2616c4510b861aac3314c2b88a2129a614c6590a911e564298794984f15ec477483190c620c2612c6810cc611ac2f94a0994121b4a611c14b05fd30860f582fc8e8b1d140124c1f842207da190c3210dd130762bb86fe983701641908280983315ec26184f4982f094404682a7163e13ea60aca070ff11c7638e800294b3296417e4c1383e20bf2608c6c516211f1e42e87c6981f011408a807e981b05fc0be82fc981702344414c09841a0bf2603c1b50b6a181a602c6990df5300e0f982fc98030e7c2ec4b9584ea2e525ffc3e90a092ff62c2870c93bb27743674bf797ee18125fdc44f07392fe626188ee97ef1b0427c4971878617ca347c30505fa045c4b8468d8d1a008434747cb90b61f2a5fac25906aa0b8a5f9c1bf05852fc600f801d0d210db60a68151136d0dae1b6802706d52e9e1ee86cf162613ea5d2c6c3174a1bf2413cba7104d2fbe11d81f697db15642ab802297d715bc2d1848309e92fa600f802106652f9616480a317ca03645f3c41d0a112f9608d8163028a141a5f1c15106dd2f8636889dd0c112f7e14c8295024201ea5eec30f11a52abe2d48aae97b709645ecc33f05452ab625e8aac908321043634bbf83662efc3024bd7897a26125eac25304a222c25e9c51109c92f2e0ca8bcb16792f460a6850c979f001c5e6c009171d2c6e2d485ab12452b6656c8b1b16211d1642d87449797278c13f4bc98726115a532c60514ca17525e3c191062e095413f475f804a024c3a588370ebd2f1619e870c9787094c13f4bc189a620742ec4bbf93320a8a5dec251130d252e4a585d4977709b416147ef90a61fba5dcc2fb0d952ede13686ca976b16ac5788a109037214c40d476790a61d9a5d2cba510e92ece16686e0976319842a54bab84a22eac53947d390a61f4a5d7c50f12a92eb62d8869916612eae4328ba98f420a923d3c7bf0f4d2e9e42988730df92e96414860495870f4c5614ba3800e01245814ba18cc20c125cfc04d01fd2e762dd8b989737001c1fb80ad0a192e6613286ca972f0eb426c4b9580920bfa5c9c1610b492e4627a860510521ff25c7c2770d951fee43288530ff613d25c6c5e30d952e2e2618ab497130e7c5c3c6cf1502134a5c2c6390be527a613586ca8fe71fcc4f4828097070d1437e4b81811a2c441a58b1f05492dfe152899b05451d263a48024946328c42cf4813902a204a5bec56710a12dee00380fd16052de61cf85d490c3060c365482f905e1922394c72910c1282650486ee96ef114c4b682fb0a95218643086e496eb17cc30a839c96e701441404a47948e09fa5b8c8650dd12dbe0b08b1116c72d8c2cf4b6d862a1ba25b5c08309ed2da61338a5e96cf099c3654b65860e1ba25b1c7f710192d860d982a696bf208c42f4b5d8dd206545adc86b0f3609fa5acc6bf0cc52d5e03a80da96ab29e43744b5394f21bea5a8c31b169f167c3748b4d940e203a5a5c2c901b126be2e589ae93df020c4f74b4984a209fa5a0c05116812d1e037829a968b028c5474b43859e01d41684b41873e139a59fcb1d0d95)) (q (ReplayFast.packedGroup 6 0x19a20f0c52d03c21d1c439887110f21eac3988788907f148441f4d27860e0b8a5a5c0a30a322d2a3c4c79504a623dc1a283091a0e0de41408bc305c60b8418882470066062c3c48d368e8f14b412988f7111e0d1418486ff146e1bf45108565120e34e428c88c11a4a1e4c3d58d030e8d343633189558de2150a3c3c51512a907866ab88f680a7014c2678d0d0f6a21cc43888790f2a1cc43d5825312260d14184837b06f20a045e182e305c20c440af82470066062c03187530f0e1c6466f81e09a1b35fc3da4cf7892a12d23dac3450dfe0c4e2b5891280a71c54267852d068a343466584cf04a61bfc51b8a210aca15dc4858511136e020c029889319c623141528d251a4e258c3d587b519ed014e37f857714421bf42968253061235f46b087b90f6e1e543d583130502014c1704d0d868a14b42678d0d19961bf2686c7150a5a133c16a86971b1e332c2a786ff146e15946a385430a8a1394271846b072635940398069128203fc014800b1a1a2f226c8cc710a91363e2a7852d099e332c6b086ff01ba15942a24d8d802a036a6c5c51b1a8135ae6b585428eaf1d5c0314d898bf2361e3ff86689b0b017c5844d8387ee002a6c0c2710d9535fe43c87311afb0d146bdc30915f935e625085969aef09bc6bac5cb0d9535ce13789a09ae3037c2994a8583522a126b7c00f081d35b66b285489ad7052c2a44d69838218a26b3c1bb0575359608a804500f1358e08a84e89ac3094c1848afd05c6357e3d587b69abb18b451a474784a60a0417182e100ae04d43a34d5b87520f926acc67f0ded2b1633f85f88627094c1898ac49aaf0d14515c253145519ee33d87b2998f09646634d55861e2bf205cc0b90b3d354e2b58d5294f329e437f4cff826200e40744411895a0f64208499d933a0a02190c253062a0c84432885f0f2a1ea467f4d4f9a9e354e37f88711aa3281c5b64d4f8a5a094c2b88b6d1a9a23b450388830a32349260dc3211482306a6a6c5750aee094c18a8b6d10ca217c3ca87a913be0a0417182e10dfa014e02987469a9721a4409859e951f144c5474d498062131c27b4a8f81460af4547826f04e2138c1c8800a9a8f144428f88849a8b1b243114d43916a220c69c88ec9a830f142714d3f97860c4469ec18b12d52dce263803909ed19161df84e2850b2dcc272401784a6219442f87950ea21ea417182e102e219140f08017032203a402b82848edb1db439d4d3b80be0a1269cc51919c134de1298d030502015c0744d358982015c26a4a538b0229ac529474f8aea1d3a699c05b018534c62d785ad0e3934be2b88d089a5b12fc260871c9a331e64397879713123462695c5bd0be90e963a287490e420e9439d4d2982fa07d2693c7910f26277c51b86ff1216159428c85071a4a028c4624d258f3e21c415286ff13f7020c4fd4a2b861228aa691c4bb1219348619f88c69a3f1fcc5844af58e9a2bd268ec51707e2142268dc3f9005934661d684d30d8226f268bc227045a074268ac6d3109e279c3a287490e760e943908d138982015c55943a5897e0e94269474f8e9e16723c4c7710ee61c843c48d0f03c1270e07489c303c1344628a84309a1f12fc2db87509457017457e8a2b050134364af8d0b8b9607a43324d09897613da683c3091a0b05641bd4d0384a60c4c680c05f050133fe140810d05c533f62de86830bf1104e007841299ef094c1a2830919ed33ee0ca899d178533e60ca85dc999721e439888710f5621cc3ca8253068a0c24665474784521d1a67bc28105c60de457e837b0066042c12380630eae1d22664c033199133d624e8bc899e706cc5974cf18f1e21e2188c2530621134614186c109a21762677c4bf09821c62676c4cb0e4133ae0ca8ce499d3003c5604ce7880e1672672c8190f2617645a0828299c7144c670c0a30a0d337e2db8cdd89921f0266dc1b1035a253a66cc51309c5335e39d8cd5895e1672669c5f70be6086c0d04cd181460af2188c311032209fa0dcc1d703aa05ac0dc47cb8f961f1265bc4bb10e621dc3f78a69196e1d42667c9cb0df53336123873c99970a041718afd06f6042c019812b199303a403187570ee1331e1aa82a4998b16c434c87c110e21bea661c75300c5330625183fa997f2c444604cbd8b7618ac3104cbb877e0e7265cc5bb0be5082e36482bc83b7064c185824903b6082a072c0e512d532be3df8533195e14c265bc81309ea329c2ce4cb58766000c3e44ca78716120c26a84d300ae101c2318ca6996716a42d588f30d5223d2658c2530f8132be27a84f7195204c43e080e704aa32b63908770995704b401c810b01cd082e339820a995316a42d78c9e994f0ecc3e287cb0e3216d41f2475d8eba1d22652c26f0389328e6328ca18f8221c264ec5af0b5a16a42698b09075a015c64e4c9f891232761f280030f9d326e1d784d2993322842b3889e94070d1441e8a030dfd325e26184f6907b0c2441e4c93992632562b5857111fd324e48685671229324612c82a2991f07943334c8d8b1a322e2c7802c9913125c250842e990f002c1cc85088d1f07cc3474c8591a6320e19f82e289f7023427d4c81917e19bc45d4c7f837a18a263ec02b093a19ac40181f498f7128424e839c98f3053c05944b7892e12da63bc4a108052ba62d88ae898d731ac63ac3450dfd31be6378c739266) (q (ReplayFast.packedGroup 6 0xa940d9808d11153afe4818d5311993af62108a9c898b0e0c2624ebb824a04641804ded9bda2c2275cc47907953ade36c8cd29d6b15ec37d4eb38b563882758c51d00f13abe28e80d29d5b11ac22a4eab822e03fa754c1fd043d3a9e10681f49d4b046408049f784a227da751c5c30d5218a2750c1a305353a7e0d182949d3b170c3144e998ae216724b4c3af074e25a268bc9cd07be11043a147b38b523a6c3d98d171d39123627c848d09ed1ece4dd87b31d313a7666d894d03a2081438f4d178362345c3034e9b83263a660c6896a9c3712ec26b81951d2e0e9c14182870d86095c70d85d70e42082439f4e97831e09541414a81811a02f2520ca8109ad27b602e89ec938329044e04e958c7e14c2707c5c30d5a383a6cbc147015d27b61d689ed1b2d3a4e18b8197050d3a461ee8e8f8986159c27a4e8d8d9e21344ef89fc9d17017472e4e8981560b0a743ca691a5d3a0e2618e829b2f06546cb86c313793a1634c86fc94fb020c53e4e838af613da740ce370d8a1c6a73fc57b0dfd39f618d8e029cf7130c2b384f69cf3150c25286629cef1abc2c4870c9ceb027c1694e73847a0712738c16100ba02f2737c23f038939b650387b69cd707141614e6981460b4a115c22b044a0de2562c5bd1589399e12e84c10f8112162d28485096139961d0896a959f1e845348ace9cc70ca414d4e61940a1eda72fc5a70d95397625e84d49cb71e8472cc87314e9395e36e80d09cab0d8417e4ad1862e2b4413f404180ae0102729c51309cd3946387833a9c9f07c41824e4d859e0342725c1f10cd5392612083709c8f07c41b083049c8b0c6c1a5825110e621e43ca87a10e6209fc1518e438396390618d83789c7f07dc1814d3d84a20d2404882a49a03064469e4581863234021ecc58107b213d271ec141016938ee1d387209c73159c5884e378636017471ac2810f2a38ce4328a729a33017468c40bf817e1d8c1534e318366305e1ee8c169c5f070c3144e2d8d3e1d12715c03301cd38a611b81f686b30d6404482a496271b4c58984f88f631c943d8443d870a10f2713c7a7054d27ae25e89ea9c4b024427b4e238a1a143c1fe49eb80ba27aa710c6d10e9a2132683c5650e1930761a18d0686af0d5c60e4e1f88c62c3a70ece1b06f6043c5844e1b82222c2270cc5170a0d385e0ac859e9c2b0c3c3734a09862a2822709c057050138460cb831704fd383e0f886649c1b153c2744e0b86960a8a704ca070dca279c3e085d109a5381e0ca8af89c0b05440a583009c070584700c37b15161ee26ffc0db01ae02840b14dfd8b5a16bc38c4d19832a34641414d97832a0eb44de82830d82365a6fdc31b0501218e43182809bf321943734df781b6035c0a0816299ef10b467b84309beb058455b8df38fda167a6f8c3ad032a2f026f7c62f07f537b669a8197031e017c6f5c3af074e25aa6f4c6e91bcf1d3442f497f89762c444bf871a9bcb058c09f8ddd0a89378e0aa859e972316c45c84de1893a15226efc14906d137760a281629bb715c46354b05832e2c126ecc6830d02008a6ebc2cb0ffb01d414b4377836602341ee800f159a1ff4400872d0ed61e9c0ea80c106ee0aa26eac3df07c2253a6e9c32f0662008a363c7a70d8d374607a85488fe712ec02e87f309ad373e1c884029b9b0bfc10783049797094418d8bca9b971dbc1818239183d372618d81951b91369e2d38da70ba9372640d87950bae371e361827e9b8b0b1c4e282bb00860d740574dc386be0bf26cacd950ba937062d782550ea125a60c789689b7f0d9c0574dbd8b5e09543e04dbb858e0aea6dcc5110a0904ee38f813a93d70c5414089eb09a936de2c686b30e1936d60a380ac9b6717146d8c5c7001504ee246813b129936be152822b054d285e27284e7024a285a6d6c3c10f6936ae28484a114a936a62518a549b4f0e7c271457d8afa1bea6d2c4bd0a65368e02180789b4301744ce4d9f81821dac4004d9d90be1ebc298478f8f1e21aa6cdc72f0ee9366620b83910795365e4f584d69b2b26243a54d93832a074a505c6891415363e2d887c09afb006c3f34d5d8b7635726b3c6050d8213d2682cd05129935861378d669997332c4544d5782c20df26a9c1b31921353e2da81ad0c0d35361c98d4b88d60f2a6a3cd6509d1212e520884a9a871b8c3894d3b9a962db269bc71f02b2091c4a64d2d8a3629fa665c017127133262a784e2969b01444ce43d587aa1312555c15f0b3d28861e287b58a1e138a3c5c5bb0c7115de28984e48643153c27242298a422012029ca070f3d005e02983150e2a094c2bb83451aa608a45b6885f0f52277c17186ff14421bf409a8016845308a46a988ef19960c8437f8a371a9e15946a14229862a094c5a68d5315561ed200bc25310be1ea4170822905c621943ca80250e8225343c58773002e130469680e9031634ea60dc5f50bf218c41e44b4d956229065208b6c9557094c60d8d531a99280e52082808aef014c18a8253099e280c2b58577068a2aac1908b6d10ca217c3ca87a9050233241714aab96da21ac3988d549407133c1a28d530f6b332c37f44c5898a13d23c4cb6d169a16720f0c62b0dc1014e38a805303c21c4a3a3c4bb09e907860f0825311ee244c3da856b097a0d14184887114061f043d587bf1236169c1708aab0a62076449684330cfe) (ReplayFast.packedGroup 6 0x188c31683faa07b0c0c0a48100a0770bf41818363020140e63168a90a06f1bdc81ac32d20670cac0115031865a282a817c4370e7940b61a588b6905f0a545a1829a8cdf16ac56f866f105d3c8e1048f22a05704040118149065640a60f382fc9fdf0be47f7502780d23d9a752c30305fa05247525025897638824b3c1b312cd065e0cb89bb041209fa811c3ef0c4d40862a8854d0045407e03a901d823e139278dc5ab1e35406e10d829aa03316242c5802c978f1c745e3871ea02f19bc4a5501597da1a4a809c47908f613a2808c34b1271403e2818c78a01b049419c500b843a086c14e50098b3a2aac6be50078c5e10ac2138521002540164af8664a007141428685170159400624f8fff8a9627542a18c2382323eb2410c5070f37010c056478586c20bf411d870c86eb054461141d1836616a40ca85d9102e20844b187850f360a8c0e8837504fd3ff6364862518aa3fee11f81c29ff309c400289c5058e010c4224ff786961c025becb7d120107d63348663047607d27f8c6631fe2199a7fac33f16fd3fce04980610eaa1d6a7f8c5cb1fdf08e40fa4fed82460a5a7f5c3c51a8217cc2fb8c4308f63fa610d80229fcf17cc2fd8fe58b8206827f1c49b072e11527f0c0a905853f7e139800a9fbb001c0574fdb8d6a1c327d6c1471f593f660a88fd49faf18b43114fd5829215127e9c0f506053f461f6850494db12ec5364fcf86ce3f361b2802c9c5716c432341358a6e14c409a8e2a9f9721943f78b0e9f93053402740998132002a5a9cb530dc93dc67b886e49f8f07643244fc58a2a3d1a381c7c110e21c0a7e1c21905f9299634c8a649f831a644134fbf9132096444b4fbd88da115a7ddc5670b393ee625d8fb79bce1b927dac195119d3ece0a683689f63152c2a1811901fd3ebe00e85629f5b012407f4fab912e21ec44c8fa9867e35527d3ca7311513e962d485d49f4711a42a58543023211cc2b14469892611a425a4fa1866e152c2a18f9f823211dc2b1471b82c237cc38d4f9d82420cea7cdc30502fa07123b1c251011a01740b089870ec602f27ccc42d085e11c41e74f978cda198c6334f95847e00b2653ce371109327671b888a98db1b046534b058976327200bc279002d2a3631e8c6c8d7319cc58246b784e22a322afc6b700561ae22adc55b003e157a657c4c3195d3b2e3618eca9f271be46654f9184f2332a00bc6f9002d27ae12989ea9b8b09b46e2486f872a21ba625c6c91895327e1c48c9e99530e346544c7d894a31f2579c5b115e531fe2e38c7e9de3172c7784dc384da370a65dc5bf197534a611b8d289e8f126c7a34f078bca3c1a753c1771d4d36d60248db49f1f10b424a843095232a440164d978092365a7c6c9a514bd3e2e3b587f49f130b241144f87873e17ea1aac35519213e16002819d17bd29f63b3877f018229f40e94f8384e61b2a569c15915a53e064f38b0e9eff14647bec2cb0dc13dee136835f05753de613280a3058a0afa7bbc00500f11e06007878116653cae1328bdf1e5600147794f75862a218a7b9cd3500be3cfc69f4b5b86362d6a7b8c73310bd3dbe18a86e69edb0d2c7634f6b82fe070a713c17f0d9520b6713882c929716a44a54f6982ee068a3d8c3290ded0c8e3d883229ecf14742724f6580a20a727b1c075053537e618d8dc91bf1341e683859e9ec300140ba8bde9ebf09944be4f5d84a20a9a7adc30714713d66133897c9eaf001c03c4205840a08241bf4f5588ca16921a7c34f0dfd3d4e2d486069ea315ac37d4f4f84ca36ea7a6c66f0b562b7c2eb830703120a527a5c1750345209e1a585a90366209c3034f498ad629c27a3c39707f939665348e589e8b09441404f43898615ec55a486f877e21ba7a0c4bb170d3cfe1d484d2994b0af465282c09e7b020c5094f3b833a0a6a79cc05d1e6f29cc51f8e5c9e6b06240e94f338696261a798c4530a853cbe31d8620869b0d341a78e2c9e5b09645704f2b8532010c5ef4f2987320ff2793c39908053c9615f82bd030239ca791c20506f13c864ee86049e3f03f41814f1d93ea397278dc66f0bad3c6627480690a51043e0878d7d9afa12c278bc7e1096139b6736837a9e2b165c2834f1382c228c2788c395079d3c3e07e854892970eb44a54f0d80a2030a785c39507953c2640c87f89e0f0e5475c4f058986328473f4f03981a070a780c04b0d953bfe12d81ab1c15098e3918262930b12ec4c24efd87f6188277dc0db01b2010c05a4ef980ea1392552c195154a20f277bc32904ce0bf26a5c9471a953bd645888db175a234a779c2bf1ce60af2778c1f30cd13bae14c829502423baa777c267052a0c9e192832700453bb613485c105320a542fa85f7024211e4775c21d00453ba6393883a9dcf09cc772c27500153b8e1b086b10e19359e41187f71acd3b8616580129dbf03d40934edd8a4a3b6e009842a9db31e3443b4ed78b8217e276ac58701f21512769c51109c533b623d8125004513262648cec8917099c3fe41338f7e14c46d286ff091604cc019810d045e1d043a4894d0ee61c8469880e704be1f02768c77301cd371e40d87951b8e1762767c5bf0b82002a766c14f01593b2e733825b0e413b260378077020137866f085448fdb017c55587ed16111f5e21f87d70ee53b1e12882a29d8b05340574ec3824201e2760cebf0546)))) (q (q (ReplayFast.packedGroup 6 0x1b647c94e31924a239c460888f1c62241a7c9ca2f005a08e42e08187048200248928c7f04de09a4127833d0e1215947c9512589fa0fea890cfd518a2009c8908421224700142729053217544860138009000a0f2c00f80ff2175447e37388cf062a228a7eac5cb221931460fc800918a23f542e085ef2236447401680fb02a2151c5e4844b03e60f24332862d0d7d4476139823d03da061a88dc361221f0d8c0164fd598a207e4004833d073e0cdc1e68ef10a8605440168a2f06c20d6c7ea910f2233159458d893912321bfc439881b0baa445e6338936a21f1bdc17685489fab07b42b282730c5e171c0c381891faa1bfc4398a2321f71b3c49a4fd5924224cc864893c9233245c48c88bb1d0a36465958bac98a300240028c510bc20f3c19b801f1b22150a628c1f9221e108c210839f18a217bc316863121f62f24886802d02a244347ea802ca22b437c37f511391ae232c6d0887ea21b090411c8664a1f70cf488685430aca05440168a2f0472061c127826904de152408990fb1f27444c37f887314461b447c988d6a22724ac49e8967118d43ee0a88585059e3bec87d4c5180120f3c19b910b003e314286ed0dd1279444640b898913be215437f86d11279443e00483c9003e11ac886cc51221705440a4854698a3001462851098052441e015836ea0a7045407f41f98052414c01581f906dd43b666588d483f307e4829802b005200142c485431bc2110c07f811521da43d621084e494bb094c52e50ed80120f2c2e090ed0d95389e7138628a1db09bc1b441f9a0a600ac014800921da17042f790f50886114460d83c90842108c0fc4a4194821b3a0fcc005067a1c5c37b8dd306d209bc0fc818705720ac488290ffa1fe23da882c0d701b2046c03f51038b62181a880c8d1114a35ec44550ff91aa22a4515888ea1fb23dc25d8906a1f724d448386cf109e279c87b50f991ea16c447950f791ee22a450a888ea1eb414c015802912b60dba879c8cd0976232a878c42121df105c28250eda0a600ac0148009000a0f3c19b801f01fe0dbc875c5890a8d43a658d90e78bb22a34872c195114d4376497891d124e24ec7428a4d1519434e37e89190d32245a829c273134209cc86990cf1bc20bb437b80f505f2414c1cf90e50b0612747788a6507824372532c93718ce24e4492892d1236241c86a8a64a1cb09cc6f082ed01ea0be42a1844321bb008c86e817b0d95438e48f8929118a22b40e8c25103a143862b88900a1bf24e42b88906a1bb00ac125821ea1a7434486950db920e2e4649c8925125a435434c8b90a1b324e486bc9250e5624b286ac92507ba239a0e4c1c9030d434e829833721a52c6e58d89190b62245a869c54905da1bdc38950d18b823e0a866c939120e15c48664e07925a246c49a88a90b56381a867c5c70d95433649c892d123616ac37f8a4d0ba9432e71b8888a19316ac4ed505384e626842c490c904e600146f082f905da03d42a186cb088605ec82950c9a192110c81b50c98a8e0bb437b50c78f3e213c36788c311222ef448450c5865a008a861c2671ac93f4e1938fd2a18305340a383049b2b051c02480b493bb16ac6ca435393ba3d4a1a8c35106a625320abc5bb0a12141c2508f288273055c2cf8139018142fe0d890bd8d3a181a731c2671cc542ee6f08bc90a912d365a684e8a1732c3c26984bd11fd42de130874ca16b1aa438650b3a0b21b2a858c26b001542be3648298a15b16ec71750ab814e1432854c5131df1429e03a8e52a14b18a431385bb0c75039606f80e4a14708f40e150a1866e10aa84fcc8d175d42766d98628a137027402750398b7640e284cc5bb0c5a3faa841c14b04da0c141ba820f03ed41fe61a8c8b8b1a1c243828c8b0b1e163484c81c121061b24137907ea107070416190830a0631fa84cc271005a07047f04c35986a41dc84c836506ce346a84cd07704e21c3430f8fe0986b30d4386908717e6360c2864c3586ca0d9c3838c351a36002c2e2908d057218a284bc78f05c53f462878fd0a12b0d9c016509389ce310c03c509189d2031c271508f830a307a842d0770b1e4212846c02d07e64182811c6b32045422e250870ca1130d9c04f82c0a10f02ac8335085a0ee163401650839d123f848338db320ff41fc0054e8986ce3a22840c31b06f541fe1fb8628a0fb0e7463d84589be737cc26a507b8aca41e64288894935712940a889aa9a67081c12481d682b7056c69950778152143283ac6ad0d5600b2839c58f0156187c286507188a607d27e3cfc705f930d60df85c7005a1acc61a4e618382346c28640978062025a6aac30f1cc23552837c02d06ca3e54386506d8b8a002a5efcbdf20d701ec00e81a2a0d307041b282baa0cf1acc35a802ca0cb005406c5063833e3bac2fc5061991a143282fc0150a46035a82ec0d10226058a82dc35f0e194166135905784d2002a716c6a11c592c4e25d8b12a0ab01c414b5053805600a4011810108a2092c346821ea0a32f4c769812108f2008a827c5450a8603d4225802295730c6c1bc81cb04fd18061a58601157141363d087510b662dfa825c2c9002530861958c2095731bf455c887083f3083c0fc504986ca3f6a395c6990e562ba2823ca310dfd33063118cc10c494116009842883df07bc0165043861233ea820c6d1109e1e4c55e503f8c52) (q (ReplayFast.packedGroup 6 0x105c89a51a5919643cc5c351a3830e002a8cbc265053544d623b8c1b0a0a465c4ba8555221644d48c0833d02c60da4015823904662f2410f854b060e374c06e8fad1152034c5ea911323430b8c8cfc7ab218d466e5c388f6a32f11dc60d8716a26b460482991350a9545ce1629140a28f1c1c253510b906e1b2a42ed14703f2217429d907b221521760fc91730a9e21743894c3783d200b42e58c3690bb07e48a3885d22e60edc270841f084610848cb84771b32466c8c187072042153c2a8833d1a161b6c8cf814d0292002c02788470d92093c332878f83b224dc45488d5062a2db43c782e0a33f058c1b480db221a41ec00580b30d9214fc02751838a9e1c5a73ece7d11b224ec45688930612380a73ed18310fe235c73e8898a3070c3c3749183140e431c455519d809e002a8cdc36706ca466c357802ca33730ac01651999422233a42ec47707a235341e585510a96001c42e5197a28e07e48cb81510a76160c83d802ca32f07e423b8d99232e1084282519788ee0f4426d8504a32b153c388517b80520dba8a3c1f922f6451c8c9c54f0e250dce0158372a28f1c248a35191a22e1b948c7c865103646362ea891aa317276463451898b4e18a458d514783f2451c8bfc007072645ba8a3d17b230207e4810854f09b613842a884770796108c20b850522fe1c5c3179146a30f2cfc07f514786d2058c1259147106e1b2c2e68b1d030206140bd80af043e271419a49f3926a27cc8c2d1171c89460e367884f140e1ba47018892a30300a40a48bc90a9545fe0fc917b0a9e154401580271792152c07f8b3f0c5e1c5a8bdc1f908ee0cdc4f08a9b1e220f440038421127a45ec2a55107a20e16628bec2b706d545ee384815106de0544015859922f30dac36582b70a1145de6e98b8ea2e70cdc54d800722df24f42a550d39636434a8b4c8fb12163d0449d50d38dca219442f881b13be31bc2ea90d29c8b281c6a5c6e5126d24f608c885d829203fa0fcc1f9127a352c42e85e1221a39141df8fd922d2458c00551698a8a0bdc52f4e45927a21742f0910d1a9607e48b9815122c639141dc800a9c8b45cc0a88d4b127a21742f0910d22a245ba4d5c3270535217642e8fd91a9645cc7229163127a07e44d59167876e002a4d5cd4d135645a2722d1730aca21746a5893d03f20cf41cf824106c208e41ad910d1c1e459c8b486c901fa112c6a6830308420c9c272806d00460cac87189390dfe230472288a8a2eb262c005517383f224f46a5917193163cc4005516fa2d245b6252802ca2d718bc35f51698cce0be42a451678482251c0054d4b9a963f6449e85e1221a0dbc7ec893d1a961784384910d1871442e0a8910a987330e4016510b8e120dba6a5cd4b1fb20dbc0fc893d22163f6438490f58a8615146a6905321e9352e0fc893d22163f64015824120f6251c6a5800b0842105c2729053008615144e387090b31442e19b910b20f600b42a18c7d094a3c440108ff0a0f709046478ff0927b24f483d85e1225242ea8b2cbb706e1458e016849d1e1d45864c58a230a852d1e1358b46a29f23944918905229e2232320c64105c1457e49c86ff10e621c45948a070dd2457649888c5175a24a28adc50d0a0a14646da5159853a414c2a44ef59dea23428abc4b9094d45462358393079144f6283913d0a093afe75f88b6a297366c587507ba29624f42f0907b06d60dbc0158bc922a21bdc2a481171b0203fa8aac8d71156094c171515380de01b419a821f0045454683d8712a29f0f746b7507b8e1241ea8a6d0f3119a2c4443f514b80522f248854b2184a62c828a4c5b12049451e06982b301b54516454801711a944d65e4912780560da283dc93d0bc207e436585450a860134511493d927a07e489390ba94470e4c005493d90ba3f6419e91350dee42ec18390530642108436c8d4d0a861594384836f00561664289893d0dfe21cc43c8a230e621b5c57e8890927b41ec49e51439b0614228a0c26505313ed67da8898a27f160c016513d81520fcc0055137882e44ea7bac8d51eea22a289ac85d1fb244d41b79137005616643888bd320a642ea89bc02b179244dc2a3513b87220fea89cc049015d44de42e802720a6139489a86d90e2144d63849134976b319c49688d5176a246a89ac85d21760524829854308d60e4c87a83caa2671c2438a5131834a087a897c549225b03f4005512b90e21bfa894c2f70d95217642e833703f21524893c0fd05ee002c1ca86ca90bb0cdc885885d06de0cdc885895b0059448e66588caa2433aac37b485d804e0cdc2a491210a861c2442e8421005627842cc85091f5a045c37b5053808a414a890c3370a861c24389511d809202bc82980da9fab319c3734c6f98de24fa42ec3cd07a2001c42e4c73883e11c41e84c51803e008419c49e1882e0e441e641f983f23f640168c5118e63f544f04c738b8217bc88e49e198a207e47ec802d06c242ec17686f71792150c2b2827306b60cf41cf89e1219e4374639511190361752639d0e318e61bfc48c8873103643a2639c921115e231c4958c731795437636d8c5293c3314485d82ed0dee07e45e485430aca3f640168361067a0e7c89090dd2222278449f51118da244444268a1d18dd44866288f9384e6433a628c1f918a23f640168239048244842e085ef078a19948918bc90a86) (ReplayFast.packedGroup 6 0xf3c19b8a5683f71c5438b9119233207e42c48585179215248eb81fb0642108431d41fba26e0f3c016801f00421ad45cf824d18fe07ea8fcc663047619a28fbc6b1191d47d68ef800a942b242c47d88ad142a224a8edc0270d7e476a8eac54308a2139487a91d523e7009c35f51f18d62079433251ef81f2002a8f6d0b50b8630b42c587051d46199411b802ca0eb170c61685050b0e00b483a86650c52079469451eb8b8630b454d83cf066e00843348d6b03de07d27b7c9491edd447e88b86cf109e206450389370baa447a8e4c70d23d2150a73ece7d2176472427251e9893e2f228f3ce7d217613942c59052a3cb0d2c45851e38a124786021800aa3bf172c0f78664a3bb172c0f48668a3b703bc07c91d3a3a6008a8ecc1b306a5311e28486cb0152311a8ebc543239215228eac545128201148e9cd0b00154746829829aa39f0cfc4b34fbf921624a455a88e897ab2f547df51cd920a44a451b51cba1760c848e4c14b20a529365268c68a38f070416151c58b06161c35b802d1ac335840054e3d81b6211c71e80d698df2484499893f18de252456d519b91b224a449888c50d322562640c8bb117e320463451998a8639f419b5187868a233a8b6c34511a144fe6a683cb08ee150a894c34511a544662a78a9a9cfb150c87a8c7380522f2252bc549003e461a0fdc1fb0486184c3654373a3321ba456d8bdc83f307e423b837318e6295c1c9839522da460473e85ef0c562edc8949119227e0dc28a3c9250d3224b289fc2332335446619e8975004603d4091854b135624e42b286ff21a721cc4388b29140e3e9c8ae4e7d86e6295c8b69181072a0e4c0fc8e7d0a9e44a43894e7d86e6295c8b69181072a0e4c63981f908ee0e7c1e8862f001244a473e833d176e446449c911721a64614412915ca2332edc1958371238244cc3654e7d867a25d401180f5024a152c71f911894af31cc1b981f908ee39f452b85e10bde18ac60d9021235a44d252bce7d03f211dc6398373067a0e7c6cc83cf0796153c810841f0c5e07ac89f91350d92172c52b84510a7614fc6dc8303060e0c9c8a391c386ba46ee1ad802ca28f438c49c8b552229295e333824122d6129452b800aa27f0d841b18c2b985600b273ec373236e07e423b8c731cfa0dcc1cf8d99079e0f2c270854f204218bc88b9147227e0d7c87186e523632c6c8c7514784ce26ac0cc87bca27f445c19e918510e2451c1ad913f222a434c49f5147a1a6438a899c267237531ce1b981f908ee44cc1c9839122da460463985ef077246c44ba832b238200b425c8715237a451a8d8d13318e60efc1b9916d23020e4c0fc84772361470611c8233043d43de87b8906a25346f489451b1867a158c07a854b0aca46f48d84e3f86b609b471f50cd8a9604642b14c7386e644cc8b69181072a0e441c981f908ee0cf41cf8c7309b6153c1db9117097218cc8e091c3219945b61ca83930cd244344a382f90a9605448b64c7398e644cc1c8839306e6460438a8361005a16248a351c3a2fa14128e0c361005a162435984a6a37f17544c48867126e2b6c49651bd86c216240165129a252152a8d9c1eb0cd146561b8918182a24602899c1f92366465489951bb84e606928dcc6c90b96467289fc35d227e14128d9d1b306e646de2f091b59dce1b2a8d9c1f922660dcc2a8836302c60d7c810854f09c239f423b8d990796108c8bc91b5236e46cc7c181a4a36f083410c8267052e0c0c1688d951d5d46d68d991ac985716243578c2aa3671b2431a897d13e546b61b0824b23370ba436551798b0a14124d5c267135544ce8998714a26b44340f586650cd2114435f513383f2217487742e985ea0ba410f50ef873e1c2a42ec58521dd1c2e49a90fd23350dce0fc885d0bc20dcc886870b2266442c1b54c179162236c44c88c911a2233443f81b30ae2305a899c009220e31f40a8802c9d7b14ec33184a50d7d39f626d8ebc986f2bbc466478f84a60b9a385c37310ba178488685ef03f211dc3859107186e306c2a790210d96093c858833d066a092c3c7821e8e1714ec3858662986f07e41b99107186e21742f09133078a138426d854f226a442c1b9885d0bc2443419e80151cfa0b3c7d980d6a2df3dac314513583f20dcc883885d0bc242c41b9513386e621742f081f9153a3af421190b1221a442c19e82cf06d23ecc0a180d921fd42c63658c5d216130de1b9885d0bc244340fc86cb220e43bc26d90210a0e05340258c370015441e003845322dd43be54e8ebd21dd0dce42e85e1226a44cc1c883bf235a441c8bc81510b320dcc8d7cb9921d945e619e917906d614645cc90fea20f46b489a8151220e217489a815103f217bc2c1802d047208cc8d789750dea087a8d8c9350d9e21344ef86ff127146be8d68710a2fb05442c18a2f005a09043145133a26a05440fc885d0bde178489983c509c2136c8d691af0c5645f42cc90ed06e60b1c8a0517d8b061b2c1fe917d0a1146be8d681f9232a44ca8d6c709226946ae8d588d4a26744d40fc885d0bde178423b8c1b226545fe47d8b0f121544d60fc917f226946ae5b688a8a3530a6c14a82c500f5469e091812505350dce0148372a26b07e442e85e1226a442c2f790210a9e15448c08369005608e41198bc9043e152c19a89e901fd44d642e85ef0bc207e454e8ebd0846))) (q (ReplayFast.packedGroup 6 0x413c4d280fb0432114400585cb03dd49460fc81fb24e644bc0fc81fb24e62e8492d517583f607e4601925122e945ae35f916b0c56353292bc2fb0cd149460fc81fb180649d48974bb9977219a27c6d25103f607e47c6927324ae49dc938846b24dd495e0fc81fb24a23e34939925724ef2e848975257a4ae49447c68e7924ee415c3828662a4ef49440fc81fb1f1a49cc93ac5411dca0bfa939cef10a8230225d0c6c90a822e82601c273180549be938854118123b9418281eb03e2008c090800b24de458a938c54905e619a2604c273181149be0a7804ea4cf162c13a80fd1c8e458a7c6d26703f6494482781eb0bc219942f78f8d043e08d41254f8da4a23e340fd526d924224cc546893ea1d324a48748916a4d7451c37d526983021b2a928d25124cf495c31a51b1a3623f52932c5430a8a11ac07a8022a4c70d2c45f525d99ea44ba92bc1fb03f2495c6168e0f24ba09cc0f99261805a03ec182525f86561bda92ed25703f6170c92dc00b24b309d4365525783f642ec07e92559f26002a929c4a1094a18a2928c1fb0bc242ec07e92339fbe1b2a909c2511181453e49088af03a2231a3e8d14f0fa2484a8eac5b11249446680888c098c30d2c45e4c0983e60c1256fc1fb03f2099c56f8c6108ee13848108327181226aa630d2330db207ec56f826709ca01bc6308da7a19e002a630c1fb15be44640fc84e518c235346d3491991760d2c48c4da789ca01bc13386cb00161ec41338ef1030a0bf449b9117060e246c6d3898910ce3f52630c0772232099c1e0832700460bf436581e703d6173256fc1fb04ce07e456f847715360c9c2f782fd0ede0a6c07e894103ce002a56fc1fb03f2318478787b1073e47541e783cd003e48cc317800b1de22b7c183924f9636445c48d85d51312219c926cfd5126d2b7e13382fd02ee444a546ca8d12922b7a919c1fb0f621c5a7e0c903120a3f0445b51d583f6446613389e4a0af198c8fc86be98c3099c2358337064e17bc17e876f135603f44a081e7144507ee0fc839f03f627846f2905722321bdc36c86db24662fa41e783cb064239f431791d70242475424e802318c222a466591c5919e23440e888b098c3471463085991a1620dc0a78ef2a467415c6f2911903f61bdc1988dd308d6217436d86cb23ae48cc8575187a30e246262fc02b18bd49268eb84e4a443070415d51dba3c23bca6f2c9e103f617843158631002a415c910854f0dee0f1c36586d90db6374c12784e5247a04840238e7900463794005807923b603641378d0b0a8a020c45489390d2e159492488d1116206cc7fb834b24972cb47635249970621cc923c7a1248b2b84460524395e6490686a8906a47f2cc444b523da3ae42ec5e4802920a548ee452921b112d2d668fc8e7916b1415e4f0871293cb178436549e183f6415c4f0862b0c5e35341e589e50799415e38781fa93cb11dc8eb86d909c927860fd89e120ae279291cc8d5235621943ca891b107a22a291bc917107a2292918c1790d952796918839f11aa249448d89e5115148c631b893711aa48c42709235124a014e460921b00a6284291ac265058e4504365923382f62112918c4211cfa1394917cc5d245b01bc005522b9c6222a282bc5e10d96415c46a8937124a46ac43287a1243620dc4605223867e22f282bc9e920ad27861cf922115360f3c1e6833713c210848bc9223244f23dc913891f1252242c45685a9032a48a625d8bc0a44f46ac43287ef244b2c3c48349e58b5206544f2883ca447314400f885d00421b2c8eb829b02f63a82910c1fb0c62178454e91510bde306c00f91a590ba1b2a889c29b052a0b2c03d485d8a9235ac5cf41fb8e2a07ec88987170a9e2a7431685ef0bc20e7c42e91a512693e0690d8f810f3d46964ba854f234a1b3c42689632442442c5ea92051e8223cc45a91eb12cd48861978b99243e0144427884d13ce258c26c88f3243622d290fd0590535487650391aaa43706cc5ed5219a2f22ff425183fca33724dc8aeca1111a9444e889871496574574595919aa42f0aec06282c2a42b0d144645213920a2c3c47a51298dfe44a434c916ca423141c907c4a107f9482e024800a9a43348446d51ff828e1432691cd2311f930de5c18c36a343044c5cf4e7988a239e20f7c1ef234147f62b888cca3b7476c82951a3822e2e7a8d0c6651f2a468a889c1fb0bc21c5c37b91132416467c08b91fea33f15142a485891791444e0fd87170dee0c1c2f081f912ba444c2c585850e0a44dc36591df0cc619948f6824f08d607641078dd30046002c090811d04e2012c31c842108460f1406988a923fa47ec8cf82e0a22725740fd87170dee0c1c2f081f90a8a42d42a1811708d63eb40118dd323e200b409f86cb049e20dc31c80dd0842108c1e290f1181e22a4069911323f64682906c9031622222a905c58b00522f242a15209805a03cc8f88022a40f0f7456e5205919a22dc19f8ebea40722cc55a88bca40323cc4768ab511b92d864798b61116947fe5cf86caa3fb444c44c51fb867e23028f5c33f1169466612c87c0a29b00b463f800a83f71c5438b911903f635ac0148bc9089636640fc91ed0c6941d60478dd494af453445841fb8c6a07ec38b911903f230b48f5863b21ea108420b907523da1662319c2d1108907ee38b9119233207ec31984212396) (q (ReplayFast.packedGroup 6 0x3af46cc8db903f607e438686970db6153c81084e10aa2136c1cf90f714ca108c20f83b7142a03f407d816301b630ac89c8fdf0d9617340f382fd060e0af458d90e921c530ae07d8ee3185529961cf8d4d1e16152c5dc9117163646fc48d41fb9f021cbc08984771d7a36646dc854f0aa20e7c63781fb000e0e4c1ca83b70a9603fc014905714c931be7c0872f022611dc75e8d991b72153c0fc839f1dca31bc8c2887121be49aa772d0211dca07ac4b6513781fa002c13989e4a1ef26ac133820d2361434e2d48a609f03460c0894ee5a042315c36485cb225a373262bd1b30a7e28525e0c54b0392373413a8a2290cf18ac31783d0903f083c334472f9dca044c29e853b0aca11dc0fc839f0e5e16142c18587103e219c318862f1e2200b482b8bc118ae268c4ba4c578ac6049462b4867903e1cbc2c385830b0a3b94089853d0a76159423b81f907a2178431589e5005a415c433897513462f068d78b2b924a23040d990d890cf18ac86990ed17322caa40fc1130a9e1cbc2c287128fa348e449b472f9dca2f043878bc10b1616240fc8ee5022614f429d8477073e3e042b181250fa23c441e8862f005a47e448d8b1b222e175440f89890e5e219c62b915d22fd315e17f826704da493c871831b11511f4608984771dca2f047c08563024a047c091858b0b1214ec1cf85e10bde18ac31889e51836001c004802d23f2315c87b8937049e09dc14e82cb11ee241c8ae87d10976475262bc015023e048c2b2826704da315c36c92789f032f042c4913703f20e7c75e8f8123da445c48d915f18d224b28afc98910ce352a8acc6ef126d3e065e08ebd022640842c5858903f214f429d839f1f0200b48fb91171636463c8cd4f819b9a18dc1db8ee69d7b27941df8ee703f52f0677281130a7a11dc0fc839f0e2625d42a7915918be00241ca915f07a218bc75e8bc103fa092c8768dd30d96087c1328189124a439448688fd11b63e0446350e59636461c47b92291f812f0658d85651b9a286c136824f124a453c48c88f71f8212ec66290e51781457e08987131dca18ac2b2863112ea45641ca8c5f1d7a490a8acc1130a7a07e450a81faa1df2324471921b11653b9677285850e293e3611d8f8c9dcb3b9487749a38656268a865c26523513b9677283bf24993bd66e488649dcb044c0fc81fb08ee3b948db83ce9dcb14f48108a1583923b946e641c984e6079c18241138392001c1c983950e22044c92849dda4ea22b2388c6f70a9235ac36582f11d55044e0e48393072a25fc3888009000e0e7c92e8713233e162c2c291d718e23aac00e81131dea45642108423076e18bc0d189dd232e489a4eed1171b2a034c50a829b049e277250acb1b222e246c2ea881f0e5e22a45ea90cb142945668cf8c71003e0f4436c91e69deb162c8cf800718e2044c755839323ae16141ca8009073e17bc1dc83bf13ca3bd487bcb9921ee0b2436c8d8ca1ef24dc8ae90f710c93bd613b86db22b12cae49c8b2b18d621cc5948ef5068a0c3c8af52738b06161c016526f894a1af292ec1c90726152407a8d6b0aca0e544bf871103f2377493785890b0a00b492e9273072a0e44003839f24ee108421183b50c5e008c92781e3060e0bf46e182671b2a01fc93cc0d303dd49de88b8637002a1ad431486d90db61b2c0e08efb049e099c45490cb24eb23a447d891f1a32224a865c95710ca206c67c90cb11e149ce1ca83b913ca2edc00a82670db21b6c77d81eea3ab47546f3526f83920e4c2b2839512fe1c449398565072a0e7c49c8bb70d96099c9379028a4e70e5431589e521a72edc49c826721a640a2938d1170dc9277649690fd13ba246a937d11710e649b640d891b19f333e463488a6a4bb0e541c883bf076e0eec01181e30c6e1b2c1789133043e08d41188628a4a30e4c2a1471183920e4c3888542a42f3aac8e8512185a60af2388c1c90726001c38887170a9235ac8905129867e233a852d1290df51c4638881c9072a0e4c2a492170ded40ce37b83bb20651c460e483930a9203d46b587110b12161401690a521de49361db863aa42f0bc436550a5872a0e442f783b9077a008c0f186390d961ad417890a50462087a8d8c32705f940a688c86fe9f1b08dc3144e7989762ad24d2c1c324a525fe6b58e7923f200b20f7c8a9120e23dc460897f111d07260fd8adf03f20e7c0f79029060e3e344c585430a8a458493289a517920bcc867832b043200ac926913f066e445c21084e503923b0c0c092172362438a926c5e103913e3681481ef1f1a07ec56f81f90aca33d478785491ad603d417882f3249a0cac38786d90db61b2c4f2800b219e06042af82bb24a2160c016824d048549461958023073e02d492883cd00fe108c06b8925229e451c37d887321ef1fbc87b52518782490e49689251272451c37d88731652490a926c1fb205207bc67a854905e60bc407a8d6b1e1e2b7c0fc925d219e49342c4802d13ca1b2c0c0925118760f3a928cb1b060e0e7c9288421078213940118ec3042a485c12190e30d2e43a67ea886510362ca48748b311901494661d83caa49b07ec81481ef19ea1524178830724ba433c2b2839f13ca49b48a386fb10e2281c92641c9976e0722814c1ef03f607e4928916124ca09cc8145251a4ba09cc17e9175830a1b2a0f7c1fb22ea49444c585430a8a) (ReplayFast.packedGroup 6 0xdea278c84d12c62154414884f0366096427847f38a7a1fca96dc9510c114b660038456a5af108c16052d587da4a0480152d38c120a843a652d1920222ec9628888a58f4b1c48248dd91e623b486988dca59f096417152cd9c2a233a965c585029a0524637854aa5930eb45c352c7911a22fc962c16115014b0e1848253169931be8bf8c6ea5830d84347800aa57f255c44c52bda0a613a24bfc5c908a625fa5d8c0fd17623c7a430c5cb10c2199295dc6650d920c12771c01d1dc54ae61458c5a8f6715cc3d952b7813a002a7f7c7091fde152a95ac0731ecd345e68b8718a567015c4b452b1a3ae13a2957c6c50b014aae27292ab09c54ab66b284e4a557359485d52a98a8a45fc0248eaaa54f07ac78f52a588a6002a951c5711fed4a862259034a53f16a457c529d8612235294dc95f0ded4a66378821e985303d46148fd2a52f110c2238402a52b09946708f7919a2160c2c38a2ea527200c827509b81fa09d484d5291a01640820fdd28f00ea463c0fd902097ff09f42ec418783e6061a08ec11b023a0a5a031cbff20b100de01b8062a51f147477c41fba01607ea946c73b216f33bc85b8718a49f1cec38f87450fc20564927528b84e60c0a944c23905fd4a1e129874ca50b078c17e5283897622d2268c8190f2613443e05281963a496293fc9750a7614f493ec32b03d646cc3648302a4f70c241bc44fb87ba13ea84dc06921353d960c48f64a0e300242e49070a4f3172422988029f93112c7784ea984ea3aa47e4802c9fa7099c7e98022a49b167438f84830fc2493293bc58724eb07c4016468f8b9609cc347526d84ea3aa2351c6a307c2181292ec4b10b3949364a684b102b21682827d021209d3af62e484531d79043e4ba84d50b3e16740ff810ea18b493461090c4a4a3374c37b524d85fe0bf407a924c9eab215c409884f103205847aa85a508c63e92927c4b10b49202e2e4880aa49b07ac011524392ea413a913c44b08f921b61cf886d03f5341638f83231a093da61068f68a3db0ebc33c85d4869b1bec1a686fea3cf138c274851d1ac947563e483b0a39f065478d51bf940e2b6a8dbc083018146c605483e900152ba64928ae91259418e0109062a35f01bc27451a9a352067c4ba8d58a353086433f85bd033a374c22581f4a32f25d437b495991aa256446051918a9604646ec518f8a3a250a8c3c2650bf20a642df85c123b546162d98604a2ff143420d85069a8f43a48108d46a2d316f45cc4ee380ee3b8a8b1c0f30a89457e4f4800aa29f0c5412982e0a2970c6c4ce513984b2473a89bc265173216fc2e085e323b642ba89ac5eb03f5448e8a386fca1d340842a24a0595ba281441250e588ae3c3a866d1631315415e3d4895a98af16f410c913518ae35627e1c7ff0cc92eb60d98bad04a226647054faf84e60c141218f9f81f600b278fc2751e3d3e063d8819f12e93b96229839d0cc6128c82b4ee3a04213a2160c26701fa0b044c54ebd87d20e72758c5450a8603d422380229d5303f44c58dcd05fe152c810812508da158a726d0211bcb13a475884e287cf0f9c0054c85987a0c02640cfc3034131be7a3850c9773138c27480750a512ed60cf89aa962b41dc76747f39b9a40823d4c44d00151cbe226802c884700847d742c18a9611b419381f98ede0c0c11c81f68227044c23b81fb084618ac31783cb0012001c39788670a9e40842a88f0b1a9a07e41cf854b0d96037412787f31f5a03fc0138b15216a1c340fe86db0c2e0b04125893722ba4644432885f10361ea46408bb50312087c1838c850b56246a58ac1fb0846044c23b919310cd1fce0fd8423022611dc433862b0c5e3c2c6a6872f0a96153c81084e103f20e7c5dc90f7222e1fcc3728931123e16ac8df47f3a4da2192211c72f022611dc1cf87170a9e108c1e890f10e15108e38a872f03f207ec38b81130dea153c4ba90b50e1a47a43598fdb0bde18b454e824b00123aa41e7c02d01f6152a0fdc7f3162a1c3c3f98b150e5e07ec089847708460f441e790f1066e152c2aa89750012001c78881f9073e31bc7d680ff0052009c82b824b03fa43b46e98a130d96087c12781891bca2c6c2ec88170e9a43946914de5a30e2482637c72f03f6044c23b842307a243c43f9833712ea3c441cf91b3176e2c6c365824f04ce24948a788f712323f0425d914a962b108c31a4a65924e247458a88aa8fe707ec211872f1f41108e6378a650e1e044c53281fb08463794397839118de15541c9854b1f5a143423b800701fe009c1258009005225d42f785e103f20e7c82b81fd043e0c1c6e988a913ca45dc652824f0592332c89188cd0fe621fa637c4231bca0e441c981fb0e5e0e7c38a8fff0e150b9618482e49857374c8d44c1b868a348256fc0151c992aee4818905116e06cc8814a65884637941c9872f022607ec7cf854a884707ec397811308ee2994211863122a21c3c866442383f2044c21189750e5e2f0429f863907721cbc89b854a884729940fd839f1576108420b83b922f22b7c2114abb83f61cbc089847722a24332532c5ef0bc207ec397811308ee1c543188c1b002a45440038391176e152c08c80fb13c2058c36c86db22b63bec50ad0df2455278619382672225108e8b4893515763e9a20fc1b3116907ee0fd8ebd083e27841db8636883f3e04397811308ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1c32831d117126e1bac43287a125c623525dfcc5d177e044c1e083b70d2a087410d8b4700152efe62e851b09c6139c037800b18b6441c405824f0e1a0f4c34b88d5123623048fd85a9177d36ee87880d5058e09946dd91350bc6418c81091878db2138a2f1c5e30bbe461a6ddc26501aa0b1c878871304461b2c61b868d163a044c77193230b9a06040bd89c51b7645041b38075015d4c8e13286cb261e0e6c7e78c23142543c68788936a63b04645cf530586d6035297fd191216143c6878805380a6235289bc9391b23451c49688c11b222562878c0d521e20b1c89b4b91920e43f486f8b90a55309a47c24ee58b7a17e4772819d22bd45fe16392a8a1e3088c97f436b8db231a2111c0d50c6e14548bf850500c6308c1f683e90d961b6c10985cb260a4372109d1e11089071e31b80d50a2a14141f483ed00c645fc8788c3718ba1b2c6118223038e478432d866106d6090c1268213042a0a6a97fc93711aa246c06a92ff222e2c6c1b988651036175c0c49315058e09948a0829500a20c1c376c9070dda23da7e5c8e7075a3f2c8ae52ff91aa246c2d492ff262b23048cc879f24354bfe61b80d4a39b062402891409ecb289490d4e3d80ea0b2c28f8e3c964f14446344a4584a62c9a40bc3ad148a093c3a688170fd626f47b284d6948b0eb414b829500a2062452251a382ea002a634d1a30a0d30de1638c5d04ca48d43658ef30b92478234cd1cd0d3230da4a4cadb129231a2954cd391e5547be2b88b18a3a3001c05651a38a0a3d1c61148e591ca1a64475509791ea1a6447e4a618f422ca453090ee9847150c611854a81ab035449a4b159e6247bc2a24b0380be4aca4e1c259061e385419f90968bdb1a2c0cd85f889e325d4378819f0bf1035638b8715138618d406a93010c722c0c2a285430e0e127c7ca8b152552468c2f6826509e1468e06e91a3022e3eb416188d523f64742954c5430a8a4aa498e82650bd92c564e180d526022c0c38b86350c7244d499286d3109a215c3b48b1511aa4b2e49290fd125a4bfc4544b158a86127c2a2930122fe4c7404180a3263d2c0e31c87150e2e270c31a913501aa4c0499285530aaa2c0c58a84f191aa13c43684b158e2e154c4ba89c301aa4c0431a8b15173209940cf832f0b7e0a6c82290530a952c5638a8717138618d489a80d526024c9431c85530aaa25d43458b030da6213c3c98b150d9617e4127818911aa4b2c55e88a6a5972af445285b126292c5638a8717138618d489a80d526024c9431c85530aaa4b2c581d301200245fc58193230106028c20d8b1517324c8636988570ed24c7a822c49f08ad035606a93108bdb1bdc50585ed208928662748ee31416286437b53118dae21344b192fb91aa2494971d21b11814b3e491921b117d474636591d1060e1b5c42787ab11aa4b3c4604ba394161bdc2fc82190665035638b80d50e2a270c31a8ba30a8644d49889313264a1cbc41b86cb0bbe1bdc01684431ba64b2e36b884d0b4e4c8446a5045822a0a6a5c7c16111192a2e54588d50f5a2e3659088a881ab1c5c38a8635226a25d43458b8d01aa0cbc0cf85f90d9216fc2e092fb05360b44212c0670015035638a8717138618d489a8ba3171a153c2aa8553059e18e489a87150e1a449c25a80d5127a152c22b8403801216fc5c740d58e2a1c3400392fd08ae100c2a59045181e052482e8163084a03525c6c9750d1615549889313005a092c37a930f25c620dc5c64c6fa4f622a25d1c71517fa4b2c5d185450a86414c63793271f5a01248938db5003e045c767931d08ae1bdc3658f47001217b48bc827701960a725d1c71525962ff42a985550c7245fc7d6854b264e449c5d1532797fa4c4c05482b70e5e268400553258a9e4af2991d00117454c8687e928711514c7e47b88a91ce2223a98ed17f1f5a012400f900307d2115a4b2c33f12c94c6e701888ea63322c446692c510fd4c5e5f886f6a24f00a48935315913a409444f4ba3a2fe2c0c28b8ba301594c4e1b2870ca5974b2c5fe531186ce1c32987c029000e113407f854aa47735642a28ebd8432045c01149c38e2e18d42de867f226a17e40c491a90ffe1b4c4b686cb106e23544268963109e1e4c55e923a825700cc0954223a2fe3af4053802c82570de41bd82230256270a75ecebd00154c3645185a911494c2e46788d1119623342d49024a6130c244545307858a02ba982cc5108ad4a360ef928ca607128c24f839d00154c0601480270d7547762a591dd23dd30ce3578c32a5ff16c494350018946400297ec0491746152c2368544a337213c503919aa08b149c82251919e62108c8c84683a3221a0c67e820d12d946462298f31232241c2278c4f112494bee36485e3052948268ef9209001513c6483892d09e2230297cc45110054b8e67e85f925c6087a5afcb5f1ea54bde228885a9feb09647fa4fcda5ea3f3477d52f58286053406c5199a1fa466446052f38d761c32581d17f22f23eb41f48b02a1eb43d495e52f188f6150a977d21b13322b72976c36324da002a975c13f00594ba60cf9021177113c62d884f0a5cf045c19c4d1588da152a681c1b311490c4655e8311183a340c0c58d14a3a3178c8e88544a5cb1514274814920a54af695e8544a5c717040fe52e18b7a44343328ea70bf14b7e13a87f2a527114494952dd82be) (ReplayFast.packedGroup 6 0xb2c8058a771a1e067c4eb85f49a1f343c46a500b85961bd44ba82650dc20a5414b8199018e3bca687c939228e2c6c5c1887311ee298448188bd097609643a84a61859624e49138a608aeb364402986f10dea25d42a980d50aea067c2fa85fb0d9216fc14a829b0792004c36e91370a9611a45e4849b085d15d66c880530dea2ac406a915f201624e48a3857511a2233c41388b08aeb24e460d9147170621dc40988730f4221c458d892511ee223c49688c102c209646878e670b3e0a8c1ac857512a1457e49c88d5228e223c86f8f131705402628a8507236214126c8cab121d934661a290fe981724e46c88924966f246c454888f1a32239a558c70f00a52a5e6bd8a2517791e6660588ec80a71e640298a970dba31a254bc79900a62cdc06a85150a0e141404183ed07d2308c54b85bd0d96093c157804b001605e42fa866d126e235470a924710c92a5e97e8bc908ae3b3c80447998e261e640298b3701aa1b8428c915e8f3323dc0298b3701aa1b8428c8c3f23222364456889311d20c24129805d02c22ac43cc8769152d46469948052a3030174447500988de17ca573c4c715cd3bb60ce8eec9fdb11dc2f948d391a615c46624053926e24940298712972f1e8490d469980ce0a5a029c699166e03540298fed058e09943708525173216f48c08b9720a645cc14b819f25cd3fb646a8b3700a623dc8d588651fda169c48388a90976094c3a84feda3e646ac965885e9d7b1e843a885b1259d3a660ce89b4994f454444cd1f91d4e19a234ccb3701aa1014653889925de1a6446d8e99058e09947c48ebc9d3323342b890f318d621cc43888770fde29a45038813161e13d43748e9908c60f8418e90088d33035444c8f7d11321a6416382651d7b3af45cbcb970a891a6659b8ca711323fb4508885f2322277c12c8699118d4bbe9778f7d8a423df2977c8fd11da232c1a28a3710ee204c2b88b35110522666538b3725de232c46688db113246ac2b8885f1bea277c43f8f8918d54bbe6538ccaa323219442f89df0d32348c49985b10ea13e161658228994f235459b80d523223e1447b8f8925de0c3c37488650f2a22a41878253156222342d88ca69f0b0b1c13282291f0a3af48b49332a3232cdc06a9191100a3e8c9988ee1243a1e7c9715331885e10c46e784a32657449c3865191966e23dc29086dd2656457e49e93310b7a46448af5331927a03548c093331d7a1b241358b9f003e007408c86932662150a999c5450a96108c2368563201a1a4c09182970d9209ac998ca230be5460601493010e1a05248c085450a96108c236869308ae4cbe2df85f2a6570c3c87f932b25fd4cb6358802ca6572f54374921d10ca1edc3ca8ab11f554bfe19f887ca1c305e42fa4fed8b7a4bfa201c5450a9611b422b836b08053f2e5128ae384b22b8a59bc93724722cdc46a915d10d61cc41878852966f246c06a86e1166e146429088f71f96241a59bc925166e23525cbc54b084611b48068fed0ac52cde47b923901aa4574432886b10361fbc39890e1166e223c2d488e71f5226f45cb91cd1181438647b915d10ca1fbc91c932b049e1b148708ebd09aa014414c8219201a1512995d15d10ca16a487e8750a653035459b8c690a3223dc994886523554ca63f788a9264f3a0444753158b52246a982c2590d8e486a913c5210dc147f628a8db50a0d47be3a88e32a30f09643e0879f1e6532c663a8cb110e13af689b82970532314475e517b8432008a89bc045022a01ea805c2c70dc21454805435782c20d143dc881110e62bfc1be874f0b4a0d5c5c1830b061a089c257873ca1c3093c3628997932e0a5a805c265052e048c03d800720ee02a435b83fd138a08f48bd4ca7a35621943a884bb194d088e2d483ad1b35071e46388b3116e47bc45d40d581aa088c0e3854f0db213942a284e3022a044c4af923c838f0354111870f038d3b96515888893ff2354492891b115227fc9714ebf967e0dae00390450a95071e11180d5038e18c41b58b909be302a47794b91a1da18c489a8df1172129868a3892d0b6229844399029170647f26f8c67f1dc9280e89a8a02838f071c8764d9b9b36134a579c8af11d6348c6f841c7838e2492574d22724a1071e0e38ae9226d0c5610d900b062a0a52574c0d5038e18dc46a893911ee24b48a38b8310e629a45948ae915e606a41e989c51d7e14542824ebf810634bc48341c781aa071c75f4f739242438445d825919e53afe46a891b0b5230dc98a4a03858e178c5cc4315808e01ea111c925126e461c89a8f730446235406a88a9062a094c36c84e700a2280c8d549999576266475f47e58fca3b1a7b9c93701aa088c8c38631260a22a446a890711ee43f447393092356094c43287511a3e1fbc3ca85b31ee54bbe2de91f3a322442a341c5bd0d06442a4ffc9ff1079461e11187d0a1e30eb44734cfd923616a467e50dd8a8a150c7a3915aa0c700a48f94dbb88f61a5267ec8f71236230444788a9032a01744df422381aa43c41119135230e43c48108223226a03540cf8cfd0c622c9c6dd8bbe94c32ca45308aba977f2354483892d21aa23042d892ee927b17042ca42239b7643c406a86370a361c4c1118bbf0d1a044c771918f09c6139c009854d00de418c183893d21ba002a49ed30f096a10a479383970d96152c49e8b9f2602)) (q (ReplayFast.packedGroup 6 0x49f638787b2a4cf2c746c047b391521c4c49b87b31235489e8d49015a23641340168e47a02a09d407e8e468f6723dc36681710f6624928f7c0270b163a0497647b3920e43f418d87b310ca2b6c377892d0cda46a488d904d005a1ac40f8901501fa4aea826c0270b1603ec9368c0900163a0622983ce8f670c6c40d87ef0efe1e545348b29161e3a0464d84d5222a34d41d3888f209a0b24136835f057a020c684848d0f65405635881f1202a17248d8c4530cd546a62c48e7708a21abc4ad854b084636ec8b6c2f90ccd41364608b0316913efe2118dba9f3709b47cd82c29f231bfc37d833d0d2e1a3a53cc25123dd255e53c89569d53009c07d85450a9611b461e84230ac60c0c0918ea91f22115c00481f69f23114c0f9800a994709646514f738f3e0a9a75ec67f235233c489a85f882e305c449a4e878bce1b2a70fcecf0d9532d64ba8544972314ec4ba86f123ed28de2e48f271f31200625485a48f4f05840af806082e3249446a8a370b6216a436186c100a615940b887a718be2f8c665871310022e4467890f9120a24cc852887314d234bc0418a131d79200662f8be30aca23c4480892118ea21cc5348d2f0106284c7b947a780a615942c4858b1f221c3c029858b0b12159448385a71d0e23dc5cc86c1196a231458f88931f0a3efc40087a7243532d62da85b30b520c3c374886510d21fbc5348813161e2c2473c8d090b3a00c470f8cb49d0f16a4478891f1d0e08840164f91913e227401682211d0e1c3c4564e878b6a1b0418786e910ca21a43f78a6910262c2468484f50e8600c46ea4b05a09a21ca51bc8d502e223dc7c8890700a62c1462f8be3115224e45098345146e020c74388729f2305c402988f7160a159449c91b120512c163878b04963f2c4458f8ae2960b24dc48380530aca2c125b6d169186d2c1625d8a1110ca21a43f78a690ea2204c5878b09098a098412f8aab0b3e1c640b0875300c12ac63a18dd48f1305d40e2417182e224d2300c0f3024d0e2e3008e0a82e32ac42b2852d16da1b043618f9111e6240c468878906121c3c495916d18ea1fb4439887114d21eac69784f505c60b841c58b7319fe05c465647899f22240c4798565125223443608a7310ca1e2491387ef14d213d42418b04a48f2c7c5de4f919f22235291ec67f1a2e3a9c3324f919f221c3c47b856511aa241c49b85a9244f1b0413c91ab0f1221943f78a6918da13d25b6c8d504f2332c5b6920d8e1e24da5b6c8d521fa2db28f9c007001209da8f3c4750969384e39d8e130e31445602f84d4826712f4099506f8df24452815c0ab20dd30ae1328c2a9be300148154a19800a37c22f1c5e10bc513c62788a18a107153c8414d8d82a236328e5c68724f942fe1fb90bea37317248dc51bd897a14da020c25700813df66768f7c9fc309c47f04c838d8a320a82ed05320b939f673e84e2a2ef40d48bb4c299852008a8d0c6f920513aa607e8ea897cb14845f2502ba0560412529c3e114a537c61388df0a2fb153c8f345e38b76178a8b5c49f22d507e613381f8a23b051c88e5083a3963322713c5c71c4d36360139082845308a46c64dcb84ce372a87bc02121ed4496270923ca17f17148be4fff8b6242fa7fec0091ff92b862c28ffe898309445704041898201026edc2d51bb5441e2a892b4a0a30b1494a50158d624b02805d26713153f5e8838f309f8b05448de4f7d843a4142583c5c7160d3c5e2dd8fd69d5b11ec80a4e018382346a60dc2d5183517b62e085ec9bcf1284892443d88c210f26c8c13f234134ae1c98eac99db08746764b6d84a6379c5b64d1f868605647004d178cfe34aa5cbc05f1a3d1d0e2b98e1688831ddc3a184f50ade1102558c05312691f7602b84bb1936065c0c792b300361cec3ee8d1694c316a471046c78b62326c0cb89cd0e761d142bac69d036e440a1abc5711809014e029857501aa29846c88cf1156230dc3638c690a32235444788e7124a23045cb83569563145428386e118463b842348337086128ae90a889b14562202530c6c715622982653c5bd0cfe17cc65385f4956303546c88f7d01aa014c2ba8d9119e210143638ab111aa249447b90fd120e223c86f891b0b52058463a887310ee1fbc53487511026326c27a825f04c2168c5f583df0e3a3c5a678c5bd0cfe46a42fa46c7956224e22bacab101aa15d43638a77197f0b2c87646c78aea2ac406a86c705921b84290893914c329844924b839d9e2e62530c8d521fa241c473834514dd234e1a28b8319e22c82363c92501aa2ac42ba8a6115622f5449c8cbf11a515d62ba8ab120161b1c2a2854323e63b740248ecf1732346649c8d1911a93b762838fc50a191b1e805857500a603543638d91058e099437085450a862e6489b846922820a5c2f48dd3252e3b7265fcab119951b1e46a8ab118361b1c88a887314d243f4483888f21be32fa363c90d125622544998d23118e16c4363500b8aea36448058545226e48d48f951fd873617328f9d1fd21b9402e6c8857520160b1c13285450a861b2c89b839b0b9a05ec14c500b95622c6c805914711aa2e0c8d8d19910e1464690688bca2bf23b44418ae31169402e48688db112a348c46386c784b21b1c57148d391a2233487988d29a1f275c37b81170665275e23786908aeb014c55880d512ea1bd43788d910aea) (q (ReplayFast.packedGroup 6 0xcf43c042338a2a43742a986d919a6288c1e4854b0722456a114c1c7176e1b2c13a8273049e263455882290aca49cc5d4855512ea14f450589a31b260cf411982e9059a06244028781966622bc49588c711d622540d9878096673e044398795175a225c599887c9b27071c558898d176e1b2c1398275045215945d485551416002c8bb86310772364a5d4c6cb04ea09cc0058bb7049e1c4450580f50a920e5c28480831272451c5d488c0975b24944548bad12592ea67fb834b175221ca8bbc015038e1b2c13a8273131a2edc11492730aca093c55885530aaa25d48bb853d00fe37740f1830101a60cf404191fd1f0224e28fec8730f420a9446047118e221bdc8cbc447206908a600585050a0e46141c883970142334c2a1854b0aaa303c0b186db045146562f986f7077a40d276fca0b0de61bc476f51858a0a141c1cb90c59b6a152a857c219034d3fbe2828f470a852ac66a18ab09fcf087419d4ab1838e2ac449b4fd384da34e41648cd11f93160c8e14ab19f922ac43654fc98d92312407e8f09141e0c0c93b8bb09e131bd481a844b1e1d38ee51782be956309cc13a800b08a62ac44af86f11ba12ac64bf927f16ed260628c8d3901462edc2c18f290a111fee3fd91b292f33da417e46cd92f22c220e3c1c7120d0d5e3f787510583134c12e825b1c75071e47b8f090582071c3878357222e2c6c48d8925126e24b44608adb036621944348fb91652204c12e825b1ffe2ac430443578d9a05c41ab81c704ce0b1c7bd926906ae1b340b881c706be284c04182c71ef60b041338845038a014411f905b0aca2602376c6ed126d37a6179854923fa1b2a57bc25d0e41071e38981c70d9a05c41ab8267065237a457b89389bd300142aa89750332444a57bc2c1038e0d5c3668171065237a47848919000a2c6c13387b10cda2fc4889818902ee3bdc19e8af71fa537a60e383570d9a05c419482c718a5071e0e3871293c30a4c18141c79e120b04366817106ae099c1948de9163a17341cc89e101f603d48898f6903463bdc010833d11ee3f241b8802b096a071c422805116121fac4ef89391fa715c47c041c7923223dc77086dd0db6249421781c71272451c4134fc985821b340b8835704ce23dc1638ef3246a020c02890df1301246648c89209f03451c38049e184ce07e41818021003a3da44f04c5781fa2ec462b854a94cf12ec5334f0985821b340b88f090e1e489a7b6d1ef00593c26366817106ae37a42e485cb18521c4a714cf690346086478f4c29865230a4953800a985325d43d886851851315e225832695df162c97642c18d9a05c41ab898d16d22bbc6f485bf0b8238a447b8ecf18ae3b3c2e08267215e0a540288067064a0b042b288c109762c243f587f71622223a714ce2911ed315e1658c570042108c787898b093a115a714cde90b821b340b8835716d22634767819f0d9a05c413380fd058207e42b283070526013c0418d090ff2281c37489369bd31b340b88b6706ad372e00f801d0d252bbe366817106ae2bbc5b48267058e0d7c7bd8a131b9616fc2e08ecf23c203f487b8e290609372e3668bb702e1315e13382c101fa31e40fc8291009d2dc6193802301ea07e2577c3570d9a05c44c68712935f0b2c13383271dde0a5c0cf80710045263613383290e1e26bc577898d0de2154c2aa89751f02444c77780fd1e3e1b6c50d81e3232a17ea4c6c3290f62282c344868b01ea3f4c50d8dcb03da26341b84aef935e0ca413382c714063bb414a8f81141603d46e549af8b7a19fc7c085f9022617d23fdc53f06010d5e1ab89068fcb3b3c5db435786ae249239ac5bd1c8e17fc1b1802d0d5e26ba2ffce471cee413401643578d9a05c439a835715de1a5c47b84bb18ae1be449b88a906361fec12887e50bfe15bc2b9872710761a942d88de88fcb089c117822d0fc917fe128831b09762dc453484f50bfe1d423fdc31b09763c242b28df5111e23047c486e921aa1fea784d05b11813ba62ce84871a9f3ba43524c578d9a05c439a83570e262bbe34b870f1272451c2de867f15de198c332915103d607cc4bb49afa5f211444d78fef0cd52bbe33f85bd0e1e18c468b85f307720f0c62b9035232d29e66e681f686af0d5c454493f90ca29cc49b435786ae29e44328a7324190d5e53c88731a9e29e41ab887310ca2bbc539893e86af29e443986cd06ae05c26c9cfe70be617ec10c820d0bda16fc78f800a9a9f2bbc45743579272437c1ab87011b2624b25fbc26d05752ade1ef918494f322a447b8a7914d21e8425d87351eda23dc3f78ab7111d29e645486cd02e21cd447b8a79165229a43f78d351a9e2304136835f1f120b2415e90d501062fda6a7cb291a9e1e840d98d3d0c163b1c1a38dd494f323dc3878f08871709441c58a789edb24e486f8ab509ea239c1f083df1f124a544604f09926e1fbc9934e1b84a21d423d9c8b5083e3db239ac8a90e6a246a0aec15d0b3d1cd648388f724fa1ecc3668171124a437c2d481950e6a39e478489bc8e6b437c3f68939124a1cd44398357125a41bc6c9c33d223209b461090c518b625d4342844b1f9244ba39ac1950b5212ec40d87ef0efe1e543d08a691652176464d8e1b1a5e1a8c1d3805700ba020c94a8bc7111e230439a82c904da004415f81a91b254a5e0b0800d01814a56128834b16fd) (ReplayFast.packedGroup 6 0x177e2ef8864949f09d45274cfd8bee334c3ff8cfc9a2324044708917240e22ea67ec27305f93276133876f05fa03d407e8f692225321e1618d9706092f9e0048cd29757262c0f681e31d62002a0e3c26d176e1f942df80fd1e1e115c6e681c692df27744b785f293c34a0c45b49dd8bee086c2f9494b84a238d2472c66f01f649b4604800a8cdf009c0148e80838f007c19d4053838e01742c280530cde14548bc83d307da0fa43878981005a0d847238bfd24da1a5c005827321a21e1488b83071236249451e8825140e4562337c1c700ba161402988e50e1e19bc4c089dd23524a044f0894b04ce3dfc36580ad131a275476e800b0946152c0bd8bfd05da44dc14d494b838e01742c280530cde1c3c4c089dd11ca46a494088c11236445c5f3894b1152146412880ad13aa0f4c67e8c9d11e5278647281c700ba1614029870f13ba46a448d866f1182445c36c9179166635d44a58f4707e60b2c629854b05da48624a5c58522f2141c1f9808324320cf44f0894b114a2eac49449e191f62eac44e494b926e252c47349dd838e01742c280530e1e260433790dd11ca00b41b08e4717fa2c6c48d86970476249475d856308da2eb41e98605104a24b48df8936930300a44c98363209a4c02337c1c700ba1614029870f11ca09b482d8bb713021a5c4f089dd190e34448d4849f123622a42a18c3d125a0c6c6e181d90cdd34462c2905b1f2a3ca47bd86dd22f1321e0148ea891cb071c02e858500a61c3c8688d1121ba108c68c88e51b263db2472c1c700ba1614029870f21ba108c68c869303ee321c76788e5187a3c7a6c9ca5f1cee0bdc5074d758b0a45e4599850707e64ada68cc70f0b0a0d84723926d0d263b3c6434d11a1a21c3c2c2835f176e49b42df800a9a07425c4794c87a1a21b2c13381a10bea44d44bb469388f61a4a635c0a3059238ec6684c61965a31aa62bc6c9058530fe13386cb1752002c07e8c570b0e403c016804f052230c69448302985f141c282809d07d23b3c91949bf832a26fa4c6c39b07322eb2413c82711c123962e0898d1d9d209e47188e5104e22ca4f0c2670d963f4c1638a191e5605ec00585bf246a3da489b89e093bb23ec44989dd115a247c47486c513d92fde04e850897cf23ec48f88e9075a438a5d6d15b0a952ea61398d748e571414283918507da1caa599c5050a0e3d1c8624a03885e10b423884b480bb24e4501805d00a6159463588730f424bea515c5a913761764336839f15d1232651588c894472b2444e4a0380ba071c59985151446346413282c71e56280c3658a19246a05ec8354a238a2a028c1648a7717ce288a599c1c700ba014c2c385831666146427f8d1913df27bc4e24b33802a01740e38a231a320b1c5018ab18c6e1b82501c2c714061b82511d05101460b2450c910493df28bc509405d80ba1c4a4c6c1c725ae437243ac1f706011cae6da82298a963ef42a2405d9562017449c9147124a08a44608827123108a6558805d038e4a0411485151272249428c826d11ee21d42b284ff125a1cac0d48fc9058521d60e38bb704da451c49292811636246c4c680830a1a0f4c1cc8605001620a40c08875058624b419e8e84931b071c473888f02c2003c0608765103226f40c4819522fe22a215ad1b70a1908ce2a184a70aa612e2114cab100ba071c1198229056a15942c380ad0a120f4c48c87b39272451c17488730bbf2ca451e8924856b141c8c28db5015a152c2a280291f7908a6119805d1562157c0e3826d176e177c939835b0f66140c49c81c724e615940098bb704520ad436d87808f67321c0c082c28f0310b41ca8f98856b0d6c5fb81a921ad08a68a381c724e60d6c2c18565176e09b458d86371e521b842848229056a24b437d887110621e0437b832b049a090c0c28de88f0319b43798fc68bbf2edc13685050732002c0c081850bbe0fb48e18faf05fa085412645df8a0e09b431b8fef0dc21bd415982fc84672ac402e81c71fa6177c11985651fa62caa119c50507d2002c3c082330652314a3c0c2cb046724e411988c08bbf2c6c31b89390dc2451c16588c1069608cc2b282e910e61e845948925247e18144f78ac884670d2c283808304662b2468182a88467451c617422992ea14f437a81e3060502fe37b847d2069017655881c7131a08a436485bf0b8202fc005805d01fa23cc44e88fd212e08cc2b285830b0e1bec01688730f42288c3d940bf845217042df86c9131a2ac40e385190a2a002c05f85530aaa25d454e903514163c7c36c820d0bf502fe07e898b1e1e160c27f8457009e007c040405d845217042df86c9131a2ac40e3800b01fa08cc2b285830b0e00b45118b33059a2014370878102ae177c04186f7060e2ea4457892b118e23ac44a82510366003c02e80be97530ba443988790ece1e84398841f06960dec152816104a221ea599c5bf0b82002c07e82330b06161c01686c9013a055c0278c3f0c6203343c08f0f179211a46884a2381fa3f4c054835b009e0bfc09080808f0325d437a81e31e3d107e44b8e7110f90ba67c08c611f02301493142338a0a141c97e849b0a9508a655886cb176e093c11488f311fa425c45a834b083e30c2114c1c70d9609d4139824f176e263455882290a32145403e82330b0e059477392731dbe159438886d912ea14f42fa89a30312)))) (q (q (ReplayFast.packedGroup 6 0xb435a8361001631542e283971f8e2d9c00a8c0f0f021c42607cc850a911e0607a8c0f0f02377472b500f81022ecc2c48053005a3e0e35a800b07d631525d9c053137a2ecc7c98f02823b04740b14f0380a618ac4de8db3137a014c0408c3d005a0204029800b11ca1c3c7d049bd80a6020461e800501fa262c016854b08a2110c38789bc987b0d847ed4bb38dce3e4c029478181ea303c0b180d28e2314945d946e78102014c6d9800b07ce383c7ed802c87cf1acc1fa86208103014c1f387110b8a171c2e1808101f605445aa44fd96ee30f487244978b760fc428a87810a121b8406480128103014c38883e70102184c6d9849709fa160c8dd8fe089fb020424b87110d92014c31785bb1b66184c7fc86db057e026c78f449780a602043888db301fa170c2e386c907ce13f462f8c31060e014c38885bb0b860f9c2b2849706521b9a59bc7a115911b9e029862f0e2216ec6d986110db2142404e88a911ee484c59b44fd86e208d224bd1170dcd020602987110b8e171436483e70aca125c250800b005a166407e850309fa30c402786e1060e01441488121010231ac4548f0310e6403a781c7951537484c140449780a61c442dd85c30b8e171436485a707ce3e0c0158583092e129400580fd219a08d454d83711c521c4c37a8f029f073e0c5178de90c4d3e0e7c1802d0c4e002c826c237149d3e0e937823b149e002a5aac027001609d411a4af396aa1bea1e8c47707a1278645b89e109e9287e25084a50c411c460298f9300a61c4c92c8f8307ce15945b38bb70e22009c2c380fb02a2002c50f86bd20a238bc315862f07a6413447e8af31265287e3fd8a1ea0a31c4c5db8f830e22014c01386bd0386188a826d1a110e629a4818c90721fa13d2388c05307ce496453c800b005a16646c190bf1f1a1c444d1830112ea40c481a471180a6496429e85410e220e74433c47910cd40c622385488dcf24dc81886e694f316646c18edc846b29e41824231846a08c4311503190be277c807d1a112713f1e11b823b0c453e0e1f380530056494c3658bb71ed52ef648088bb177a22227b6c90d115e231c5de88949e3f22a447b90fd13db246c44789ed11cd3456005845310b52dee07e8b7b131530ee61e854496ef007c61d43e780a62ddc0158d150b8a171c2e1800b01fa262c2a5846d07ce26f6211856303ee049478f43e796ee345402985c70b8a002c07e854b0936127c23485bb13162a6c23686c90b4e00ac01483e712ea40d478f820d06e241dc781862f0c261b6c7fc82bf013626f447b918111513c0e31382b90562013c14a900700a226f687e88f709aa1fc44c488e71152246c0ca89bc9dbf127c24d8b069d0b079c1814d1587ce2ddc015802922c92dee68a8b7a96ef2ddc3894e0f9dba28bc4d9862296ef014c76f83e700a63e4c5bb4de984821af25bbd2590d962edc17b85450a9615545bb800b072e3db4120823d0c512dde5bb800a993b02c45e0c16702a52e562a1854501f63b741cb800a95230fbc80348e587ea254a1f3c0531bd20f9c64e8a9124da3efc7d08db311ca30b45ca48e580a60f9c548926d1b6637a47d08c9d1f7e23945cacf830846002c6c1839d08da158c75d8f8d03ed23964728e0f00592a4602983e7193a37a42a9903515220fe4282850d0a2a2e546d990309523154c54885c31e052a464ba85530ff62edc3658b7b04e63b9c5488d8317823f1a64ec98b0a8a36cc548c6cb176e09cc6c1915a87cf014c1f386c90b8a171c00580fd24da262c6e6897487cf327401580291bd2014c826862f07de2a4424c900f1d0a49b41f380091536401a1f3cfa107cd3a168078053193a00ac826862f1d0a387a826cc9d1bd2014c807903124da41341fa9254a09b37a4818802b005246d43978fa1073940c6029802b0052154c1e886cb04e609d4773930307ea1cbc119500f993a46d47fbc02b00521cbc2a14fd39146094445d4c9d993a1c4a7dec6250c4208fc35e4c9d80a6327476fc5c31dbe154c781cb7b1b653b7e029898b1b6532760298bb70d963b9c64e862f1b2b0fac7fe4c9d9dbe1fec02986cb1dce09cc12785550aa62dec6f49035193a01fc5db801507a23c0c7e38397079e152c0138d9502c61b640698fbc9f8f25d43fd839d0a7e268c7b6c6bd1c5d3c0e76f87fb00a625d43658ee71bd244cc5db8553206a3db47fe83cf07a63f1c31186971e053f1e0f1823125312bce49085ab15e53b7e0298fc70c5e3b7a7e4c623037a05f49304fc79bd200544c58053176e1b2c2a28edf049e099c36c80f51b2a1b6c03f80d71f7b2cdc47b47fb8aa640d44ba855512be07ac3fd4edf8d96150c2a28edf1dcd3db64ba83970a7e18844d186bc9e07241c87e90df1272230453592a296ef257c5bb4edf872e03ec76ec6251f2a18826f4c0530b7618ac6f48bb721a21b2c13a800b1b063ff26f4c71300a618ac2dd8de91c3e3aa401585bb1d0a150a754c49f09361882742c553206a2edc7814e1f8c46128c3124cfd99fa40c42f94de980a637a431585bb1c3e25d44ee83b92369387e2a280f5141617cc37b83c3206937a6029862b1bd2014c31585bb0aa625d45db86cb13ba0f2489d8ffc9bd316ec4c5854501ea282c2fa85f3232a44ec8d1862495e3445c58d86ef15e2246a6bac54b01fa0bdc70f4d198936109a650c2511941) (q (ReplayFast.packedGroup 6 0x365c11a41858a3e3be4370870f222e1a3408984e3030a48e4498891f11b222b42d58aa48bff1cbc76f800a854f41243598617211200b20c2c12b06be2edc13687f30c1e1c32095c70f025606142c28d390a2226dc05480ab054e3f448048fcf205600b46b98d7717fa3d3c11d8b1b222e3afc8498dc3126e0e7c183891b0dde219440d90e6854f06142c28db90a2204ac593835f176e0e6490c41c79b9e280a0c2c70f0256071c15385ff03090a9e28d88050c620f148258f8f201d061609581c70e1e1a0c16482c7054e0edc3e8835f176e09b42e681850302321a36fcd9705851a0e387868d0256071c28d86e10226138c34187090dbe0a9c4318936854f04ac93381c70a360a9c8494863a22e0dcc46a88650f2a206c77c891b246e2cf445446df84da1fca341c0d520b62edc7bd81811cdd071e38781c7126d177e36f800a838f218c09581c70b7a36046bb85df0e0a313c00545df8b7a04ac6c08d770e1e177c3f2868290c7071c095870f0bff177c61b87d08bbf0d7c2ff41c782561c3c2ef81c71ae6218c13282c7173216fc005806f22820a5c0cf85e91dc60ce2431c12b0bbe35cc0e3886313021b645028bbf9b022c763f28cd2940b04ac2ef8863140a071c4c086dd0e12169c36482bb035246ac4328b29124a241c86a8608956336040054a0591520c6c09585df1ae6071c43180d513021b745028d470042277436485bf1de6002c6cb836b0e1a46ac19e886b0e622bf44474a058bbe218c0e389811152136c8e4833d11aa223c90e87b71af52606454831b13020e7c8d588650fa6241c47390d51ade223a4c0c4e700a238d412988d48fcb0efc00541c782561c3c1af826d0fca03f49368a390b121fcc0e390bb235d218e095851f05921b8489a84e309ce01a43f280d50b12162c384853b080200b465d8d608bbf04ac2ef872b8a3e0b2455845df8e1e0a9c45491171bf2246a153c12b04ca0b1c3658b1d054e06040e2823f1ce63bcc62c870c854f0b1c13289c51b7e0aea095c70f126e04ac38782a70b0a14446dc898107a62814431872b1fa230bc1f4909b005a445c005891b06c207b41398bfd05fa1a5c18385df0ddd218e09582a70b0a1c3c4c08a050a222ccc77c909b10c6434400583bf1ca60144577c8c1144f1fa445448638a22218a502ce4717522812431d11710c51fa618d894a8e6b0e4489f42a782560a9c39a851b0c620f147f5900f0b123b3c07e854b08d2346239ac12b054e1c3c39a87e8940b283401647e9924a0a9c3f488a911820c6c48390d5125a16c450247e98256434438782671df21b2c2df8aef1d9e02cc51342a782561c3c3f49117054e3be449288c112362f2c45442a79636249444788c1120e246c496808d036646fc3cf8825054e0aa47ff860904ba0d2412d8dd4941b162435784512526152c2e4912c8fd32ea45068e470fd200b42e485890d5e4a4a5a0c16302364072506c02923dd218e454831b1182246c4968251151a2d0443147e99c8e2bbc005802d01fa2832095d06b01aa390428f8ef90dc204ac4db8b27018a394c1e289fe82572354720870f1df222a449b89ff21ae2f54296831b124a23045df91fb25f618f43f4879f0f4209243c987ab0f7209fc095828094bb16f47f5412b863642048a78a5d02be05b409550e18e1e43767e58936a1af146c83580d51b160f148078feb0a9a139c01491270b7a3b3c829836b0e193afe866802126023afc7d891e9212543368749021255943162de80ef01f237648708276a17f001c004827718b541ae2c285890b161c147208ef920d627fc318900ea0d73be428f8bbf20d616f4365884909ca01a403982771bb2477a84bc06909cd41ae4ff8ef98a3e3be403a82cb2522147c165894302261b82807c51b1b160f147f5854d1e4e12d42134e418e1e3902462c8d9118a0cfc4494fcb911e230448388d51f963ea2720c937111e2304512c8d525f628947d4490b9c823eaa449c8d9118a224c4568a97121537ee8078bd510ca21ac3ca87311bf63eaa828cd4d1f92199a807ce15257d3f266a68f070cd53c0e91b88d09c533c1c08946df877e334c36f9092990b3b0c1804c3ba33e13a25dfcbbf12492f7e3468112941b1624506482d87ba06cc046882d15b92ece35592f6937b0fec76e43c9936a334c0d08021079121d675483971db9219e029886702251c465ef88448ddb114c7d846ad8d5a19aa373c8d5192223020f7c053010207bc2c58363216a1c3c7c984fd81f60d8c2c58027046a099c2a28c3b084621d20f7c08100a607bc136835f0dda1b9c00380fd137a0bfc2c4802d0e1e41a472382c709f91bb62e381bf20ce3dec36d86228dcf02040f7826d00a61b9c7818589005a1b6c83446e783de020402986e70b1200b435a800b0382171431141ef8102014c5d985850b121c44315862f18fe07bc003827501fa00b47148c311c8e0c1c38786db09fa445c376829898ff002401683fb0d6a31fa0f7c0811766161405a80530e2218bc00a85650016171436c86db16ce44140f7471181022ecc2c4858500a6303c388800704ea03f40168c310d6a0d847238307149e1c3c11b8fc709fa189c2dd83fb190a395e165883e990b445c07e82750166013c376c0510dd9303e2e38273005a446c35a8fc88f030e44669471181021c3c0408bb30b0a403c05a858900a6) (ReplayFast.packedGroup 6 0x35341e7454d830a16242c58cf5181e44ec76e85c50b76201489743e78a86262c15842b78b8a0f9a0c2c185187a07f42a785450a86262c07d802d05633aa42e39056830b16242c58c0f030a0ab609585bb13ba17dc97481a0830b07f40c28cc883fb04ac38b4185825614a438b854f1772153c2c4858b181e04ac2748069096e002c2e28875017e04fe3368e06825704ac0c2813f0b0a2eba09fc1850a3604ac317870f108207f409f85c30d5225f4310862307d60fbc156817f0016011c4f4804b09ce139420c8849216a0cf4517814301a63f2c449413f83fa04ac0c288410c5e26f409f86b30462408c158870c827f26f40c2812b0a364264317870f222e07f4420854d076e44941148a05027e03e40168b410d6a41247ed8a2f0c4e106406990dc827f146c31788412132445c2a6912509ca40841db8229140a2f2434682b71f62171c8678183126205e40bf813f04d2189419a8419043e034c12288c5235621ac3988fab12160c6c1bf816125fe21fa4dec1850256146c84c862f0e1e445c0fe88410b12162c382854d076e26f400585c7219e05fc31149bd8a3618bc4209099222e153489284e50a7a2d044de8a510fa1176e2ed88ce937b146c1cf9099222e18bc42089bd0b4e1b24027808318f2395c49b91ab10ca206c3ca87a1163a31344584b1d97aa0a9419f91290bb73ed42ed49bd8d963b744f4804b08323abc166454d8a36138c273854d00a212d42188ee1209603346fd88c483fb061428d812b0c5e3e4c4de81fd187a2c74359902320b6070a58ecb7b056f459c271854d001612d41f5842683fb26f40958f93030a146c31785890b161c240168f8304ea03f43f990bb09c5061609581850b0a14444db8db907f20fdc38781fd140a170c354897d216a093c82c804b00160db415b8e0f23be2d0405686db0cda005406d80511eea24da502cc2308ae08a400f8fac83fb04ac2c28db907ee0fe47c989bd16f6002a0c2c12b030a07f42e186a9137a28342c4858b140a00b489d8f8d197a3f243324a0d8d52170c85a82311fae0fec7518e27047a38ba502c1fd137a04ac4be86a90b8616242c5884918fe13a48eb8047254926f6095820b92fa2ea47238275141a002c80c8e8083fb0614095820b03fa16ec31586cb140a2c741df8bbf046244ec4de8625004e3daa5dfc5890b1626f258ec9dd0bee4084144817909d2011c13b4a05825626062dd86cb0c563e4c5b3873584ea2c720fec1fd0416061409586db13021cd489f85c51ffa1b2a4c0c20b03fa28146a6812b0b12162c89d8805130128160fe8d4d041604ac36d8a05187a44fc1e7c5c507ce0f3a502c20b03fa1b6c0958f931a9a16242c5913b100a3c3c8368edc900b15342a78f0b0d1a044c76e41fd83fa06140958bbf1992138c273868d2042281477c8069066a2014867818302f2087c125802b004e31fa643c06f185f1b2c867906c940b2efc6648a0503fb06145df8cc909ce01446178ef903f930be5df84e70416061409582cd17bf2d9c5e5c06f1b652efe36e820a864b099c4d58325041a0c0a105c12b04162efc2dd862b03c20efc36584db21760134005817f1c3e44ec3124bbf841606145e5851f21c2082c6a6812b1796136c7c9916112b644ec5df4bcb8dc21c3c5ef4bbf82563e4c6a684db1e1e406435a800b0db23152593c16111112bbe38681490452152c552c39718a9211e013870d029208a42a580090b8a0e5c71742318d664caa105c20b0462211a502c18521b9211e0c290e0900b09dc2efc00b0b8a1b2a118c12b1f2608c42dd862b16ce334a118c20b0bbe20140958f9304622d9c423906c8463061463c858b0b1208c413a80fd005a013c618836100da3734728423182563e4c0d2858b0aca4064005870f0db2171443a8fc7046228146b684e8940b1a3488b9021043e0c1c49b86ef10d227be4098863966a223a402c4e30e121fcc13a82672125177e10585df025620140958f93030a351c38789ef0e1e1a3400e81a510c641b48d64863987a1c343598863005927be003827501fa4bb4059898b09ba013a431c0fb1939177e09585df100b2d9c4238db28bbf139c0288cc9030a07f2105c1850a3e3be466484e700a207f65778936830b04ac49881850b861aa46c08bb70016114c40190210e1e21bc9584185825624c40c282c9058e07f42dd8d810bbd07f60c2812b03fa353410588050b1244ec431854d13031b7492448639e16406435a8d68900b1cd489f85c50d960ab436d8624841735340958931176e1714785854d225d07f616382c904161b740958931034a332427184e7212615346b28271008607f42c4858b005a1a0e1b291c683fb001c114802b03fa092c346915284170b1c164835f04da1b7466484e321261fcc9364185825624c40c285bb0c562e745df41858256061434188051a9a449443184db2176150c6b5895b1b2e1b6489d8edd0e12082a431c6e106422f7a402c12b030a1a0c40288630b12162c36c87090e0a00b40e08d452441218e095893120921c3c346824b10c63b8c42393230015218e19a88ad1a8d201609586e109ce218c40285890b1631644f79092830b04ac28f81e1030924c613790ce915b07f489845ff8bfe3ec2431c12b0dc2310c2738805212609949918da6900b09c46c080430c260afa341c35f176e09b42e382bd20d2))) (q (ReplayFast.packedGroup 6 0x4ac12280bf0a8a03742a1818507ce0354126821523d22f241c9846b00521c3419e8369106e1b2c7839251151517fe50580230dee08642fa424d9a9a09321f3c0bf025609142a28543131603d407d872f1fbe0f3c1f382ed0d961bdc783866d14162ee470343e785fa40d4221802c879f0bcc4d386f685630d84386424582561c5c01580bf0a862f240138545030a04ac7068cc9257a0454022836117563bdc03c8513048a282c7678b84848b0d8458d86cf10aa20a4492870d0d2e4904302421589d2138c8eb852900e601a4767896e83db1b3c4cf8fa4827f09cc01681ed22360bf205fc12b017e153c09f893523361b3a09fc0bf0a7a40842c4813f2236072209fc1850b0a1624200813f017e14ec65d858b079e00b205fc1fd025624d40958585027e02fc8418529056242ec1e383bf042a24f4928800b01e6282a10ac12b0b0a04fc05f90830a520ac41df87050e12162c2c48215001600b44d08d7302fe060c121824511aa2304369833f10b21cc463742158256161409f80bf210614a415890bb078e1c14384858b0b12061402680f3005a1b2c50580230b4e1bdc1078215048606a4492890721aa2f82158cbb909d201cc0348ecf174502fe0fe813f096e161409590d1017e33d41df912e817f13a4271852900e601a405f800a827f04ac4f9813f0b16061409583e7073e42ec2018b1b0561100e59f8eab262e31c21f3c13f0b0a04ac126cbb9126a082e46a92c3115104fe09589f3030a3f141059019027e0e542e681ed03023c2c01085890e0a09347d7413f84161b240958fc50b0a2ee427484e300a214a484880cf057a04fc49a88c1126e22a4128914a827f138c29490910d920af449a8bb90d9e23044278793115209441408307027e1bda105cfc50256061458d820b073e0f9c158d117056224d21f3c20b217603d467a8f0f073e04ac0c286cb1fbe40cc336893516360ac63678277909e20648c6420b82561c5c0c285850b12100409586cb1c1a332494085291fbe01cc80c839d0a82111c4d18022830b061410582770b0a0ac415390b50b8625742a292e5029230ec70742b1841606142c290b517ba09de35485c30b0a30f494989930059082e13b85bb030a1614158820b07ce40842a78403118a277461184db0a0d100e0c2827705621acc105858507ce153c09590210b7630ec30a8ae10a1a14fc8438403033e17e4336890a87cf16ec36585430a8a47a4626804d257a360c8ff42b184ee061410582a717fa16ec36585850a8615145e692e5029201340168c3b0561082e09587170a9e082a156c58500560fe411890770bfd09de1538277055a06142c285430a8a353495e8ed5028e36cc4fc850707ee002c289904500421b2c1348d4684ef0ab40c282770b0a2bbc1f382b7227e4c940fe43e78b0a2bbc095802d0e2e153c5e642ad830a09dc2c2812b055a1acc5bd8db3230615145ca80fb181d0ab62c28c3d0256264c38b802d0a9e0f9a13bc12b230606142c285430a8a353410582770c2a47fc87a42778b0a26f2105c5850a8a150c61e898b01f61cbc92a418584160a9c13b8185055a42d47eb86a90b86257497283fb18761882156c27712fa1aa42e185890b1621241568c4f07f6453461d804709d1082e13b8185041642d45eecfd7227e42d415392e4841716242c58c7f04ee170c3548849030a04ac5ee83fb0416001c2298d150a92007c6384bdd8c763b72105c3fb0722082c664427784ee07f2462c5bb1d522f242f98dcb12dd09de63c85bb04ee23140c2812b0a9e150c5ee8ea9179131e61538c78993b1c341188c9d0b8a383a64ec70d06d208c411e83fb0c4d2bbe0148aee98f30614462812b0a8635345dc87170a8635342a2812b1c1a4c9468780510052008422b85c50d96093c703866d11521bdc183899d126909de13b82a78a9e07f213bc2a7187616ec36588c5030a04ac2a18545009a4b9495e84e909c61c3430b8c4d001614a413b80cf211131360048179208a11bc2fc4c3b8bd6044a5eec54517724af40778ba2979b150c015802717924af2153c12b23060a9a4d6d117140e20c449b8fd517ba26b496649bda5ca1c32153c12b0e2e04ac46285431a9a2ee42a281851992383487a92e50a5201140678d0f00521c34010860f054e2f3422b48c58256231415689bd13e7153c4f942ad8b12162c63f85bb055a0efc5df49bda03204ac0c28589137a17141fd88c50d6a189c0d481c1126a235436b884d12c62c768fd86e6937b2314095858b0b1206145df8edd10ea0e448eb8e0d0e2d231609588c50a9e06144f985bb0b12162c63f86cb137a002c13589350da2213c50391ab126d26f64f983bf126a27cc49b86cf109e281c37291ab0cda4ba42fc490b926a1b3c722884e918b16242c5802d0b12162c63f8185025623142e285bb1c5239f478c800a918b07f435a85890b1631fc0c2812b21061b2c1058d690c7609dc0058047009a30ea13bc007077e2ee413b420b9bce0e441cb91d71c1906161058184912701bc192454d8b8a239401643cf86c24b7c005418582560f3c0c285bb21a2460c3658275187a151482b8f9e879f06142dd86cb04ea04ac2c5858918fe12dc0059183077e13a4271852900e61c5c05fca0b0dee465c05f4185830a04ac31d4185830a224c2a683ce912716ec402c3bf21a2496a1e7cc3d227e) (q (ReplayFast.packedGroup 6 0x431c40c8fa483db1b3c4268963109e1e4c00591df0cda22a48e289bd03da48da15ac0bf007a0edc2c58589220e257c38291f483bf162c2c486a9229a4064005841703bd082e153820b007a3cc415a91af09e3317400542b5817e0ad4105c20b03f90ec600f801d10b61a5422991f48417162c2c48585007a02fc095854f1992383428e872f23ae114c225820b07623b8c4af925087630ec42de8ba3024235621e7c0470015082e4be86a9008e002c016914d0836077a01ec12b126a13c401e820b079e04ac05f83c507821c5c892854f0a8a150c63987c489e307f41e7820b007a153c2a29325026e153c2a184331c1a014405f87b525ca46bc8c78db30e1a13c4365869704ca0a3c37b866d0da6213c42b88310ed24b4496385ab0c8d0f3e09587170256082c54588d7115627dc892803d017e153c2a285431ece03748f4889106122f141e74a8b82561c5c4fb803d0a9e02fc105854501ba0f1409591c9067a1b4c46a884f0f56381c33688a90dee094c6934a818c5a16ec4ee4a2b89360e5c11449f7854e27da09bd301026d27de05f803d056b1514095917d0e2d0936223800a8417093410580bf078a3b8c15a81fc93e3067476b42b58a9e282c3d8424d83fa082c05f82b507820c9c133803d0256153c3d8928f24ca086c126882e93af0d8494242b5856a07f2266cbab1ca90ad6095803d041602fc8c782670a9e0ca43d8824d0a86275c10d882e84ef17e40c489f0841702fc01e820b078a0a9c13b420b84160ad213bc545131603d46f2420b854e00f40958717017e262c2a280f51bca45841398e5f073e078c81a86f70da219b413b403d825624d40959183007a082c26681fc93e716ec36544cd817e0f148d78ecf09e1082e01e80bf078a133410548438c5a2a6478b8175108513362c58589005a02fc01e8709078a133427480511a8214742c28237120e223c369816110ae1da454080bd1182020c5dd44cd949e1332421c62d0b76334a01ec12b007a24d23e2d25117e21a445cf8184876311a41d8403d8e0a00f2266c4e309d214746b28c84807b0a9c01e41df9b662a7a01ec58b0b1200b405f812b108600f413591af00de0f0485d80f300461c5c0c2d2511ba6406a01ec12b0e2e06142c580bf210600f41db90bb084210540058aa1080500f609580bf10861c2494781850b0a316429684e923ae00f413282c30d9606ec1cd800a807b4a3c234843300a2159436b884f10ae1da440992d1258e4c642d5803d03be0ec6206839718ed077e2d58831103210146d986cb051e1bdc33685d50c96077c26786cb049e09a400587c10702118c1d887c515ce1332231c4630b3900f613087c1098e00f45728884934f0fac1ce4843830a02fc4219027134e0e7c85d804d13e6397c88f49f38b0a365c09589f306ca44824f9c6d11152213c42688d51032258c4de89f31cbe17524f9c66d0dee0c1c67d49bd917644a45de49a78256001c2c484e923ae115c237871710932fa437b4843830a162c05f8843073e0edc89290bb001613946388eab082a2fc471386f71636447a421c0bf025613a46f2812117e21bdc38b440d8c6a3b6a0f1c01f078237920c2c58b0b1200b4095871703c60d842c280bf0f621bdc183903506560cb41e08e4d030a38340028275204e293c02891e1046e0b0c368884f10ae1e4c3b48a9b113e21ec962889683c70d842c280bf025619b43468bf1081a4a3c1338ef70652286c6cb81e3046e008c16186cb0b4e404c02886d710ae1da49688af9031220ba206c3610b16162405f8185081a115c81a8f0f027e002a206c3c108de45f42a44185800e0edc726917d134502fe05f82b4826f052438640bf9092210c05f8137030a035462e81fd0a9e2c54206499f81f2152a485c5bd13b9212642181fd030a04dc06a80bf0a9e15142a1840d089603bc58a802312be172c37b819b060e3534365824f169a22a2421c0bf026e413c0fe88158a9e1a1c92f440d8a9e4c94798913f078e48ec68b4137825624d409587170a9e12dc0958585030a159405f87090e5e04dc5dc839f081a353449291d7249214a4367884f109a20644b1881511c228ac0c4917321dd20564838ba71092020c46082650bb70b1415e440d987633c209bc0bf0e5e1c14384854f0b1216142b28185025604dc225840d0a52332419088430b7a356461d81210bfd103605f812b030a15942c285890b161c24382872f026e112c229854f124a10341cf8d4d0b7a356433f8c3b0bea1b2c18391df0312002c138890b116627dc44d440d9c1a01a4039895f23a504de2a792490a52239c2a791d71c1a0e7c49284011216241c6bb829f0d9e21343fb885510521f5442787ab103202dc2a791d71c1a0e7c2a480dd07ba2e9c55a840d1ace020c36086c5098e121c30481a9045a0b0c3af86c9009a002c09b86630cd6205433681d905ce176a485c8c1120e2126367884d0fee215441487d507ba2e9c1ea8ab5081a359c01e80910d82121c96d472f9c8e40621f3c34912a10f3e8aa8d5f15f902fe05f82b5825624d2126c54f0a86151407a83cf20b60d7c77b91e91aca3832122c3d308120ad210ac19f1f0d02fe0959183017d066e2e0819b0be902fe1228185017e150c7a38545025608547f7850d0a2601240a3802d1b6a415c397849f106e1c5c82d89a11a9a4c9210ac12b0e2e) (ReplayFast.packedGroup 6 0x1ac425d8d09010618045c8872f0aca22f48c8833f04b2019c02780dd0a8203cc4af86f70cce0c1c0ec82de8c0324941f083df1fea18022dac03d0aca16140678e4702e21b3c42687f712c61d1c90244c7882e10643aa80cf0b6a2e6401e85651c8e16140b884c7120e1e5e1e9829f0d9e2164398884d0fee08846848083017e24941f0879711524c241298c1d1b421d7a3cbc4bb0d9e21343fb802f1a92002c520839f10151d560678e4711a916d62da803d0aca161411080cf1c8e05c4367884d0fee02444b18907124a1cbe46091fb07c20f7c12c8b7e8c0334245ea8897061236841408c1d1a921d7a2dac03d0aca16140678e4702e2131e367884d0fee40c2048d0f311a2233445884f509ee023c0488dd50b6a096c8124419926a1b3c06785c3007a16143588e470aca21344b187f711aa40c41e98ea31ad206a458e4417807a23da1f3d19911a90a9e6738746837b23e446588f120862272067c0cf037a00f40f780530b0a159447b90fd120e24b448d88d50b560a9c1f381fd1cae230456c888e87cf24b448d85ab1152065441e879713121c3c88b85d6854f239c1d682a703fa230412c8d9a854f4c2452288a8837b00f402986b50b12161431585bb197a0a9c31181c1037a1c3c669913b083210543658f8307860784025804d008e0b348cf80d3023e158a1dac4bb0f4229a43a882a30e8e169c54242a7807a014c35a81ef0b1616242c2862b0b76180465e8bbf227621d42f989dd0e1e1b2c6e5869310b907f6163826520d1033e49a8585120e0a9c06785cf082e09e401e82210aca0ed447a86cf124612ec42688570fee204c27b8747156a2aac04183e107be07f445f826506ca0af41628b8f0b3d0ed606785cf0b0a105c1538279007a08842b288f721fa249436785b110aa213442b88290fee204c4e684f70e8e2ad4555808307be07f4460826506ca0af4162886283fb1b3c42b8813109a1fdc5888091011e25343aa87c700c2290423183b2821f131c36283e716fd033e2c28907125a105c01e85850d9e21343fb8565054e23dc68480830e8e0f4c42789e709760884341840510ae204c42a8829140e206458d892512362b6c4e6879d126e043c06788d50f824664127826104be0d9415e8dd5058a022c44740cf92362c6c2c5858906c2099c1948a1b0f6204fc4eb80fd0cda2dc40058af9076a06241b082670b1200f41948a1b03fa398c94082950dee03d403d80cf019a479c21446838d9e21343fb88f721aa1d1a20bc935007a161415384170d9e21343fb8963109e1ad42b288f7120e23543a38d0907a6020c34188c123f6466412c8a8905451a0e13286828c0316ec3168edd07d642ca20bc36104ce1c5c50d80fd185d0a9e49a8585082e0a9c202803d0aca0f3447b90fd120e24b445489250da616c4427884d0fee4a1c68488d5010618041b0825109e22302300c5850b6200f487e87c089e309b43658ecf209a0b0a210c7dd13390f363678857102621343fb884f13ce206411083cc882f24d420b86b5054e00f42c2858b0b121594210862d1e2e16ec0d481c1037a3b745ea82cf0da63e0c1e9884d12c61fdc42186cb13c2106420a804700960a8c06b833f14ad1086367884d21fa24b4454891b11aa16ac9434417854e108420b89348843162c2c4862d181e3e0c13a89f2882f00f415384050b0a08842b286cf109e213442b881913ce1fdc40983cd91ee43f449688a9123640c464d91150d72493215ac6cf25962132153c03d0b0a159449a86cf0e16213442b87f71026082e4738ce7206107f64ba853d134507b61ca83cc83bf009c01590b50b86383a0e4ca2b0a9504ae1b1870c81ff0d840e440bf86ca06ec13782c2807b02fc10583c101fe077c01e812b03fa00142a78b1503d904ae07f80bf04160f0401e812b0b16077c38b81ed80de02fc2a792511ba6409c0b2860112bd077e01e80bf04160edc27880ff83fa077c07f8005017e082c1e2839f007a04ac2a78545162a402c813804d008a30e44be83210d62143c98981ec83bf04ac38b803d0b1203fc2c5802d0d62391c2c2820b017e04ac2a7902703be0a9c1e2854f073e07b2153c12b007a082c07f85890b1600b435881df017e0f14723839f054e22ac46b891d14ca278c41e42a781fe36042d3820b017e0f141cf891b0d9e213c40c85d9032a22a20f6c1ed1156235c484889111860cfc54b41ed856a19b437b830711520a9c8e241df817e170c4be804706421054210862081ff07f405f820b078a077c0f683b7007a153c2a280ff01f6002c6bb89fe854f1b3c427884d0f26258c5e18195054d03fe0ef854f0a86151410581ed017e0f041db83c5073e00f409580ff003a03d48838117219a1bdc33686510a1e1ed415a88ab123a249c5e28416856b1b3c427884d1032258c1538fa51206222c45288bd11a2023426042a7937a228a07fc023102a03fa0f6c0bf07820edc1e2803d054e42d42e186a912ba3f647078d992299077e095803d04160e7c05f83c5076e077c0f682b50b16162480c86b10016477c336872f0d9e213c40c89251f4a228c4678a09123d1cbe45588d7123a24ec4938f6f1f490ad62c4901483db04ac2c280bf007a082c1db81df0b16162439782b50f6a1c141db83c5073e07b23dacd77001507b60f688ab11ae2474493800b1186477c19f866d082f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4434335862b0db23efc23786950a0e151400e8fac82e3010404880cf007a014c01386b503de3f6c11e83b1067a00ac50282290a0e414c36c85190dba383c36485bb0b8e211487f40cf8122009c01e804100a61ad40f78fdb047a0ec401580cf03be37bc75140cf805600f402080530d6a02447ed823d004e07bc1d880cf0e1e445c1b28a05045203740b8862f1c1e189c2d383d305be0b9e49b89c311810b7e87988cd11b222c47db837317aa219472b8a69159a21fa0b8c0270d6a3f6c3878365193a005436d905d21b903ae0038170808324d438b809105be1ac4989841900822ff419e80eb124a0b9c46040eb812203ac16f86b12626106406a84cd00822ff401e88d1119e1b3c2d4885510521a0c27883b50a8241ec23483370d8e2754282809d0b151b1e45888d107a62b72341c8cf004e00ac8ef866d15f231747da4655807a1806479858991960b9c45a4041812203ac16f80410d6210644669313116e44e448145418caa25521dac6b10e1a08e41da910c89e3009c376800a8833024416f86b101d63f6c2e1833d04723f5c80284190016155462e85450d9e037442787ab171a235216fc0eb004e00ac04884f105be03542a0931306ca3e547f08fb1086611a45e4892d0d9e24942d883650056009c9898f951fc21a5c42788310c8e19b42c48855105224949898697007a18141e985b593aa1414051858b881a14aa2c4cecf0be5150607582df26210b9e12c896685bf13c407580270056024401e8fdb0d6a0cf41b2823d0762281411489d50a0e037482983f10a560b7c48d88f711aa24b446088e70b562c2c12c86d3109e213442c88190f561f04398879d05c60b9c25f8207061a4a3216fc5bb0d9642cc6c88ade81d71c5c1b080910082009c01580eb05be416c1368f951ef60b0c734890685bf0b7c20b809101d630f41b08e47004e00ac3698855105213c45fe8b7b0d2e150476790d1001605c431c8cfd073e2e1c36084f28a830d845fe86970122391c61e8b1b09e72cc446044f18082241a16fc091187a2492150c9751d6105c61f49002821f0a8430440e98ae63892020c71709da03a401e8091008203540b8810f099a2354367892d124a16c4013802b007a213c426919905be4b2a266c02700561ac42de867f184a47c48389209196912de1cf8f4085bf4c4c1b284b6821f105c07484ed007a01040b884bb0442024429686cf109a258c3fb82df0d624c4c49288d5118209645ec8441021e13d2220c56f067e3fd40008018879b279c25d84ed119e22c42d48c9b2616399c12d8ecb1baa0e9c22042df807a13b4074804102e21b3c426884f004e00ac0488b1b11aa4b2c8cc931324ce3e541b282b184ca0aec98382c28083010449a40eb84ce0ca416f404186c20244158823b1dee1a5c20b8e4705aa03a4110852d0d9e213c42a885913ce20a41e68925156e24b445485730ade16c48818d850e8218143b984f301d6010466d43cd81d2105c25d86cf109a1fdc4b1885510520f341b08091056208ec77b86971c8e088427b84f5010613c449284cd2206043c46044cd917e229c69e8c0720e90f3620b83611c8e13b4074803d0442009c0158b1b0d9e213c42a881913ce20a42c486971f2a08ec77b8a4f079a133430283d3125a15041368f7b058602bc06580c90c6a280c86a454196361b3c42a8829109e20644f384bb109a1fdc2668ab7139a1e4c2b988c1123622a43a48ecb0a81133649189170f3a13322c4c3610b0b024438645419b0a1b1a266c923122e22942b9856f0d72361439e43cd89da1a0c20283cc896f09947ca82c305760b1497e80ae87cf1b5c42a884d1052258c55b8ff4861711a485042df899a275c4ba410f87be0f84087899b09ed03a635a80911fb608f40138c3d0762105c1f389350ade15cc1b2833d044214b425b802f118200662b7857309761b4c427884d10b2279c3d589630e6238743a087450ee603a446a825919220b7c57180190e750b7e185837904020b7a00cc7410eb21b4c427879313ce006455983a500c205ac55e44b7805613b435a823d06ca0cf411080271b66002c314816918fe0f4c2028b13096e2302263c30b0e3d12de36788590e622154396884f13ce023c0468e1d0e921cdc0088d3307490ec600385c5076218a21f3c41709da02447ed8365047a1ad461e803d005612dc00380cf126a1ad427686d3109e21343fb874707a63a8c8c483e6896f12ec7ed823d0d6a36cc31483d309ea1ddc42b90fa8833170c33283b5a00a1bc48b143b1872e3ec2067c5bb207d024680c80cf01220ed401e80530e1e170c3588e470b1616242c281c11ad2188c315862f0db60fec6c0906908a649e41d891f91b7621721dac585120e10642b280cf1c8e024420b88d5007a014c35888c123f6284412c83b510c91066906809083db1b6483240918e2e161448380cf007a161420c8417098e16f42e585c90016391c0b886cf10aa20a442687f710ae1da4364809106ca2e442a085650b12162c6848083057a18d446a8797058a149c0b28013146e12dc0f68ae912be1bcc079806b024d15062de86c90b4e16142b2803d0e8e240c30481a90586020c04d8049110a1524738833708d21954574889e812300f42c280cf1c8e05c4367884d0fee21643988963109e1eac3c985b5240a00f42b285850442033c72381710122) (ReplayFast.packedGroup 6 0x11442e18d0c8033241c06480910256010400c82cf007a0a2c2de8ebd01aa345c0c483cd0cfe12dc2f943e191a2410445243cd9196410444e42cf8192024402080190d9e213c4f383e70f2604ac1e68697082e0b3c1f0843d1aee2ac21f0c04100590b3e367884d0fee0b3c42a8829156e12ec42789e7005a0f8409483d3161213e4305803119b5105e0488041051623440168917082e106c21ec5cb0cb6150458a91dd12e9106e5cc8f02882f17245878b99114a37b455e43e7807a0324048804100320a2c36788570ed22154414812b079a1a5c06a802d11e623c41b38f53196623740d4860507a60f9c41b82c30106027c2938883252e3e621f3c03d0b922e640de43cd8122010484a870c8517425485a401981920244095803d00321aa406a828b0b7a19fc2f9839f0da6213c4f38b0f082d0a2e06480190d5200f4095828b0d2e18f429683cd11810f865c4880a879b1b3c1e684bb109a1fdc074841a879b12ec367884d0fee03a44b188551052215c42788d1119e0b3c55b8f53079a254412e8b7e851700f4367885510521aa434b88cb116a23cc4788cb30c0a0f841f340198256032402080910b0a0a2c00c80d5087a16f491e443d918214b401e812b019201041b481290c7a235420dc43d1249006614580c90256161419e88c10da621343fb89630b8614b446a825917b20a940d4808f0c520f4c3a381af00310a2e04880c90b0a01040958fd7067a00f4300836902863ecc2e1828b0cfe4b8461d923c8517170c01e88b511960964369884d12c6457c5ec81a90c52188c1fd841b083a034c7e681bd051625f221ec6cf109a1fdc167884f12c6215c1e68c9107ce06dc30184410e8d0f3619f8347129a1d243e183cc882f23cc46588b5067e1622095c12b0e2d0ed635783b4825704ac06443b588a2256c92186f103d6199a095c041012204ac357836ba23600b433780fb1812002c4c58f0917621fea095c091008204ac386802d08a2256c2a586f122d90b7e4969117123616ac7dc42b58e7e1cec39082df011e36ba158c5c71089085627e80fb001208a2087c0950551033e2dd8b6681931c5c49a892d120e033c0878925007a02442d8843d0192235415a82b1067a035401e88f706d608545c1895b0a8a110c0798a0b24a10dae01e88f711aa11fc48d86cf109e20643ce84bb0b621f0412f826110b21cc442a882913ce076c70e801b0fce0dac7ff83a486d721343fb8573076a39e425842b18122043c38688d5005200f406786cf10aa213441492cb06d6499c15840c9821e0244067843d0052249401e804120b60d7c34b84a30932105c369885510ae20a43b4826d06be00f4531910311ce06a47bd82c301064c7c06480cb085e10a461d8634887b02440208419a12a4bca158c70d157e0ac21b5c265007a10644ba85550aa61bd40cf8c2b053601141b5421592ea1bc410a8f408833127c2a143238d960c8c2a5441786523bdc50d80f501fa0ac4865817d076308340fb410f821e24d2191c0fd1d9d043e49689071182033c49284170da62154414857509761b4c42687f701d2215441485b12292097412d8dd5021e13e2167c3e1059d0b6e962888a819f024401e80410a5a033c19188f7120e24d446a892d21fa12341d8891b0b561b3c812884f10aa216420c826104be279c0ed873105b61acc386833d1c3a1cec38c83a7170d0b6e36788590e62215c409884d0fee21540ed884f1062279c20c89070b56409484a870d0d2e00b40948373111e05845f582db1c3a33346ab42db86820b6c4a689a90f8610f45c3448d853e17f498488a90da6094c5cb8d1f109e21348128da113ce1e4c3fb85b70b720a0402b871d1a7e1d6c3e68093161e12346ad84f886e709941b94419993620743ce43b590ae204c42687f70ae6342409685a287632e741914373813e176a191c0cf007a14b447b8907126a235449691fb118243f412c86d3204a213c42688590b6e16e44f387ab12c61cc457182a51c3a023c39087190ee21d4c67f8b2100c22aca16fc7450e32023c24642cf8ade1d1a103d1291175033e0488041019e416c1af826d0d6600b407d8a1b060a08d40be8bf31cea3dea067c091008200f4067833d06c6081c2dd870720722d9c16782df11ee241c46088a90ec6223a16fc0150a463bec0b185550236262c05a905e840f00f402080cf067a0b7c47b840505aa1b8c4838935125a230448d910f0b561b3c23f884f10b220644f387310f3a387410386cf109e20643ce8857102621344b186b91d8e06bc9274207864619cc1038af886473414191824706f10b7e0678363008205c416f417384e605cc00542df81220b7c133863b0082033c1b1802d056e369c00280fd0386152c515862685bf00f447b8907126a24b4460891b115216ac12890248543369c0b9c03d1fee0f442a640cf81221c343598b7b019e05cc868862d0b762d9c00583b919f905ce048870d0d662dec01e804102e203ec6d98545143608a437a89750d960e0418081ff049e076438588f7126a24b446090fd123622a43678ab30b560ebc5818d1300be213c39d8719035605ca0b8c6b30059033e048870d0d66010406790d10b7600b407d8b550a8a152c15083930de21bd42fc820d0601033e01e870b11ee43c448d4041812200f4020805303de3f6c35a82390e1e033c0b885c303be)) (q (ReplayFast.packedGroup 6 0x15142e28433088e26b42b18765023e054c041809f17324c7a07cc68d028e03e40778a1317e636cc19a800b073a09340b98022859f006401e80a703de014c30f8f4f0fa108ce01e8019014e05c434b88c10e0e013c01481ef00a6024411988d5055a03740e4854b0a8a10cc4d6879f0452111c1cd8259067e158c312811f0352054c04182aa855b445c1734233807a029c0b8801900a6183c47b86cb049e24dc16f890682e300640278091018f1c341b38029007a211c029404f807a00640f780530082013c119802c809f029c00c803d00a60104048804f005a3e847d18a90809f00f400c80530082029c0488fa10a9a3e8c0f780c706d21c1c19e8171160e0ab4211900d005a20dc253800b088614fc2b181231d42013c04d90fe855b1a3401e81ef0a8a150c829802d0016110c0798023246a0cd40b9c24b115905c601e801903de029c029804101223e842a680c706d20fec0e4849b106e414c7d8854318460014211900d1d4205c400c803d00a60afc30e8d8082e30b2478f40c7803200f40298041012205c438640a78e1e006203fd0731d11006600c8934808f03ec11440198e2e024400c8047014e031c0b98d730052010403f8a93210a1ea203fc0910032011c05380c702e608cc06a8d73227a11fc014803d07a60fb424d83f30a0201fc7d88543106e36043788a9d1de6169c2fd82c50d9e0624427885510b20f341f0879310521cc47908609045a22a418888d4846700a41564173a0b609b424f8322818f029c0238019012205cc6c980c682e740048938bfc818f029c0238019012200a4020803d21a20b944ea85050106031c0758517200647846da8aa3131608d44ba8553067a0c94368884d10ae258c3b48172818f00640488047014e0b944ea808300824344063803d059e0274767800b0d9611344a9824f04660e7c369869710aa2134414896316c22e1c36084f312490b96251849b1aea2ff2063c3f90d6642b2053c0470032024402080a70d5e1144507895d1cee0ed406e86f1067a0f9c33381d90d9e213c3d588d50f1e22a2053c03d008e00640488029014e031c172836b0936124c19b85b486d7499c7d842e58122031c0538047003200f482d849f094612642a189d50a0a154c051852b176e3c4420640c7808e006404880290082031c800836917f9031e05380470052006404880c725aa0b3e01e852b1665031e0488019014e23043678855109a20a44b182cf067a0b944ea85050106032c0638ac911520ca4133829685cb2c6c1e98add12490b3e00c80a70d9e21544148b1b17fa1a5c150cb311249029e0238019008236dc1fc86b313aa029c84282b92139029e00c8091008e0fe44ea80831b6e0cf401e8029008208c405380ad1b6a1e6c368898b109a215c4ba855312c61da4192817382e6107c56488a882e7288c45a40a787f214144ea8029013a145c0b982a080ff00f42958c68808f1c5c03f809100820064016836b008e03540538fd7029a3f644ea850712ea0ff420a890b01220064020802d00fe0dac0538fd7008e05344ea83fd08820f4c1b3803d0da2215442c88290e620b9434b848d059d0b9600c8091008200b4053814d00fe0dac7eb804713aa0ff4220803d0da2215441483d3067a43fc85885a705ca181420b42e58122010400c802d014e0d9c023807f1fb225d43438d0b05ca0dac7eb814d13aa0ff422081490df200f4094833d07a643fc85891b900a22acc25f85a7001600bc368885710262154414863d082e182411688c11dd212444a84417808e2492172c091008200b4053836700fe0dac023833d0ca9029e0488041003201fc1b5804701aa00b401e8bfd08360b942de8d171d7a329c2f986cb08820ee41e18179106e48ec00590c50aaa029c5e042e580322ff4048807f008200b420b80ab13aa0b941f48441106e123489042e58122010400c807f06d6011c5fe8697005a105c05589d507a6141c01e86cf0842213c3d5841b1e523d1c295854b0cd20dcc06e81d90d96093c4928f2105ca4c32167c43d059d12368588c5d0cb6267c00544418142386221ec421087a3c842d4930d040e3b9221ed2232201108646788d10b523c8220bc04700fe105c367441b8ca2255220bc091109a258c020836b25f50b3e4798a3d11e1011e0488041003201fc1b5802d007a42d435485c305163f5c0a681431fb2275428386f110c20fc436590b1001614ac0238ade80ff00640488041005a01fc10ac14d029207244ea407f808200640168bfd0d7601fc0ded08720e627545f98fe11b0501fe020801917fa024435d81bd005a00f410a8a050452275428392eb01f203bc1f886191b0614ac2ca807f15bd0856020801917fa1aec0de802d07ee17144fc80830da221343658963049e491446a41bd8082024401e910f037a085401641bd8122010400c802d01f6152c51589f90142020c01e8a1b2641006600c893482570964530401980321c5a064c17d038500660648019025616f433f8c328257024402080c9025600641f3803d059e06f448388d50d9e213c4f3884d0fee215441487931032215c048804107ce18f42968925123622a498485a904a636142108abc87cf1abc228870d224e3f5c41b802907ce15044ae854b0cce1bd48298ea705350f9e22886af00524be43358d8112ea3a9c90b90ea859f032400c86af0122) (q (ReplayFast.packedGroup 6 0x2dba385c4bd164a3d22376c01d03d64012363c2c90e123292208c7d314d210441ea894e8d7f139c23b8bd28d47226c44086a300321c3c46f8f3911d11ad6281814f1db91a8e475889b099e2204464808111be12f4349c56b0e351a360df85b8826704cc37d44f184ca09a45518d8309e11a0e28882cb059e01d46ff411d859609945a58cd10286047233ec5bb197a190e7fd862487df1b2419389ab12820c0c6188657211d0d3623b829b234e13842ae420984b208246798902841309645c08cf31115044667681250b9211dc1c9881f0045006e1df84e919da17e2000ca0713ce12f437486e509a6082408884670e761c9400d87590f9220cc321800100c209ec1a683ef0f81000600080351c120eca321c9e7097a134c23387bf075a0e8433e834d00c200d401987c10c8646f21a6c9e709a6119c69a834d0e31196e2b88567118e006445c465597a6139c1e385608c3f27a449e8b6700160efc07c86448c3300742b0460f84622222305c1dd05c1131e18684c68c0739b43744601867a1dba2edcaa51b623aa477e45b9908a010c388421384ca0b1c62f8be31e9e284c0df8213000e31622dbc57114ea21cc3d08a690b2516d613490ce8b273044799458b82c22c7c4638a311bb516262b88a6c8b0b348c00c82e68ae70c0c17e81491c91150645a88ed11fa1e644778e8313961bf2173c54105ce23b22b7cd21183647922b1c34b1171153603b84e48a830b9c5fc453f966a2212293cc1b1921148e7c580c28a030b246718a8f01462d1413784a106da38ea27ecdcd1f3a0bfa279ca7106962cdc43944f1829e1412211c5090a0a053c21144cd88561e6a25dd0351dce0bfa25bcc3106e1123688c88a915922302228cb1b228e113488c86fc889b21cc59486051249110e1398e84887b14446d589b6885700a40a78a551b71108e3cd80ad09ca001c2ab83ca8843139c8498043000e26dc9078508883b147c84b441b963e231a0bac17519810f6e0c4828687af0f5c1ed894e882f107400a44158f261f046de828704ae1c6418c873a87df37f42db867c869b36f412a867d036316e43e040e181c224b40d885cb173106c62e781b1126e038413282c9053e02dc2618567108a014403a806711ee002c58483810fd61ebc298853316121fc44c487eb0fee299c6848b73091204c4049875b0f8634c48f6843e8363038449682650592159c2e781b10e1e24e41a6887314d20fbc72b8c3687f72c24028884487cf375c03a86f51ba60f04275434d8dfe31d437d833d11aa1a5c3478c2106523a7a0d8c0e1125a09942b385210a3e239c47b8b1912fa2492070c3fb103216ac1a685d709da0fec4f383e7140e099416488191e9a24dc38785cf0f7e06c42d5818903260a54070845d1ba50fee1fd89390e1e24dc2e7863d222e16ac13c829f0986159c20a8e57124a1b947db886510be206c3d785d70baa19ec2988533031a11841c280e5007e098a20ac5cf0ff224dc31e9117101e130c2b388e709ea339c4a443fb90e21fe426185670dfe0cf45b58a128363130c2b381b0869b0b1c13285cf0c7a445c33886730986159c27685ab13ce1efc1f3870f01c206c66b8853311aa03741948303027b3da414a40e192720b1c13285670c7a1cec39f80e11cae0fbc53488730699038649c856724d6451c86c892510e621e40d481ad03622ca415d82bf0d462adc19e80830e8a1c840ac80e102790fbe1638265002a39ec0418a1301b24bd408e43e78a5a148428f88e711ee0eb485c43e1a39a135a1e6cea908ad0ed60a7832286d70fac1dc842a86d3008c5058970866f1b241ce43238b2600642cc431189aa0b9e25e84bb11fd0b964898e7b120d0b7e12383411aad0b3e03b82cb0a3e407c06d42b78a8635ac53c42ad897a2452155c267052e3bbc03b8fe8851716f433f8ca70516128c30a86bf1e8e47e2145c5bd0cc619941cb91510bf242cc3ff424d86360d2c5398e3310d61e543d0873104fe390c70542338f4238ca118c4c31c710856382870702a507d628285090b1a163c025800b005a1ac4625412f8d5e1aa41fe40f98b7a37642fc819f033a07d42368022818f04bc09682a4814f006438a4091833e17d2027c6b12625010612c8964807b16ec8594019807a0244020801900a6013c35480a7197a031c14580f8818f00f402983ef018d03e600c80a7007a014c315804f0d52170c31180411ed625f2053c019012200f4029804f0d52170c85a80a703de010410a8ddf1f6603e42a2850704621b6431140f9807a00640f780410122014c02790b50d52029c10a8ddf0b8603e431786230a8a08c62118fbf1a52199210ac5c30516114461692f1176503e601e80190122014c02781ef1419013e0488019007a014c05381ef009e18ac2dd88c50d96150c2a580f9263906f655c8ec6818f00f402985bb0c560adc70f80c7136a36048d140f9807a006402980a7009e18ac46285bb0122150c2a584230d2603bc7f68022818f00f40f7823100a5013e01e801900a6024402780f9042a031c0de803d0032014c048804f01f2031c0538697118200a40f788d5055a0cfc12c80dd045207242a5898d13aa141421980830db226b4312879f03520aaa0b8d1a7222503e60b8870701f208ca0b9c39707f503e601e80a701223e8434b8019009e00a40f7805300820b3c07c82290a96) (ReplayFast.packedGroup 6 0x7c461882fd06b609046da860105360a5c5d486cb0f9a068c40f85c90a22008464781ef08a91f36015826717521b2c28481a3103e172461f802108aa323a300c2671862011462d8ba900150dc61338371052a0a5c7b482fd06060524410802c86e3099c16388cf1ed207cc14d86cb0b92002c8f0804505fe0dc401681510c021f321b8c029119a0dc2467c2fd06061f5c0a48db5005a23362c686dd0a0d20860228115226e04042888583186e2082464cca114e12316193829109ca230e23b84e6917f0d6c72748b58a3e0b2c03a80d691630fe450f8db8915b2d6423585ff1a9922ae19e9046914f239c5eb891a9137244c44d89388faf0c0c17e814906e112063a1859d01ce12043eb489b84a23d2438587ed09e621cc4388cb7074e023c53483ad195d224e036800a912324ac463921b11b5218e13282c71de6009c0a681c51e9d218625e8e5d09a63cfc02d80551cc9216e0f9928a908f367437248438b663372419c141024d109e1db84268d6b142435a850489e316ec4f989e909e1209e4d2802c903f086c0d147dd943e3b72278c4f10fb908be2e186a9045e3a8a40ec56b11d5205631093031f791fee6c186290f9a28ba3eec26922851f360a88bd087df130c1f740ef81de15223e4c8d1117a2b8c44547c79226241c454888f126e159c0b08b508f8b24948ec88c08f873fc438647b3a3ae430c2a44797919a096445b4701858a3342277c9df12c631942778cc68ae7096c12e8721087614c2275c0831ee511ce73f89cb1d050fbe2bd8a6b1cfd0dd623b81250ac108be694866a838f1bec11786fe80f7041c035c165024d010e19482670e1e01ec002800700d617f41f78573008601bc3e182971d420b1c77086db0dba00842738893079603dc0e381f980560dc2021c3ef0ae60cf403585fd0e5e01ec002870f0f52099c19487c500a244dc0218c3103f21b2c23984eb06e200a41ba90ab0c03141c28a8f2889d71ea403d872f00d60fbc3e28005226e07e42fe8c3688e717f43d98c3709d50fbe397807b000a099c3cb83ef14be07e21f7c72f0f2e0fbc17387a90e1e01ac2fe8c930652099c009807b01e2011450582970f621b6c36e855d08e611dc2188a5f21b50fbe3d4832904ce004c3cb872f00f600143658a5f03f203c4024804514160a5c73187b10db61b742f4855d08e610c40ab41f984ce0ca418181f9003a1f1a035c72f0e1e1ea413383290d9601ac3cb85bb14be222c49588f31222451c0b0856b0b3e203c40687bf13be369438080dd0c0101ae1f7826700f61b2c39780050e1e1ea419487c30f8a014489b806b06061f1c0fc85c3111624ac479891102c212f42b58df28f8f0084108855d0f611f16397807b000a099c1948ea1004200742ae81848f8715cc03d872f0e1e099c194806f168e14441b692351ed20dc4181802b00923c521f7c3ef120d1ece4868c930a7e2874406454d858e0a5a1f7c54d07de1e5e03d8267065201bc5a38297033e1b745f684e487df0ca413387a900f6153400283ef052a0a5c0cf913714be07e21f7c7a90e1e01ec2a68007058e00f41f7454d8e1e1cbc649807b0f52099c1948573067a153448a8895098605843cb88fd16de167c4638811058e1fbc4cb479780de0a5c1638b6f118d1cbe03d8007000a1c3c04087c513163c3c8d78c2919e915ce03d800504ce0ca450d804521ee3a822a6cc930a9a099c0378297058e244c447857311811b3626185328ae7130c5b7454d84ce15cc44388ef0e5e22e4163854c8ae739fc228c9ef10ed05c60b0888e80f71ea4133832902e2114403d854d852a0a5c89b879689d7324c17384eb118e2dbc44a44eb91ee13ac45c86cd1cfd13ae397888e87df222c2a6892a80f711440b881ef00f61ec4387826706520b1c2759113003e00741f786ca8a9b240c479872f117913ae133832904363da40d18ef7060615cc3c7800902f6052400f8bf106e219ac015845488a3114403d87b10d1619fc194826702e21ea489b89a103f11146133807b0f623a1c731417180f61ec4194817114161a2403b82ab1cc61b742f884ea82e305c403d84510f661ec42a686910f6b11e4271454d8a9a257a3d9c26706521b7409e445182e201ec3d8870f0f52099c1948ef706060cf40a48451052e0aac764868508de11e42a18ed31992159462f85990db20dc493784a118a61b2c0058dc518aa169c0d48939228e3e044398b290c0e2492228c26706061b740f3c4e309ca11e44a0417180f61ec438787a904ce0ca4010801d0d0e084434582ab1dee0c0c3c78013058e1b6c36e80fb1b6a33241b886cb1e1600ac6d981c7140624644db83d30aca1eca03dc70f0f52099c19486f10f8a3a9403d8bed0ab2155c0f5820d03ce004c14a834d00160b1c36d86dd0f6a17ec365802906ea0e642e284b51b7210a44928939123211447e083dd104d01ee0b88177041a002c03d87c30b7e1b2a03dc00b00f6008c14b8ea108ee1b6c99747c58a9e02023e1c01d02463a823dac267020230c41b8876e8f53099c19482cb052a122c0f7829700e2019c3c7817700161b2c2df8f688f1f099c194878e8f33105c28447979ed20c0a3c7d03d1ded1dde28883f10c5e2ebc3b1cc8914051d567bf8519023a028c20b850a88c7118c269473d8cfe16f46c447379d0615ec667472f811a3964697471b8ace)))) (q (q (ReplayFast.packedGroup 6 0x246c49688c121be43f42d58ca283c7006449c405d80da014c00c80811cae43b2024c04900da078c02e81d10032001c82c833313d20014040841b0dba21148eb91370a8a159424e845708de1bdc183893911aa468443c873115fe223a20dc01900da02042d384039272235444782750a0e1594485404980da078c02e81d10032001c82c83330102020c02485450aca235449c91a110e61e8466388c08667001400c8081058e16e400c8a13138a0c567ec8a48852711bc424405d83c601b40298019010216ec6c089e90d9601342a4854500ba33d400f88e884eb24e446a8907111e230487e918683c701b40298db303c6006404091a500da014c13a862b1b66078c1498a1f0a850a4e036805303c609d414980091b66004c00f862b096a0c543658b3902f226d218ac1e30a86078c6b58322852718ac6d9800b1ad6150c3ee8a1f07ee0c8a13ac01900da02048768275003e2fc4928427583c601b40298019010221742ef81e3003201b4040885d219e014a0f1c1e300da014c0e89251088e002c82c90ce83c701b4029801908de01e4315869117e2087436d831503a301b400c80fd810243b203cc079154a36c41e640f387ee315203cc49f0d7a41140138db310e901b600c854f01fa03cc6648ed31c1a147c36c851b23ae10cc0f186f70cda01e4505868b00ee01b46a3856518be49bc2ed8939228e49ac4388831125a38ac49240798a9e03f40798e0d23ae078c37b846f1992147c13a8d6503a201e213ac0f31992147c07e86d90a9e078c37b8e0d23ae11bc348821b0dba00648d78eeb18a62bac13a8c0a83c703cc664851f0a9e03f470691d70db23b4c00c86f302fe17ec0f191af24a20a3c22386cb0016060486789491815078e2a791d71aca01e45f481d19bc24b620bfc12104320a4c19940f381fa153c00c912521760c845e980dd0a3e1b6436e851b1b2e07441e3817f01e61bcc6e9811711520ccc2ff819b0d923bcc0f140f38032153c85d817f077e037489286f7141617c4079829d001622a46b981e39272305c8a388d283a303f489283210a36153c85d8d4d1ad6150c201854f01fa4494190851b1a9a150c5e98d6b0646129400c91090aca42ec28f8d970dba1b6406e84cf143e1b2478382bd0dee0c1c00c856f03a2236c54a841b112a231c641808d159e1eb20e8d1a110e21eac46a8bf5118105fe2a783bf078e16ec66085ff0d9605fc079800a81fb24b4397854f003224e42cc891b0b56074448a85110db2146c07e890721be01e470690bb1a9a03ec2a18c5f064649bc2508815228e4354226926a83a3166448d801912721cbc454854f0a3e138c190806903c607440059161072a0e442b28bb70a12230404184f283a3147c271839f1f26140449281d11181078e28f832100d2166448d801912721cbc454854f120e437c4778f9324d624948a3887310362ca486988e703c640d437b866d167923be00c893921be153c28f84e3064201cc034839f0b32246c005839520662edc3368a4d234116662a788ef0a3e138c19080730b3123be39788a90032223c48a851101fa23ba48ac54f255523be49c8511120e437c868800b0b7e2edc460808d09e503f62a7800501f901e603c8ec3262d20567c98c55001516661e38a0b206d09d600585c50032383440a83970f6503f600c80fd04ea262c6f08c5f0b323f6411a48cf860630c40fb48b984a209323f3c913111e22a44f588d482b7056c4bd87648517386c45442898d5e4cb207cc9130ad62caa056c5bd0cfe0a2431580ad00a603e438786d9051619fc2de8f470e7a36a4331428b8a0a14240a78c630b2e127433140f9815a0a242de80430e1e1b641458a5f17321414284826b1d9902b6144862b0cfe144452f870f015a3b4c2108c43008603e2056c62b0b7a0efc21e804b001609bc0c180ad0cd21994013916a851319fc68b87e7117214443708a5f051205e41e78ee70642233a45cc5bd0cfe17cc68b8ca722a2010c6c347e78b7a19fc2f98d17077e0e4c653804311dd1f86132826b1b06190a39cc439205d00463f087e70e3e1ce4124801103ae1df44f387931a6a2f1a211c5050a12108c0a7879b09cd20b636286c10986237c44388b9105a244247ec90d0986245220dc8db0836225202ec05d0a92151424e84570b8a2f3a052c0a500150ab615688fc8d6b145431783f10f0e129435a4953898e25324a4cf4f1d8a2712457c93911aa244c483857b18e9190e32186208ae3227c64c8571003222ba4a0c08d0e6d24ee3b18504924f14543188b3907e2357424c8a02924700242e08e98877b0ef42fc491d8662282a48cc5e31731242e7898c7491ff0f4c7bf890705963bb4387804321aa16ec65e8625047e329c7de802906de284c33e407180e223fa484c06711ff0b1414b434d869a1bda2aec0190ab90246345809087d70dac1f584b5093232f247cc2cb20a923c62b38b1e91df16f46c343698c620da2474c62b12dd237600485c7198123662f484e891a3146c52e48cf8b7a17cc2fa88990ffe2336695849f0cc91cd62de8ba90e6a297a032c0c1018600c403248219c3e1894660913b17cd10560ca85a910321e4c59e85d91d260a0c23383a70d8a10523e6c265059233447bc8a4b0ea9180644788c1120e023423941f9805207e21b8c26706050906133824112fa0dc2120c2670056) (q (ReplayFast.packedGroup 6 0xb8e13c809d127201e428f81e105922304128890705c606a472d8e0a85c716ec3158feb1041058e13c809d12720c4447b851f228a023e04788c1059209b441f801501b2026c6d98bb681b30af406c80d725ea01cc0b1408f80f2027447b82e3126e437c0ca8939120e02dc1289011079a0c1c18c83d112263d2478284f310e616b42d7808f0f2a1c64661828287a3147c024854f064201cc94d43cd832a2d24399879086672edc460431186220eb44738017899e09e404e893900f2241c41f90df0592451400b88c10102226a188c07924490b8e04e8d42841724b42d58d9a813f09440ca8af4813b00644898079120e1c3c49b809d05c6082c1648f7b04da0d7c04f81e10c26185c15e891b0e1a03841da88a9093a29cc7cb8ef484170b54489893704160ccc432886914d2204c4608079120e159c2618e7b09ea020c1e98310866729cc37488a9060e0b2c24543118b3e16740aa84a9062200548038e57078a22a448d8315863609445ae431181a622d415bc051144d082e4608079122624dc4838567098602dc47b81bd0ff2203c73d903101d22aac2ce808f07a612a415b8b0f073e401c10542b78fd61fbc3d788650a6214cc374845f056d0b8e04e82d50032244c387893700f2241c2b384c3016e148436e86d90a3e239c47b809f118206f43fc880f1cf6082c0748aab19aa023c58787eb0fde1ebc43285330dd20ade073831d0ed906f647b8913126e279c0008310813f3dec136835f03820af404d809f20ce00b46d9908b0c41027600c89130e1e24dc03c89070ace235404e85210a3e23dc508886510d21fbc534881304162c3a04ec70f126e23541878019122602741298a7310ca21ac3ca87a10e620adc48d81e1059223048fd81bc856f0064489870f126e2354187884b013b24dc03c89070ace22a472b82cb002a078448d86e901c221944348e3d0fde29a4409820b161e23da03cc51900da01e400c8913013a18ac199891b002a0b8c49b82b711aa457443287ef0f2a229c41e88f70d0622a215bc6cb16ce093c4548195056d0b8e036870f00f1027603680790e1e3dfc454826f1182094449b806d00f2006418d8a470312252c028809d0a3200540ca891b05c617d42fb89b508f222c45e98655023e372c069897d0d52312c95b409d84de23047bf88a904a201b403c85bb12361c3c0ca82b7126d01b63178d1d00da02746d94079927209bc460851911ce01e47bf862b0666005448d868311ee1c4c1d6870b12261654365804910ce27a482c8d83101501e618a8519127209bc37091451f260ccc92c8d830a0a14242b2808300f10cce6d9861117ed0c5613788c11152094449c8519062a1b242e185bb0b8e36cc48d809d032a141c28482b707f224dc02491450b2e009c0a5815104690c5613786db1272451436591b507ee3ff2171c00907ee19f215bcb5b14e509be164851919c225141fc82b702a209bc3648c6a856f1adc15b426f8a3225141fc8ce102a231ac4d9826f04e21fea15bcd830a062fca149c62f092e01b213ac3ad1559084e1af8cd083a30d2c4ab41c990f616dc44f419b8cb622da036c6b514690176024804d80321c4a024c06d0092074402e8053003202040cd8213056e013436c85070a0a36d40e44213858e099449887110d96184c7fc419b80ba004c036804903a2014c00c808103360a4c3658db304ea48d452882131ff244dc292861d0616152a13ac04900da074400c808103360a4c36585a700ba09d215bc01905c50a4e00c826505c5066e0e8806d00a6066c364822984d21f820cdc19b009a01b402990cf045200ac1fc81c3175a127c313422980da014c3658db30b8a169c0cd804d0092074400c805d010228141148403008a1b74158419b809a01b402481d100ba014c00c8081058e099491a89310e221adc89b8007221208a2026c06d0092074402e8053003215942c38583005a013416381c11ff209944988710809b24e422891a08093017402485530aaa25d403680530032020431585bb0d1617cc0cd80130d96013450f82931f7a249c1c88a9c809b00640268391261e3ef2026c3cd001601342a5429398be287c9378fbd0c460e4441b81c280bb0a4c024897500da014c0e8832f00ba1b2434c8db280bb01244ba81d1065e01b4029829318a6017436589e920b20c541e882b70a32360c282853b066d0ade0368053009225d40e88315065e0adc00c808105c70b8c49c43158c560242171c01906650ade1328aeb121206642ef4293803201b40408cbe80f324e446084f311510126024805d002a0b8c024806d00a6006404082930d96099403c4293859200643648db301360af418a82be80f30b8c0368053126200640408d81083601e42a18a1f056d01e6149807888370b8c03680531262360400586cb0092017420d82c90032020443388e50db244141da85451b22447220dc2c900a600640408519014625143e68a77002a44143088d8085c7012402e806d00a60064040841b05c618ac2dd89f31efe47cc4da817907910b8e00c806d0102012420d856f0a32017449688f712722354473891b118211341d685ab1a4a20644f387ab0f82399c3ce85d9097e3a6c18682e3021a1362226c8c1088f096446a441b8032012402e806d00a602040f183330c5616ec46a8ccb1246190c4f4803d072e0fd415b433391aa) (ReplayFast.packedGroup 6 0x12f40008e5d0fd6258c3a692fb0b4e2d9a000c017013a014c48988f7016e014400084eb01ad050625e831b04a229cc79b8a4710ca017c02b87ef0ea23cfc2d98d008227005c04e800301b3028c16480151432047488240d580021352047c2511272244c2b5808f0dfd027600b89250a3e03644548141013a244c0d680d5022644d448d805d0b5221b44af881b127d035604e891300321c4c28f809d122606b400c81410006005c19080490a9e257c0348c491159027606c88a901aa23040a082510006005c492809d036624dc719892511ce1e845348f5d1d22020c21e8906835b01cc2a884e48283147c0a089371992244c06c88a901aa23041288017013b1c3c49c856b0139050606c88a901aa230400188e7002e24940a0801912261fa4539805110ca394c53481639d22241a0a0c0d91152035446088b91271038600c891281b3035400180b580ea0b2c28f8015059e2d5c45a814101b21a0c05a8e3d04d60f1c3fe917b0531036645a82cb0a3e2d5c0a0841d214e02d206ac51f01aa03644a188a881b3035428f80d9120e310c67080031bba00545a540d981b2000c00b80d5083a147c49c892509da239c38990df1992244c2618a6f21b60d146248bb711a9036600188e7002e249400c870f1226058c49b40d58a3e0b24370800311ce005c49280d5120e03642f791351226038449b81331152058e5398c151d2104ce03a917281c3005c28f82c90dc2036489a89130bc2249400180d5120e239c3878e9114d221cc5db88ae81b3005c001872a81ab028c21e409b9a9a21bc75c8662810309442d48cea802306f43fc4003802e2494070891b0006020446080d5068e0d2419e809b0032244c00881b3062a22a4165826701b223dc25e81330dd20c1c4bc8294826716a419e801912261be4432885f16521d443d78f5314761a5c247870d0e4e1d242b2883b0ae61a92070c081118203541a383490006026c00c891300220b5400b89251f0a22a418d8251129629cc523805110ca217c0c8818b1a5a1e543d788f7097a160402b87510b66384c39087710e9210d409a40d58006005c4928081118206cc07080d511510386001809b003202044608011002e24941658f8504ce246c07083271dde0a5c47c813281c3099c00c801f08ba03841838297052a04ce0338f69207503862d481b30dd22194435881b16521cc433d8b3114760dec1bc848f02be34da06cc2cb04ce3e1437187fd00ea4a3c1838327108a0a6423d846d03123bc457840d584663b1a04dcd430005020604088a900061b8c7c4891b0592004400b892501360134489409b832a0c6c1368a73148e219442f86c504aa095c40d87951b92371c3d7867b050e19e404d856b0ace24e41098906813714cc298810d070a25aa040cf8912360b2400880030dc6148400b8a5101aa241c04d808081ab09b4380835f0e25004600b80111272006448980d505923e2448d80d911520994070890701463de43aa86c703763bca06cc8d501aa3e2448d884b0005035600b92fb0f3e281c8ae8002813707ec02940118006003637c8d428007005c49b8003120e00344548f7f0f521c3c46a87cd1272230412c809d0aca15ac06a8912801b24dc13c870f21da24dc38789390006241c13c8521002e0044489856b01b2093c12888c101460b247c4809b00f20af415f910512360cf40d4800d032a1dec37f40d9926e1c3c49c80170022244c2b58003120e1484492809d01460b247c4826d00f20af448d88f7067a16a40ca84d12255027649c892511824464814808f965a260a03cc0a3059209b44a280d9082e29da008c52100a633241e883c12069000e49b801700f222a40018053122613b487e88f7124a1c3c49c90df14a6004446091192052094458240118fda101400b8925016e3e2448d81950b5248a41d783a7002212c47dd880f101a10544ef813280f313b42908017124a3e143d4891b11aa1c3c2d4893921be31d443988710f4201e41f3805323320206070891280f3005c492826525c5000e13c84ed002e133c03c891b01020b24387893921be4514136809b011e012400184c31225026e002809b1de5023e1368c490d95000e0ca8939080a2494496914721b249ac66281ad10e6095c40d8b291376274455b846700064752040c8c104a2005c49284ed00f2246c2d485210e1e24e488c90df1e0a244c1908cc907a201441e08307206a0a0446a879109de32c203cc017124a3e2438788c1223224e486f81b324961bfa00bc017079a147c2678079013a437c0b187eb13be24e41718c751236023c46a401780f2027486f816313ce203c3f587af0fee277c49c8907016e23dc87e8d2f080622a400b88e718ea0f6446a808112263d246d281c70e862dcc3af4403813a1c4c03c809d21be058c3f589df12721ea40f0cc7511a9058e0b1809d00f2437c0f086d90806246c38983cd11ee22a472b809d127201e448387a911aa329c1a28c7500921624439891311fe29a40418e82880701e40b183cd11ee22a472b88e7130a241a0f0c07902c60f3447b88a91cae239c165890703c2261448d43cd91520c461658e5700f2241c28f8ef903c20054489891b01c238f20b1c279013a01e40b1891b05c60c4448388f7123616ec3158279161e0e7c1e690d119a50f364898939120e15ec46a88af04a632da188c09d01f9))) (q (ReplayFast.packedGroup 6 0x1274016434f81f6263a14cc34f0e8a38b42be41919aca13f209dc07d11aa094c71b88f702c20c6c13c86e300021f1c3748d5510ca21a443589c11c6a0d043e885110fa6204c398819100a2016456b8d2d09ce073c473839f1726103c69d84af0275012e28886e30532012c32291e109c90a662888299078a0efc1e3843d02ae154427283cf13e515463158561003a372c0d085f4853314442718c4305321584010847b034217ea14cc5110c5618c4210404b8096139c6218f5723c1012e1df80a9078e482c02586e30ac2007409288cf03f5067e00d819f142e139c14b83bf20b1006e14c801b0539100e1e286310a36100a2a6cee713e5152e132854c80371b2400d90588a4f2fb4197852687cf17041f345278ab22fb4505819f0a4e0a6c36490590a770efc2fc452797da067c2ac8a0b09c214ea1a6c2670a4e2fb42a786f1033e0d3414d853b8bf217b41f3452784ce1ec4505868900ee26ac46c86ca8173159c05c8e7a895715a4255859c8a4715944284521922601f474588a88a171e6c8e883cb09cd140e08a81468a03048418044ef8f42260a275c5c3176d13666468fd1088200b2213c3e9084d134623b8f0a845b18241168604897f0b143fe448f8a220b24163842085732c1c05482b90b8a18a2245c1c118ae35a2240cb2d150511e63b9813488cf1fbc3a8825b10c106c612d81b088cb0964759414788ca051c1574465a416051c080445783320a6a228c59d0b3e1194569444d88ee0f2a1a7c57f069d10d6164883e816b395c05a42bb858e09940df82ba883f099449886cb0b8a48b215dc2bb138a0534057441d9c020b0a20dc4e909c6105e28f8f5681b3146406c4415815210f2201c431085a12541e291e7096a290c2fd80211fc90f9e2df922c87bb10f427343db8ace2d8c74843d98ad60f460b0859f101a277c0f043cd8a3e1b821d7c18f075e36f21e4c515002618bc1f8893a875f1b0436284d086a30964390871d0e920d4430543a9880e134a1d0c52309a90dde25e800f10ca21a43f787670efe204c72e84d30272014402a83a10532336c79a43678dc62bc206cc26f01b1056e02d815a83eb00640fa422f89da08ba19ac837188d0c8614f8526826f052c09b40178d52005a053c05d014d0b8e07b8b5480e3099403842cf84da22fa082c2650e0103c63548b22801703c400540f781ee002a054c0a9001501a6034800a8097012c0054045808a002a017c02f0015001e00381048203001c0804107800e041a058c007016100160028104855f00140804287800a041a057c005015d09c6138858f0b1a28bc157427184e20a1c157c6b717050a1e1b38a2e84e309c40548b8284e309c401492a904ca3984779427184ca1c040518f7906ce0d946468e61127a07120a0c3ed0a2e142a097cd8f1259013e01580270646013a06ac4c30e3501f6000888e80f719fc389807b0cfe0354097821300fa18c40008937124a23dc35188a911820504489426b80021f1a03ec21300f601f437080010599066e646850480fb01ec33f812f042616f403e819b0a321b2c49288f70db209ac0fd8ee704e22a8c84642718b7a1b2c1358c8d0cfe376433682731dce264c1b180ed19a60e4434b8653073e143449b830101060c1c37788650fde1d9c59484d3083e1b04598426b81aa1a042de802b0d62312c1e48cd323e60e4c725419b84d601f628a8521033501ee10985bd00f618c46b98cd307722ac203dc07d0cfe0354097855b042637642de82710a321b745db8a19066a01ea138c07d04d704bc000852480fb000403e819b8cfe035410987c680fb19fc06a812f0ab6084c6ec85bd176e1b2c6bb833504e2002c0cd8cd30c621b6c06c807b80fa01ec0138367015632920cdc5eb07221b841578508825f066c09782130b7a1b2c6bb827100160efc75b419b825e37642de86cb1aee310c13887e4825f04bc0c1c63111a104be06a8dd90d0216f40cd86cb0a22310c21e83bf0096002c0fa81831fc604bc335419b84260354000819b120d08ce78080b0833748ac0cd882d0466159c4888377110d08ce46f88810e3622ca117d191240613dc55a808d1101084e000867f14be099c13281fb926e235444781bda3f635520ddc8fb1196355444141638af640b2089c6011225036e7c686ac81ab19fc026409d9dce297a047c6f70bf60c1c1ed406f82462fb42a7806f041a1e3a033c4ed0ace038486f40178b86200c11740118d923c92000c09d11ee000c47380010a32241c00b8053122624941ee8e8f0ff2279c58783a90742159c534887310221efc53380b7002224e438781bc8023159c25e8da50a622aac6028c7500661202000c00111820b240088939002e027402989130ad623dc00188e7124a005406c890707ba3d0c5338a6900a220446f180da8003004449c8001002e02740298913124a0a7c88c8f4910e6023c3d088a90f524bea008c70f0003005c04e80531226000c473892500ce1fe40b180111efe22a453b82c911820944000406793ce005c04e8053122623dc49b84bd016e0352008c09d0006239c0338907002e24940298913016e004474840678226230404e88f70006239c00b892500a6244c49b80150c6e050445482cb0002096446a89af003e37dc0338ecf16cd000600b89250006239c04e88f700a6244c49b88c1028222a416581b3002a) (q (ReplayFast.packedGroup 6 0x36e4284814f0a150a6603484e484eb0efc04e424982920aba113c6650cd2127c22a420ba3860bf2066c631078a28040668e5283af0e7c2548430837300ac01383231879063616483cc81771fbc4328d4a810f0fc428a87630f0d012e2888bd309a2139a012c00d1272009434b870f126e22a403e831b02c229cc3018869067a204c6834025801a24e400c8913125a1c3c49b807d02c2009402589070ace130c2cf880f140e1efc29885330c7e037470a86eb1eb62352025c04b004a294413282c700fa003449c81610d2e1c3c49b80191226280428a88f711ce12f4043915d10ca21a43f7881309a613542d2840b00a245040c48a7c810f416c1af84ff14250096025800d12721a5c496870f126e0064489807d1182021c46a80d5120e009419e870d0aca022c4078a070f7e2b6c48d80bb11ee1b9425e8e948177099c50085110d96231405d408b966a01f2012c07d001a24e400c8913125a1c3c49b88c1010e23540b080250d8a097404586750cee445c31f8603063e1cec06789250d361a740d98745011215b415485310f1a1e92045c1610dca21ac398837b06fa0c7418f8227011615a421c884681171b94434881310be1ebc0b0808b0ada167a045c7410e721dcc0738536804b01f400689390032244c025892d0e1e24dc46080d5120e021c46a826702c2022c1bd8307004a12f436588f7140202ec770911704ea1b943bb886509de2492012c00d127201f40b0892d0e1e24dc045837d044e0dec18f831d0032244c0c685690ada1d14012873b107219d435385b11f6d063603e88c1001a24e4496870f126e0584045837b060e006448980d5120e021c46a859f101e281c93882670032244c067892516ce02ec47b84bd1b1d02ee28883e709ce17a414d408b80fa24b400689390e1e24dc04388d504ce23043dc87b70f42281c56d891b130627cc4924087918209648fd830f1f521edc50387ab0c821baa006c07d010e230400685b7120d0036045914700961a5c00684971469003600689370096451c0248913011623dc25e856b0d2e03cc05d88d500863b9c45489f306ed02ee485807c8117003449b80491226012c8a3856b010e2304496869f0d4201f40008a0100260b348d08777008621cc43b887911ce23543d088130e62335412c885306b2254a043c00d126e0124489807d02c215ac455800d126e01f402489130096451c043808b115202ec46a856b02c21a5c0dc859f1022203c53487bf031906e613680f30a22433c05482e3083a14220c6c26d120e0b942618c19010614cc1e98bf301ba122c11a40bb9afe2c02045c00d070624da043c00d126e0124489807d010e010c1ec40879152003449b8049122623dc25e869300f9012e05d807d00960124489856b02c2021c51891a0810f02ec496807d02c2451c31788e700960124489856b001e1a7c35081d70416133c14c890707a2022c3a28753010e1e0c396877f0ed2204c3dd824902ba335456b8065062e1cea043c0bb125a1a8434f807d0096012448991470c5e239c007816107a2022c0128779010e020c14f856b03ae18ac48d85fd03720924208818d1b82074c51488a884932044439824887a3367c74142998176451c0eb820b0c5614442aa9145176e3e4c2e28611015214220ebc92d0176012c0248913097a23dc26186c50d82451c31788e70c56246c350807d120e003c28883d111520654672877d101e21c40eb82498ad6092414c815d19ad0f4605d804b07070124489856b00fa010c1e8420b817623dc105804b070622a402188d504b21b0c8a3862b123618bc47383ad00fa23041638817060e0f843db8afe87c320644f383e10bb1082e05d88f7228e18ac48d862f11ce0eb410543838176451c315862f11ee0dde00089ec851701f44898907115223049238230813f130c2d5809e817724e4387804b80ba24b4025862b222e02ec13ac07d126e239c48d891302c2003c2d582750dca23dc43288690ece204c060859f0106159403389b7120d012e49b914701761a5c000807d125a24e447389250032244c145837711aa012c48d915d202e0584187886511ee0f6c546881b120e0e7c78d851108423b4c621818915d631442b0404b81761a5c49b914712720a2c1bb8019009604ee09d82c71151012e6b98919228e24e400c891300fa239c492816107b6241c00087e7009623da1bbc07d20b609b42b286db02c2167c40786cb140e29cc31b85e311510a2e03e80bb11ce451c49c89370032244c49689250b621a6c00088c102c20f6c483800f0c6e0e0c16a86db0db20f8c47b828b097a056c33a86770c7e0e842338725100e11e2145c8f70dca12f44328fb70516093c1bb43e3a1a2012c0e78b6687072304512807c839f0f9c2f084e6817718bc3189147163624dc88b891b000224b449c892500261a7434d8019122602ec46081b300fa1014372816110ca21a440d8a691652204c2ea823114760e7c48383d307060f8c28a84290f9e12a4393856d0b4102ee49b8631125a01f448d91170dca37e40b0886510d622a440d87670e6209941638f1b0312450414a8051060e2b5c1bd81cf067a3cf405d4555883e48d22a9c26d18b6154a18ac3151179154e5db8d7722e244b416785491bc200b47ec8ba08aa318ac65c440f8b861b2c82c822908a60fdc4338336869f0d3c61885450a92) (ReplayFast.packedGroup 6 0x21c49281df01b2350c00c8913097a246c4538223155e1fbc12c8c6710ca190446a4135887e04d2124c2490605077e06b8d43003200042c4413d8b3a14fc2548b0d0e8d02ee2d08900810f000404380d71a8600642c440879a86000400980870032244c09e83eb017504f66a180010026021c138801912261aa40ef86db0c5604f451f88a683bf350c35480d70002004c043827106ce03cc3108de703be42d21f5c6e31a86035c00080191226223c0fd8f39019e22a21b3c0d70002004c04382710dc20b34114897d1a86035c0008013010e1b8416686e30032244c05d80cf03f502ee37180ba84e31b8c6a180191226170c2dd80bb98ce02ec45340878c5e021a0efc5c303be188c8518f6b219d04f637486e522ba3e9c183866d04ce04f206bc0d71a860d9c6458d4301ae30d41b341fd83fa32341388fcf0d660faa138c2c704ca284c7a782710d190fae7e782b987f20ae428643679a8600641b386e9060e14641f5915c8a33350c00c86e304d50d9e2d9836681af14646a180d700321b8c13585038032140a28cc0d70b66142e374836790d2204c04542638e8e31b47dd410d81ca098a06bcd4301ae142c00c84cf01b20b1c79581890a0630dc1b340d99a8600640868fa681af133c06c82c914ee14640518be50f32035a285c1450caa133c16392a90a1617a232acd430032244c4548f39111d04361728864806700cc08680e686af0d5c3a4464196ca0902314c11b02cd189e07b82fe89031204663461d88aa199a30dc94d01062b5438f40c9846e03222ffc35f0d1d10ae215804b0b92172c034442b8bfe026c21582888bff00642ff8ed3004211b46dd866323f21abc646802d014226da2fdc46d0bf5186666992311531185e00483f521590c8e191870c8c2716fc5b3426984d23cea2a5c117028d0fae1f5854a8a070c1c187854b11aa0fae1af8a390a06284a02fc05700be25aa04bc00f05be1d7404b434f8aea375207ac54f253603d46e883eb069d183e1d5873a8c173f8c1fe84a30cc50fce1f98bfa86d315641b484438aae2fb42a790351be2110a0f4c55717da153c0f482268c033d947d444cd9da613345e945ff8a223b4c2fdcc430ac105167c48015028a03622fbd04b092917ce3ff8c808bdb149c6c545eb866e3b9a191c02b004e0c8a27cc6c510461fdc27c41758b7605d42fa409782c22b0404b80c28a8f15942a38c92899b133421e44158a2210542f485bf077e2e6421045e9906e02a477945e3a45a218c7ee4495878a10b421884951e4e3faa215c42b0879123e23b8d9906350c7628f82cb0639033620180cd0025105620a83bf091d10562478d73082917862c68fd08b0f06cc2c345df8042186225fc265097d176e1af86df147116de91684e489e31a0c28884f08b67019c48345a1921e183c45d4599859a28022cad1c1250907260e48896819b0334201458b8b8a269a2c4c88f120e244c06a88c08b0f3d245968e0a8a8b05a4916444b8bf21e2c2fd417f82fe17e2171c3c50e7905460a78aa281f72e6438682c30c360712065c26d019600b2023c0a7008e19bc22985c91ad640840f591b3043a3812065c35d0469031606580c509cd03be63386e4808f03ec02385450a9e0132023c0471dce05440a787f301de35aa023cee70052011c0a880fb060a45d417140ef81f60bfc6e6844b181203bc01144f9a5a613e209ec13d0cc9160e3e489028b030c6496e43b3913e130c4504203a62a24920eac3b31205074e0d9800f0fde1dfc59481d303aa301c1018860862b0c5448b457f920624444a0888a8ae715cc483457d83a222a227dc873165229a427d90d3111115ce2db888e849b228c45d8fd3049a247a18ac8a5062a24a22b1c07d11e2241a2adc26522dd15263e2891a8a87051c2844429a0b2147403a84288a1716fc5cc44ff8a1e29fa277c5c10b7e0da2268c25b15ed125e1b182ff1806316c07b420b804e00a410587d689170cf485a44858a4e13a41e383bf1ba6487a23cc3e709d1051628f8ce3169605145a04467876e138a230c70f001910a61db84e6883b1e047fe4411890a167a1f5c4531dcd0f8e905850c876716a44804387870e14c43a38461195212241d987cb07c90f861328f791ce633421ecc3b71eae139a1e8cd6b0646150a1e6c56d1c2d0f0e2d783b984be1d32088c4e509ce04441e543858d92093c4ca43838e4a1cfc3b98721070a04d2077c125024203bc229919c86d301a427342278012172c1134209843204840114163a25a1524950834e81fb1bec07e86fc8227223c4608ae3120d03f60b185628123309c476400d8e2624e404880fd11ee18c4089800d04120b963f78520841321cc18986fa822716f468b867f0ffe17cc466866881fb03f4048c631008602446788048812324e40218f850c620ddc04885a70d9216ec2e0811314a20b1c77985150106324c0f0887314d20b92089c939001a2354009856f12b224944398b29022614544e4893a82270b9c64989990412162c43e40918c6202442fb83b921650246318809106d2007c7c28013033a42cc1f5811304ca294416388631de614547ee41138c62010c7c280130706044c49c43838a2a0fa449d41138ade044a1bbc5bd1a2e19fc44c85f31a560f0c1dc802b1d4e089a1acc2651b2a416218fc4e509c601cc4af9032863b01d40cf431b8a22))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac2618eb510ee1e34298853310261cdc2cf859d021632ac22f876c800703340c38d43126e244c49c813d04da0634288851f1926000c03c86f517da07ac6108303067a0374837887110ee1efc4098533098614fa03cc13d1a8624dc1368187019a0634288800318b601e436580a525361bdc4498f0709d1029609e818d0a22350c49b8187019a01e4136800318b60ffc36e851f0b2224e481a8ef30106365c05291e105ca0b3c01684e90d2e111423884a6800704f413686cb0086173400180cb065a4c5a0c6cd43126e061c0668079027a010c49c826d034a18dc0c6821f18b6069c1378bed09ca01446b2889323c20b3c94d8e6b060e0cf483788730f2a09264548b171235087e09e826d0d96010c2e683950842000c2714079827a09b436580430a360694263801d034e173406583d900f2000a0d3c32b0d0e07ac10f8595049503366a18937027a09b436580430b76069c06688090a3618c42fb41a784da04f40c386cb0b76069c0a28414834f09b436585bb14be244c64989070986436a0c3c26d13423e4c49c89130ad614546a18937127214ec0c3854b0a41061e4388831027a09b41d080430dee092434385cb034e061a2a5c26d065a0bb40a382c28a773e4493545218a2a350c49b80430a42172c42d90af030d14866a18937127209b4935887110f220c43988249060e1484182833d15fa01f2290c26d22e9092658d813d04da0e8437b8bf104911456136926885570c9c155443590e621dc53488131cf614fa1aec86510d229a44098e830a7d0b964898737120d04f609e8293926e015447b413d83de04f4021870f192623dc03e88a91bea241a09ec04303de244c09e80250e1e24e42b588f70df60b94439413d827a145414981ef176e2ea42e4900901520cd41f68435004e0d7407b8f9a886b1c3c2cb413d886a010c0f78913027a1c3c49c856b24d6146643987ef0a4223da09ec1ef027910d65db826d12fa09bc36e8434827b1c3c49c813d11ed10d65d485c90bd109be5db8ba90b9202a49088334827b244c267826f086a18bc1498c93004a004c4838eb510e621dc3f78a6910262c3c1cf813c84df015449b84790086244c25e851904de27b44544519804a244c4838eb5073721cc3f788a684930094024826d0dee19b412481d90c9224b2124c24905f9032e36583950835000e024870f192624e493588710f7e16442af826d00861bd42ac855707421b2c2e683990736146461880cb094e12e428d800307b1146648980dd0a660f9e261890685b30f9c24241db84c221540ed884f0f7e0c3416c8aa70a6d0ab62d5885503b62164398884f0f7e21340b082df06f60c3409484c90e9a0b641308721087614da094c5ab10ae204c4278831106a1cfc2558671086e1a9c32340d3999609e442b8769109a258c427852d04b23cb466f87c1010612f426184cb11fa0ab438e8723139e1d6c3ac88eb002a034c00781611c060c3403240d38106225404a80750a26034c0948b40898f2fb4152431986320a0224ac265057e3d84779448589d212141e385f124a111e62dd8bb6810f00d4043424582c221442d2856504890ef629383c708f10a363649059051a0ef2249c2c30c26482a23bc6c10ba62902233c267058a0d7c0388a39028e0af2221c0831e5910fe2e48b98885b1bdc1838b4c87d716fc29d425b8de2096a12ec6f704b729640f58bec836f095c39040eb81d64ada074c7f712c6261c15486c30d8a096c12e84f9036e03a46ea43e38b961724330849d09360f8c1b840418112010436b43a18ab2110a1c1cbff14810a9623382a485a701a491682d286eb119c2db436b858a286c89b8e6286cf152c1824359869225321abc4d10e99061e13981868563219442f87a113be1bfc7b6419d8c5a16ec7f5851d00260f145408a9914860d5c0ce8a0b17da13a49188892833b18b4158835912fa06721abc3c50c5a16ec521836b134e124c8f3419d8c5a0f1454c819d150216ec5218ead1b9613a44b789a724590ac631685bb078a1862152c4e309ca0f04449802282c7011c4bf8ee7225a0c146f0927481eb153c07a8ee702c509c600986311012146c1e28495085a0b341f490b307ce29fa120c5ed0805036e3d980da81eb153c07a86f312fd036e22985c31e6213a463e839101b600b2111c1b7068e0a8a063c8590e6221344b18349018e0dea0fac4af0b36131c1bd41df84a2213c3c9828110b21cc4426896315a22b2457e873f00621d5a0ebc6b11919023e2748051011d074e21b853082e70644272817309cd06ce01685970a0e1e6c6da84e509ce0dd4618417388ee158408c899082b70f1c1df83c5003201ec2de86cb0c1607d2077c1f318062ddc11340d99d5205ca06bc5c70b8a1094158408780620a9202ac6e31a86006448984bd01ae021c06c81df124a2304000888f00aa07ec0d9816102b6246c2d480ef04820c1c3748603169e21941a483470ad20d5a077c02516be03ba0adc001111e14540b088c1124a06cc0098019122612f43188b691276009449683d30b621834412882b13ce204c26981d70b49015606b80010dc607ec06b88c10002223c04380d90446239c00789250366350c00c8913097a0b540b0815b074201545b48025125a074c8818807102221944128b930dca279c6c784af0cee134c12d83828447239c00080d71182) (q (ReplayFast.packedGroup 6 0x7ac00180b30a3610046dd813d8db2107204dc09d0cb2026477386c919760cdc1db813d0135051e2c88152827b0264773809d0cb207ac19b83bb00460edc0f880f5005a0bec17782670d9201e4347804700061c3c12d8591022e08cc0a9811b09ca1b647fe8a14822f147c18f40f581ea19b404c8ee7013a07ac03c80031182045c1c884a109d21c345f68939126e16cc7b84117813a196404c8ee70d9201e4347804719760cdc1db83bb022e1b8c04d4117926e1c3c2c8915681eb027432c809905f60bbc773826700f21a3c02389130006014408b870f04b619fc34285470b2224e407a8337094e0edc25c40f591820f4c1fa91a110e629a460c80f4822f027433680991dce099c36480790d1e011c00188c1126e21bc63d870d127232542be40f5913e240c48081d5137d02ce2718c4508f611b4331409980f21a3c04e81eb18b61b2c52f811705fe026405985b709c60a947858b7700f21a3c36585c30006026462d80cb013a07ac05982a5099a0ffc27291e11126297c2718f0b08e2045c330804703e21c3c2c88167094e054c01640b380f21a3c62d80990196000c36585c30a22146c05980430e1e2852059c0790d1e316c08b80b3027a4672059c5110b6601e4347809d008e244c0018c5b0132032c04180b3029e1c3449c8003118210d4538409980f2045c17f83070d1e316c04e8047122607c40f5812517da008c49b80f5005a051c8ce80cd010602641da85b30e1a24e41ae86e8828f027403c81eb17da045c62d813c81eb01e4347809d03d62fb408b82ff024a008c62d8003005203d409ed22f09f903d607a919c822f027403c868f14be316c02381eb0016011417980231d42033408b8bed04d5045e03c868f0d96316c022809d03d6002c01180cd14be0bcc7508657008e1bdc135404783e207ac023904f204200b424e8de1225e0bec62d409d80f21a3c04e80a50d9246c477340a598b644b4182409d80f21a3c04e80a5014f316c0228304814b029404e80790d92099c773866b0726138c28f8f571aca1402052c09d00f23aec05380a512be1582052c68f14b2199419390350d92172402284fc813b029404e80a788f611b4333409d80f2029475d809c814b1394274851b04ea414204ec09d236a4014437856109d1027603c80230d9216f46108561014901e6001807905ee0be40a48c5b175244b4022800b14be029c052809d0e1e257c2ab81f90c39027603c82f917520bdc62d804514be000c0a480a7014a002c896809d0ac211148098666814b1394274851b20a10276001807905f20bdc62d8ba9225a01140058149014e24dc17688c1223624e404e86670cda404c011821b053622a418981d0813b1154695846d09d101e65d480790006027462d85c905ea02941b680a70cd60e5c2278db92236165a052c0a500f20cf4001828a813b029403c833d00063b9c04e91b5022e19841818173030e04f45bb8455093a051a0c3c3070006230438790350dea24e423580cb20de13a4439805103921e547a241739dce46d408b8661060605cc81a86f508d63b4a0b9c5111dce46d408b86610606029403c813d16ee0d846468fe30a09045e8da809d014a01e4001811706c60d84016870f0e12051e49b88c1028e01448f080690fd226dc44f857107662dbc43d414784d617840254117822e46d4773800303f204f48e58bed028e00b40a691b91126257c94d82eb0ccd051e11c8c3112e6199a09ec00303f23b9c0528079067a24dc09e81470a220db40d94147927216cc1588a73039104f6773800300d2032c8ce85df029a03bc25b4117a36a170c00180a706c6418a07ac0cd0166147c46180ca819b144435f40a584ce316c0018ba916ce2da4917919d029a029405380cd03d60bac75040cd86e2199c8098326814f0a2472440a58cc20dc4193846d08d613a203cc019175203d43894003827a000c00c80792326154a03cc0a70007000c3878079014a000c1af826d0bbe033409280ef1e9e284c0a38305046e07144be8234819b0d7c1368dc3147204640a382c3046e07144be81f680f30294001835f027a09b41d085df019a3e4c03c80ef147204dc08c82ae81df049419d407980060d7c1368f4f00f2284a066cc030b9607cc4dc40a580060d7c136870f014a03342ff8c03181207cc14481172182284c7f380ee819b04f4001826d014a316c387835f0d96032c4be8a5f186e06440b98bd309d2146c0278f0b038a2ddc2ed40a580060d7c09e826d014a1b2c066818701520e547694187830e482c6cb83952121061e1828dcd046a2fbc19140cd800604f4136870f06be284c15e82c90dba05ca052c00306be09b47c980a5058602fc6068f9b022e04dc15740a580061c3c1af813d04da01e47bd8f4f059206440528bd3015d0296980814f20b501e60be83671819000e489813d04da24e46a189370086061c365800309d6171401280a5120e01e40658737010606346b280cd0dee0c0c17f82111c7d03360668d43126e010c0018079030e09b436585c5122613ac0128939014a241c39b8083031a014475a88730f2a0c1c124418d827a09b436584e509d2467428d8f070dba1bdc17682bc8197147c14c40799a8624dc09e800309d60094052890717da07fc49c891305aa01e2052c13d04da061c36580030b8a13ac28880a9136e14246c68d7880f3) (ReplayFast.packedGroup 6 0x2d9c7ab4045a1a2011477385110016012c8f084e500d2007409288ce80d3012c8f080cd00462ed402591e10a22139c95b8ee7000627942cc404b808a3b9c2888043000626dc284919d094201a413883fc808b144402190d1008a482c27f83dc8087027433680430b76011c402855080870274021800b0006230416a8c67126e012445489130e1e24e42b5804b0072241a025c04700160274633893700f219b437b85570ab2010c00185111f26027c273804b0c5e1b6c24780151bed012e28884e70b3201b402583cb0722190a04fc0471f26144403c809d0cda1bdc2ab800b0092010c00184e1014a3b9c1b4809f0b3102962e283f720fa141204fd1e30c2246d203cc00b013a027c6338937008e40d42ab80030e1e24e401280491226010c2b586fb10e61e544548307014a000403c40a5918209442888284813f02743368043008e16ec0ce862b0aa217d41e383bf041208640d0903502ea03bc5e9409d813a2604023409d80160294024809d0086000c04f88c08073130c01c409f813e244a052c04d013a010c135409d8016027402e8912813b002c021809d0e1e24dc3728865103624b445491cf1235027602380430006027400188c11272002c01280430ad61bec439887910361e84398892d00fa4044454891b11ce33e435c848d1dfe16041d183ab0e7e0214390409f915224b4483809f12350276420806d0599010e02187130006011c05a801304ce0064052809d00061622052c0190006011c05a83c90b11027627886cb1796026e28880cd09ce0f2c1c8831a80f3000c460870f1272002c012804901fa21cc0e4825114d2244c05d8907098608c43a885ab1119011e47b8055008e24da005c00b00f20a4a01cc25114e213cc4648b2f10e621c40b787950f7e14cc298803902620e34390877100660c640734099808622a203cc00b008f1c3c02181ef0006244c49c856b0a324682005c09b01321a5c03c8ba9013a011c77391b5001644b407b865d05120bf405283071272324c065855715e624da065d0350ac1029604c8ba9013a011c07b82891272026c00188c1019615ca023c09d00f2316c2e482fb014a19a41c980471d76358a023c09d18b60bec2e480a50cd20e4c22484331752011c13380dd0836244c04d80990d2e15843878939192614d476c86fa814b01e404e8c5b05f6029475d895f08f619b404d80990d2e24dc2d9856116a6078a052cc5b04ce027405284e909c6045420b40a58cda316c1db8391014a257c07684e500a2099c04e80dd0136000c46089370b661c4c00c89130dca217c3d785330fd20eca076cc5b04ce026c001851f0b661b644548ffd1c61029604c8651013a099c04d800311823744076828912720d2c145409d813201e408b8c5b04ce02743298301043a33b44b980a507760efc34a40a589d2138c0908416813b01e404c811718b62ea404e811b014a139c27480f50a3e047a052c3bb014a008a08fc51b008e026c2d980030b9208cc62d826701321a5c03c84db0ac2177c4bb844923f217ac25184010d5224e408f813c823701e404c8117013a316c13380011ead011e023896c81eb1bd45f681eb0601027603c8099022e17245d4809b00060274090812300e6046c1808163046607c432f80f5076e0efc053813d8b661a5c46089390b22054c01686ab0df615fc48384fb11cd03d603c8099022e316c04d85eb1886128c28d8401005a1aa40a3409d80f2026408b809d0726197c75d84e8813b01e404c811718b6099c2e48ba9013619a4023809d0a3e03d438787c681eb026c00180790132045c2e4809d0a3e08cc5d48669008e316c17791f90d2e24e42c88c9301ea049c08fc155146503d626d811f0bd6054c4d8409d975201e404c81170b9219a4023801d09ca2fb404e40a7842a0a2204ecc5b04ce09ac04dc09900f2000c5d4809b013a029c0058116814f1444621801f0b920edc1df839307220c6c8fc85090a0a06b40cd80a1094a165a04ec09b1752026403c809d0046033405380f5022f3b9c59d91b481eb2ea404d809d0046033404c86970006316c2e483bb0892099c76985eb07e625dc8fc8f5717da0f4c1fb802d014226dc2b281d712721bec4398b29049a28f418a40a7808a316c2e4844924ad027604d8ba90a2201e40f5809d09c62f4c05380a58d923b9c1c991b2813b01e4288809b013a0cac0f58021014a3734773896d0ac1029603c85110136027419581eb00422ea417880a50ac102760f582fd06021b2477391b312da0e5c2a1409b8a22026403c80031182193c08b86531efa2d9c8da83010136008c4af8937013a03d415b84e681eb14441c885050a7a177a04ec51109c60e4428281d70e25026e00e8ebb03cd026603c80030d1e02740f581f101321b241338ee70136144407a866d022e008c62183b7077e0e44284850503360c6c0a7893900e615dc5f6839f126e1b94413831510ca09342d49110822f11ec3da40f58cc6251c2248c430045026e04e809905de099c03c868f008e026c12e826a8137027404c82fb05de3b9c36480790d1e011c0f8800301ea00b404d8391027a1c3c12d895f0b2213a408b811b0466054a09ec0991dce026c1c8809d01ea099c36480790d1e07ac001817309d2138c28d851f08023d5c00f813d0d2905ce04c8ee701360e4404e80f504ce1b2403c868f008e))) (q (ReplayFast.packedGroup 6 0x100c04c8cca8087039429a40258e1e005200dc0150e1e0064000826a802b000404e400d89864812000c001002a1c4c0068925002a24dc00c8913001a015401288f700360b1c03e88e702c2003c1ed89070122144450087b90c6e1d9c786819e8037011446040158e1e006c0248015127100960128043058e2024025404380260094052824108c10096012800d12490096006801b1636000c46a804d1226011c2678055097a24dc0128043058e099424a85b902d23d847a7833d029a1c3c1b78939044215ac0f0870310e209845d287bf1b4a14c407183890912253a021c04d1226011c25e801b1182003458d800311aa0964021874a809b006c02e4047801a006c58d80030a5a011c47b851b009a1c3c49b91170a061bac432881b1236175c2ea8189073e2bac6288c44809b006c01282c70a5a003458d8003127215ac0f088731652181c30281a907a627147a79109029a165c6dc80af013d011e460800311aa0cfc00188d51182096400d800d13061e8c021c82916360094598401b803623dc006801b00a6244c02380010086019c02684bd00062354460870f127215ac1018ca2808f01a4000801b001a014c0218067015a1c3c649804680d3003400d80531226010c03488c10006235425e892504064c12034c01b11ed010e034800d003645a40218053122624e42b5800311ee0e6c0f04069801a006c0298293186e0136001863106ed006e045800d0002006c026800100360034001870f127215bc034906e809b000c49b804d10ca4572026c8c1000623543d0921b0b05006e00d8183009a022e00d8183001a30da026c0010036146c026806da0b2018c1f48151138d013600d851b18ba0dd462d922f00da022c02685de8117000c8068ea080db000c46a88c104b200342a7870f122624e42c3892480370004006801b00da02b462e8637186e026c50092b9245901b600d870f000200345b685b3008d006e00d8712808f24e4001856f008d01a6596806c808f3184036401b80020034001801b058e01a486e401b801a006c0458511008d022e37086370032000c10985bd0bde22642fd84e2808f24dc2d9800311aa0c3c285401b926e006448980030002003400d85110b664574432886914d2204c29f89251716239a00dc01900020034001801b0c5201dc0238aeb052a01a436490590466001c053886f0165011e03b801900063144147833918b63bac10782272459006e00d829d18a20442006c047001a18ac2dd822913e50056489856b00062354485888e801b011c00a8001001a14441e485b50aaa026c21183f72459003600a891b008e00041e488e711ee0eb400680b51226022c45340b5881e0122045c07d001e000c46a87f10fea279c3ea876b0e62203c209813905be022c256894d012e0cfc0fa4047801a241a00ac00d120e011c05a862b002a02ec08e87130aaa07f205dc001014902d605a8f7f058e28040fe8712816b3dfc052c00303f5019e49b8055000623548f581ba808f395c1e48e57126e0154006800311aa23b44428841058e06f2006c047052613b402380bb00ce18ac05285250e1e0032033c4ed008e02ec05a82e71226019c00188d511ee158c460808b058e099415d88110fde0fea052c6e10e1e0292065c6c901ad02ee02384ed1cae0b2c05a82e71226019c00188d50e1e24e405d88c10ade31d465183ef08e621cc43b85a707a6020c3d088130b3e05540f6862503520d5205dc70f04ca25f449c8e570596000c05a8913004a3ad439b8873010629a44e28a13183206fc0e0910906de00541e98de925ea050c36c80d118aa109205ac019017602d438940bb80321c4c03380191272000c46a8c7510e629a402380490b8613b42da86cb20b202ec32183d30e8e23da05dc04908a6170c433880b11ca18541e8880312e902d67af8048814b24e400188d5058e2304240808d00f9011e023801900060c4402e85c30b6a1b2c82c919308a635ac06d4047814a011c48940a584ca27cc2aa409f84ca21142f18ef2813b000c87640998a22108421e80830006235403e88e7115233a43b28d512419024613282c70006235403e88e702c2003c0488939068a2bfc1838aeb031229f44398b6d22450246163870f052614445008637039e2e6203dc139012d01e64448ce911c101b600188d51182096476040698006144403485bd00f6056c3658c4309ce17e40bc861f217e0f3a034c6370e1e2804215809b059a4ae49174045a41a000c46a860100f9003628d800c801705dc1d84003808a241c00589390032244c00180479182035403e404391ee00e602a920c80170114021800b000623041a5906f10e62ca40128abb0006230402389370132011400580490df2324c48982d50071011e0348871140e3e9c001806910e61e84534806d00f2002c6338043063a09c400188c100d221cc3d08a6900da01e40058c67063a2ca40218045004a2aec2d9804680f3002c6338055000623041a586f9008a010c0f788f305ce02441c5889d2402002c0218d0303de01140018f850a8101b653d80698086000c022800b0b660ba2023ca690f420d2c11785930d8a260c44540458016011449b80490086000c02380f91271011e90680458016010c0228c670e522094012800311822c6c1504045808a011a025c461052501160008511008a0efc2738c430b7e) (q (ReplayFast.packedGroup 6 0x314a007c0af175e026c28785070a0a0fa48f083d31636038c2f084b5003a09e403180751ba60664629801300720acc218800f0e1a0e7c34b86d1109e215440c88290baa181448b401d8a1e141c28283e923c2007402880e11152368c08e80a109b2048c07f88d4823b094c184899c8213038c27286f724a201441839035115202bc46a8253133904161e787bc8047008c5f684e502421bda07dc3b70b1503b6236811c81d707c43588664817f0ee485b40a38b8a0fdc1ce4001906e00048ed40918a2e028c0488141017e1062065c0b3052d03065a2920f19c501fe065807e815703842ac85570dea153407783eb077e446c08d87ff06022dd4080814b0e19029600d8329052e0a5489b807a81233384283844101d501ee1b88c31001501e6013800b041501961948ef7143644dc7b4829a80b7052c08140538d923b9c1f4805280870ca41338f62806b0b14132884f109a279c3fb8b0909ee014404191730f120afa015c8a9015e003c032826501c224b448385b3124a246c26186710ce61b3c010884f10aa213416287bf10521fdc7478e7b07be020c15f82bd03520d7c88188d50c7e0f0c0214021911e16cc42880ae801f019433688a904ca0384007822106ca04ec023801f163602bc0108697047e08ec1618ef7010624b44478925123623540b086d506a619cc427885710b220c43b48731018207341be837f06860b5c18687390c9900861b2870d0aca04ec05786d713de215a00fc365004e00ac13280e10d62477c36585c9015217a416182371dee199c08b801f08da040c37b82912339003e03288a9008e323433680e1000a2c6c057800f0d2e1aec23f84a30932127c01a805b1fa21414286808300422fb492886f708fa0c1c1cf86d710aa21644148731125a246c49290c902e2181c0e5837e8043239c0578b1b0cda0994010832f24a2137436b829b109e215442b8189103220a43b48813124a181403c81710bb2101c2d2405b91ee02bc367884f10ae21644f388130e6201ec202891b02e20814496888f0ce2169478e805b1af901ee45388f6806b1c1c082400f815e3234070870d1f9e003c0518ce3028223dc367884f13ce229a007cc8d0cda00143868fcf08fe416c19e80af163613b43368265053e038404d8013001e3f441f688f70d9e0c2c25e885710b2129c71088130e6212a42598f2324a215740488b871566042400e91a7006a068c0b48dea801f239c36b88590e62215c409876911aa223c007807a800b323413280e1000a316c6bb922f0152467407d850d02923f3c1af87070936040c00e87c2800b099407080a50d5e0a243838e8906e602ac15e8789038a0dac00485cb02fa19a408b801f02ce001405340a5991a1c347e782651aee1b2c2e480a90a1a141c1f680ed014901960a985fd053e22a407086f900ca0cf47e7835f08fe02bc065892d120e23542618b9d123616ac3678e21109a2164130825f03b61fdc39882ad1a3e39ec0a6837881973f3c3598c8b0571019605788a902a605540ad84cf04ca01fc07086cb01961b5c42688570fee1da4409892d120e246c2d9888f09863a3c339867102c2057439285a317d61d646be840900c9056e132807f0b6a1be42c280e111ee1b3c42b8813109a1fdc42789e704ca13540288845058a241c05c888e82ab2e7445440cb858a032a03fcc8b1b6e1c347ed807f0059054e7af88a882a303240e186650cd60024342849d022d024e24184c307ca1f3c3b0809316e614ca0a7c8310f7e1b14361864b05ba14da0a6c2470ebd051e071850f206a14140eb825c828b1784071850f1752446c81a84c70d0e09720a1c5b1045642f209ec5b10d36274a065c5bb019504ee7bc823d0209015636080548273159c13141318d8613e2036c50f00d90496010818481df1acc07740078a5a001a002c52d0009048e29682ae823f14b414341018a5a0402083c52d020d0476296845a823714b422c41178a5a1152081c52d020504562a789128223171400483f70c8501563618054821b1b242ad40fd8d86260a07cc549015d01b6214806c81ef09b42ed40f58a4e121200cc01908cd03be015861681db0b141f040e780420c9203ec58d00f90396287842681c7155c6d640db84e60e8206cc5bf0b8202a2033c07700cd000600082d281af000422540d5800218ca068c001081903360008bb88177000479740b580022d0a059c00105a102be0008934815b000429440a5800214aa04fc0010c710276000863a8137000431a40998b863ca201dcc97098600ec5b987750f1a14ca045d22d0115024659385a4811716dc22684e680fb0fb428b850480d30364310406789ca13a42878eb880bb32343848c1280ab16b42d782b480a70edc1ce404d947244dc134404b803239ec48940499dce189a023c0010e2d011600c89130f7e14c4299804516361f0401f8851111900fe01f843b086e0432022c00111ae2aa44974039800220ba012cbb704da00948ce912d01ee00b41ad82c30382165c7118506804b09b40c091c30585006e194834c802b01440398a0b0dee1384277827680071c54000c001002a1c3c05d40018002000c46a8ccb007200940008003124a23dc876801b000600646458db9136e1c3c1fc83f7015624dc0168837027641a2012c8f7000200942fe804500061f42022c01b0002000c46a81450026) (ReplayFast.packedGroup 6 0x4674037c0dd14b6241a020c0e721ee446c1b187070e12040407684a7007f0f4c74789068073005c2938009015e09e401c803f04ca00ac72f829b03122be448d403f8072005c004852717da04540578085019a41641c0803b007e230404488e7111e1b5c42b88130ed221344b1885102c22e4c2b68569081623548fd89250dce030c0438950807f155c08a80bd07ee136c211403b8dae21344b18112807302bc00b805109ba00e436b88570ed2223c42889fb15c900e605780170a4e002436b884d0fee213c5f681ff022a09e4013829f04ca1b2c5e580bb0072235448384c30ace0f0c022403997da036c07b89d70389009e05780170dae21344b1811304ce01bc01c4009802e149c2ab855917da0454057800900ea12fc01390a7073e0f2c01d86d10ade21344ef896313fa24cc49088c711b622442d5832101a605ac864403b84ce26ac08280e6804f1b5c427884d0f7e277c013856f13fa24cc49088c7121a236c2618464804f039c87b80dd067a27f448680430d99002600b8bed03fe149c2ab8115015e002414f82650dae215c4098027073e1384785829b031200ec5438bb7007d00ee5c790c9164d009e00b80af0a4e2fb400486d7109a277c132829f03fe156408a802709ce0a6c056819909da00fc5db80e700f200ec0bb403f90b21cc442b8769007e23ac44a88db10a215b42b48096807f215c409884d13be27f42b5874f242a071c66a8ad30b3d00ee132829b03322edc07390f700f21714905833d06b6346c286856513fa41e2013c0af002e149c5f680090dae21344ef81ff022a0144013803f179601040b9803a808313741328559022a036c037922d052a0e6428285091b1a0acc080876e807f002400b80af0dae04545db816f007723ac0ba8894804f02bc36b8857102621343fb884f0f7e0a7c13c841f163602ec021853f0b3e130c73d8b8f025a3acc01d85310a6610dc01f810b0e4a0f0c7684009802e149c2ab8009004e136c0ae83ca804f002400b85270aae2fb408a80af004e02140669059017a0102066c29b0332035205ec0a3023600a424e8b9a810b149c06d8106804f02bc00b81150a4e00245f684dd004e010421183f720b248b40cc8038804f014400b80af022a149c06d8bdf245a1b4c1c0884d13be009c1749078804f1b4c42b8769102615ac2b68569103a248444a88c7125605845c980bd0186021420489511881002600b85270aae045405780cd09c20f2c0048027020f099c06a40cd815e005c08a80cd015a139c5ef8026819b1b4c42688570fee204c021853f098608ba021c5670ad62432013c6d3109a277c3fb856f13fa047446382311219005e0218d590006005c0aa843f004d005e85480cd0086356437b866d015e000c85486d7109e206442687f701c20e7c00b80bb1f4a249205dc8e112023a4448b40179ab21bdc75c83911a9a049400b402781c24a6c03b8d5902aa04ec0b184e90b920e44365813f20c2009c0b28107024d010e05786f70086099425f86d710ae1da43658f0709d201444478aed11cd018e0418ae5111d010e00186f7003602bc021817921521b5c426896302fa3ae446a83910846230426f806301761c14221850c82fb13a4460817d0dae21344b1892502ff23548fd8d5282fb03842da922d014611bc08d91271b6d05e602186f7003602bc06686d7109a258c7838eb900120e4404e864325f5010e00d86f704ce010c85480b30072314c40f417782021732021c6f70cda006c05786d710aa20a40bb8043024a062458d8af91a2105de36b88570ed2213c40c82670cda058c02892d11cbe2de406641758dae215c3b48aec82e715ac852416f90ae1da442689df0ad61bfc90a834515da21fa089c11311a9058e05684e482bb0e442114129844a04a40d584c880831b4c4278855109a20a44ef896302ba231c44a88eb11b624cc4958bdb04b201042ba813d036a363c264874882bb15bc4fe415b84ca25f4002401f8cd63b7c08b4005803e0012012c2650a1e316c917833501520fb4012919d00b6141a0aac6f725363ae403b84e882a712fc00982650a1e178403f84b5013633dc51684e108ae17320a6cdd306521a241e383bd02fe13a20a5c0f71b860d7c6068237183d003e13280e30bc21b2c28786911f9e13941ba8211042e003c0c08705048632320a4d0a70a2635341e5839123ee066a034c0f10d5201a20a0cc5b245e0a6a033c06700da316a09fcdb510662a8a09dc7b10d0a02cc15541238bc2275c88d8c8d213e4bca05dc4e902463ae41c880ba824b42a403a8267008604947a5809d11ba068a079c09d01e5048e7838bcb09d1048628783750166314a00dc52701ea0b6400d80771416494437b83c702fd0476746889482133d2c15f410580f2040207fc5f903122bea072c56d129902d61a3835881432164398858103bd022658d80e10dae215442688591052258c3fb873111ce24b448d8925111e462c8648671027a3a443398907014215d405a873b0e8a0d24563808903960aa205ac6d710aa20a42ba813d10ae204c3b4884d109e0574122856d0c123c843a481b50c7e13241c783568143246c46081950055018e36b833f109a258c12c89831249007600e800e80471a44011401d8bc2038c25a850f013602d4072801d020a018c10e86f50211018e2c785e1027e27fa00ed22d1ba6)))) (q (q (ReplayFast.packedGroup 6 0x16a40cb859f0ada186c008400f91ce001c00188a901c20084909808900361be41d186d110ae204c3b488551052213c460892d111e003c09e8d8f10a2132c2b68951048a3102010c91b0006006c010826d00fd008600d8003004225f435480f31dcd008600380031152006c01088c10a261b444278251125a16ac675402191ce038490985fd0df2003e368884f0f26384442b8813118224b40b8888f0b56337c009800f0f820d1c1a480b509961d1438e818f1d2e432402c860e803702bc48380070da621343fb800301c216cc454801b10ae204c427801f1236038426184f5080a0b5401089250b520f7c7108257195d008648d8dbd07a61efc20281b9004e008407040278bfa038449685ab1c42093c12882570d96230464f85c706be14e406e82348043008427586a90b860544751402192fa42d477380fb089e446a00dc0af1236000c00d89070da221343fb80e121aa3a3a00dc0030da2213c3df80e10372006c13684eb176e0d7c2e3806f0469006e00181b9000e16cc45489070da2215c409884d0fee258c427881901c2130c7478dbd07a6006c00fc15f150d006e00d8ea31752070a00dc0e10986239c49688c107aa335435c82511a7a0ad200bc52f164100462b2856d0a1a0f4c302822d1a9d003e2d5884d04a21d3442788190d722164398896306fa16040948ec6801b35947ab84ba800f02bc0038dd3065e155c0a6800d00ea42a400186d7109e2064007826502660b140c48109010600444808b9909d2169c60040118dae21343fb804a801f001c18380af1ba6155c0a6800d00060ca400490a9120e1b5c42c873106f60de40af815911aa246c07084c30dae21343fb8963109e1eac22e88c104b23884170820100a900360038dd30aae0534057800d04ca000c070802101c6003c03f86cb0da6215c3b48089073e13a4028829100c60042009c4ad0ad2168a007c26506620ca46bb8c5b245e1b2c0548029233900360038329015e0c1c98d8009a3f62352003c0af001200340038075097e147421480f50536062400180e100262fb42ab86f10332139c4be839f076e003c03e84d9022e47da007c0e10dae213c42687bf12c61fdc00792051cf6020c8ce80dd14b5003e00f85a7001d004e01f8007801a002400d8bed0aae149c378800704ca25f4009801702b61b2c04d8141041a00e401380d109b610ba013cf270936009a01cc4b508d2009e3578666804b223c2d98850802f02bc00d800d000e09945f686d110ae204c42689df109e1efc37881e90ab204540048025002e009c261857b1ea214c434b84330cce08340a04007801a006c37881e90ab2059c2938bed022a002401c8107019a1b2482c806d000e000c05880a7200a0834059829c8073003400d86f103d22fb400480af245a1724001801f007601b4365401f84ce125c14486ec8037003405786f725363564336868500ee000c00d82650536316c0c48f69103e007c492929f1235007e2e580e10d52007a00dc00d253601dc37b866d1ab20024057813b00ce13a4460839f076e416414d897d0312006c36b88891202081c48b884d011a03a200dc9d90bb9003600480af0036003403a851d08523d8c0c48e5f09ce0e7c007c9db12350036001801b01c200240578279001a003c132802b0536062401c8bed0aae1b2c72f815315f22df444440398036003c006826505361bdc40f817b1731003e006801b001202bc0078bed010a0334036803a803b010c070400f8dee13a41e083b70d224164066400d8006006c004800d17da155c27084dd0072003c00e8020807309943658013179600e2007c0e1179616d4365922d04ce010c07d400d8006006c00486f7001a003c090400d8dee006c48d866d015e000c00d800d0296107c58d86d7109e2be413286cb0136004c14f800904f2016c3488475145a48b40b481930089016e36b809b10ae204c427829f04f207fc02d8545008b241c07084c30ace011202dc013145a12a45c9888e801b000c336805100360384057896112c602cc36b884f10ae1da4968805b16362be40c48295049e099c00687c080b7000c0708009190e099c82c80fb08de010e08d849d093e4caa020c88d258a241201fd28f001100e604d8cf6804f22540218850802f010c29f4009815e005c5f685570a4e00243438003004e12fc0a4809d0dae21344b180390d92099c03492fa807302bc00480270dae21344b184bf12fa4bec00b8bed004e3d8c1068189000600244be80af0a4e1a1c2ab81490dae215c409884d12c62154414884f0f7e01d425f81ff022a125c61089d701ce0a24016833d01ba1bb4333847f0b4e10cc4608d1115f200e415181af08a2159c48340398d8a14da013c0030012005c5f6868703d2149c013826502b6316c056808a804f009c00b80af0a4e000c36b884d12c615640b3800917da1a1c08a8085019a4164003803925f6416436486a907ee40140f2810c807302b405884e7014e251a013c0170a4e00245f6868703d2137491685c91732009c211839707ee198c34b80f88053016c081850d00520262004c0170a4e155c0578039097e027400490a71e160f2c365811104ce4c42004c0170a4e002401c807517da027425f85570972156408a80af0dae213c42687bf12c61fdc02092fb0b6a01e4364803f0c8501e62da80750ffa1b2c78585c5018a) (q (ReplayFast.packedGroup 6 0x1c47a5881f1d12047c035401b804e000c07084bd00260024367804f1ebe16cc48380350049002648d801b0026000447b88c10006038425e86cf109a258c01b800911aa04ac49240098006038425e92c90d5223544738bdb0352002201bc6cf109e21343fb896302fe12f44f384d309aa1efc964802b897a23542d9890704b235241c390248037246c01380030026038425e92c90652099c24b8289003601747ac87850e1a00b419e86cf170e213c42a884d10ae0e9c4f3882912c6204c26a83cd1182099c23f805d010e00ac2d489510c122b0c154402b84ce017447183ed16ce01f41f1888b094e0584400401b804e000c00980e1097a09e4367884f10aa213442b89e71052204c26a80511cc606247ac88c1097a134c26a8007259200ac2e88925120e1fdc25e856704623eec00f89cd1a92018400d875880574a7c4924027800223da009c0030002009c019891b125a23dc36780e1097a213c2d587c113ce001c42b88131062213413c802b04ca23541e18261079a053c21d8439017e1c743ef894d03ba192434e8013124a01fc2d9403384ca000c000832906be006403240279236000400180e104f223dc49688c10da612f42d58f1d109e215c96489e70362399c3e08813000e134c01383a70fc61c8c20887590f4d00c64f38d3513ce12f426983a71b7a32b400a40298922353a013c6c5058100863df84bd0a62005421d80230ee1005625e89e70029006e3ed84b0801f206400786b913ce16ac1d78cef0f82095c6f584d704fa432200bc84f0f822154414884d0262399c0d8834e802b1efc26a80331b49004e42b8813109e279c5eb925c801f1e740074011a55e4452007c6b90e75003625e911480130fc474e4007897a326a000c0af000e22a4007800100120f140068ac503121b444278793157a2352006c00f000600240008007115203840ce892d11aa249412983090da2267442780511b1e13fc1f34009801e00342de867f0006000400388a901c2133c46a825306121b4c427884d0f261eac4b1827f03122b141f583c700222494365883700120084460401181c21aa40788665022e076424e848b05c1003600380030002003445480e1099e249446a892d11ce1b3c12985b1109e215442187c100361e4c41484cb06860d0455e813d129a062c38e400d801e16ec00186cb049e0034000800711520384267801320fe235449688e70012230418480110da6213c42b80a10f56204c00b8cd48027003c2dd80030d96093c00080071152133c369884f0f26004c88583bf253a0e12009c0e10012230446a892d120e130c008400d801e16ec365824f0d162fb40008007115223549848b4d077e1b4c885884f109a21648fd88c10f26258c398927b1d8e072c5a44001800e000c0078013000219fc2de83c5158a062445486d1004e1c1c427879305c6297c8da824f072e0a0c0a3805114fe147401240018052003c0018013033a101400380e100022fb42ac85570dea07fc0068925120e1b4c42b8813109a1fdc42787bf0ace130c00f85790b3a24b40e98d7c801b22a427f850f0bc2048c88d824f002a0032000c00f033a0f1400388a90dee10b46a084e9065a094428e88c11eee3d5c0004029801e000c009800711521bc43798a210da6213c42b8769033a0f140708d4109d21474028814b11820944020802907ce363a014c2db1205004e0078007000622a400980270d5200da013c5bd0dda2fb4018401391ce003c00380031152009c01c86d3109e1e4c01d884d0fee00a4483892517da07fc37a80db11521b4c42c873110ae204c3b4884d12c62154414884f01c224b401f83bf09b63b9c365815701b24adc460888f0026214201fc6d310aa20a4496813d10ae204c01f8cd510a2167c4478ad30a2613bc2ba8332807f24b445480e1007e2304136835f0be6035a01fc6d310b21cc442b88130ed221344b188551052213c1288013111e144c00a8e5280771bdc81a83c7013e023a01cc8e70de61bc4369884d0fee00a4483803b0da6213c42b876910b21cc4409884d12c62154414892519b224b40b880390b3d00ee1df85e5236900e645480e109d233646b2888f1472004c460402981c23a4449240278006001c00780290006003c3788a0b0d12009a01bc09f0e6900c62de867f0dee0c1c81a83c709d2014407f40298b7622a436584790a9a093c1df80ab0859009e07084790a9a0efc077864509d2046c03980a30159004e2b685b102c2004c3c982510446210c6c78745099625445c98609095e102406180590e760c5c5658b48804709540db400f801e02ba010c0fd00370c2412987930f56210c3e08abd05022c8417084cb0a5e037c0b688510e461d6401b400f9236001c00788a920862352008c3090da6213c4268857018e02843c987ab0362337c4b1881309560a04564803106a1003e05780030036003c071850f0bc240d488d8011028a2ea438282890a0a0fa4024401181c640d42f0850f01c2008c08d80530245003e48d8021000e006c454800f0a2600445db80c107322d12008c6d1109e23040408924801f239c0108003124a223c00786d110ae204c3b488551052006c291905b0d2e091451e400f8006001c010801b1152003c31e88e701c21be4368885710261da4426896310aa20a44278793103223040b8888f124a094411180131eaa) (ReplayFast.packedGroup 5 0x1fdc4b180051181002e127800b001b001c52f892c8017000c00088a901c20024369884f10aa20a442b8813004e3c7413d83cd13ce3a2c12a825704a61b0c42c87310042002c2b2863d124a235444785b320b6024434b88e71e42050c1eb400b8002484c45440098012000c83f829f01c21b4c42789e7004e12f442b8813109a1fdc3df85fd002d002600180e1000222a4369884f13ce009c25e800709a60e7c00488c11e3a015c369884f10ae204c42687f712c6173c002c0051259002600385bb0002000c33f86a91f862b12002c251079a279c74584bd19be06c43e0871d0e4204e43ad8771012a13046d780050029001e057891b004e000400188a901c21b4c42789e7001a12f442b88130f263c741e68d1309a625a455e800b000e3844004400793ce12f426983a7000e00343df802300621dc43ec85690269002e4f3800d001d0026369884f13ce003440c80091b7a388412b8deb0705002636186d3109e1e4c4f380071c2236f42d6805f08ee0a0a002c56901c9000605780050012099452f86cf0006001400480010016006c13280e1109e279c01384bd09aa134c028839f00262e642df80d9233a04dc081833102320a6c2f386f680031b3c000800301c2002414f86f90b0a006442789e709aa215c4098279079a241c42b8813109a1fdc2b38e7b003e02e46a48ff280331b4c00180050002038447685670012002c465801b11e643e447a86f90b0a213c42a884d10ae1f0441487f71026098412f8e8f1ffe385c6ea400b84ca000c000832906be00646e18a39009a02941b5800b046e124a00dc00904ca0a7c00180e10df200042fe807f0b0a009c367884f109a215c3fb881313ce1efc00bc3cd120e134c26a85671d1e39ec7dd80b9098a0ea4049400980060014004867f0b7a005c5b39310802f16f435480f10cca03247518397007900263698009002e000c0708027109e24b425e88c1124a111c6c740098006002427680e1004e12f4002832904ce184c55980511cc609a4065807b005e02dc36580dd0b4e1b4c42b8813109a258c25e884f079a230449687bf036214cc29b87c10ad210ec268871d0e921d6c05a81af021d005e0048027000a27d4067800301c212f4269839f13e64164051801d0d1211b414686f6802709a448e89f08013005c00180e1004e1b4c460885710260f34427884d0fee004c496884f097a363c0048796802f009c00180e10652099c78e86d300a2213c73187bf00de01ea009c4bd13ce135426987bf0b66241c153802a801316c400b4005801200cc13280030026038401384bd0d9e213c4f384d500a2006c4be80050de61bc4343895f0536))) (q (ReplayFast.packedGroup 2 0x2c369884f0f26001c4f380e1004e12f4269839f0b9e00240028ac5031209fc18b8307157a19fc2de863d1e3a015c42b8813079a0044426896310aa20a437c88c1124a235411180eb001e301c1d2847f095600b402f849707023b9a007c02908c6167c2ce848715a50016369884f1e3a015c42b8813109a) (q (ReplayFast.packedGroup 1 0x1e4c4f3800701c2009c25e84d3073e0014004863d158a062455e800d04da2352004c0030da6213c0708027097a002c004812f1249001600180011152) (ReplayFast.packedGroup 0 0x2380af0002000c45486d3109e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h28 h32 h44 h46 h48 h52 h56 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u20 := (R (R (R Z4044 u56 56) u84 84) u120 120)
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3724,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1060 6),(R Z1797 u67 67),Z2607⟩,⟨⟨(R Z473 u66 66),Z4020,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1292 u28 28) u58 58),(R u7 Z1962 7),Z2785⟩,⟨⟨(R Z628 u69 69),Z4125,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1478 u125 125),Z2205,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z834 65),Z1640,Z2399,Z3512⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3783,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,Z1839,(R Z2641 u123 123)⟩,⟨⟨Z507,Z4054,Z507,Z507⟩,Z1336,(R u71 Z2002 71),Z2821⟩,⟨⟨(R u70 Z676 70),Z4152,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1500,Z2269,Z3321⟩,⟨(R (R Z892 u66 66) u84 84),Z1695,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3575⟩⟩,⟨⟨⟨Z391,Z3835,Z391,Z391⟩,(R u71 Z1156 71),(R Z1876 u5 5),Z2704⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R (R Z4073 u56 56) u120 120),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1373 u123 123),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨(R u71 Z717 71),(R u32 Z1536 32),Z2317,Z3376⟩,⟨Z942,Z1730,(R u121 Z2523 121),Z3623⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3874,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1235 57),(R u6 Z1912 6),Z2745⟩,⟨⟨Z593,Z4106,Z593,Z593⟩,(R Z1450 u61 61),Z2161,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u48 (R u32 Z758 32) 48),Z1575,(R Z2379 u112 112),Z3430⟩,⟨(R Z1027 u5 5),Z1763,Z2570,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1077 6),Z1806,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z480,Z4025,Z480,Z480⟩,Z1297,(R u7 Z1971 7),Z2796⟩,⟨⟨Z633,Z4129,Z633,Z633⟩,(R u32 Z1482 32),(R (R Z2220 u105 105) u123 123),(R u128 Z3247 128)⟩,⟨Z845,(R u1 Z1653 1),Z2422,Z3522⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3789,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1126 7),Z1847,(R Z2646 u123 123)⟩,⟨⟨Z516,(R (R Z4059 u56 56) u120 120),Z516,Z516⟩,(R (R Z1347 u28 28) u59 59),Z2011,Z2843⟩,⟨⟨Z686,Z4156,Z686,Z686⟩,Z1514,(R Z2274 u112 112),Z3331⟩,⟨Z898,Z1704,(R u57 Z2490 57),Z3589⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3841,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 (R u20 Z1174 20) 32),Z1884,(R Z2722 u61 61)⟩,⟨⟨Z561,Z4078,Z561,Z561⟩,Z1411,(R u57 Z2081 57),(R u121 Z2943 121)⟩,⟨(R u71 Z726 71),(R u32 Z1540 32),(R (R Z2327 u105 105) u125 125),Z3385⟩,⟨(R (R Z949 u67 67) u84 84),(R Z1741 u66 66),(R u121 Z2531 121),Z3641⟩⟩,⟨⟨⟨Z451,Z3878,Z451,Z451⟩,(R u121 Z1251 121),(R u70 Z1935 70),(R Z2751 u125 125)⟩,⟨⟨(R Z602 u5 5),Z4111,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1455,(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z792,(R Z1581 u96 96),(R u48 Z2384 48),Z3437⟩,⟨Z1037,Z1774,Z2577,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3760,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1093 70),(R (R Z1824 u44 44) u52 52),Z2623⟩,⟨⟨Z493,Z4029,Z493,Z493⟩,Z1307,(R u7 Z1978 7),(R Z2802 u120 120)⟩,⟨⟨(R u6 Z650 6),Z4134,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1486,Z2252,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨(R u20 Z856 20),(R u65 Z1670 65),(R Z2429 u112 112),Z3563⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3803,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1142 71),Z1851,Z2687⟩,⟨⟨(R Z524 u67 67),Z4063,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1353,(R (R Z2034 u8 8) u56 56),Z2847⟩,⟨⟨(R u7 Z697 7),Z4160,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1526,(R (R Z2297 u46 46) u61 61),Z3339⟩,⟨(R u20 Z905 20),(R Z1715 u2 2),(R u57 Z2499 57),Z3602⟩⟩,⟨⟨⟨Z421,Z3860,Z421,Z421⟩,(R u57 Z1220 57),Z1892,Z2729⟩,⟨⟨Z574,Z4084,Z574,Z574⟩,(R (R Z1426 u84 84) u96 96),Z2126,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z732 71),Z1545,Z2362,Z3410⟩,⟨(R (R (R u20 Z973 20) u28 28) u52 52),(R Z1745 u66 66),Z2547,Z3653⟩⟩,⟨⟨⟨Z459,Z3882,Z459,Z459⟩,(R u121 Z1258 121),(R u70 Z1944 70),Z2759⟩,⟨⟨Z612,Z4116,Z612,Z612⟩,Z1460,Z2185,(R u128 Z3198 128)⟩,⟨(R u1 Z811 1),(R Z1585 u96 96),(R u48 Z2388 48),Z3445⟩,⟨Z1045,Z1780,Z2586,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3776,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1100 70),Z1829,Z2632⟩,⟨⟨Z501,Z4049,Z501,Z501⟩,(R Z1319 u122 122),(R u71 Z1994 71),Z2817⟩,⟨⟨(R u70 Z668 70),Z4148,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1493 32),Z2259,Z3317⟩,⟨Z876,(R u65 Z1682 65),(R Z2433 u112 112),Z3569⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3824,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),Z1866,(R (R Z2698 u84 84) u120 120)⟩,⟨⟨Z528,Z4068,Z528,Z528⟩,Z1365,(R (R (R Z2063 u72 72) u112 112) u120 120),(R Z2854 u120 120)⟩,⟨⟨(R u7 Z704 7),(R (R Z4164 u56 56) u120 120),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1531 u96 96),(R Z2302 u61 61),Z3359⟩,⟨(R Z924 u3 3),Z1722,(R u57 Z2506 57),Z3616⟩⟩,⟨⟨⟨Z433,Z3864,Z433,Z433⟩,(R u57 Z1229 57),(R Z1902 u69 69),Z2736⟩,⟨⟨Z578,Z4088,Z578,Z578⟩,Z1434,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u128 Z3095 128)⟩,⟨(R u48 (R u32 Z749 32) 48),Z1553,Z2374,Z3417⟩,⟨Z1004,Z1751,(R (R Z2565 u52 52) u58 58),Z3665⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3886,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1269,(R u70 Z1950 70),Z2770⟩,⟨⟨Z619,Z4120,Z619,Z619⟩,Z1468,(R (R Z2194 u44 44) u59 59),Z3211⟩,⟨(R u65 Z826 65),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2393,Z3505⟩,⟨(R Z1054 u69 69),Z1789,(R Z2592 u122 122),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3733,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1069 6),(R Z1798 u67 67),Z2613⟩,⟨⟨Z474,Z4021,Z474,Z474⟩,(R (R Z1293 u28 28) u58 58),(R u7 Z1965 7),Z2786⟩,⟨⟨(R Z630 u69 69),Z4126,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1479 u125 125),Z2214,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u65 Z835 65),(R u1 Z1644 1),Z2419,Z3514⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3784,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1113 7),Z1841,(R Z2642 u123 123)⟩,⟨⟨Z510,Z4056,Z510,Z510⟩,(R (R Z1344 u28 28) u59 59),(R u71 Z2003 71),Z2823⟩,⟨⟨(R u70 Z677 70),Z4153,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1506,(R Z2270 u112 112),Z3323⟩,⟨(R (R Z894 u66 66) u84 84),Z1696,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3577⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3837,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,Z1880,Z2706⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4074,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1374 u123 123),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨(R u71 Z720 71),(R u32 Z1537 32),(R (R Z2323 u105 105) u125 125),Z3380⟩,⟨(R (R Z945 u67 67) u84 84),Z1731,(R u121 Z2525 121),Z3629⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3875,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1237,(R u6 Z1918 6),(R Z2747 u125 125)⟩,⟨⟨Z596,Z4107,Z596,Z596⟩,(R Z1451 u61 61),(R (R Z2164 u105 105) u122 122),Z3158⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1576,(R Z2381 u112 112),Z3432⟩,⟨Z1032,(R Z1768 u3 3),Z2571,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3756,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1079,Z1812,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z481,Z4026,Z481,Z481⟩,Z1298,(R u7 Z1974 7),Z2797⟩,⟨⟨(R u6 Z635 6),Z4130,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1483 32),(R Z2221 u123 123),Z3257⟩,⟨(R u20 Z847 20),(R u1 Z1656 1),Z2424,Z3524⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3791,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),Z1848,Z2675⟩,⟨⟨Z519,Z4060,Z519,Z519⟩,(R Z1348 u59 59),(R u48 Z2013 48),Z2844⟩,⟨⟨(R u7 Z688 7),Z4157,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1516,(R Z2275 u112 112),Z3333⟩,⟨(R u20 Z900 20),Z1705,(R u57 Z2493 57),Z3591⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3854,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120),Z1886,(R Z2725 u61 61)⟩,⟨⟨Z563,Z4079,Z563,Z563⟩,Z1417,(R u57 Z2083 57),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z727 71),(R u32 Z1541 32),(R (R Z2328 u105 105) u125 125),Z3386⟩,⟨(R u20 Z952 20),(R Z1742 u66 66),(R u121 Z2532 121),Z3642⟩⟩,⟨⟨⟨Z453,Z3879,Z453,Z453⟩,(R u121 Z1252 121),(R u70 Z1938 70),(R Z2752 u125 125)⟩,⟨⟨(R Z604 u5 5),Z4112,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1456,(R Z2169 u122 122),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨(R u1 Z795 1),(R Z1582 u96 96),(R u48 Z2385 48),Z3439⟩,⟨Z1039,Z1775,Z2579,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3762,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u70 Z1095 70),(R (R Z1825 u44 44) u52 52),Z2624⟩,⟨⟨(R Z495 u3 3),Z4030,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1312,(R u71 Z1988 71),(R Z2803 u120 120)⟩,⟨⟨(R u70 Z661 70),(R (R Z4136 u56 56) u120 120),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,Z2253,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨(R u20 Z858 20),(R u65 Z1673 65),(R Z2430 u112 112),Z3564⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3817,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1144 71),Z1852,(R Z2694 u120 120)⟩,⟨⟨(R Z525 u67 67),Z4065,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1354,Z2038,Z2849⟩,⟨⟨(R u7 Z700 7),Z4161,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1528 u96 96),(R (R Z2299 u46 46) u61 61),Z3341⟩,⟨(R u20 Z907 20),(R Z1716 u2 2),(R u57 Z2502 57),Z3613⟩⟩,⟨⟨⟨Z424,Z3861,Z424,Z424⟩,(R u57 Z1223 57),Z1895,Z2730⟩,⟨⟨Z575,Z4085,Z575,Z575⟩,(R (R Z1427 u84 84) u96 96),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z735,Z1546,Z2363,Z3412⟩,⟨(R (R (R u20 Z975 20) u28 28) u52 52),Z1746,Z2551,Z3654⟩⟩,⟨⟨⟨Z460,Z3883,Z460,Z460⟩,(R u121 Z1260 121),(R u70 Z1946 70),Z2760⟩,⟨⟨Z613,Z4117,Z613,Z613⟩,Z1462,Z2188,(R u128 Z3199 128)⟩,⟨Z814,Z1586,(R u48 Z2389 48),Z3446⟩,⟨Z1048,Z1783,(R Z2588 u122 122),Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3778,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1102 70),Z1833,Z2633⟩,⟨⟨Z503,Z4051,Z503,Z503⟩,(R Z1320 u122 122),(R u71 Z1997 71),Z2818⟩,⟨⟨(R u70 Z670 70),(R (R Z4149 u56 56) u120 120),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1494 32),Z2263,Z3318⟩,⟨Z878,(R u65 Z1685 65),(R u48 Z2444 48),Z3570⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3825,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1152 71),Z1869,(R (R Z2699 u84 84) u120 120)⟩,⟨⟨(R Z548 u28 28),Z4070,(R Z548 u28 28),(R Z548 u28 28)⟩,(R Z1370 u123 123),(R u57 Z2067 57),(R Z2855 u120 120)⟩,⟨⟨(R u7 Z706 7),Z4165,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1533 u96 96),Z2304,Z3372⟩,⟨Z935,Z1724,(R u121 Z2516 121),Z3617⟩⟩,⟨⟨⟨Z434,Z3866,Z434,Z434⟩,(R u57 Z1231 57),(R Z1903 u69 69),Z2738⟩,⟨⟨Z579,Z4089,Z579,Z579⟩,Z1439,Z2154,(R u128 Z3096 128)⟩,⟨(R u32 Z751 32),Z1571,(R Z2376 u112 112),Z3424⟩,⟨Z1013,Z1752,(R Z2566 u58 58),Z3666⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4016,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1275,(R u70 Z1951 70),Z2771⟩,⟨⟨Z622,Z4121,Z622,Z622⟩,Z1471,(R (R Z2195 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z828 65),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2394,Z3508⟩,⟨(R Z1055 u69 69),(R Z1794 u67 67),(R Z2593 u122 122),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1073 6),Z1799,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z477,Z4022,Z477,Z477⟩,(R Z1294 u58 58),(R u7 Z1967 7),Z2787⟩,⟨⟨(R Z631 u69 69),Z4127,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1480 u125 125),(R (R Z2217 u105 105) u123 123),(R u128 Z3245 128)⟩,⟨(R u65 Z837 65),(R u1 Z1647 1),Z2420,Z3515⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3786,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1116 7),Z1845,(R Z2644 u123 123)⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,(R (R Z1345 u28 28) u59 59),(R u71 Z2004 71),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z679 70),(R (R Z4154 u56 56) u120 120),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1512,(R Z2271 u112 112),Z3327⟩,⟨(R (R Z895 u66 66) u84 84),Z1698,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3578⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3839,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,Z1881,Z2713⟩,⟨⟨Z556,Z4075,Z556,Z556⟩,Z1404,(R u57 Z2078 57),(R u57 Z2928 57)⟩,⟨(R u71 Z721 71),(R u32 Z1538 32),(R (R Z2325 u105 105) u125 125),Z3382⟩,⟨(R (R Z947 u67 67) u84 84),Z1733,(R u121 Z2528 121),Z3632⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3876,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u121 Z1246 121),(R u6 Z1921 6),(R Z2748 u125 125)⟩,⟨⟨Z599,Z4108,Z599,Z599⟩,(R Z1453 u61 61),(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1578,Z2382,Z3433⟩,⟨Z1034,(R Z1769 u3 3),Z2573,Z3692⟩⟩⟩,⟨⟨⟨⟨Z141,Z3758,Z141,Z141⟩,(R u70 Z1089 70),(R (R Z1820 u44 44) u52 52),(R Z2620 u59 59)⟩,⟨⟨Z484,Z4027,Z484,Z484⟩,Z1300,(R u7 Z1976 7),(R Z2800 u120 120)⟩,⟨⟨(R u6 Z638 6),Z4131,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1484 32),(R (R Z2222 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u20 Z849 20),(R u1 Z1659 1),Z2425,Z3531⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3792,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1129 7),Z1849,Z2676⟩,⟨⟨(R Z521 u67 67),Z4061,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1350,(R u48 Z2016 48),Z2845⟩,⟨⟨(R u7 Z691 7),(R (R Z4158 u56 56) u120 120),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1517,Z2276,Z3335⟩,⟨(R u20 Z902 20),Z1707,(R u57 Z2496 57),Z3593⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3858,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R (R (R Z1215 u72 72) u84 84) u96 96) u120 120),Z1889,(R Z2726 u61 61)⟩,⟨⟨Z567,Z4080,Z567,Z567⟩,(R (R Z1422 u84 84) u96 96),Z2086,Z3052⟩,⟨(R u71 Z729 71),(R u32 Z1543 32),Z2360,Z3388⟩,⟨(R u20 Z957 20),(R Z1743 u66 66),Z2537,Z3644⟩⟩,⟨⟨⟨Z454,Z3880,Z454,Z454⟩,(R u121 Z1255 121),(R u70 Z1940 70),Z2753⟩,⟨⟨Z609,Z4113,Z609,Z609⟩,Z1457,Z2170,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨(R u1 Z798 1),(R Z1583 u96 96),(R u48 Z2386 48),Z3441⟩,⟨Z1041,Z1777,Z2580,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3763,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u70 Z1097 70),Z1827,Z2626⟩,⟨⟨(R Z496 u3 3),Z4031,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1317 u122 122),(R u71 Z1991 71),(R Z2805 u120 120)⟩,⟨⟨(R u70 Z664 70),Z4139,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,Z2257,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨(R u20 Z860 20),(R u65 Z1676 65),(R Z2431 u112 112),Z3566⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3821,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1146 71),Z1854,(R (R Z2695 u84 84) u120 120)⟩,⟨⟨(R Z526 u67 67),Z4066,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1356,(R (R (R Z2061 u72 72) u112 112) u120 120),Z2850⟩,⟨⟨(R u7 Z701 7),(R (R Z4162 u56 56) u120 120),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1529 u96 96),(R (R Z2300 u46 46) u61 61),Z3352⟩,⟨Z913,Z1720,(R u57 Z2503 57),Z3614⟩⟩,⟨⟨⟨Z425,Z3862,Z425,Z425⟩,(R u57 Z1225 57),(R Z1900 u69 69),Z2732⟩,⟨⟨Z576,(R (R Z4086 u56 56) u120 120),Z576,Z576⟩,Z1428,(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨Z739,Z1547,Z2365,Z3413⟩,⟨(R (R (R u20 Z976 20) u28 28) u52 52),Z1748,(R (R Z2562 u52 52) u58 58),Z3656⟩⟩,⟨⟨⟨Z463,Z3884,Z463,Z463⟩,(R u121 Z1261 121),(R u70 Z1947 70),Z2761⟩,⟨⟨Z616,Z4118,Z616,Z616⟩,Z1465,(R (R Z2191 u44 44) u59 59),(R u128 Z3200 128)⟩,⟨(R u65 Z821 65),(R u32 Z1589 32),(R u48 Z2390 48),Z3467⟩,⟨(R Z1051 u69 69),Z1784,(R Z2589 u122 122),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3780,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),Z1835,Z2636⟩,⟨⟨Z504,Z4052,Z504,Z504⟩,(R Z1321 u122 122),(R u71 Z1999 71),Z2819⟩,⟨⟨(R u70 Z673 70),Z4150,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1496 32),Z2264,Z3319⟩,⟨Z880,(R Z1687 u105 105),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3572⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3830,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R Z1874 u5 5),Z2700⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4071,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1371 u123 123),(R u57 Z2070 57),(R Z2856 u120 120)⟩,⟨⟨Z709,Z4166,Z709,Z709⟩,Z1534,Z2306,Z3373⟩,⟨Z937,Z1725,(R u121 Z2519 121),Z3619⟩⟩,⟨⟨⟨Z437,Z3868,Z437,Z437⟩,(R u57 Z1232 57),Z1905,Z2739⟩,⟨⟨Z580,Z4102,Z580,Z580⟩,Z1445,Z2156,(R u128 Z3097 128)⟩,⟨(R u48 Z752 48),Z1572,(R Z2377 u112 112),Z3425⟩,⟨Z1019,Z1754,(R (R Z2567 u52 52) u58 58),Z3670⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4017,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1277,Z1952,(R Z2776 u56 56)⟩,⟨⟨Z625,Z4122,Z625,Z625⟩,(R Z1476 u125 125),Z2201,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z830 65),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2396,Z3509⟩,⟨(R Z1056 u69 69),(R Z1795 u67 67),Z2594,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),Z1800,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z478,Z4023,Z478,Z478⟩,(R (R Z1295 u28 28) u58 58),(R u7 Z1968 7),Z2788⟩,⟨⟨(R Z632 u69 69),(R (R Z4128 u56 56) u120 120),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1481,(R (R Z2219 u105 105) u123 123),(R u128 Z3246 128)⟩,⟨Z840,(R u1 Z1650 1),Z2421,Z3517⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3787,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),Z1846,(R Z2645 u123 123)⟩,⟨⟨Z513,Z4058,Z513,Z513⟩,(R (R Z1346 u28 28) u59 59),Z2005,(R Z2831 u56 56)⟩,⟨⟨Z682,Z4155,Z682,Z682⟩,Z1513,(R Z2272 u112 112),Z3328⟩,⟨(R (R Z897 u66 66) u84 84),Z1701,Z2488,Z3579⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3840,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 (R u20 Z1168 20) 32),Z1883,(R Z2721 u61 61)⟩,⟨⟨Z557,Z4076,Z557,Z557⟩,Z1405,(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u71 Z723 71),(R u32 Z1539 32),(R Z2326 u125 125),Z3384⟩,⟨(R (R Z948 u67 67) u84 84),Z1736,(R u121 Z2529 121),Z3633⟩⟩,⟨⟨⟨Z450,Z3877,Z450,Z450⟩,(R u121 Z1249 121),(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨(R Z601 u5 5),(R (R Z4109 u56 56) u120 120),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1454 u61 61),(R (R Z2167 u105 105) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1579,(R u48 Z2383 48),Z3434⟩,⟨Z1035,Z1773,Z2574,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z3759,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u70 Z1091 70),(R (R Z1823 u44 44) u52 52),Z2621⟩,⟨⟨Z490,(R (R Z4028 u56 56) u120 120),Z490,Z490⟩,Z1301,(R u7 Z1977 7),(R Z2801 u120 120)⟩,⟨⟨(R u6 Z644 6),Z4133,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1485 32),Z2251,(R u128 Z3291 128)⟩,⟨Z854,Z1661,Z2427,Z3559⟩⟩,⟨⟨⟨Z368,Z3801,Z368,Z368⟩,(R u7 Z1130 7),Z1850,Z2681⟩,⟨⟨(R Z522 u67 67),Z4062,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1351,(R u48 Z2022 48),Z2846⟩,⟨⟨(R u7 Z694 7),Z4159,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1525,Z2289,Z3337⟩,⟨(R u20 Z903 20),Z1710,(R u57 Z2497 57),Z3596⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3859,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1216,Z1890,Z2727⟩,⟨⟨Z569,Z4083,Z569,Z569⟩,(R (R Z1423 u84 84) u96 96),Z2117,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z730 71),(R u32 Z1544 32),Z2361,Z3390⟩,⟨(R u20 Z963 20),(R Z1744 u66 66),Z2541,Z3651⟩⟩,⟨⟨⟨Z457,Z3881,Z457,Z457⟩,(R u121 Z1257 121),(R u70 Z1941 70),Z2758⟩,⟨⟨Z610,Z4114,Z610,Z610⟩,Z1459,Z2183,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R u1 Z808 1),(R Z1584 u96 96),(R u48 Z2387 48),Z3443⟩,⟨Z1043,Z1778,Z2583,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3775,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1099 70),Z1828,Z2627⟩,⟨⟨(R Z500 u3 3),Z4048,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1318 u122 122),(R u71 Z1993 71),Z2806⟩,⟨⟨(R u70 Z667 70),Z4147,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1492 32),Z2258,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨Z863,(R u65 Z1679 65),(R Z2432 u112 112),Z3568⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3823,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),Z1860,(R (R Z2696 u84 84) u120 120)⟩,⟨⟨Z527,Z4067,Z527,Z527⟩,Z1360,(R (R (R Z2062 u72 72) u112 112) u120 120),(R Z2853 u120 120)⟩,⟨⟨(R u7 Z703 7),(R (R Z4163 u56 56) u120 120),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1530 u96 96),(R (R Z2301 u46 46) u61 61),Z3353⟩,⟨Z916,Z1721,(R u57 Z2505 57),Z3615⟩⟩,⟨⟨⟨Z431,Z3863,Z431,Z431⟩,(R u57 Z1226 57),(R Z1901 u69 69),Z2733⟩,⟨⟨Z577,Z4087,Z577,Z577⟩,Z1430,(R (R Z2141 u44 44) u58 58),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u48 Z746 48),Z1550,Z2372,Z3415⟩,⟨(R (R (R u20 Z977 20) u28 28) u52 52),Z1749,(R (R Z2563 u52 52) u58 58),Z3663⟩⟩,⟨⟨⟨Z466,Z3885,Z466,Z466⟩,Z1263,(R u70 Z1949 70),Z2762⟩,⟨⟨Z618,(R (R Z4119 u56 56) u120 120),Z618,Z618⟩,Z1466,(R (R Z2193 u44 44) u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z824 65),(R u32 Z1595 32),(R u48 Z2392 48),Z3479⟩,⟨(R Z1053 u69 69),Z1786,(R Z2591 u122 122),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3782,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,Z1837,Z2639⟩,⟨⟨Z506,Z4053,Z506,Z506⟩,Z1322,(R u71 Z2000 71),Z2820⟩,⟨⟨(R u70 Z674 70),Z4151,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1497 32),Z2265,Z3320⟩,⟨Z889,Z1693,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3574⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3833,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1155 71),(R Z1875 u5 5),Z2703⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4072,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1372 u123 123),(R u57 Z2072 57),(R Z2857 u120 120)⟩,⟨⟨(R u71 Z714 71),Z4167,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1535 32),Z2311,Z3375⟩,⟨Z939,Z1727,(R u121 Z2522 121),Z3620⟩⟩,⟨⟨⟨Z440,Z3873,Z440,Z440⟩,(R u57 Z1234 57),(R u6 Z1909 6),Z2742⟩,⟨⟨Z590,Z4104,Z590,Z590⟩,Z1449,Z2158,Z3098⟩,⟨(R u48 (R u32 Z755 32) 48),Z1573,(R Z2378 u112 112),Z3427⟩,⟨Z1022,Z1760,Z2568,Z3689⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4018,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1291 u28 28) u58 58),Z1958,Z2784⟩,⟨⟨(R Z627 u69 69),Z4123,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1477 u125 125),Z2203,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z832 65),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2398,Z3510⟩,⟨Z1057,(R Z1796 u67 67),Z2606,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
