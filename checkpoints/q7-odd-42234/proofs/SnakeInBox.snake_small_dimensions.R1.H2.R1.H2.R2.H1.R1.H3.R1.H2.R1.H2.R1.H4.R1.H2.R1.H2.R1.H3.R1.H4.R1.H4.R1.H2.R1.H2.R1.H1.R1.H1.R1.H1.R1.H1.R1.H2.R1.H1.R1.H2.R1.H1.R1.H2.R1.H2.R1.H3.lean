import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (lf 286739) (lf 103366241058964) (lf 1925349) (lf 3285391)) (node (lf 1450129) (lf 13356277955) (lf 139104127639725) (lf 1245191)) (node (lf 10537361557) (lf 15906480325) (lf 208915598770236) (lf 14228324436)) (node (lf 1342104577880981547) (lf 122060287959190) (lf 3195163) (lf 139652204838996))) (node (node (lf 1220741) (lf 104466222637226) (lf 15906676933) (lf 3391869)) (node (lf 117108525670547) (lf 125908377247941) (lf 69826438291503) (lf 15301640199)) (node (lf 14966579355) (lf 14966972619) (lf 141304358887647) (lf 15302197348)) (node (lf 7315234853) (lf 122610379350171) (lf 3350935) (lf 126459138850916))) (node (node (lf 368657) (lf 139100906021021) (lf 136905372803301) (lf 1245189)) (node (lf 118208171548823) (lf 44535120453701) (lf 9372026984762365821102) (lf 1376273)) (node (lf 11476967587) (lf 5839167571) (lf 141304157634800) (lf 2031796)) (node (lf 7449468971) (lf 1135028616360984732) (lf 3211601) (lf 138554572243056))) (node (node (lf 1302673) (lf 69823216705567) (lf 1941613) (lf 15301640197)) (node (lf 120407194837147) (lf 1053955576194228418) (lf 8892402629997261095088) (lf 15435874321)) (node (lf 1368103) (lf 119311307415701) (lf 3195149) (lf 14630469704)) (node (lf 7583703085) (lf 140202699612367) (lf 3408225) (lf 7583703085)))) (node (node (node (lf 1335431) (lf 3422871575) (lf 1892547) (lf 3457393)) (node (lf 3422724115) (lf 1630403) (lf 139104127590605) (lf 1474567)) (node (lf 12684894365) (lf 5436465223) (lf 140754468831452) (lf 15436284006)) (node (lf 129205167038635) (lf 119311441764505) (lf 3178789) (lf 15705227350))) (node (node (lf 188423) (lf 104466155389082) (lf 1062977070777794724) (lf 3506557)) (node (lf 117110136316053) (lf 8412670172895966150788) (lf 140203907735783) (lf 1916935)) (node (lf 8191210140627843104918) (lf 16040845519) (lf 140754603065566) (lf 2031784)) (node (lf 12684992683) (lf 999920078253801626) (lf 3227975) (lf 138553766936676))) (node (node (lf 1286289) (lf 1135011022429913260) (lf 1117024664621465828) (lf 1474565)) (node (lf 963857191810515078) (lf 1477224663142154248) (lf 1657386792662171728) (lf 12482723857)) (node (lf 1400995) (lf 6107619411) (lf 3219847) (lf 116560715481146)) (node (lf 11879702695) (lf 8523604059) (lf 3424597) (lf 139654889193596))) (node (node (lf 1433735) (lf 105015844126878) (lf 68727060930637) (lf 1916933)) (node (lf 102815008776339) (lf 7315497035) (lf 679987) (lf 16107044881)) (node (lf 127004935774371) (lf 118761551593620) (lf 3326221) (lf 16107044936)) (node (lf 132503030833321) (lf 1144036915530088654) (lf 3375461) (lf 132503030833321)))) (node (node (node (lf 1597603) (lf 11584834534455804051482) (lf 1053968771944300706) (lf 3424627)) (node (lf 10403094675) (lf 55530236715075) (lf 8855504637150434525356) (lf 589831)) (node (lf 1302559) (lf 6375989323) (lf 2089087) (lf 16912679036)) (node (lf 837765199746654370) (lf 136354006220952) (lf 3309873) (lf 139652339056726))) (node (node (lf 1237127) (lf 68723570860077) (lf 196819494158374) (lf 3408255)) (node (lf 7822230220957683957892) (lf 56630687899719) (lf 140203773485287) (lf 2031623)) (node (lf 88521290514576) (lf 7583965263) (lf 140203706269886) (lf 1474632)) (node (lf 15906250925) (lf 139103053766869) (lf 3424585) (lf 16644882534))) (node (node (lf 1679517) (lf 1564735) (lf 131407546245323) (lf 589829)) (node (lf 972865490711134356) (lf 120410416455883) (lf 132507192107241) (lf 14227767313)) (node (lf 95119098552483) (lf 6107586579) (lf 3416479) (lf 126456320278586)) (node (lf 12819226795) (lf 8523604047) (lf 3408215) (lf 12819226795))) (node (node (lf 1695919) (lf 4228358193) (lf 13429734148748914294828) (lf 2031621)) (node (lf 837756402579759250) (lf 14027432139) (lf 17181909224) (lf 16912449553)) (node (lf 128104447385737) (lf 1540282755446358086) (lf 3260687) (lf 117661971955796)) (node (lf 417827) (lf 1144036915261587614) (lf 3359079) (lf 417827)))) (node (node (node (lf 172037) (lf 105016045559979) (lf 195719848296484) (lf 3449251)) (node (lf 1243008891726479364) (lf 55531042054213) (lf 69826572574823) (lf 14362001415)) (node (lf 10805829783) (lf 14027448523) (lf 210015244501054) (lf 1376328)) (node (lf 7315234859) (lf 1558297154224275482) (lf 3391803) (lf 131956025983066))) (node (node (lf 1188959098322862084) (lf 103916399665325) (lf 1071984270166769830) (lf 3539327)) (node (lf 5838725143) (lf 98531217785703672605851654) (lf 140203773452463) (lf 17046683655)) (node (lf 2885984291) (lf 101553901283135817486237712) (lf 141304224751857) (lf 15302295652)) (node (lf 8707709976289488486564) (lf 139103053717709) (lf 3244363) (lf 2031850))) (node (node (lf 385041) (lf 8523341871) (lf 16040943787) (lf 14362001413)) (node (lf 50031738724379) (lf 120410416439491) (lf 141303419314385) (lf 14630469649)) (node (lf 125906229469349) (lf 1531270608053633044) (lf 3547567) (lf 138550948364346)) (node (lf 16040583343) (lf 69825364418591) (lf 3359067) (lf 16040583343))) (node (node (lf 401425) (lf 1597507) (lf 132507057873101) (lf 17046683653)) (node (lf 1946378261) (lf 14027432133) (lf 2072701) (lf 1376408)) (node (lf 1044931881915957384) (lf 12617996332616565440534) (lf 3195157) (lf 15705210964)) (node (lf 103915996881045) (lf 193520355377184) (lf 3506535) (lf 103915996881045))))) (node (node (node (node (lf 548883) (lf 103366241058964) (lf 1876163) (lf 3375473)) (node (lf 1712273) (lf 13624713411) (lf 139104396091621) (lf 1245319)) (node (lf 12684861595) (lf 15906611405) (lf 141304224653533) (lf 14362542166)) (node (lf 129204361732267) (lf 118761685827734) (lf 3244315) (lf 119861129461846))) (node (node (lf 1351813) (lf 104466222637210) (lf 15906676901) (lf 3416479)) (node (lf 117110136283283) (lf 954875284410613892) (lf 140203907735787) (lf 15301927012)) (node (lf 12819095703) (lf 16040714443) (lf 141304358887615) (lf 15436415078)) (node (lf 7315365933) (lf 122610245001371) (lf 3522881) (lf 15705342052))) (node (node (lf 630801) (lf 139100905971885) (lf 132506789388457) (lf 1245317)) (node (lf 118208171532435) (lf 1477224663142154308) (lf 9372026984762097385646) (lf 1376401)) (node (lf 1351843) (lf 6107603027) (lf 3162371) (lf 16912908412)) (node (lf 4228243495) (lf 1826911) (lf 3342673) (lf 139654083887216))) (node (node (lf 1433745) (lf 8523341855) (lf 68727060930661) (lf 15301910628)) (node (lf 102814874558611) (lf 1679437) (lf 9445818464107209818288) (lf 15436226662)) (node (lf 56628003266595) (lf 121510330671253) (lf 3244301) (lf 15301640264)) (node (lf 11216124826914795126800) (lf 140202699612319) (lf 3440993) (lf 11216124826914795126800)))) (node (node (node (lf 1597575) (lf 1396149972701069334) (lf 1892515) (lf 3482023)) (node (lf 5570207763) (lf 1663171) (lf 139104127590573) (lf 1474695)) (node (lf 12684861589) (lf 6376005711) (lf 140754468831420) (lf 1917080)) (node (lf 102816082649251) (lf 136903762043033) (lf 3227941) (lf 131955757547606))) (node (node (lf 319495) (lf 1548349) (lf 1892455) (lf 3539325)) (node (lf 117110136348821) (lf 1630279) (lf 132507192058031) (lf 1917063)) (node (lf 1318945) (lf 8781650092566125297862) (lf 140754603065534) (lf 16912810108)) (node (lf 15906218155) (lf 120960977551514) (lf 3342663) (lf 139653278580836))) (node (node (lf 1417361) (lf 1135011022429913244) (lf 1080992019110461608) (lf 1474693)) (node (lf 119307280507017) (lf 1477224663142137864) (lf 1657386792662171696) (lf 12483436602)) (node (lf 1351717) (lf 5839151171) (lf 3227907) (lf 117660227125306)) (node (lf 12819243183) (lf 6376087583) (lf 3473749) (lf 12819243183))) (node (node (lf 1695879) (lf 139650796044462) (lf 68727060930605) (lf 1917061)) (node (lf 120407194820755) (lf 5436448837) (lf 24830951474) (lf 16107315312)) (node (lf 127005338443943) (lf 120960574849172) (lf 3162383) (lf 2031688)) (node (lf 797232803100295312) (lf 1004422578034032798) (lf 3391845) (lf 797232803100295312)))) (node (node (node (lf 873787397950718084) (lf 11584834534455803985946) (lf 1876069) (lf 3473779)) (node (lf 10403111059) (lf 55531042021443) (lf 9298226494919463764140) (lf 1105992)) (node (lf 2080595991) (lf 6375989319) (lf 69826438225983) (lf 17046896766)) (node (lf 1053937981860438178) (lf 136354006204568) (lf 3424567) (lf 125358956118106))) (node (node (lf 1368199) (lf 68723570860061) (lf 16040927463) (lf 3441023)) (node (lf 7822230220957885309060) (lf 56630687883331) (lf 140203773485263) (lf 2031751)) (node (lf 88521156264080) (lf 5436448841) (lf 141304359002361) (lf 14228553812)) (node (lf 12684992677) (lf 121510733455517) (lf 3457353) (lf 138553901154406))) (node (node (lf 1679533) (lf 516155) (lf 15906726059) (lf 1089608)) (node (lf 972861642219094152) (lf 129206509478091) (lf 141303419363561) (lf 14228267092)) (node (lf 99517145063587) (lf 1744981) (lf 3449251) (lf 15704997946)) (node (lf 16040452267) (lf 8523603999) (lf 3424599) (lf 16040452267))) (node (node (lf 927837191354318982) (lf 4228259873) (lf 13429788193594314162220) (lf 2031749)) (node (lf 981871590655615122) (lf 13758980293) (lf 17181909208) (lf 16912621692)) (node (lf 792726454291169416) (lf 1540282755446358038) (lf 3293455) (lf 119860995244116)) (node (lf 417811) (lf 6376005665) (lf 3408231) (lf 417811)))) (node (node (node (lf 303109) (lf 105016045559963) (lf 1603340847750348836) (lf 3187075)) (node (lf 99516071190675) (lf 55531042086981) (lf 62129856897103) (lf 14362402902)) (node (lf 12819112095) (lf 14966989007) (lf 1720444884026638398) (lf 14228455508)) (node (lf 3288703013) (lf 1558297154224209946) (lf 3440955) (lf 16644784218))) (node (node (lf 684626317392527492) (lf 103916399665309) (lf 136904835916005) (lf 1105925)) (node (lf 10256777031044682629126) (lf 963883583311200390) (lf 9372026984762366017742) (lf 17046757502)) (node (lf 3422855203) (lf 114912791199888) (lf 141304291885304) (lf 15436513382)) (node (lf 1433647) (lf 139103053717661) (lf 3260747) (lf 16913350780))) (node (node (lf 647185) (lf 8523341855) (lf 131407411765419) (lf 14362386518)) (node (lf 50031738740763) (lf 129207314800843) (lf 141303419314353) (lf 14630920282)) (node (lf 125906229502117) (lf 1531270608053633044) (lf 3383707) (lf 139650460008506)) (node (lf 8781505959783715651750) (lf 122610245099727) (lf 3391835) (lf 8781505959783715651750))) (node (node (lf 663569) (lf 4765294659) (lf 132507057873069) (lf 17046741118)) (node (lf 4093878299) (lf 14832771277) (lf 25502392428) (lf 1474712)) (node (lf 1044931881915941000) (lf 122610110881991) (lf 3277077) (lf 131955623329876)) (node (lf 12617949348) (lf 193520355377184) (lf 3539303) (lf 12617949348))))) (node (node (node (node (lf 9518817198302440767492) (lf 516119) (lf 1876131) (lf 3408241)) (node (lf 1204243) (lf 1614019) (lf 139104396091597) (lf 1376263)) (node (lf 14832345243) (lf 8707854109071898132676) (lf 141304224653501) (lf 14630977626)) (node (lf 102815948431523) (lf 122060220711062) (lf 3277083) (lf 125358687682646))) (node (node (lf 1613957) (lf 855787295844155546) (lf 128108474179749) (lf 3441021)) (node (lf 99516339658901) (lf 1026932878448541828) (lf 132507192090831) (lf 15435874311)) (node (lf 14966579351) (lf 14966972615) (lf 141304358756543) (lf 1917096)) (node (lf 11879686315) (lf 122060556427466) (lf 3547567) (lf 131956697071716))) (node (node (lf 630813) (lf 139100905971869) (lf 136904835899561) (lf 1376261)) (node (lf 711652314142883974) (lf 12101424440460528091144) (lf 9372022478413690945710) (lf 1474577)) (node (lf 11476983971) (lf 5704933443) (lf 3187075) (lf 17047126142)) (node (lf 7449600047) (lf 6376087639) (lf 3375445) (lf 16913465468))) (node (node (lf 1695889) (lf 140200551866543) (lf 62129722662989) (lf 15435874309)) (node (lf 120407060603027) (lf 5436448843) (lf 9445818464106941382832) (lf 1916945)) (node (lf 6912532515) (lf 120960776315076) (lf 3260685) (lf 15435874376)) (node (lf 132503030849709) (lf 140202699579599) (lf 3490145) (lf 132503030849709)))) (node (node (node (lf 1335443) (lf 1531963) (lf 1925315) (lf 3359091)) (node (lf 1812127763) (lf 1613893) (lf 9298240007368016167116) (lf 12482723847)) (node (lf 14832345237) (lf 7449747535) (lf 140754468700348) (lf 16107372656)) (node (lf 129205167055019) (lf 136903762026649) (lf 3162411) (lf 16644751446))) (node (node (lf 581639) (lf 4094124061) (lf 196819964190790) (lf 3359103)) (node (lf 6641530511650192507012) (lf 47833655337027) (lf 140203907735759) (lf 16107044871)) (node (lf 270367) (lf 1712209) (lf 140754602934462) (lf 17047027838)) (node (lf 11879686309) (lf 122060489179290) (lf 3375433) (lf 15705358438))) (node (node (lf 1679505) (lf 1135011022429847708) (lf 1117020816129425576) (lf 12482723845)) (node (lf 119307280490633) (lf 1663051) (lf 1657386792661942320) (lf 589841)) (node (lf 55528357404707) (lf 5839151123) (lf 3326211) (lf 119859250413626)) (node (lf 16040468655) (lf 8523604055) (lf 3490133) (lf 16040468655))) (node (node (lf 1433759) (lf 139650796044446) (lf 68726792429645) (lf 16107044869)) (node (lf 120409073901723) (lf 7315529805) (lf 141303956185305) (lf 2031633)) (node (lf 1035923583015338118) (lf 1761367) (lf 3211535) (lf 16912449608)) (node (lf 1080961229026328720) (lf 1144036915530088606) (lf 3424613) (lf 1080961229026328720)))) (node (node (node (lf 1089541) (lf 11584825526706189451290) (lf 195720318328900) (lf 3506547)) (node (lf 84672462880915) (lf 46734412161093) (lf 9298240007367613317292) (lf 14227767303)) (node (lf 6375596059) (lf 7449731143) (lf 210015244632158) (lf 1474728)) (node (lf 1417261) (lf 1794139) (lf 3522871) (lf 126458467762266))) (node (node (lf 1630343) (lf 8389107757) (lf 15638257863) (lf 3473791)) (node (lf 1237015) (lf 56630687948871) (lf 140203773485231) (lf 16912449543)) (node (lf 1335331) (lf 7583965261) (lf 141304359002353) (lf 14362771542)) (node (lf 15906218149) (lf 139103053766861) (lf 3490121) (lf 139653412798566))) (node (node (lf 918828892453732484) (lf 8523341883) (lf 130307900137643) (lf 14227767301)) (node (lf 972865490711117960) (lf 120410282221763) (lf 141303419347177) (lf 14362001425)) (node (lf 99517413499043) (lf 186922681647172) (lf 3482023) (lf 131953878499386)) (node (lf 12819226791) (lf 69825364451415) (lf 3473751) (lf 12819226791))) (node (node (lf 139273) (lf 401441) (lf 132507057873125) (lf 16912449541)) (node (lf 1286173) (lf 14832738507) (lf 16712007896) (lf 17046683665)) (node (lf 1044931881915957412) (lf 1540278906820018198) (lf 3326223) (lf 125358553464916)) (node (lf 3959840803) (lf 23623090256) (lf 3424615) (lf 3959840803)))) (node (node (node (lf 565253) (lf 103916399583387) (lf 1603340847750348836) (lf 3219847)) (node (lf 117108257235091) (lf 97926681079912863791333380) (lf 62129856897071) (lf 14630469639)) (node (lf 10671579287) (lf 16040730831) (lf 1720444884026638398) (lf 14362673238)) (node (lf 7315267629) (lf 1558295504352788506) (lf 3506491) (lf 138553095848026))) (node (node (lf 756683911430455428) (lf 139100906021045) (lf 136905372803303) (lf 1089553)) (node (lf 87421443301523) (lf 1035941177349128326) (lf 9372026984762366017710) (lf 1245201)) (node (lf 3422871587) (lf 131955422773392) (lf 141304291885296) (lf 1917108)) (node (lf 3288719399) (lf 995415378645057692) (lf 3342667) (lf 17047568510))) (node (node (lf 385055) (lf 8523341883) (lf 15772246187) (lf 14630469637)) (node (lf 10404224882845128286226) (lf 129207314768067) (lf 9445818464107210014928) (lf 15301640209)) (node (lf 8412490009117514285188) (lf 186922681532436) (lf 3227913) (lf 14227767368)) (node (lf 1450033) (lf 140202699612375) (lf 3318163) (lf 1450033))) (node (node (lf 1187977) (lf 5033730115) (lf 139104127639781) (lf 1105937)) (node (lf 2214830101) (lf 15906513101) (lf 208915598770236) (lf 12483493946)) (node (lf 1400875) (lf 122610110881943) (lf 3227927) (lf 16644735060)) (node (lf 12617949332) (lf 23622975520) (lf 3309933) (lf 12617949332))))) (node (node (node (node (lf 1204359) (lf 319511) (lf 1925351) (lf 3441009)) (node (lf 1812111379) (lf 13624729795) (lf 139104396091565) (lf 1376391)) (node (lf 10805813397) (lf 5436465227) (lf 141304224522429) (lf 15302066276)) (node (lf 129204227498147) (lf 136903762043093) (lf 3424547) (lf 126458199326806))) (node (node (lf 73735) (lf 103366643761306) (lf 130307497435301) (lf 3473789)) (node (lf 117108525703317) (lf 1026937276495052932) (lf 132507192090799) (lf 15436144742)) (node (lf 14966841503) (lf 16040714439) (lf 140203773386943) (lf 16107503728)) (node (lf 11611234469) (lf 122060556427418) (lf 3342661) (lf 16644866148))) (node (node (lf 9887797121271134814212) (lf 851282596235411612) (lf 136905372803241) (lf 1376389)) (node (lf 963857191877664902) (lf 1477220814650114056) (lf 1974385) (lf 1474705)) (node (lf 1368227) (lf 5704933395) (lf 3195139) (lf 12482838586)) (node (lf 11879702699) (lf 6376087631) (lf 3391829) (lf 17047683198))) (node (node (lf 1302663) (lf 140200551866527) (lf 62129722662957) (lf 15436128358)) (node (lf 120409073885339) (lf 5167996997) (lf 9445818463007429755056) (lf 1917073)) (node (lf 6912598055) (lf 120960776315028) (lf 3293453) (lf 1917000)) (node (lf 132503030849705) (lf 140202699579551) (lf 3514795) (lf 132503030849705)))) (node (node (node (lf 1597587) (lf 11584834534455804051498) (lf 1925283) (lf 3391859)) (node (lf 10134659219) (lf 46734143692867) (lf 9298240007368016167084) (lf 12483354682)) (node (lf 14832607389) (lf 5302214727) (lf 139104060407996) (lf 2031768)) (node (lf 129205167022243) (lf 119311374647448) (lf 3195179) (lf 138552827412566))) (node (node (lf 1122439) (lf 8389107771) (lf 196819964190758) (lf 3383707)) (node (lf 7822122132367603810436) (lf 56630151028807) (lf 140203907735727) (lf 16107233392)) (node (lf 270365) (lf 5436465225) (lf 1153061708313116862) (lf 12483723322)) (node (lf 12685025453) (lf 121510733455565) (lf 3408201) (lf 131956831289446))) (node (node (lf 1417373) (lf 1135011022027194524) (lf 16040960235) (lf 12483338298)) (node (lf 720660063086346376) (lf 1486230763086635074) (lf 1657386792527724592) (lf 1187912)) (node (lf 1315075282931302404) (lf 6107586627) (lf 3350935) (lf 125356808634426)) (node (lf 11745452199) (lf 6376054815) (lf 3359063) (lf 11745452199))) (node (node (lf 1695903) (lf 139650795946142) (lf 68726792429613) (lf 16107217008)) (node (lf 120409073868947) (lf 7315497029) (lf 140754200363224) (lf 2031761)) (node (lf 128104447402149) (lf 52232641372183) (lf 3244303) (lf 17046683720)) (node (lf 483379) (lf 1144036915530023070) (lf 3457381) (lf 483379)))) (node (node (node (lf 73733) (lf 11584834533905444192282) (lf 195720318328868) (lf 3252619)) (node (lf 1220629) (lf 55530505183301) (lf 1957999) (lf 14228185172)) (node (lf 6375858207) (lf 7449862223) (lf 210015244632126) (lf 12483625018)) (node (lf 3020251173) (lf 1558297154224275530) (lf 3359035) (lf 15705260122))) (node (node (lf 1122313) (lf 8389107741) (lf 131407277777095) (lf 3506559)) (node (lf 5838659603) (lf 98530627489893313900199942) (lf 140203773452495) (lf 16912539772)) (node (lf 2617548835) (lf 7583965257) (lf 141304358969585) (lf 14631207002)) (node (lf 15906349229) (lf 139103053766813) (lf 3162443) (lf 16108044400))) (node (node (lf 253969) (lf 1040447) (lf 16040943819) (lf 14228168788)) (node (lf 1269787) (lf 129207314784459) (lf 132507057856721) (lf 14362484822)) (node (lf 99517413531813) (lf 186922681647124) (lf 3514795) (lf 16644522042)) (node (lf 16040452263) (lf 69825364418639) (lf 3490135) (lf 16040452263))) (node (node (lf 270353) (lf 1441185969645944864) (lf 139104396091627) (lf 16912523388)) (node (lf 2214830107) (lf 15906480331) (lf 140754200363224) (lf 17046839422)) (node (lf 1044928033423917192) (lf 1540282755446259734) (lf 3178773) (lf 126458065109076)) (node (lf 3959840787) (lf 23623090208) (lf 3457383) (lf 3959840787)))) (node (node (node (lf 1122437) (lf 105015911211163) (lf 15638241477) (lf 3375485)) (node (lf 99516339626131) (lf 117111747289283) (lf 69826438291535) (lf 14630838362)) (node (lf 12819095707) (lf 13893198023) (lf 1720444884026638398) (lf 14631108698)) (node (lf 4094009381) (lf 122610379350219) (lf 3522875) (lf 139652607492186))) (node (node (lf 237585) (lf 139100906021037) (lf 136904835915945) (lf 1187973)) (node (lf 118207768879251) (lf 1035945575395639430) (lf 8855513644349823500462) (lf 1245329)) (node (lf 10699336765825203077155) (lf 131955422757008) (lf 141304291852528) (lf 16107602032)) (node (lf 4228259887) (lf 1135028616763637916) (lf 3178833) (lf 16644964464))) (node (node (lf 9961593105864873607174) (lf 69823216705583) (lf 1071986469458493610) (lf 14630821978)) (node (lf 10404368998033204142098) (lf 981897982156300482) (lf 9445818464107210014896) (lf 15302008932)) (node (lf 8412526040113556504708) (lf 121510599237781) (lf 3178765) (lf 14362001480)) (node (lf 7583703087) (lf 122610245099679) (lf 3375457) (lf 7583703087))) (node (node (lf 1319057) (lf 5033746499) (lf 139104127639757) (lf 1187975)) (node (lf 4093878293) (lf 14832738501) (lf 25502392380) (lf 1245256)) (node (lf 1342097980676988962) (lf 122060287959238) (lf 3162395) (lf 138552693194836)) (node (lf 12148048020) (lf 1892581) (lf 3342701) (lf 12148048020))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154433f804b0c7e150437387e701de0eb422e8227049e241c35f4809801e03bc450445b8aa2116c3738621894614c222dc45b0aa2018c030804b009214c41108223101203cc0068620901303bc404445b8a0e1544032804d00920efc37785370a62202400780ef075a08a422d82e090130194031867f0c7e20243f384be8c4311640c945518c421bac47d88e111ba0f0c0328061116e14941f583a10de6235c2a885e0920f01fc03e838d11dd22de45b89070ddd173e0a584168ab7173c2ad861f09fd23d647a8430920f13cc481c38d0d7d23c646086de8c43238448185370ddd15462a8862111e1240e47086ef11fa240a482c5530bbd240e04180810d861392480c5f10ab6187c27d48ff8aa2188427d48fd89461b9a47dc8dd116e019403083b107d523e624c851491eb204c30f48dd91ba238647083c300ca01841f783a111e923de264862d0c0718bc30148f58de623ce37b806300c209bc43e862d0ab6187c478c4ff045608bc11186ca91df02a406a48ed8bde13fa475c6e7080e1b8a474c3f711cf13fc472c8330bc1238645b806500c20ec41f748dd809201341ee83bf116e1bbc299882e91b3028c10048b7809a012445b88d907ba0ef246cc8cd11b21bac37388e111b9238e22c822891c31bbc361c4470d85237e1c584f291bb11dc041808109ce14e437748db84ae147246cc6f707861b3c46a88cb9196177a46bc6cf11ab0cdc1fa45938c32164a469c63311a318642fa48cf8c6e209c1aa48cd809a01241e048b780ca018445b83f09197156c316887c916f013402488b7078123260b2842e918f033c1c748c585620cdc1b888c38b9e156c2ef83f4916f0f0c45b48c188021b9a45fc00d001e104245ec5d10c46183a45bc6ef0a6622dc45dc4070dcd22de45b88b989e2111436148b78dc61b4c36b86df116b1b3c3f7c34105620a641b887ef06a922ae45586e691671f9c37348098cfe18fc2048808916308ac27f47ed8fda228a457c5cf0ab6177c1fb48ad847a09a2455c0830102128c23b84e291530d041aa486390c6105a453c4970a5122961e686f691470d041ab48a185c20eb244fc5350a15168e29a85088ab315642d1489d879a145244dc5010fa31f442f64899866e132244bc337099d225614b8414912710f4448c53909e1151e30e8546911f04bc2b0c56100bd223615883370992180c3f1c62f0fc5157e2af80468a8b0f0c1e4854491170a6420a4545874a1b6a2a1c5450a8522261588370910f18a441383568b6f0a6420a882106a9146e12a851a8553186c2db424b85060bcc15442498496013c12448858a1a142c1dd884c9107187c2ad862d0fb5220640282de85470bfc151484f85fe0aa23f5c3b70fd5209611581fc8b67182c2d9455584ae145a162c671058a190427884f3003a005c1c6838b0caa194432c8555107d191627d85ef9036187a2d7c38b09e90b1633885af058a081c3228445087e198433286510562218443a84308b5f196433882c509da02d432284450cc2209432842c58c8213d41c582c50cb115562e385cb0aa215542d785ef109e0b2a43fc4a3101521be1e6887c909f21bc427487d84ae146243dc3cd10b221e640b837090ef18642e947ed8fde0dc22a9c62f0b9d0dbe19b85c90aa60fd2162c641003a005c3f686790a6e19b427a838d0caa194441f83370b8e15442d785e1058a0dbc1fa47ed8c82095c27a838d0caa20fc3f6885890eb204c2f4486f888221ba439c4470a790c36158842c86170c2c1864575803a00641ae454f80be153c2ba4871866e0fea437c8610cc121b62e386230bc121ae14082bc90d308f4287486781de08a2432c49f0a29218e40d85e89047208c4084861803a006c20c484d890a213242fc7d10b91217624c842c90b712642174859879a146242bc3e510ab12dc29448538a2a206c2ef48298a5620a429645cd83aa01ca2a9c5530bc5155e2e684ff0aae18a23f6c7ed0c59214621e84ee861b0c3428a484f866e19b22f5c6230bd5213624380548aff186c2bf484b8a320c5c28b456d80be037c2b685818c3a1602424c463082d211e1b883150a2921162ad862d0a31210e11e8222907f007400c883e90830a8402a483f86820d6241ec22f09fd20ee1ed883985b60eb241bc48b00a920d6254852a9067188c3104831870e13d2417c38709e5205600e8019102920b61e1851890570b741d6482987ce12bc03948278aae1732412c01d0036005c20c85eb0aa216bc16382ab0705208e1ac88218bde182c2e5481f8b5e207631185c6903718bc316481987ba0e122cbc55b0b2d16d62ab85b4902f174c30c86328b53185c2d4481586860d62409c62f0be1204614c8418900b0bd4402480f870e0e02406c32703b201ca405c5370a5120262058012900f0bdc1d5480585ee1422401c4ad0a6a14a2400c0b9016e1f623ffc60b0bed1ff604b83568ff7099c1f385308ff3088c3fbc127074d1fd607783a68fe715542f747f185320d523f7c5cf0fdb156c2e247eb876a01523f4c2410fc115862b68549808e15242b045438a8600123f3c40d081e004a3f2c005008e150c30d855e8fc717c421647e1890211fc02a47df85b61f761f083a48fb7097428b47d982ca059c3ebc00500be151c30e856c8fab15b402f47d389f61f462a986248f9f028c1b447cd82a607fa3e5c0a906d1) (ReplayFast.packedGroup 6 0x19c0094035806a004a019c033002500be01780128b4318ec009406b80d6004a018c0310025011e2d08046800b1684002405f8bba017a2b2c6010ac91536300854c8b7718042dd454b8c2e152a2c5c6170b1515f630b857c8abb185c2ae458f8c3a163a2bcc61d0af1163630d858c8ae718642b9413f8c3204fa2ecc6230c1d175e31185da8b33188c2cc45718c5e15c22d2c62f0bb1167e2d2859e8b0f179c2eb44eb8c2a13aa2b9c61109d515c630684ea8ad3184c275413f8b0e04fa02fc57300bd15962b8805e808f15a402345638ac6011a2a6c565008d00162a680048a97152c002480188c622ca3ecc02910010ce601587d8817700a405d41e380f2078a0a7c01b029d0ade01682b6857300b415c429d803a0a7201cc0170071026603d83388033006404c486b834e24ea427c08112a10bf604182fc854700d44354025804a0a8a19fc025109d0cf6041833c857700d415d42bf806a0afa15ec03505790a9e01282a6807b00bc01e433b81060cfa0f5c083067502b601080ac815f008405740b1804202c2099c08103d501fe03f8132807700bc01d480d806a2032062c0310189031e01880c6819300c406440b3804202ca0f6c08103d904c603f813082db00cc0b642a5804a0a920afc02302bd0576011815c8c5b0bcc316424b804a092a4aac15302ae064a4a9c1f1029e105a4a8c1a503d9253e08783c1129b014c127431d89be0c74273494b85b60caa22ac455075525260908222928f11e423d8054928b1f842854943831208822b5c56b00bd25060d5819284c7098c49fc3d30a31159e02385dd0acd24f622284f48a8f151c002489d8932227249dc14102bd24e62f784fc926f069c1104935896214c2499c18f044124c61e1837e92570f74298492983ba246e0b0817292271114278490188c62402301c4c90be3180c2f8490386921dca480c4cb09fa123e4198604891b1234029848e91fb07bc12e821091f30144027849091ef0ec428688cd874e0e940db8103100a0152136c123024e203a135c26d00da09aa45cc8f70fb522de1dd83b900a922ae0288053048d21d60ff81fb021602ba428c22f0ea50bf617e833a85f70bec03380690d162144456889f08ee1aaa428c2fb0a6e14ac25186aa9053111c27842fb917222ac29b8829117214dc4558851095e072c45b84470a6e22ac45c8851095e072c45b82fb10ea138a307c60f09d521d623b872490a322ac45c807307ce048c45c8875117222ac29b84a91226214421e852b07ce0dec21c85cd8066173245ec4af04ca14aa45cc3e510051fc61a187f0916f137c27284850675135e1c3836685f7135c19d82fb0a1122ae29b88aa916b1acc0394875916e0e12410c103075515ae30d856a8c5b0a0c17045f5885a21d420a45e58042042c42645c789d622f41b84551804200941b5448386aa208420c445b85320b0c40f83548093116c2fa85e500920ec43698341090617cc31185c70c5a1b7c1aa82990d9d120e24186eb08b617d4299855111761b8c49589308c5b14cc45c45f58092120c2fa862d0c5e177c48d86ce8beb012445d86e309061bdc1e688f90dd5131629985288907116c29c88ab0bca116c1d886d309061b7c02488bb0dc61bdc1e688b488b72334481845b0dd6233445d80490aa217d422084c50dee1f9e29b84ee898b116c3758551009222ec46685f50882020c040806300ca144449484e1080213122fac6f30dc61b3c15887e7085a17d430c8633113a1bdc47e880a8fcf125c40586f70dce0f343f348f38c3e18bc316886e8fcf202c31f867f009a1f9c20682a506d20244479445b91761b8c2a8806300c2240424b849908b624aa480c04911761b8c36782b1120223c2498c049125f0c3436749018de6118c45d86e3120210b2496c2b10d9d116e22d86f69257125c24c85290ded24a623a86e688b7116c29845c98c3217241aa492388c6248a493c85f06a9249630c85c892470a641aa87d38fa61722490c4c9123b23fc302491b8dd61bdc1e688d4916713ec3e884168bdb18642f640498dae1bbc024843787161afa024c0490dde22cc29986d70aa2019433f852906fe13bc21b88b691671bdc2a886d70dde01241bf82ab04ae22cc29c86eb09ea10d448d89170dc617de2fb8634916713cc377404991661bbc36b8049009a0e1c1e048b38bca154436b8381119a18fc33f891d017e22ca48ec38100c218fc33f8065009a031404783690702003c48e84010549247e22e83ac8b6318642d845958b4a165248ec00f0126228222dc45b04d1246e48b8516923311741144917893223aa445c4b10a51182e231888a8bef182c2fb842c922b094428b45e58bca1bba489c535095214a2488c2b1121b0dc4216890b8ffe175245bc289057917962f288b709e5179648588b70aa214cc29c86f70dd6179448686d6921f217446985188bcb242c36d85330dee0f2429c86eb0d9e0cdc1fa85e50bce18dc437490d84ae0dfc27a82ab0db60f2428c86330c3217d442e84350dc5242e024804d077d174e30c85d306e124261a48888920f18d426686098c16182247dc2b111c30cdc16148dd86920f1446244838906020c04085390882139a46bc499056221e428a456f8ade017a45bc049009a0ef448186ee8a47179c2f2445b809a01241df845b0a46154445b880b0ddd22de024804d0782)) (q (ReplayFast.packedGroup 6 0x26fc1d34a058d7e002400580070c1d0cd619a89f89283103c0b645fd83c2158213dc27b0bf900860108940936700844d94837804220da4a2c02112892106010884090430084410496f804225ba47bc02111ed01a601080688c8f008432340678042019a018c021006101ae010806a8067008401946578042195a01ac021006922de01088b6928f00844a34875804221d2442c02111092136010884c8fd700843f54055804201523f0c0210fc11fa601087e8844b043c082822494070c041524a0185e60b7a4ffc1af03d927f60d3819093f7041407943d9821a07f212dc3d904b614724fcc3cd07e927de29a852a93eb0ac44f9c349078a0dc24f8c117002527be1a483d506e527b61ea851893d70d241e2837293d312cc1f0853093cf14c4269852c93cb07cc1a385d88c9708f410040218042192a4f1c34306ad278649288a893bf18cc43749dd894615024c9c38906d100e64c9803893b7076413749d9831a099411449d7823203224eac43f09e9274e149854a93a311b427d49cf857a0e124e6c3e30a5924fe1f183a484c3098449f49cb825a0fda4e4c3c511a9271e05a812b019d271614c83370fb622e431984670bda23442b98419119216264ac8589029d030606a80d3018204c24e1c0d501a6046409848c5868223124cdc99b11a927062318012937f0c841d549af815207f2249c051009e124a485c90b08611f5e15982b50fad2506121824500a917c607383aa8b5722a43c0431384a61d6a15bc223035208a2138c223044e07444a041c3935e10520dfc5eb0c09045e23184990be2145c08b842d0be62344419860709fa09c4265411788c6247424c85f10a2a0c4c0e1802d0a2e06fc08b84631346153c2d582b7137b10544ddc7f30c4e13ea15bc31304f60f3415b45f188c619120e1c49908c62264231891c837f126423181c3037e216c2f884ca9373047406249b7881226d6205861490830d9c1b4810f108126ce004800b006126c61c18325054526be1468364935b0d0c1cc456788c61322238c56708e126ae30f85a5072d167e2cf862a93530d0438d428185020a924d3c8d10619269630484c8934701ec03c84cc906f122441b49a1805a00a41ba45c3808e170a4bfc25512fe14624cfc43d09e9267611984fe9337239427d4999880e1cea4cbc4670995265614182f30549264e2ae85629317262c161499186860d52156c2ad0bf9263e09783f6931b0ec41b34865866e1c622fbc49f055e17dc43245fd86960dc2238c5fd08e1262e2a985ac93130d041b84987879221f24c1c983074926160908094930704841d5498180720b224bfc5d30c61066611884fd0332083a178c2f103d525f636380070016002430845d3906620f2172c6330562174a089c2e507e90236089808d01bd25ee1c684f292f300242f34977801218620cbc599042105fe09c819702fd25d61c3838d0e0525ce2c280de908f15cc31243d787ae211a43cc3d710f221924b2c3d112c925c639f84990e7525be286850b09161faa163c299058d25b61e6896292d70d141a3854692d310043dd496786821e424b2c30b07e9258e1a0837292c30d042b948f78016001c01948cd88ca0cd4264456d81f207042b648218a1a233428445518762143428481b70aa223dc410847d09120154081810b07560dac4afc3210c5920861d8850d0a1206dc2a888f71042042c02a8805075602443294821836e0ec42a8836b06020a9402a8283104125760f783c90c9e0d0c33b46398b3e18e24adc4990fb5172614c85c892b30d141a3854292af235438c495188e6011c2ff493b870e13ba46bc6e10d4a1582459c4010f710cce19983f490d70d441a780db0fad214e1fa884f8f6e0cdc3b346db90da0d5235dc4010e791ade20087968d6710043c446af8932214c46a46ab8682235a353c8170a291a8e2a985df11a91a4e12a869284bf098412f85608d3f10f4278469b8c661a5e0f785728d2719dc42c468f80f601dc1fd45bb8b0a16ec167468b8f0a0f143c946878db6002c00380090bb51a0e2b885c48cff07bc2ec467b87ea177c40d864e8cef17643184673805a0c3c15c80050b5519be14c875e8cd70a6c1aa45b9859e152c2dc46678e6e0f1439a45798faa15e400c466386920dca32fc65f07920f343c1465f8f220f143cf465b8306117a32bc03500620e0a329c12101e1190e32187b68c9f097428c43ed8652130c011c06d07e10086011802103fd0fa61f6806f07d1191e035806707e101f60a181fa807b01f401e464388c61e8a31fc369021a0d9231ec00d014618ee0ff81fd03660572317c2dd05ae0e7c1528364802719bc00946238cb618ea30ec6570c5d186e33b86228c3319cc30e46178cf6186a30ac66b0c31184e32986168c23192c30a460f8c86184a306c6670c211806331860e8bcf191c30645dd8c9e18022edc65f0bcd168631f85dc805f18f42ed401f803e00ba00ac0150b4119f6011886a80e7071c427403d803e00f201dc01f007500e603a80270071002e0058072801300240394007800e01ca009c6af002518ee34d80128c5f1a5c00946238d6e004a30ec6b30025186e35d80128c331aac00946178d26004a30ac68b0025184e34180128c231a9c009460f8d46004a306c6870025180634780128bcf1a7c00945dd8cfe004a2edc67d002501a6034801280cf) (q (ReplayFast.packedGroup 6 0x1802524c23b149107560ea826e956b047404980c895670ffc1c18381064a019254dc00915352ac612184870a1526fe4df862d07552abe4df83ab0c5a0daa556c8a906aa0d0c3c1416982a605a2555c1f70ae12aa604b80d48187030c1c243898712264c054836705fe22dc0108aa782ae080a01cc12f00712a961c48a18932702a44c94aa38a6a2a22493c299124d167e2cf821093ef12bc4fb40ad86d218fc0564aa18016185254ec4dd15392a7e0e584e2953b049c19481d91537001c005861689bb0ca409381d9001106c627284dd036204ca54cc58b0ac52a5e00580070012188a0f6c17902ee06b40f648259066209427f4a95894e079c2704a938682171a548c4db09aa06e2547c3a7074a039c16b8054951b0e1c1bf4a8b847e250a544c885090a1f9628585090772008236dc2990db628c2118c217042607d40fb823304621f92543c15303f52a162868509090b12140104a83897214aa540c227023e03ca53fc50f14fb090411f805494f71bbc3c54a798b3223f253bc1850441284625284a7000d01260248a10942b012450a4a0d80922832010c049004120de0248836928b01244a2484180922102410c049104125be024896e8aa301242a8400980920022003c049000d002e024800a916f012445b49478092251a2f2c0490bc922160248884909b012442647eb80921faa01dc04900752036024880c80ab012402a47e180921f823f4c0490fd127ee1138221023e27ea19cc345068e0ce253ac0490fae001c0058009006a10e2539c47708bd29c602483b3075e0152537c109135d057e0d9815e94c301240108a610a1525de024800b12ed22d602483e107c622d2536c3c30a5929ae180830306d529a612b87c28477012411d4a6783662996087824c94c706dc530c1b50405297e02480550fd60b541d249798092002c4bc4a5d891e132252dc32314b30eb440c83a514af04145014a55811e03124a4c1271291234e28e88d3085d1b7e24c86df10b5294e1d783aa932f07844cb45dd80920024003800b0bb9294622f840f149f07440c84a4d80920ed41db80211289282e0248a0b0a1122763ff8635113926160928984949712e42984a03823a280a523c127148d29260738226948f047c1d34a4582ca053a521c4ad0a5127864f0862480c30f343f783410c6618c431b892510ee20cc29188a911460dc427d84ff13f20a6c07f82b508de018218cc31905e1290612e81ef041528fe05e8066947b13ec2f7c5ef10f928ee08b873e82d305a40bb4a398a8a17bc3274a3783de28aa51ac1ef0e5d28ce17a82e094630f141fa4a2f88c628b61a08a2b908e13ea514c12304d1289e1d683a5020a03c2512c04f0781288e3aa84630e9d280e04980f091c30a6447049b38092001c4d949fd8216093a4dec3e5096614a24c5c34105620a6419b898b111126e60ec84be936f0124004800b000e186a47bc1cb02f1235e259878883af075c3ebc04911ed12f6024810100a912ee25d807109791b3e01687d68ccb199446b467384fe19ca18fc31f0d9d10862108a02925f05044fe492d812626e248bc407136d18360248009000e002c3064911813a02522e6c0490b9923de00488f684eb09d41fd488f825a223a478c377102e2162475c4451175230605481fe91770e3427a48a58682248a37bc3410b6d1bce0a0815c8ddf118c27d46eb8532012a373c09710491b8e2f584148dbf234c28e46d791da145a369c38d133d191632289868d9f0a1c15e46cb88ee1422363c87713bd1b0e11b84fe8d7f0a541aa45fd83be17f22e1c46b03c2132a2d0c33908610f5e2a9881b07ad151611784fc889f0b741d2443784ea225a024c0490ddd02060d0895080cb0a2415e406381de089a030c5c3013101362e080988097118c4de404991e20124031806100ca0134209804b0d7e1b9c207840d0b42028c4be404b8da61b3c02586eb0d860202041c3411221020645d86e300961bac21b86d70dce0d041588081092e128c452890c8103020c04084e108c216da025c413009201343638a1d00961b4c1b586e70146103c20685a08097012c3798463143e1b3a025c6c7098e104c024806300c2012c02685450a121434248844f047a1b2c37b82690a551b2e36380490a8a143411e86cb086e1b5c45d86e3122e1f6c31988d1125a21722a2c4370dae22ec37185330dee245c1e68a250c6623444974437886e151235fca1d06d5151602680490a8a1b4c1b2828511820a921f7c3ef07011516279804900ca230436f88eb0dd614dc37b86cf0a8a22ec37187ef0dae1b9c207840d0b420af435f48eb91821b7c2798a230d9e23ac50f81bf0de6126429986f6944b245c28a454580c60184032804d07860f3436b837f07020f242a282890d0e0b841d3840f01261682511c8c10dbe13cc024806300c2019423186f30dce14cc203840f081a1bdc37185a1122e288c42e87ff0c6a1f6c365851507860f243fa868694470aac49686d70d7f0e0c05f86be944303bc1d541bf866e0a6426481bf0829287e14c89bc943b0a141524a03850a280a50dc3490cee27b250cc0a906cd285e11e8220942b07ec11dc23904760152509c38706c92846181810f00a9283e11f850a941b143428482411099282e3f082450a1922562368894883b007400d841c941327940f8854a940f028c05580f2937f) (ReplayFast.packedGroup 6 0x2bd444dc89d0619050e0c882410426257c1d580e70286107c4a682a486c314dc45e424184260644125824115da29dc1b0424192be2be40a482208427194c0c8824b04821fd41d282131136115c298489b881e0bcc57f841f1601090649986530322103c44d8241047e142402a853309da0bcc51083ec913706442078919126608ac329828d15c226d4009861b164e1804231889b08292b860c8840f164124ce0c8824b0a1e24cc4a18a8e9267092c0c8893302862b844da8610964f11142f34ae195c2092c0c889331643107c4ca8a211603101c4f84ae18496064449989198ca611040c889951442050c0358069130625f2329c24b03221ee4329840f15c20e8e1d1891895c3288430c49b587c603bc4ec8afa926f103c4f846538f720644323c7f50ca5188e20f8b068beb2bd428a4361874a0e9c17980e700a9084e0c88a8f038708fc287416f82de076a0c7c18f0451050e0c8824b1642050c17f836314e208ec49b826a82872c840c8824b051a21a4109841f03860d841c384ed132a0a9458381ff1442260c029814302ba184c03486010c3601ac3118647087e111c306852b00260ac424b84630be9070e5908367014626d40e14425880e18520e1cb2106ce028c50c8191083e092c4ca82a5160e294c0e18ae1084a191a570c3db057a24b41c1442596422864207870a8387260c1b380a314320f843078869081e052458082210f762b5c11587a303861fcc3138ae084270644590821306c210944ca8a21164e26d620389b4964f11340ff81530c31194e2078618884b1094150826a8867101c54e421396420d9c05182130c310fb632b86468427103c3dc4191883e084c5908191087e1c544ca82a505fe10fc5858361081618ea0c8c2131642107c21983ed15fe2654028805305fe2c2c1c383a50756260c32983f1001a22fc03884a50321008e038802287db084c590841f08662654152805100a60bfc5858387074a0eac4c183ed0ca60fc40068a11117d06460c8845e96172c2c1b349f180d201ac03389f0964b045c3a749bf8f561f2402587c28c5b2c2c4df862d00de2b42219c21304962c9c21d8995054a0a9c17f8b0b06ce10cc5924b278496084c590841f132a0a94583805105fe294c1f183e11616194c5818367117e12d4592c4ed0a552c8e29188d50ecd2c8620f82a6903f1d1c3a887490eaa207c3a542e58ed61f1c3c68b1305ca216258ec83316392c7e3ab8883910620f258ec4ff163708bc3974b1990a21eea192c32505792c5e115809704012c5612a875096272af43e34b0590362c143de496792ce1e02575caeb0a29084e20f8212833b13340ce84c8903f0cdc15888a9103e0b0a588c7770ee222243ae4a999532053a587c40f15e7023c0184aeb948e12643278754948f193c3a849f1800e26dc306800913e22a6a508c45f00e20642109c2130f72101c22444c380da130a49fc0eb00cd18e60ab81fa867f06a410042138f7224fc19f85a3161e2bcc02882f3160e0eac4c1850f0786035c329822b1422117c0be87c70eae09743278639042524fe523893f0f722c3c579805100a60bcc1538b0707562c2c4c18653001a284422f819106ce01c40f38aea961b03ac5864b0f961e1ee2585c3a516160eaa587c407089924fe523893e961b103c033493f932a0a941d5893f15a22b6c0fe8740960b1e2458288589617048456849d781aa18f44eb80d2961309543a74b07932a0a9417f83a4960b09543a9433f87620cfa581c00701e12c0620881490012051c257852b09b6076a57fc44105492bce22182a495cb103c572494b87c212cc4a5451f801e0b7428f4af1821a043c1004ae983b214a2125c41f04952b9604a806695a720f43a74a9f83b22a7a125c24b15730bfc50e4a9d801600245724a4785fe0a92428c85109fd147e1d68105023e03c2125c41f049509ae11d820084972b4c1258aff15d22bcc1358ab9148e2bec1e18251132a2c0c24b8329153a002c3098b01080e183428f863311a20c345788a9695a72bfc574826b0a4e2b4a579caff04d60764569c9951605092e57f826b1572092c5698a21074a2bcc581832900160a9a581c45f043e0eaa580c0070c312bfe20f8a4704d209ac4ca8afc95bb1e9c3e387c515ba1ec257ec1d90cb62942576c7f515da0e9257dc0070642288257cca210c292bde04e836695eb1eb424c87b695430e141bf838b125909ae20f826b157226fc0778aed148e2a841378af3850a01a2550c2650fba2a82578c3870cad2bb6316828300d509ae5768509132a09ac1d24aeb95d6138c276853a95db26fc08f8ad1050a2bb2577c85115c12bb639e82a515b607f2575c2f903d52ba64ca83a495cf002c572c0070c292b460488ad095c7189c2a2426b8a4a09aa570c64309f92b7e3e8854495bb045c3df4adb80a2014c1264ab9881e2ae44df821b00fa1cf255ccab9148e0024202840f00da004400689bf01e201441524ad984ca099c0044ad78c861eea56ac5190a2e2b0c24c8ac495a7049c08f83a895a304040784acf80e201bc1344acd8ef60d043c54acb8e960d043a44ac98f920f343c74ac7879a1e12562c3cd0f0d2b0e3e183cd0f152b063d782b10ed116ae2d5879095732ae455d4abf879a1e2255ec3cd0f192aee038806f04dd2ae620283e1074a0b4450e4ab781ce042c11349f193e2)))) (q (q (ReplayFast.packedGroup 6 0x134629484d10b452cd61ee895b166e279c58cc4af139e2bee1ee8123023e2cc41d64abd90662c62555c40f00d12a4655583a682df01a40b7805501420daa0b7c4db1522060c0b74aaf889e2abc1d34a9183062a42557cb0d15572b441b54a7f894614a248fc0ef123e018a1d1c3a313cd29360278b3492b70f7429449598f1e20f43a5495184ce2b6400580070c3924465b5876c910b02fc01841bd8ffe182424e842f037a132a323c7e1076e1fa428645ff8312018a2f8c3b514fa142a0a2c1cf028a05b22f2c7d910b5166e15987d88acb03bc035454f876a1422022c8b3008a1122289c1b3035e05ca25ec2d714f911ce3f0850e88ab039c22a8a4887432934505410994c629c2083c107021207f218bc6fd12b61c32182c6fd107a1c42178c77b022e1dfa125c78b022e1e3a116c4e305e2117a0c3c3db07be061a10bc55f12b22aac2a14045808a1f1a0c3c40f1536185c0c6806282a3074411140fd876222143658509109a17940818aae808b1ee412588b3008a1e9c3b58151030e1d5c07e874108ee050c5ad8a0b09b22d2a07ec3b101fa1df20c3c4770286085c0c38477042e29fa0a8cb610ed622cc3d38045049611dc18b877d02a21d5c07e83a505ae2d6c3a040fd85321bb433884f9098e1fac0ca864f0c6618c431b89250dc6148c1ae833307ee03f44a8415182a22d3210bc7eb074205f20c3c2d7060a1364284417d847e06241134045957a22cc3d387b104960f0c5b08045089e0e9c1d2831f081e18640498384808b1dac1e183170efa0a6437686b10ce20e543f5819507a20f4c0a88757008a0974045c5170c6618c42f6892511a2166420c818706a901161e187eb062e1df43b583d307a206541da82990dda1ac427c84c70a26128420785650a9e16142bd85ff02fa166c2f68925082a0d741aa84730116011400c417d8e8205443ab839500422ac40ab8a9102fa060c0f78217041e035c116883b075a037c4bb82dd010a019a0a8c1e908ee103411f8150862f11dc0a183b1074e0e94287844f06d60b5c25e8b0d047e2b4212fc3cd0ebd092e3dc831704be092a1c8cb2f0e810c5e5b083170f8a0e443188833081a17c4207861914420b5c32387408be329c427f847b03d208ac0a84391862e097c459851904a22da40778b3316ce0adc0118a7115f617c4092891107220d92596c87711a210c415687d906ed2c5e3ec84309377193c397407580f601d436a82b1059117c60a189950be2251a323c97314e22d5c5248055043e2cd459f8142862f097c45987b10f4e1d043e2877d062e25fc3ab43178f8a1dac18b85d10c6214641288b6904262d9c3c643178ed60a642f5881d162d097e3dc874104be0f0c459831714e2113c1d28b0705ae2d7a18bc25f08f6050c58989930e1d059e0b3842e84bf191c3ab877d0f8a1dac45987a70f621bb43588671072a045614c89bb143e11bc18b825f0c4a187c2f6892511a2165c08a4317853218cc31885ed124a23442cc811590220d542c48345026e04e42178513062e08c408a81868c8f1d043b588b30f4e1df414c87c50f6226ec50f846f0c8e18cc31885ed124a2c5e419881106ba13fc0a58b1692e711ec5b1425f87a20f4c4ce825f0abe2cb428b41518312018c0a886188c8f0f0c20683d107a6191c16b8915922a0eb20dcc2390c71061e27483470b1204dc09c842f0a26128410b820f0aca03ec4b9415182a2061c0dc4b6f813607fa5b6c83d0ea12dae41e8746821b0b5c08680549493292402a4b63847207a40c4815703712cfe11d8b3e8b83263c1fa8549061217045b14b69881e103430c4b6781de2ccc41d822916cb0f7c0c6800696c71f5404c812d07f1245620780ef0c31191e5ab89150dda1ac433884a10faa152407a83c10c8d26ee23689bb16912d86459844c951f29c45474b5f966a01524bcc00712f12d76184842c96b700842874b598b7e026212fc99d04bd2d5e11d82230442039c5a84b5580f601dc1fe4b5387a20f4c3ea86c30a912d460c48054969f00b40158430969b1fac5474b4b85ae0c12379c1a70de52d2614d846d08292d1e09783fc968b028c1b54b438c122d063db884f099126063ed872e8abb15744c04b3581562cd259fc455044d269627d8627066e269259ec2570f8d2cee53883a696730b845104afb95f61fd259bc3e114852afe434815b0fd5211655f8844966b29c41b54b2981de2ca43fa42d5874e0e9407382d500a92cce07787f5056e088c1d68a71021e0bd41e04977800e25da598c31f0709273e00589b3139d2cbe1b2836b01520e42596c4a10ad528960298a249657100c202861496432c8401a838496530eb417a823b164f088c11381d103252c86201840500612c7e00580ed07592c061e6877095ff09741894af9963e1f1a577c3370eb9107e57a87bc8287050c17f841f14392bb60ab81fe95c30c7c1bf49578a46255a53bc3a1056e29c20a1c285028524ce3ac876d0f661e3c3bf865385620f340f78a928c470e3450c45ef90662bbc3dd44fd8652130225dc3e106c2002a125c75712fe1f12120c4fd0bde1ef2109c3411111064618d832909c5050e31182410426194c0c8824b0786257c51083ab130608740a185090a6613b429c83ed0816051c25d891907b600240ed81dd120f1ef442787b715ea241c28a49198f5a1ef43b387890f6e) (q (ReplayFast.packedGroup 6 0x1d543d784851236182a03aca8500ea1d8c5bb87aa80eb01d40d0c7910ede259c22d878080eb126403a874b11361d1a03ac4990fb618cc2f685b110ee234403a8b4f160610b421788610342097c3af85d312c506862f68299102210540d0813703de16242b94a85849a1d54305c60b0ed1246e224801f137e0ed43f580210c71182e126877b09aa1e2c2e88ac30425180e1a0887a89b30f344c544858892007c126844a86eb1cb45b584990d361f6a126c53915621fac5424249890a143200fc249003d03c620087ac803f03c439d80f10f5a09341ba844b15f6007a1bac0f10f5a1004078824d0f661ddc0eec7af0f42136431285ed0c161d92078c44901e21114392840101e311241ba8b7101e21d0c078873915da093422580f10e6a1cbc23181dd0a890b26301830c83bb18942f688490296189c30488d10b62118c3988337112e0ac416481dd086200dc48d4aed81e2093439f4a798562227442e4a4d81ae29e2310c621089128460038600925324a43a449bf874e0e9418f8aa0926f2b5c3dd8b7d0f45130e03784c2864f103c52b838500ca0c9c50848a186061252078c0f10493112420089c481e326fc224824d126e2bec0788365049213b429640f1849a26fc592893708922bec00f8aed149a0ebc5388acd09da1f2c01d8b7f11422dfc31c828b0a260eb40b6806d01e12286033806b00d222825bfc07d028e144a00fc40f15da10340338033003e2a4453885130c7124de2248b25137e093449b8b71123124de126893715f726545838143074a0a7c24a836314c524de126840d126e2bb65a280a315da29c2566c52d0a522b3c4dc49bf86ea26fc22489c5888a1c924dfc40106e9220e468830d0ee119d63aa878b159a1da412e887a86eb0dd4441877f0eda1ea412687c115f61f2424c86b50cea1d640f789c491070dd457d824d103e26fc3d287ab09322bec44187aa95f71124126862194fe13b429686210a522bec4de81d9139d2df63de811705e2287c3b449bf889209341ba8a7f07161c3408b89bf0f022dee14c876e964b09342254adf835a06bc1004a3788c6045c3c08adf0edd207e592875a86eb09341ba87a90efe1a5e3c783410f821db422dc2b1066e116a1bac24d0d2e033c3a487470e9e0a6440f40cf946e1d8c3d287750f0a0ac41a0833715a6189431489250b6221dc291835705920dd41fe8097006e02d409580cf0e0d2d860038b60946f2de4494834113c2118c51b4b798f161d7c375877095bf2b7c30549e18ed20a644f0852492531dec3ae833708c60ac42a286250c4e17b42d888d10c1221241648431112e052c01b89288d2f1c5c390824d0e361c9c23185450c4a1c741a08696964b2c943aa4b6396c61d8c3d28b778eea2b1c462878496c7144412582f1022e1da456187ee849b1124223872308922d8c43f824d088e1cb2126c449088e1cac224824d16e2111c220803d0e2a1be44ebc0a9071a275a5b8c38714fd2da62c384ea90470a640fe81fb012e052c41149a9958e25fa126c44916d2093459a844716ea09741178b7313522dc25bac25f12fd2dce117825510f62dc632c86d50d32060c3b8487b856221ea59ac74b0e922cd43a34b6b93521c72126c44908822d8c2238715081e2dac18f83ad074a0414512824d02ba07ea53fca7f07012dae20783851542103452b83a715e60b5c1e0810f03f92da62248441088e1c825b1c4491693111c3924b35879a1fba586c00f01892abe12e874894ff0dfc18f8a568c4314a4310852c8a9f12242a7444988921ee2310c6211371295e1d28a570759296e227893f074d283e0f78a2c93ef1a5c312459f83de08bc2a282530b3d25864b0878c9203077c24e890093cf0c8c17049c187622a4216cc06f001e0b6407883ac936b06cc0818054922b0b5c1d244bf80de01b425f46e1961a0eb2310c32714b5112620080450891174e15a859a8a4b13ec27f822f1445136e00380091382180226cc7af0dde1e8226acacd0cfd110e18183a4808b01142218728890f099c599806687470bd41d64249874e0dac08f8ad082df1fac2438a0e808b05bc0228249116a1ee41d184d511790e8e0c684af04ca0e8c22f44d3916a09945b48a771369092602289e7008a05bc132826712ee1ee410bc2db081a24520b7c04502de092410b89f711690926022816f0a6a092445a85270f7211360e88a73073e1b2a124c045042f1ee4103c53514fd076e257852a82df1d5c3e2822f0f4e01140b7877d09fe187c0ed8b35040d076e3e2877d0eae08bc27f861f09a6076c49582078f1a0d040f7857083b71f143be8757045e1bb4358867104a21dac0c1c4ff0c4a17b45a4861f0b2e249414c8811143e0d541ae846f09d20d14108820f01f204e410b416f8eae01143dc816f14fe01141e18b350f1a1ec412485d10be61dac1588431040e0dda0b7c0450f72128c3d884d90be6174c1ee8525116a103c226878d09b61dac158843102c2076c0c18a71081a05ba2e9c0450f7218843dc84d502862abc39487b90a3e29c420786190e82055c05181fe89b31d5c124c5d30f8905be26c84d502862d2c597824902dd01d637080750d992d86004800b0c012cfe59f876296bf28945944b3f8f421dd4109878495971d443a5874715962222581c7770ee20c343ae452f80de01c425682690a5d2286581800b1141) (ReplayFast.packedGroup 6 0x166e004861c8b1306bc271458587861d4c2c284010e9d16163f7874689cb25fc3c842fd89be0bf4272434b86960acc2e3408d8b0a0232273c02d09cd14be2888ad4802f01dc00b451f881a2b921cec3430739078e26381e289cf1a3c2e0418787ba061a22ac45500a9136e1a086da883b0ad443c4039883a254a00dc01b0b11005e00b803889b3014c530441f8016136a162c5350a5d0abe1b1862c85070f7452c41e38856107a0dbc51f089d058e1d8836482c30a0c5004049836e012208dc5490abe1f5408d8542826f0f3c4e5411b893a058c21740b184b2128428e408b83c609da01bc03714fe0e2c37e80b10236220c09b8401006e29fc4df87eb09b20b141c58aff0e0229fc1c587090e0e12643ed86370a4618d4304863311a217b40ca801f072a21840b0885d169e268c14c88d5055e0f4c04544d989ce00dc53f838b0e1904de01b8a7f07161bf427380b1110600dc162873f08021ce44df87eb032a1cec51a84990fb618cc2f688d10ae6218442d8b4f0e661cc440881370b110b1608d803714fe0e2c38940378236220c27389190802166c26c87510eee1e1c58a8ac50eca1e84162833706822b5414c8633006e18da26cc4e70162220c08d8919080201d426c42c589ce2464162859b8cea1eba26cc73f0e76208426c8775158e1aac3b142c58e121c0438184990fb618dc291863310ee0d044688499079a25b43478371058a0ad42cd49198236220c273840108b5220e273811b003e1c2c2d7891882c3216c0b0803b0e32055c0bb459b8e12166c21748218f0e13643c2445b8f021f0c3d587910f6a259c22d876e8dc314e418e86ca89cf02c429c801f063a14e4410431d876a0edc3f5884d0a1606bc273831d03d5046e0588533098a14b40ec888304d2047c08d851f08ae1b82441c0b10a662b340588533098a14b40ec8269023e2cdc1038821075a0ed434bc28b05c11886294852d166e2c62058c91b0162007c27a838b0c410c7e3ae849911050bc60ac840502f605dc0f3816c81630bc44b480b085e302c41788401063d1a4e29b84f085e3246c058869708021a4c178872515a205640ff49b5871e13d2494c4010e49246e35d80b0913b10043bc489b88021d4a34dcacf0a61188631082f185e20e9a349c06f097e1a4c29846978a6e14b4058880b095a12bc43f82690d27047c1d383ad05ea100c17040cf90fe1e22058c0b1019e007c27a877f0f521c4408ac7b307161a5a067c0b1003e13d408a87a10e9e1c1c1c580cf0e41045600f84f5016204541c586930d361ebc3c388a50ec91a6e5bc834113c2116c2318a0f0e8d1a4e00f84f5071602c43bb86838ee224a438d42f1875a289417a8a6507b20f0208ac70101621c3437586fe8163045429b80b0822b045429e80b084bb0bc43ba4115822a09743d987b5162a2db430f881b10b226fc3c3425d822a26fc12e4621830607f40ff8adb136913460d9805484bb09743ac877f0f921e3c564845186820c9e34d864e863f2144582861e84bb0974310875a84bb134444d84e91139060e0488101015d045608a801f0d2613d41c58708822b1a0c53f8683144a299408a87490eb21d3c3a38a1f0ea61184397840d081e07f45798b31064d0456341838b072a060c39c87010e621d143a186490d121b1408a897e8307246c228868307161c1c341838b0e222894532868304ba246c117883d0c4a187c49285970aea26a410880d70306103c1d6831f05ba0e1457981fc83071d9c35486e5030526a627489818ffa07f248dc68307161c02341c4c70d0522765ba8b731351226e2e9891b0ba622743d48b09113522762e9889d0f1e2b24499c7ef0ed9227612a889a88a31f2433c86b90dea11443d54683913a1a0a310c6210f9122762e981ef113a246e3d589670ede231e14c860a913b174c0f7825d1266226e5ba89a90532182c11783410cb21b5434c81828ba71dfc3c085d30ee11a4e3a887b30f6a2b144bf46838c9a1b243a587490eb61d643a7865380c221ba310c96713ee20f22e9c3cd12fd134659a874e88a30c4c3b781a1845e060a058c4f1003f112400f80b10aa20ec42768367074e0d9408081430fc218b2058c449016211040d0801f0a66100456640b18ba611240d080b1088e188439d873f0e661ce439a873107530d0422d40b18162112a08dc533098a142422883a88163174c00f844903421314299852d03b20bec103803d09a20ed41db82691452046c08f86530162231c2794653801e279c1d645d3803e11240d08533049a0e845664513876a1fac01081b50a15068600f8449034211142428a7f09da0d6438a44858882100448c435992de153c01041a1890a007c22481a10ba6111c4df8a7f0fd613b41c5873f0e721cec3a283590e6506862428a350892174c22381a10ea21ddc3da878706821a4a0d0ca350a2606843a787630f561dd43298784834313640d045138d061dea1acc03b0e6212640df84610a16144c0b0885b0ffe18d44c04037924a16c443b852306b200dc16544d98932226c39a84d90e61226e3b8889d16051a0e3c58ac315822a4a305c68306a9174e242871489070a642414485803e11242e98485123601d43a887770f6a1e843b28787158a097414c8337068221643198637124a16c443b852306b20b2c384803792da0fec04b8037138d174e224801f049a))) (q (ReplayFast.packedGroup 6 0x1eb422d887b0e3102f600a8359082201d4017823d03f6052c0ab87eb10d20b5423083c3004625543de8a1715ea094428e88450c6617a443b8417167d026657a851c802b0d6403a8115081e0054125816f0a6e21fc251840d166e14ac1e183e304f6001c30687ef0c2500560178115049a0d6403a8015062a008c08a8075005e0d6412680cb002a131c04c8315078603bc137822304560d2c18f863b012e155c4514099862a0f0c0778111017a25244c2822b0476025c171834b013213541588708862b03bc48f85770759032e0178115049a0d6403a8973002a03bc0658023031a0eb416b8a48819701d40178359022a093400a80ef088e13d418a826f1666088c1e1822b069615a40a680cb007515a60fc8095016a0d044b185d103ee0c7e3d989330f510c5603a802f06b20454126801501de111c27a80bd071d026618f84d5114600b418a881d0bc21c4c3478709094215ac2df809913f113561a087ec86971e043bf88ed10dd0c7e45185c5124a206c312831e817b026c05e8094863f13fc26a4015898e10340ed861700d2019c00a411586b201d40178115049610340ee834b063e09241d0825d000e107c2cd8a1f0c250e86125800915b20b920eec533074104561ac8075005e103420784550a7a04520d9c6f302ba06cc0314115823613cc1c7811508b62d8c0ee4455847a11542ff8a8b00d215a222ac7eb10d211fc22a411b82361dda08ac1150f5115de16b823a892b125445088068197026c06580948ad3019c137435986b215a42208692890f0f8c2434569805e10042b48b2b0ae307fc04d870a8ad310043bc8405005e1004595815b00ea03bc5948b27078607e404a80b512c621dc2f1885281cf08ec02a80e7164d0d66200877908021ef403a802f03160d041ac87b310de07dc31843598682095c437887b0c6207dc3b6418b86b208f40fa84010316140c55f81fa831708f443488370912122c0738a49108609c40c587f704dd157620086a88a9f16cc2ae856e8a870adc0c9402f8d7600ba275c31d141913563e48ac911b5133629189f889970f8c1bac2670a5907d6299896f0a9e29f20b7c3610a6e2cdc0fa89cd0b3500be01783750d8a1a24324873b0e6a1ccc39c873f0e8a0d044b883cd121a132c2f1898f02dd132e15982b50c921b1443b88d10bca25b225dc5e30c0e133413983d307a22d1c2fe42738c66181c2f1827307f512160f08467112d09ce28e827309990dd61ba80750a66113432387a306ea01d4299844d0c8e00bc3c487790f6e12143d641df83be132a242c3a90ecd11362f8850886eb00bc03a873b0e721d0c39f81170e8a1cf41258249066a25f21a5c249049626dc19ac26705c90c7e124827b05ca2d84125c24b01de2762172c0ed031e097213dc26515b2099c0058a1084bb01b41f1848704b70b7458f424b881a2aaa124c3e113d20b6c25987dd075a2894450821f08bd07d6132895082df0d0448682b50bc6181c31983350162096c2b589970abd00be03a802f0a7205bc50641db881a103c035402f805e131c36286490e761cd439987390e86194c3a2402f80ea0d8429b8b3703b60f0c1f184bb000e18342cd8009152e18043f7862c802b26dc003860d0b36002c0048a970c020054017865283b714dc1b0852d10fe2b641338ae68393092c3c2411b84ba1e0203ac0750eae046c3c687c70f621df41a0825505c905de0ac84050299046e03a88b3023505360bd8177039205b208dc0750e821df40ed87c50f1a046c1e183410eae07bc27588270f721ff41d081fd0a0e053208dc0750e821df43ab81db0f8a07d43d387bf0f621ac4376867102361e320a6c1fd122a008208dc34103de13ac2b4834b0b8e209c2c385230fe61ffc15a866b12c6263c05c80b70fb2046c2178467093a105c0a686ce83eb14d455887eb0492168a0edc0750efa1d5c41e862503de25820bac4ff012e221a03ac037078601d43bb87870ea20d040ba83270f6905d63bb8751006e0f0c3c3873b03ea1ecc29983a10f5901d603a874b0e92161401b4075863e076c226827b06ea1cd438e817500e90dd62428037063e076c22683c306ea1352242c037063e076c22685430ae205d601b8023090a0564202816d02ea27fc0fd4571806e0c7c226854300ea09ea26ac7c310fa1354318454386820f0c3a28a350cee26ea226c1db006e0f0c13d8533089a1cd41d08788889b11341d083590b8223143b3444d8e7e1c54489873113161ce213dc03703b60f0c22641f7903a20cc2ec88b1135107d61a0883d0c4a18a449288770ae6148c41f88a91146268413d81f703ea263c2a1857700311136226875f0f162564272c8e511a911361a081ef0ae2171c30f82b11221076e01b83c303b6113412687450e6a26ec1a086aa889b0f0c129844d0f1e1f24301876c889b13940f7867483b700dc1f083e30a6e174c126897d03b612bc226873c8ba714dc01b83e307c220a42e9853710521a4c22087208ba714dc3958725094614ac13481cb03a208b42308a1f141e1d7a18fc03707861ccc34187810c9e18cc2e9824d063e1dea341c6830efe14cc1d087788d071b6c341889d0ee91b6e29b88290e35084e40b82128d5718cc51a85728ceb0d0427585d90b0e18c4109864f0edd166e003800b0b35076e29b81da8c5b001c00580090c2517063d287ef0ed1) (q (ReplayFast.packedGroup 6 0xa640958aa906b9054643e863110660c1209fc01b0206093400a8025006e0f7c1ed83c3088e055401d8177029621f409f8abd0c61052e3ad83130f0219e435c86f50ede1f240d087aa827f1c0401d817710fa18c441989110c6617b4207814d0296062c40887a882070054012803707b60f0c00d81510a7204fc08180e70639040e2868509115621340818697075505460a8871502ab111c2d741518e8a0594388413f80361b84073c4470e2902f60a88226817710142018015017a2c82012c0bb004a1be205dc015004a02ec00d838b09ea1104392840f081a060431d809b07d902ee39e80250df2005420780bb07b60e2c207840d00ca195c05f8382817700541c5813f0701009600d8447002a00943de80bb09ea103c2d78181081a0df401d8617030e053407781f9012902ee3a280258036111c05d8025002a05542d7816f117e21d40ab815301ce1044028828b051202bc0fe822b0f7606741e1805c833b2a841d6416f8076103c206816f03020f0c1ed83df031721f431886371066148c27d83f508c20cb454a8a0483031034207831503b601a403389ce82df186c5b380ef062a20ec1ef85cd136e079c0bc41558036005422385af0df502ee29c84ea804b005400d84470b5e00ec17886ba8037006c396801b02aa009401b83c315d618cc31a86370b62182429187270e46126438d872101761c620aac01b1251046e200844a80fb112c2d7401b804a006c0b7807d003600540128037078605540b7811b10fa18cc31885ed124a20cc48887070df60a64408814b03fe025c1ae416f8a7a244a0b2c87d163a18c20aac53d11bd01f63ad87b50f861f2451b87aa803701f400d870a810311140bb401b804a100403e803707861c4c38087090e1a126437e83170d021c1c37f8253003501f60128037078600541c5893d00fa1ef42fa86370a46213c13a890680fb13e4207807d0f021f0c3b787ab11aa178c2d888e105560e0c20680bf0c2d006e14c833711a622e4319816508ce0c9c2f6801b083101f603e87770f42291c3d787650c6618d431b8299066e16c4304852307f60b2c1998485002d01f603e8aaf0ef6243c1558383081a02fc30e407d80fa1d543d286e90cda1da432782990c6618dc2f6852310221054199898f010101f603e8255121e0aac1c1813f817e1034018407d89321d1c3a78299066e236c13981bf0c6e16c423284670a4601f416540bb85320cdc19982cb033a01f600b83fa805f1f5c0f64025805e00943de807d0e7a101459580bd078602ec43e40bd802a2d7c4df4099875a28cc1d3407d926e1eb2012c02f002a009445f807d07161c2a03ec02f002a01f404c83c307be03141c182ab0f7a17d431988d115ea02ce21687ac81330e0404c892d018a0eb41d3806f146501f60178725005e00543de80bd047a01f40fe81fb0cae02940ab87eb14be21a41e180b2817b00bc39e40b388c22bd42fa8b430c69009605e84050806062c01780150716185405983b5076e1fac0128a7d106e25bc03184ed034e10a2059c0ef0fea28841ed837d05c2025402880b2817b005449e86f90806101432b80bf156502ee31b852310a502661bf8381050e24b41d6402f802a00bc2078401081a11544f88b6701de0c5441d83df000e276c0c68063047608e416b849508bd00be01784f908020054206840f13e203bc41d806501320e2c05d83df06fa001c04a818d156e02ca05dc015137e253c48f409981de20ec1bf838307860f7c4d9818d00c608ac3a2805d91da21f2019c1cd02f100be00a802f0e56017c01980ef00ba20ec1138b65123d00ce207840d0bcd00be00a802f0e8600cc02fc647089901762838a7d05ae2882019c0150802103401d82a7081e103401980ef10760cf402e8063123e088c33e807307be07540b9405d8a0e29f42828b4a8067195c019806909da07b2017c38b081a103c32b80bf01de0e0c41d82bc802b01d4017801500ba017c3c480990496077412483a104ba2a5a04cc3610a6e2cdc2658a9680bf0054359405d802a1e2400a8791005e01d404c878f0802095c3c387850ee21a6436a8659041a017427d8a3d0c4a187c1e983d10b26206c28b84a10ade15f402f825709d20d1c19c808b8176082a02fc9250ae60d540f981f113a5017608b846d08de017c3198631124a20cc4f284ff0d8608ac2b1855f03fa07ec2c68097029601741ad85730526282202ec57d0b26095c27483450a960594105813f0302017405d405f84ae145c425826310fa12845a987d500be18ac2a485910ab204bc11b808a8133103c2068454802b00543bc8099002a01d405e83610a6e2cdc2658a9c817b0d640178099049a131c00a80bd0f59045629b8828817b1e8c05e87bb09f618942f689251146025c2e781fe817b1e8c1a087bb0f7a11b423783cd0cd21b940fb87ef00c217442f080b109ce0dc204cc099002a1de204cc075005e00541ac8099017a2b5c3d186f70ecd032e0f9854a817b08f4299850d0a2607ea04cc01506b200bc06580bd00ea00bc11e8a87022a026439641158fd605540fd409986b202f40178075047a00543d1886908c207ec0a58141142e09444318098817b00541ac802f017a032e08d80cb10de1ef2065c3410c6207dc3dd40bd802a0d6403a802f047a02f40fd86f3142e09440654099879a0262065c7790682) (ReplayFast.packedGroup 6 0x2a3c1258033038609ce19a897683d31d1c186874a835b01bc0f483b314e20ebc4a3840f03d613840d781ad081a23640334131881e01c416d813100d6117c051892f067d09762278b071521096e10580450482103c12d802f139e15044de425b8762296c0dc40eb81d60eb2019c40f0065047622783a7057a047440c424d808a082c12087df05b604c41d782bf0676252a0f4c40f14b5070e1d884810385071e022820b049612d4036802f12b615040dcc3b11382113c2008b06808b00bc10583e103d2128c1208045116a134c3ab81b90f8a09341ee8741165e0a3412d840d08022654152845f05f2071a12dc46108ea2b8c3d387f3082909361d98a71075e0e7c4a381eb08be069427041c7838e13820f4c02f07ba09041e1820b0ce21bb43b588b50f621e343df84b505620cdc0f482c3051a10343948741165e29c41cf865b02ae103c02488d90c3107a615885ad1026154c3f182ad06ee126c58b41e5880226520bdc1e902ae05ea0b6c1e502d909263df87a710021f120dcc53501f905ae25c816b03710906203820b805e1ee20b6c1eb09c1014652b82e101320144501402f805e101c0b641f984d608e40d3822683db14c408f84090131075e5a1862683a7219426441b98872102415d41a18a6e1a7a0b6c16d0e15061e254880a828718f448b411b87c20f8c005403387c20b6c1d6840d0ac900be08d8533005e00cc084816d081e050a0b6c1090e7900ce017811b0a6e00ec37c870b0496103c0b680330df5050e206824b090e18444be80ef030d00ce0dc8a7103da13b40d08364805f00bc0a1801f117500be01786bb00760204494402f823614dc01d81430df2074c298801f005e01b425f894103d900be298801f005e27a419188bf144d00be01781d70065074e37d801f036601b408f81ed16762dfc0b641b3959e09a42e688f68287046c29b853307c20f8c29081b3028604243a14143828610041e181d30eaa1d1c511899a83a70e3431781d303f2118420f8463081e196c206860114e22bda0fcc62f078615142cf862901ae148c52988d5081e103450e861303ab02741b441d382121cfa0a1c38d03a624f43924109871a286405481090285074e246873d02870e343e5814309e906ce08d85370a660f0c38584010e221c340d986fd0dfe13942a2419d8076020208dc11b033a092c265897b03f214a42598a04823725ec08d41b38e0e118c386411b8df607542a8811b0366067420784f109e6244c00f83e107c6074c2958497096a26dc306800700162a5c316841f111a004a0fcc3e11409046e0d9819d023613c20eac3dd16e1074e20783e30a4e09a40e881d303aa07d64ca842108bd07562068b4500d1074e538839f06be298c22f41b39052067443f83e3166e06cc1b0897883670674251852b166e06cc0e881cb045a11ec538842106ca0e3437c41c984d2149c08f83ad051602620d9c80b0a560f8c13441a18842050a0cec97b0e15061e1f08838830307243c44131875a0e9408282d880c700540b7806307c6099c49a840b01da099c0f3406382de005403183e1030e10fc21d840b0262003c0778007036602f4132824b150614cc2b88180826305bc031801507c204c40058424830f05bc03183e107ba00540ce800f000e12e41328867039e0aec21c4131881201a2083c1070261018e00a8917002a05bc0c3800d01de1fd400383ad096e0b6c16884c500c5061e1328a4a82df00540c3840b080e05bc076812703cd05be0b78015087a101c2058187122e03bc0d080710956008c0ea84390b9a074a0eac37b09e906060c5894f167105be00a816f122e03bc203840b030e068401180bd045600541ff8917086a101c0c383c3030208f453e823f03aa288440284ed070602fc38541d58fd6253a0c0cad703a905be00a83ff080e061c1e18181002a101c2058409030e05bc038806b01de068613781cc82df05bc2e681a1087105be0b78a75087201a40e9c1cf10cd05be27e81d302dd079e03681cc83bb23b428a41db8de6089a0c0c2ab0f7a21f431985b103021de20eac2410f7507362a18228839322943b3418b80a22532031ca250782064c0878062830f062c55d8186830b06141134187802a101c0ce818701de0e8c40441a183b213020c0c7b703021e8a0cec9170029062e00a818b0812102c03580ef16661fd415b87ea831700540c58b33122d062e00a8407030e0ed44048916830f00543fa8916830323843b3417787fe005202fc05f0e2105be4338068829724e428c40bb83921e1a02fc7090e1a045c3834037803603b4599818f00cd006e036806f04b5005600a801b07ba00dc29b8620806f02ec00a801b07ba00dc02f814b049205963d18ad70ef21eec50f87668297005400d83dd006e017c0a589bf0176273c132824b12562b5c24b81d30f5a08941e082f5033a0aac21688d10c0e2d020a5c06f0ff6099c17284be80bf0f7429984c500be14b426589b9101a0c8c0ce40bb880a100400a801b07ba00dc0fa89bf144a052c0c98b2b0176253c031414b83ea0f74132824b16662caa09fc73b0e8a1d0c51d8738820719a435486e50ac100d633086a10dba1582012c03500620e1200dc025006e0f0c00d80150206093409f814b088205462d786f8829700f40a5871902a20e2c43e86370a4618c44198633124a1cac38d8ad307ee))))) (q (q (q (ReplayFast.packedGroup 6 0x7ae17e81eb036103061c380d50152030210bc7730532012c3ce4089906620741a184ff09f60d540d180ff05de15342bd801901121762001c003010e0e744d68311059d07ae0f58053026507de3de80250f2d068602783be82d70f244bf416987fe10f40d0889302d205ac0fb82170cbe09cc2d7870104960f24382424b8f3e1d6c1a182751079085e0d084070f7a101c44987bb087a07dc10b85af0dfa10f41ff816902d60f441e982170b5e1c041ca883d04aa08bc312861f0c52249440d85970a462d5434087070dfe0a641aa835d0fb613a41a382110ada083a10bc1a102d205ac10b8b010f01085e0d081f7112605ac56483ff02d2085c56383d307a20f3412f86d50d3225643a5824b0532189430f8255045e13a41a389251036165c3ed8211041e0d7407c81c10af107de0b581690342018c20381f684e71f241e4879c83ef1ef41e4879682d705a40b5843d034207dc13987910b5e1c4a139c2a3087a224c0fb8287124a189427f822b03fa09cc1418702854710f41ff889302d207dc14382a30f0a0a9c031866f15590a9e4bf874a854710f41ff889303ee0a1c2d782a306ba21f404b88250c610a8e383828985321bfa143c78f0b5e1c420fbc89304b6068412688f309fe08ac0fb81fd0507026c48b41f7912605a40d087110e2621bc3808631068207da0b4c6d3133e06840b48975079a1c4a0b4c6d31126068438881690e2509ee37384fe82d310f4369803b04f605a443e8631106613fc11581fd0e16028c206860e84f70ffc0a14257930e0d0c12b42758f021894492804506a909ce2d7825d880e1c2a12dc4070f75095e2e48632849b101c3de41db8a72283411e850b109a2bc4082c10503b5092e3c287710ebe249c4ac4249879a216440b8988842f01143ad85ab10be20f208dc21702361dc2120c257062508ce3b682990f51085e08d8902842b0adc4fe8222815b0e1c05684f4840f0f2446a40c5840e295205fc0bd04dd02ce1c38214815b20bc0568445087e03141c48387016622dc50984d7014e027402a829f0cae103c39e40b3870e02cc1c180bf042e1cf2059c0530a660e1c155828103aa08cc05987bc8467103c11940b395ea155431988d1016508ce1448656842f10342078656818b10fc4178387018a284c04788b70a0e18e2062c43f088a0314105c3870415085604780c5041726c440740c5870e0314103c06f024a0a8c54640c594aa03141b3800f07720a92056c4470a7224ea047c369015a023c007880f064a0e0a0f6c44709e907561c681d4839327d43cf41b980921f920dbc125035b0fac01283f0832b142c18183bc82db0d5c08dc34306821e0a05dc0bb0f210356055838d14de035207bc3430f3d005e2e5881d0b661784165801707f901d64ea801480a307f450a80ab036a0152022c78116f61eaa018c0510ef900be25c8528804b00bc0128015080e0094017801507fe00bc0128015023600c429484a9008a125c03a40eb887e13c2018c02f008a00c424b80250a6e01d60318ad70bde18145a04031804a00c408d806f005e07b400a403180ea00940178063006209a203ac025005e0054018811b035a14c2022c11b004a14cc296802f002a1314258885500c600c40e4402580ea046c01287b9006203dc022897701d6206409181c6808b00bc4f484b305b620ec3ef804501ca28941e0844314a103ae0ca80eb0f71009607b811b0f7206e43dc80f700ea00c408d897702da2064141812305ba0094495416d88020aac20387b1040e1efc017877d0f4e06dc24b842d0bf216d40b641b7880e24ac0db82bc813303b404c41c3906621443a140eb881a0af2012c40f08ae03ac01240758f7203dc017840700e9059e24e8166837312cc34d40f78f7200c408d80f7042e09ca07bc1b912ee006c13381c301ed071e29889dd0a5906e625981b90a51070e076818f00ce116443341b985b61f745a685030312117a0d9c3ff0f4506b625b8a9c8263005c16540518ed60a643d34031805e00c400a84070062046c098802f002a01b425c806314961024294807100a202641c08ad109da0e2c01d83ff081606cc31d86fa826300bc0188015080e00bc018801500e204c2018c11b03721e340d687b9080e00bc25a892b036e01c453f82bd0726206405f840f006106e60ca836d005e01d40d6c24b0f71065620387b882d7101c3bc411b805e0f841f1816b0236001c0048195084a00520cac8b502d705ac12583dd005e01d4203816a82db23843b5416b8f720f74017801507c204c6392843f02d50476577877a81ef099c298404580de0b6c513403385d60fd2017c20b080200bc105804501ee128c0198241003e04740d68740823b00bc105804501ee128c0198241003e04741d98a71075e251c0b681310e8105b60b68976823b082c022803304b903de105840103720444017876b0f7e0cdc12087b100661d5c37686b10ce21e9c08e8a71076206543e284630096092427d8921052e187c314849b093a165c29187d50b1e15241fe81ef02fe08cc07b8214823b090401781b900de0114105844f023a2c1c1c841b98416100401981b900e2096c12641b9848200bc3d887a70ed61efc19b80330eae01143768671041625dc0e3878d056206e43e2846300960b244cd84fb03de0a4424d83cf0c4a28ac468834d0b4100ce022820b005e) (ReplayFast.packedGroup 6 0x1b41564345867e08fc3f488b70a110cfe28683bb12890cb620387b6861b060422542fb8152270a061c73d0186042438541c3870e07b20c0c181004a050456b81c309f6189c30487bd15ae2bd45a041c382821eea0c0c141004a10fc0c081690619060606186fb02df0e344ea40c3804a05bc00a843f05f6030c0b4814105d61ef412081c30c6221643c440c3804a050429e80c30f761e8c3db81810ef10bee17d86fa862310fc186c53d09e10bee00a843f09e205a40a080250a790abe012871282831c2c0a08015055e0bac39242af804a020c0a0816f0f7a1d4c4278789079a19ea0a0c14105f6058a0a0c141055e263417dc38d0e1505060a0873c805f14b442a802f04ce002a02fc05f0e25076e1f28a42833b12cc25a800a81fb11142d784010e15039e22285af0339020e07385391512020c44884470e3502ce46387308107224422383110106076c0734083867e0cb417d80b301fa224421e8447062214e40118317063a125c390829906aa182c05785c50106204c186879481070a6430583c5010607bc3a8433f867e2242196c891065a0cfe2238718865b0cb407e8891088e1c7a196c891088e1cb412b8891088e0c4439040b381fa224422380b306590cf61e4877286771e541a1877686731d841a1875c866b1e4c1a18774865b1c7c1a1871a838b071438040b381660e3429c84f2816714e4448843d0622111c07e832d0e3a2a24059432d86921c7a194c79106921e7a192c7190e3a222439140fd912210f429c80fd0029039e073889086470d243cb431f8e6e0d0c3994095812a019a18ec52b024e14a218bc00b035a12bc4054315824e14aa07bc0f70f010c4e4c38796862314e4183c44109e104f62ec813d08610a261448700832b065428643058e6a199c1e680250e890c061e288c485fb0f24357409f813e019a17bc5330a5a14ac25f82f1865206b2175c43f0b5d0b9625284a700150b8624d8b5d09910b66294852b117a049c00542d585fe0da2053c0a7021e0d9a069c38d0152034a168c6a313e90b2649287f084f7178c2f08925106609ec4f142b985320d5410bc9250c4a13fc115882280d3144403182b907921cdc3cc80090a7a244c3b0821700d10ae628880630572002429e88df122603ac16482cb8ed21db43b181170ec90b2616482bd0d5e1c32164c7990587085c3c942b98e7e232c15c42bd8f5e1d9400987a085771da43f887a48573235439842ad844e088408f826e854f04dc1fa80dd060e16ea138c85704e209d61338265001509c642b852d15060f9c00542098eba1dcc3b8811b1392241444441cf896a01ca0e2c3430e09028605080668357113c3fa806682db21dc492811b02da2c420d3c9ab09f5064e57c87c482f30a943e7806682971c4c0a5871080d706d40ae40698f560f243c9406780ce01ac034800a81c303841d540c3871613da057c1ef0e9502964f6881713dd01ce1f383e50015019628a81c50a31008e567852b065214b2004c23d004601cc0044051854a0da2004c0af04a209c4028842b0282008c29c8533014a08f40c98183017a0024137806f129201940614009885600243814093964618da028c0a502f201440118141001a029411e80930326060c04f8227034e2c9c2038708834f014c0d583bd10d1064e11e81fc812702bc011814104e214cc11e88d9070e02b413686f304de089c038809307dd014605280510e0505e61ff870880a309c42998141004614e4052823d015e094402887128283008c007800d04e214cc0b782a70fea28845a2845512bd02be011823d108602440fe40518cbe02141068073023601443824073814607f2028c9ed0c6618c431b88770bae148c1b8898f146204dc1cc83970612037413f85830e1a16a44e482b8804709c429c80a5047a069c434802300a207f4057818311f2114c11340098e12197c38987050e1a1b7c50d849904120022028c051034e21a4245847d047a008c0528183080a2c9a028c1a710d2108c3254023834e21a411e802309120142011c275034e21a4011807304e221a429c814109220c041b241418fc202ac1b3407384e214e403980a5047a13b40fd805100760504379847f0326073c0bc402384e2069c4348533047a285c113811f03fa014450382f706020e94509802304dd09d60d38869047a014c02841a784e214cc052823d054e27ec13a88b7034e07ea13ac3d9015e07f2138c23d0a1a09c413a8025054f0ec40b74271847a142c2868303001a0f644a2805504e2024426c4275847a142c286830313f606ac1ec8054814b08f44d781fb03fa018c052809b04ea069c02a82a70a160c0c28642a7847a07f404d81fb135e018c052827502820a9c0d38533055a01b42068192855b03cc05e826f04450a9e035806900ce001a13ac23d04e90a0e19b84da84eb2a0450b401391aa21b43f8400b800e25da004c9ef07aa1a9a003c62d05062a5c0048007001609d400984330c1a0a9c53c8a9a854f0024003800b04ea004c219860d066e0a0c54b80250d0e0f1446189f48547119400b428385060e2c50242838016001c004865684eb18b45028275071a07b44bc42758012002c003861d04ea180414c82830a6e2a6c14385db002a05a44be42878686233c4c34283905225e213ac401153909ce279887309e9097e1b482ff09ad092e11989910f39)) (q (ReplayFast.packedGroup 6 0x1bb436086d1002a1b64366801701fa1b7200bc2990082010c03d80170fe103de02d805900ae010c01f8041080e040a03ac7c7008b1cb4022807502de1c4a03ac0750f6a0aac3b781090f220ac43e183370d721bd43cf83290cbe06cc4fa890d025a175424e849b0a9d01d63968045015a0c42022c2ab0f860724396878100ea1e7c07b893d0f561dbc02283370fe207862db81e105450c460e4827285570724396808304e507260e4838d0e2506ce3cf865f13ea24140d9424d82d20c420e4c2ab0bc624940e4838f0e5a03f40228781049a0d5400a80f683930aac2f18877124a1dbc3c0838b0f220d2c0e48aad07fe0112155c7450ede1c4c1c5879106961e7c4e4815702d20aaa157c4630ee90426012834d055e04243a2434d804a0d2e126801482f7111c084803b02f50cc62068066864703bc113431386620f1c1fa42a58796272a085c369081a0a92070c10f0216038416e809485f702741b4425781de0eac25e825683931ed400a81c88557020c3e487810f221bd433c87b5002a1e7c4fa80890ba1056e054815a83c70aac49841b390e21f0a028c387151a0e0c092805082cb02741b34147823e0032079c75f0f1e1dc44918784812705943c480f30126078c3dd8767092e1edc0d98093004a03cc17d870b0f2e0f144e485e30bc221dc41985d706e60dc43778399016a0aac06b843907fe10240a387390136025217dc16501260094191878882cb06cc1ff80f3106213c4049853302c9024e04987bc84270e1c26b8ab906d1078e29984f083671eb404987b703c60094079870b0b5e22ec17d876681271edc28880f301261c2c0d98779071a14f427741b381261eec57a87670dd606ca049c1410f2e0f24049831281e703cc1098af4867f213c33d419591f20652197c0090e7903ce07987bd065e14cc46f870a865f1ef424b80f30a660c7426281ad0e7a002401142fb8ef21e5c150c3010f1103ce0798213887e1c9206ac38d01aa0bea079c9c501e5078e0f187b481e71edc0798ad70ece1eec10987a30f2e1c2c27d86eb009618943bc828d10ee27d4150878884271eec3b38ad70f421e54384821309f618a40258523051a27243c382a193261cf2122c245081e094441681aa84af095c05e83a707560c84005425781da1fe20adc1ff02b621040fe424596ae103c16b83af03ef0eac0b1c40d01dd02ae05588b7048607da055c163106e02ac122836b084e08020b1c16306d60a845ad41f7916e056c1008163880a058a0f6c5290a560994039405194aa2c3402841db88c61512061c7670f72030c38541198a6e0d840ed8118818707dc3cb80c30f12190c3d1838b0e7a07b427980c10a6e1de412b87bc83ef0b2400a80c30f12190c0e18724818707dc3cb80c30e4907de19782b10c8607dc4f988770c6621f439281150f7907de1e683c503ed0cbe16487ac861b1fc43d142c98f72190c0b4873c852b0fd41fb82ed111d01f603e84070ea50a0e0b780c083d3103c033407d913601f20b1c40300cd01f638b807d022a1c5c0b186fc83cb0f1445789f483730cfc0dc8a0a80fb1d1c03e874b0eb60f343a8864d0d920ac42fb8b2d0eb601f44ef874a80fb079403e81c30e2d079637e8751103e1d640f2871680fb005403e875b0e921d343a789870c6624943f8874680fb1bf40f487550e8e1d243a7875107521d2c0f4816300f907a63a780150e9a1d2429b874705320d0c2db835508c217143a985530b4a21fc25183c30a560e5c56582cd15fa0a520b1c1630e9a1d540f481e50a66237c4bd89130e8e1d2c3a482830e9d07a63ac81e90c4a0ae20f4c1630e9a1d643a885ed124a21dc0f4874f14461cbc20a8747051a27d43f8874b13261d220f4c4450b5e07a215cc851080214920f2c75b02c61d343a88083057218cc43b81e501fa07a63a589f50e8d07963a8875b02c61d3404182b90c6623443aa84990e9e0794056874705921d220f2c1e90ea1058e0128015071a09cc1c681410762058c0f28b0a85ef042400a42b987922baa0f0c29908ce07843718605112d0a561f283e70bb9022640e808913c5084e3d087650f661bac3bb42098a6614aa08bc3370f81018608b806083cf020c17b41d5879a23c2079c30d0891028e07481e680cf028c03340e381c6019a074c0e900cd027604e80668137026c03340ef81de019a048c09100cd02160428066801f003c079400d801a03ca0bcc7770ee61dc41e2820882af034c386411980e60dd400340e581ca019a064c36d078a032456140d382321da4069838b065a00543d7877b0f161e6415889f30ba220744548295051e0f1443b85e30baa1ffc26a86ad0cda0fd419785d7068626b41cb813d010e16e2069c0d30f860cb408c80150f321dec3b487af14d2055c143878b05321e9439f80e70e4d034e069853309e5034e1968119002a1e643b487af02f2174406981d50b5d05e640e832d023200543cc877b0f820d0c374866d02f1075608c877b0ed20cb400a87990f820d0c39384450f4a0ae439f417981120d5a0abc3d5042627b208cc0a70e7d034e4fa878a819300943cc40a7871a02a41b480c1019202a41c688c1135e1f340ab8067053e029c02a40c9871a003400781d516de28640ac82ff02f10306054803d01aa032406089d7054226bc26881fe8193034c1c688ef023207544c980c8855b) (q (ReplayFast.packedGroup 6 0x540318b1b02d214920cac0450c6220cc27f84fb034618dc29185d70c6624941a183c9072e0e6417480fb03361fc4377876912fe1cc403e81690329066e3b1866111aa005a0cac4f906a601143188833072a13fc1158633124a1fc432882cb0eca018439886ff0ebe055400640ff90fa18cc3188925102a022207bc9870089000e1a1881d1066175c35f835509fe0a3c07f80f701a207241548002831f101c164417b841a28d43988733063e231c39c41598dfe1c0438381c5118d045e2038092803f096c00f8117002a010c4b4877f04660a1c3e4414f861604245ac41178e221cac00f88bb088e14f44bd40cd85be117a015c40d0055007e00f8537019a13c2067c4a9030e01b40d840cd803e111c39540c98a6e20d200fc01f0e2100e656b838702b200e417f808f06d2022e20783308073009450e80cc803f1db43e080250086007c3bf8343022e25a43b687a9049608cc0f0401f8f76007c20080358426103401a401f8eda1f0412d87b3004a010c46e878e8003033c000868b08020322000c0cf00860f140678043078e0f2c00f865f0a6e1e2c231817b0286104c27c81830c4e18240ef81330b1615f431585590c4a23442c985ed10020f0c0c784970a62094400082350336133c1f982768003053c01c8a450002022a0c7c42f0b862912067c0cf02f7101c06440cf860a033c00f84f9004a14f422380151176063c1e1817b007629c404080c9081e113c59d8b07127e2a420c7c06301920f0c5478053081a0d34182414381761e1a067c0bb0e39007e00f84f081931e2405dc3cd078a01140128042803f03240678045079a197c1e180bb003e10fc38e40bb808a0f3432f84f900c6050c0c780ba8287050c39a418f808a0f34182815b0e05033e0648045079a197c1e1843d003e00540ca878881930f0c0128043078a033c0c7807d004a010c1e283c301921d7c19b88a703c6118c3c484010d15078e52e8544831f009402183c5078614b4294826711ae063a0dfc52d0a52099c256818e832b0044547840f05ca11ec0c4840d08be0c8c18c8588828710ec21f814300c5060e3c78a7b0f0904060ca850a801b07f40fd86f3044e0ab40c18101001a003c04d404380861c7a0acca1309ae082c1428b0e818b284c06284d68087010c39b40cd870e284c31f83be8087010c3b980cd09ea1c1406a80a902e207fa066c0430ee60e3438240438d6e1e4c38280430ec203ac41488df0f2a03343cc404380861e640ac879502d21cda0acc0430f3214dc22387050d6e1e4c3b085af0f06197c3f740438ec2010c1a986b70585010e38286b70f26010c3b0829902b214cc02281bf0f2a0bac556865f06dd06fe35b8793066e19741d484990f0606fc1c58465062216c447081e30d5d0566382876100861adc3c980eb11be1e54066c3a90f0501c62028159127a01c401d80cd03fd01c60ac844507fe0532036c07100da06b2062c0c5041501461408050836314dc40581eb063606c215bc23b03f9056e1c6815a8517125c24c82090089079e0f385330106063c4dc831c84db02a445b8507154d068602981a080cf019c1b340c981921e2a0c7c1ad00162ba4296412d87fe0202070c9bb0e89026609682c6802301b40768099002203840e6812705160eb2070c40d0131028e06184fa813303b405183a707622cec15b802501c214ec04c8189055a06bc0248123075a063c2078095080e115c04e844909be017a070c0ed01460e9c1d88b3b004a0adc04c8189055a08e41158123008a09b42078095013a1c4427f861f103621bc39a40a38132049c0928a7701c2260a04cc06f0132049c07682290292028a0c7c35908060d6a070c0ed04460adc16b818f01c201521adc4050802028a1acc12700de1004201809883bf12740ef434d881e08ec0c4832286971e3458983c5004a1e6a02cc5d7106613ec27f8399072e11ac23480fb04fe0c3c0238040804f009c02c4017802e11c214ac027002e0a52044c01701110ca600b8a988623005c01384ba858f009c00b85fc8557005c0138b528463005c013823080c3005c03042a3804e25aa002c02700090916013854683cb009c00b886a8393009c2a541b3804e005c3ea4133804e005c2b74109802e009c2b54103802e1532023c017008d03de00b856281cb005c2a440d1802e157a065c0170fb101ee26e807989c62a7c099405b8a5608a409082f0805b07bc3ab402b813622140684027804e1a9420386a88053101c0a04027969e00ac35085f90b6a016c34c86b10052009c0168691105e0b1c34a402b8d6200a4489868480531ac403c802b005a1a2435484310d7200ac01485fb0ffe165431a807b14821a3203dc42b081e103403d89870d3901ee00a824501de019c1d781f914e101e62ae86a1005600b429985370d6a1ab447a86ee80b7016c34e8349005600a401683c512160de203bc01709f613fc1cb839903460ba407d847080b7009435c86c7004a1ae41e68029005a0dda02cc1f10195015e072809480871e64041879a808316f4167403f86e2174443b88330bc623543778762802f1af400b86d500ae0164020805b007e010c07b866500ee01e40f286cc80f303dc37686d905ee1b1201ac40f0139005e37686c100f2016c02c8057008600fc0208017106202b422284470de21b3401a86e908c6247444b401781ee) (ReplayFast.packedGroup 6 0x103c20680910802047c05180bf01c603bc04e83bf05a629ac22f40bf83ea0daa04ec049043e103420780ef0122038c08f80a3013a101c200821b00d602fc22f8a6b00aa06d4100813e813b251c22f809d017f0b7c0b082f506d5027655d832110150126207840d009101ae1338265000d012603580490802033c22e822701e202fc0c5826705be0c8443f809c81e30d1428380f6819f100403580f104ce03cc0678537013b03e404e86fa81f3007c04a82130e7e031c1c682fb051a03ea067c0f104ce033c200806b03da03dc07c80950192031c1c68a1d05f503ee025873881f30d7c27940f781121bea079c533068903c60678abb017e05f445b80f10016048c28f80a10fc211cc10c845e81e3074405e87e908bd02fe03580490df6027404480950342048c04b80be819f101c128849708b2028c1138267098608ac02280830dae007a064c0b3018e0e3416a808881670e1c12f406b881a103c0f48095024601ac05180b3043207f2059c22708be29ac11d40a3833a276a035c45d044e08ec17a82f306d501262078011004a094455d826f13b601241d383ab05ba02242038011018a06b2024c025008a103c035801f14e202f4203822b009213fc32d861f073e206c28c8001070e2b8204bc10f049d02261c68164810b18cc43b89eb0e0501ee312887713de1c0a03cc01f00061de2009c78b0f0a1dc4009875e80ef046c588407180fa1d5a026c0e5009901b618e806d04d1006640e85eb06aa0d741a380190af6040c0cf81a30835010e021879a808f128c29a80470a5501ae1d8840d04ad008e01181e680b7111c45d405983220b12023c26704ca002c256847710060c8422f82190a1500fe27d84ff0d86068c1778016805f056c00a87650eee1e5400183c90f66002404187510f5e0cdc33d402781e200943ca8777004e050c15e40278eee000c3d9853311bd007620781aa801f04bc4744003801e000c00e84010f6d0076001800f0ed2021400e802500860d0c3d282170575000e0018085005e00740128043007e039c0238337000600740128043005e021401f80e7004e01dc1c5834304f60ff4095802b150e1f341158174808f1d8c3b28651011100fe0018027001e00bc200844b02a1009e0018085005e1d9c37587a301ce1c92001c00f02ae021400e8001005e00941a980030eca235402385e3045607f404b816c800700bc1a9801d000200940218343004e011c46a8301046a178c2f0865911a205b402c813d0005009e38c8353001e13e4042801d005e00040128043068601c413d82bd02ae235418982a501e600fc328876305661bbc2318a2f004e189c0de8132809f14dc0118315062d003e00e8537060e02cc000801d022a009402180c9019e013c007807c809f0d0c3c481ef0b8e0ac438c400f819e02cc00e8537037e22f4007805b0a560bc409081490399003e059801d0a6e06fc0428115004a033c061802f0002010c1a184f90a4e0b6418d800f0292013c03d8493028e089c11585010c4a21dc192404f809e08e40a38184801f02cc00e8537037e149c16c831b010a033c0008115005e0094007805300f2025c1358adf00d6138a03cc35302da1894051400f8166007429b81bf0a4e0b6418d8127019e030c0008115005e00941a984f900f2124c07b809702da18942088501001e08ac59340f782ba07fc04240cf81660074042853710fe128c2958127062e033c4a38479081e103404f82b7159d033e43f831b064214dc251852b022a117c0c881a500f10326017801d010a02cc0008537004a010c1a187a10eca1fc42e287ad0b4a21fc25183970a560b3409383170192118422f8191081e06945278219104503263d087650fa61fc2059c01d0a6e237c08a86f8810b1aec042802f003a009402183430e76192439c80890e7e046451a80b281130d0c3778463100218943138a2b009604ec4688609037a07cc149829b000a091417085bd03660f2c16781a6810b1cd4017801d004a010c39d86490e6227d404485d080ef1bfc3758706805f0974017801d00ee03240694077898e01dc203801d004a010c2d7840b010900be00e802f0a6e034c0128043019e16bc2058407010b0004042403f86a613e401f80f2810b0d4c215834309f210241ff80850146030c07986250c52069c51689250a4600fc0f8857511aa19ca067c01d005e14dc0698077880e10fc21d80930146123c03b402f803a03ac067818701a6229c01782b90c4e18a43048523111601dc277838b0e32000446a4077887601da067c0eb003a03dc21e87e70716033a07bc0d307860074012804306860d4c27c80f7041a09c41ff80f3007e063c00e802500860d0c27d81a70c4a187c314827f124a1694291835706aa0e644c7808705ce0a9a07bc127159e237c0d640778186074a023c8e711a900761a980f9003a05dc021401d808a03dc318883309f60f241a185d7072e0ba427f81a3073203ec31b852301f2104c0ca801d04fa011c2d380770539065607b8633124a264203bc8d500ed03e627c83530362010c00a819501f21c841268738832b005427c8719049a1cc207cc0450362010c0cd86290a46187c2cb8625124a0d4c031824100fa065414c89650aaa09841aa835d09d20d1c1178211041e03e40e080df0b0206ca0d8c0f7032b18c4419819b032a010a0cdc35309fe)))) (q (q (ReplayFast.packedGroup 6 0x1dd442489010ace118c0258895092e126c44b829100820fe41e183cb0a6206cc16382510b1e03640bf8230808304bc04c40058802001c03e80450052012417b8043079221f431986310c6a21dc46885d70c12018c04180d300ce0c9c1a7835106860ce419a833b0caa12640b388c90bee23340f2800500820e6a033c97b04da188a031c04500520bdc02183c9003e09cc001838b071a01da024c049000e01f40228063003e00044bf4063800e09040148049008a020c06080d30a5e005431b865f12ad012601485af0056112a014c0490106045c0248083065a00a4024800700fa097446f8533008a1f6c31b8523080e013e0a08767040e010a014c029080e1e22024c029003e000c024877105061c0a024c049087e00f400f8003009e035438d404f809210fc37c4049803e000c2d788310e0100a6003807d009200a4021804f003e000c0b4877b107a18a42918066809f0db4024804f00c610ec4da40638106055c1b68049009e00a405d838f13aa1c6c03585e3124a2ab41448706809f013c1ff80eb0106034c02480290086101c3bc8767066e136c390404f80920db4014811b0176001c03e8533064e0112014c049004a05a402780d3008a001c03e80bb0c9e18c44198029003e000c27d83ff055d013e0248025008a02ec003807d08a21c02024c40705061c2a01ac0ad070e09ca015c083003e000c38d86f901821c52004c049001a0124200804900561e2c3af8659000e01f401280430f0a1c0c4bd8533003e060c231804b0c4e167c00482970c12036c06c849b058e225a015c387005600d4062840100a20d8c045808e806b23ac01a40498f121d9c02480ad0e490126024801f01261c940278ad701ce1cf2027c00700fa151431386091132055a024c38716921f9a011c0070a66008a015c401001a112c418400d800e21fc29b84a3009e26f4200852b070e01cc0e881cb03ea08b431f8946800f001c048800d000e00ac042805b0e1500ae00380490f12001c0ab802b0126018c4468766805700ac2098007065e2b5a031c063000e1eb2015c02b00d201ec00387a302b61c2a024c0070e4a0124056801f0112001c06184fb0c4e18240448049015a026c003801f0126030c5a0409b83860122048c003065e007a044c0fd010b001c392407f80061c6a03dc003001901a6003873c80c7018c034871480df14f4417406380d20124060806280a30e1c059805106d101ae1fa83370dfd01a6024816f00c7001c3854049801a000c015c01f000e0cba006c0070ef100264d2801e800f001c115804900d1001e03480070012007c001800d00c604643bd84ff0c4e1824200877508c61c041c5875d1132125c3fd840f020e00aa034c0070012007c001873280c7002400f8003000e1ccc00380630236002400f8049045613fc3128877000600042038b1080cf27243ae4049800e002400f80030e02103c0fe8011881a026a006c009003e000c003865500c6010c1068045067a191443e86330c6221dc41985d709fe08ac11a82370e66003408d840f0ee20e641cb80d705d21c0411180bd01a209bc2bf82a903fa044404d80dd04f202dc167830f06f10036004801f0006001c0318045067a21f431888330e6613fc1158011080200340aa8700801b001c031800c8023007c001853d11be1c02004c0070092004402280090106019c034873280cf002438a40118a6607b400881cf0a59012602480091331012600380630012020c02187330e6a1cfc1808730802312cc03540078022001c24b8049081e019c20680e301de03a422c819d044201bc11580450cbe01ec1dc81dd003d01ee53e83be80df001c2078067081a03a40ce82e5080e1004044806f0012017a037c40f081a0224033809106ce00ec008800701d206741b5828d008a012422c8221080e0b94200849702be04fc1a284ed0aaa1c240a686330e7e16c438e88fb0e31019e003804911c500460038049081e004420680e311c5004620780070092004402a80b311c610340484011881e01240c480110146135a008c049128608fc0c48053081e02fc1df40078092103c2068401019a088c037807b00ce0d9450e818b0092103c203806f081a022404e807b018a0afc1b38af3014210041b28a1d05f2033422e8011031a08241f4807f065604a4003407b8092103c206806f01120334111809d080e0514200818d007601ec041800913fe19f40b9871480f70124207840d019a01ec067809480f70e1c00f80010092103c04e8011008610340378089016a031c0928531008a021443e406f80920334111822b081e103404e8011008606340c4810f116e015400f806f000e032404a80b3016a28fc0db8531008a01ec27f40f186922da41b940c9813a01240c488b7019a1034067406f8092103c04e8189116e0334111810f00aa103403780c9019f07a410a40c981920252066c09d081e10340c480e30122087402a81fd019a0bfc1b4838d0df50336207840d0122027410e81fd01ed00460c6818900222a3c538800b064207da04ec049081e027405fc40d01de08a204ec049081e0274051c40d012208a204ec0a3013a0c0c17a845e813b012405182250139028e1b5840103e90276024805508022a2c1df80be8093012410f811f081a103c077809101c6100405180bf013a03cc3f083b91576033204ec049043e) (q (ReplayFast.packedGroup 6 0xf441e18671000e189430f89250b2e00243ab819304aa08bc009801b01ae0eb41d3801905ae289409a805501ea00740d981c1005a083a00ec5810546037c0438356803700043ab802d042100661d6882b074e0b5c5128055013e015c44280148013006420781ab02c600245128097044500260d58163144a025c0044019803a103c5128163075a0b5c5ab823b001320ec05e882b0012002a003c001003e01d41e48043078600943e28671107a13fc0388235003a103c2008a250f4e274415581bb000e002c01b80ed0036002200bc01f00ea21f4000877d001e19c426386310c6e20cc29184fb09fe0fd411a82ed002e00642098030804b00043e2877d003e01d433884c70f1a0d2c1a0800f12fe01c4012804300ba08d401482e301a2101c3d8841d006618cc3188061124a20cc01f88a88067098c0328108805300043388741046a2d5c1288519049218cc31b89250a4622a401983f505820c240264025803e03fc03a401f8802101c014801f00021e9c3d8878d06961df43f7876a803f004c0128043003e101c014802b00021f143c6870f000226bc3b5822b0ab627d2007c237001d00be23688ff034e1784089402b80021ec2014c01300021dac0008025003e1f1420087a70ce2009c021802b046e08d4017877d0686287c2368028805f000400f87c5004a010c20080270f4e00ac115840d03d207f2015c00109fe189449280150fe2000c3be4029918e120c0f88328804f00043944023800208ec3a0401f88ee227c29a86cb003e11dc02384a3004a043c12381af03520164206888114e5007e23b8535008e128c558850b1416008429582f514a1000e0018aa4802b0004387401380021d02004c12702460eb40868094800f058c41d400580021ee2001c99305fe26bc46083890476299a000c01300120014000800700fa1cfc18286fb002a1ce4398891311d60cdc3998003003e14cc01140158002002439a8305000a1cfc00980070df61cc419b8015008a038453c86330c6a18dc39d85b10c12148c0b783fb0e6610dc14c833308ce04c200ac001000a1cfc0098731066e002439a80250086136c399816f00521cea004c00900021aea004c001000e01f40048027085600540bd40278012001401580150eee1c8c3848043071624f40138041057900ae009800105d61bea004c36d000a00ac2158009002602b4037402b80021cec20380010e7900a600080050e6a0c14012804b0085008e33d8044800b0004002801300b61bea009c0010e290016041801f00061ccc000c00700fa00a400080050106007c0098003002a1ddc3ae883d0086189443b89f50ee2055401540058052004c00a80050002034c003807d004616bc27881790006007c29980450cbe0cfa011c013000a01e400287670052008c2258013002a010c00080d3005e00d446f853305fa0112017c0010052009c0178044806b004c01480150002034c0bc8043000a0a82011c4450002034c01a8005002600a400a80430046024c003807d007201141e4851b0c6e148c02740398052004c00a80430002034c0028533004e237c1508178806b00143b340238126007c56b8003134a1d72009c0a700030014014800700fa1be400080230126004c01a803b015a007c01c81d70a8900ee00287790df200140118013030200a401d83c3000200d4001801f0a6613145368101097e0764456403b800a008c00986f903021de4021876702ae23542f18925061900d601a803c8047000437c8029000e01f404181150386007c022801500060cf44bf40138df200ec0964001800a00a4000801f0106008c009400180521be401d8081000a001c03e80030002030c38480490ee2002451c80448093001c03e80290e12001437c803b0102030c37f8001056213e40f78253045e171c0a58349001b00940214005800e01f40f78029001a0054002840102b101061e48044807b005402180450792001c03e803d15d618cc31b89250a4601ac15d403d8ef62bbc33d400d800a0034200840f06620142006c00d037214cc04180050027001c022802904821bfc29786330e1a1c2424c89a70e0500360248013000a0104006803d003e0094021800100521c8c37f870d05a20022025c2d102ad00f600f80250086000400380291226045401e4041802600140148041122620a402f4049905e004e009853d009200d40154049800a1c0c003807d003e004c02280290002001443e86370a4618c42cc88330c66095437f81ef066626740cc864101ca1c2443b82b1134e0ddc24f84a1017206ca020c0050df1004e29b8029002601241c38040809313d4200844b02a60cc41b48ab906cd010629b80050802007c00080070a4a18a4291806b02ad00f629286250c5221dc291806b0e061ebc48487688027022c0ff4005800e001400980d511760e34054815b12f614cc01e817104062b6c0854013800e001401280290082020c29980d311be100408d8179002602ec345875f053202bc3054013800a010429988df004a046c20080290106034c003807d0086009c00982d10ca2012448682b5056619fc0f785f301e2032c2174049800a14cc04188df01a6001c24b828b00da229a020c00700fa00940218029003e000c3bb86550eba08bc41e86250c4e187c31485ed10ee18242cb852313ea1dc42d7838b00fe111c49e80d3023a) (ReplayFast.packedGroup 5 0x10c01c80590009000e00a80010016001400380430026011400182ff004600dc08280468017000401e800b00090006002802b000e009c00a8021006a01c403a816b04aa08bc004801b00ca000c00c800110b20ac443d8a39001e18c40ea84e908de00c40cb400b802e016401180bd044e002c0c4803a803b007c00e4039807e00e40334013954a004a01fc03f0025011e1358012808b264c00940438152004a001c003002500c6081808c803b00740184041908e076a01ec007000900ee02980548073014c02b8054806326f40f68275039e00c2008c01100bd00de008805c800f00440034031802200ea012c011006d00860088024803b004400e401780ae010a005c045007a016c027800a8023004c0358021001a011c00b80090686004401688c7003500460138005002a08f40fe81fb02a60042010c021008e004c018807512ba005a018c021008e01d400b80710686261c11e8633124a2602010c013007201d4018800508ee01b403880270042012c020850f0456012428c80630c6101261e18048804311dc0108b5b00a218e402a406d88ee016411e8869044e01440258b508093012c0244031800a1004009800500ea00240238017006201b40378633124a1fc400d406f930e01b65058051009600844a2406b88020012034c4070009011e02380128087010402c804280cf0dac4ca8042808f005405580a9004e0e24023806d116e0dac4ca801900e201a4129806b00ea019c0528ab5008501ae0348015004e0e2400c8001001a2a8c331802910ee178c0354069802a009c054806d116e0dac0378021053e02d40ff8153012a035c1158389008e006400d802d00e208140338075001a2a8c014821100d21672037c9af002901b61218aa680d7006c4e4800c80d3148c4e440678a2200540238027071202a4000887d0c6216640388067154e22dc286850f006211dc00240678456008447e83b901ae0dac14f81ff02a60252023c23d135d00f6023803c80b31034207805880cb27443e8889480c729340214061803e001202fc025003600a4000899a8093010401e403390360f5c019404580920114005405d872a0efa021c3ab0085016e1d3804280b303bc0214057875e010a029c3b3008501461db8042809f03b4021404b876a010a024c3df0085011e16d8042808b0f6c021404185ae010a01fc05303f100f61d28042800300041a5402d800200b201dc001038d00e60008b3c806f000456e4035800219c2018c0010a7d00a600087be804b00043e2401d8002150200dc0010ed50066000878c802f00043be400980021e9a003c001003e1f143be8025002e01d41e4804307a6))) (q (ReplayFast.packedGroup 2 0x165c20b82e1041e04e40f24003805200060348061000a100400180010056002403a84c7004200d400c83d5069200bc20e800f000e096425080b10dae21ec31b8235009a1332003c021069210741ea802f000e23fc2e885e10c6227d409b814f13f1001e010803508de0a5406880330bbd000601e8001002a) (q (ReplayFast.packedGroup 1 0x4010800908c60042003c001004a00740008021000600d4012800d0012118c0158071005a076c11782530b3e010431286270c3e24042f688d10c12) (ReplayFast.packedGroup 0 0x28407000a100400280070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h112 h113 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1320 u89 89) u122 122),(R u121 (R u113 Z2519 113) 121),Z3823⟩,⟨(R u71 (R u70 Z344 70) 71),(R u65 Z1670 65),Z2788,(R Z3943 u12 12)⟩,⟨(R u70 Z664 70),(R u70 Z1950 70),(R (R (R Z3183 u46 46) u58 58) u61 61),(R Z4021 u12 12)⟩,⟨(R (R Z1028 u5 5) u53 53),(R (R Z2219 u105 105) u123 123),Z3443,Z4122⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1476 u89 89) u125 125),(R u113 Z2573 113),Z3874⟩,⟨Z454,Z1736,Z2824,Z3965⟩,⟨(R u71 Z727 71),(R u71 Z1999 71),Z3245,(R Z4041 u20 20)⟩,⟨(R u6 Z1076 6),Z2306,Z3613,Z4147⟩⟩,⟨⟨(R u6 Z256 6),Z1517,Z2684,(R Z3903 u12 12)⟩,⟨Z507,Z1800,Z2856,(R Z3981 u20 20)⟩,⟨(R u65 Z824 65),(R u57 Z2067 57),(R (R Z3316 u96 96) u112 112),(R (R Z4060 u26 26) u60 60)⟩,⟨(R u7 Z1126 7),(R Z2381 u112 112),Z3690,Z4163⟩⟩,⟨⟨(R u71 Z301 71),Z1550,Z2753,Z3925⟩,⟨Z610,(R Z1901 u69 69),Z2908,Z4003⟩,⟨Z898,Z2158,Z3373,(R Z4104 u100 100)⟩,⟨(R u32 Z1178 32),Z2422,Z3759,(R u32 Z1178 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u27 Z1336 27),(R u121 (R u113 Z2528 113) 121),Z3829⟩,⟨(R u1 Z376 1),(R u113 (R u65 Z1682 65) 113),Z2796,(R Z3947 u26 26)⟩,⟨(R u70 Z673 70),(R u7 Z1965 7),(R (R Z3205 u122 122) u125 125),(R Z4026 u12 12)⟩,⟨Z1039,Z2253,Z3488,(R Z4127 u53 53)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1480 u89 89) u125 125),(R Z2593 u122 122),Z3878⟩,⟨Z463,Z1744,Z2837,(R Z3969 u53 53)⟩,⟨Z735,(R u71 Z2004 71),(R (R Z3258 u123 123) u125 125),(R (R Z4045 u20 20) u60 60)⟩,⟨(R u70 Z1091 70),(R Z2326 u125 125),Z3645,Z4151⟩⟩,⟨⟨(R u70 Z271 70),(R Z1529 u96 96),(R Z2694 u100 100),(R Z3907 u26 26)⟩,⟨(R Z526 u91 91),(R (R Z1824 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z3987⟩,⟨(R u113 (R u65 Z837 65) 113),(R u57 Z2076 57),Z3320,Z4079⟩,⟨(R u71 Z1142 71),(R u48 Z2385 48),Z3710,Z4167⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1581 u91 91) u96 96),Z2767,(R Z3929 u53 53)⟩,⟨Z618,(R u6 Z1915 6),(R u57 Z2928 57),Z4007⟩,⟨Z928,(R (R Z2167 u105 105) u122 122),Z3380,(R Z4109 u100 100)⟩,⟨Z1202,(R Z2429 u112 112),Z3775,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1451 u61 61),(R u113 Z2537 113),Z3837⟩,⟨(R u65 Z399 65),Z1696,Z2802,(R Z3955 u100 100)⟩,⟨Z686,(R u7 Z1973 7),Z3211,(R Z4030 u12 12)⟩,⟨(R Z1051 u69 69),(R (R Z2274 u100 100) u112 112),Z3550,Z4131⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1490,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3882⟩,⟨Z472,Z1754,Z2843,(R Z3973 u60 60)⟩,⟨(R (R Z789 u96 96) u112 112),(R u48 Z2019 48),(R (R Z3263 u123 123) u125 125),(R (R Z4051 u26 26) u100 100)⟩,⟨(R u70 Z1099 70),Z2361,Z3654,(R Z4155 u60 60)⟩⟩,⟨⟨(R u70 Z278 70),Z1534,Z2729,(R Z3915 u100 100)⟩,⟨(R Z576 u92 92),Z1880,Z2886,Z3993⟩,⟨Z872,(R u57 Z2083 57),Z3331,Z4084⟩,⟨(R u71 Z1150 71),(R u48 Z2390 48),Z3718,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1589 32),(R Z2776 u53 53),(R Z3933 u60 60)⟩,⟨(R Z627 u69 69),(R u70 Z1935 70),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4011⟩,⟨Z993,(R (R Z2191 u44 44) u59 59),Z3386,Z4113⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z2433 u112 112),Z3784,(R u57 (R u27 Z1231 27) 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1456,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3861⟩,⟨(R (R Z442 u12 12) u26 26),Z1707,Z2811,Z3959⟩,⟨(R u71 Z717 71),(R u71 Z1988 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z4036 u20 20) u100 100)⟩,⟨(R u6 Z1067 6),(R (R Z2299 u46 46) u61 61),Z3591,Z4136⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1512,(R Z2645 u123 123),Z3886⟩,⟨(R u27 Z493 27),Z1769,Z2850,Z3977⟩,⟨(R u1 Z798 1),Z2034,Z3301,(R Z4056 u26 26)⟩,⟨Z1105,Z2372,Z3665,(R (R Z4159 u53 53) u60 60)⟩⟩,⟨⟨(R u7 Z286 7),(R u32 Z1543 32),(R u113 Z2739 113),Z3919⟩,⟨Z590,Z1889,Z2902,Z3997⟩,⟨Z886,(R (R Z2141 u44 44) u58 58),Z3339,Z4088⟩,⟨(R u71 Z1156 71),Z2401,Z3733,(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1640,Z2782,Z3937⟩,⟨(R u6 Z638 6),(R u70 Z1944 70),Z3158,(R (R Z4015 u12 12) u20 20)⟩,⟨(R Z1002 u92 92),(R Z2196 u59 59),Z3413,(R Z4118 u53 53)⟩,⟨Z1312,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3791,Z1312⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1321 u92 92) u122 122),(R u121 (R u113 Z2522 113) 121),Z3826⟩,⟨(R u71 (R u70 Z345 70) 71),(R u65 Z1673 65),Z2790,(R Z3944 u12 12)⟩,⟨(R u70 Z667 70),(R u70 Z1951 70),Z3198,(R Z4022 u12 12)⟩,⟨Z1034,(R (R Z2220 u105 105) u123 123),Z3445,Z4123⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1477 u89 89) u125 125),(R u113 Z2574 113),Z3875⟩,⟨Z457,(R Z1741 u100 100),Z2834,Z3966⟩,⟨(R u71 Z729 71),(R u71 Z2000 71),Z3246,(R Z4042 u20 20)⟩,⟨(R u6 Z1077 6),Z2317,Z3619,(R Z4148 u53 53)⟩⟩,⟨⟨(R u6 Z257 6),Z1525,Z2686,(R Z3904 u12 12)⟩,⟨Z513,(R (R Z1820 u44 44) u52 52),Z2857,(R Z3982 u20 20)⟩,⟨(R u113 (R u65 Z828 65) 113),(R u57 Z2070 57),Z3317,(R Z4061 u26 26)⟩,⟨(R u7 Z1127 7),Z2382,Z3696,Z4164⟩⟩,⟨⟨(R u71 Z302 71),(R u27 Z1553 27),Z2764,Z3926⟩,⟨Z612,Z1905,Z2909,Z4004⟩,⟨Z911,Z2161,Z3375,(R Z4106 u100 100)⟩,⟨(R Z1186 u20 20),Z2424,Z3760,(R Z1186 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u27 Z1348 27) u59 59),(R u121 (R u113 Z2529 113) 121),Z3830⟩,⟨(R u1 Z377 1),(R u113 (R u65 Z1685 65) 113),Z2797,(R Z3948 u26 26)⟩,⟨(R u70 Z676 70),(R u7 Z1967 7),(R (R Z3206 u122 122) u125 125),(R (R Z4027 u12 12) u53 53)⟩,⟨Z1041,Z2259,Z3491,Z4128⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1481,Z2594,Z3879⟩,⟨Z466,Z1746,Z2839,(R Z3970 u53 53)⟩,⟨Z739,Z2005,(R (R Z3259 u123 123) u125 125),(R Z4046 u20 20)⟩,⟨(R u70 Z1093 70),(R (R Z2327 u105 105) u125 125),Z3651,Z4152⟩⟩,⟨⟨(R u70 Z272 70),(R Z1530 u96 96),(R Z2696 u100 100),(R Z3908 u26 26)⟩,⟨Z562,(R (R Z1825 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3988⟩,⟨Z845,(R u57 Z2078 57),Z3321,Z4080⟩,⟨(R u71 Z1144 71),(R u48 Z2386 48),Z3712,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1582 u91 91) u96 96),Z2768,(R Z3930 u53 53)⟩,⟨Z619,(R u6 Z1918 6),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4008⟩,⟨Z931,(R (R Z2168 u105 105) u122 122),Z3382,(R (R Z4110 u60 60) u100 100)⟩,⟨(R Z1210 u96 96),(R Z2430 u112 112),Z3776,(R Z1210 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1452 u61 61),Z2541,Z3839⟩,⟨(R u65 Z405 65),Z1701,Z2804,(R Z3956 u100 100)⟩,⟨(R u7 Z697 7),(R u7 Z1976 7),Z3231,(R Z4031 u12 12)⟩,⟨(R Z1053 u69 69),(R (R Z2275 u100 100) u112 112),Z3575,Z4133⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1491,(R u113 Z2621 113),Z3883⟩,⟨Z473,Z1760,Z2846,(R Z3974 u60 60)⟩,⟨(R (R Z791 u96 96) u112 112),(R u48 Z2022 48),Z3291,(R Z4052 u26 26)⟩,⟨(R u70 Z1100 70),Z2362,Z3656,Z4156⟩⟩,⟨⟨(R u70 Z279 70),(R u32 (R u27 Z1535 27) 32),(R u113 Z2733 113),(R Z3916 u100 100)⟩,⟨(R Z577 u92 92),Z1881,Z2890,Z3994⟩,⟨Z873,Z2117,Z3333,(R Z4085 u53 53)⟩,⟨(R u71 Z1152 71),(R u48 Z2392 48),Z3719,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1595 32),(R Z2777 u53 53),(R Z3934 u60 60)⟩,⟨(R Z628 u69 69),(R u70 Z1938 70),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4012⟩,⟨(R Z998 u92 92),(R (R Z2193 u44 44) u59 59),Z3388,Z4114⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u48 Z2444 48),Z3786,(R u57 (R u27 Z1232 27) 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1457,(R (R Z2566 u49 49) u58 58),Z3866⟩,⟨Z450,Z1710,Z2812,Z3960⟩,⟨(R u71 Z720 71),(R u71 Z1993 71),(R (R Z3235 u61 61) u64 64),(R Z4037 u20 20)⟩,⟨(R u6 Z1069 6),(R (R Z2300 u46 46) u61 61),Z3593,(R Z4137 u60 60)⟩⟩,⟨⟨(R Z189 u100 100),Z1513,Z2675,Z3896⟩,⟨(R Z496 u12 12),(R Z1794 u100 100),Z2853,Z3978⟩,⟨(R u1 Z800 1),(R (R Z2059 u100 100) u112 112),(R (R Z3313 u96 96) u112 112),(R Z4057 u26 26)⟩,⟨Z1110,Z2374,Z3666,(R Z4160 u53 53)⟩⟩,⟨⟨(R u7 Z287 7),(R u32 Z1544 32),Z2742,Z3920⟩,⟨Z596,Z1892,Z2903,Z3998⟩,⟨Z889,(R (R Z2142 u46 46) u58 58),Z3341,Z4089⟩,⟨Z1158,Z2419,Z3735,Z1158⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u1 Z1644 1),Z2783,Z3938⟩,⟨(R u6 Z641 6),(R u70 Z1946 70),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R (R Z4016 u12 12) u26 26)⟩,⟨(R Z1003 u92 92),Z2201,Z3417,Z4119⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3792,(R (R (R Z1317 u89 89) u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u28 (R u27 Z1328 27) 28),(R u121 (R u113 Z2523 113) 121),Z3827⟩,⟨Z368,(R u113 (R u65 Z1676 65) 113),Z2793,(R Z3945 u20 20)⟩,⟨(R u70 Z668 70),Z1952,Z3199,(R Z4023 u12 12)⟩,⟨Z1035,(R (R Z2222 u105 105) u123 123),Z3446,Z4125⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1478 u125 125),Z2583,Z3876⟩,⟨Z459,(R Z1742 u100 100),Z2835,Z3967⟩,⟨(R u71 Z730 71),(R u71 Z2002 71),Z3247,(R (R Z4043 u20 20) u53 53)⟩,⟨(R u70 Z1086 70),(R (R Z2323 u105 105) u125 125),Z3620,Z4149⟩⟩,⟨⟨(R u6 Z262 6),Z1526,Z2688,(R Z3905 u20 20)⟩,⟨(R Z521 u91 91),(R Z1821 u44 44),Z2858,(R Z3983 u26 26)⟩,⟨(R u65 Z830 65),(R u57 Z2072 57),Z3318,(R Z4062 u26 26)⟩,⟨(R u7 Z1130 7),(R u48 Z2383 48),Z3707,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 Z303 71),Z1575,Z2765,Z3927⟩,⟨Z613,(R u6 Z1909 6),Z2910,(R Z4005 u53 53)⟩,⟨(R u27 Z913 27),(R (R Z2164 u105 105) u122 122),Z3376,(R Z4107 u100 100)⟩,⟨Z1193,Z2425,Z3762,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1428,(R u121 (R u113 Z2531 113) 121),Z3833⟩,⟨(R u1 Z379 1),Z1693,Z2800,Z3951⟩,⟨(R u70 Z677 70),(R u7 Z1968 7),(R (R Z3207 u122 122) u125 125),(R Z4028 u12 12)⟩,⟨Z1045,Z2265,Z3517,(R Z4129 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1484 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3880⟩,⟨Z468,Z1748,Z2840,Z3971⟩,⟨(R u48 (R u32 Z749 32) 48),Z2011,(R (R Z3260 u123 123) u125 125),(R Z4047 u20 20)⟩,⟨(R u70 Z1095 70),(R (R Z2328 u105 105) u125 125),Z3652,(R Z4153 u53 53)⟩⟩,⟨⟨(R u70 Z273 70),(R Z1531 u96 96),(R Z2697 u100 100),Z3911⟩,⟨Z568,Z1852,(R (R Z2884 u52 52) u64 64),(R Z3991 u100 100)⟩,⟨Z852,(R u57 Z2080 57),Z3327,Z4081⟩,⟨(R u71 Z1146 71),(R u48 Z2388 48),Z3713,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1583 u91 91) u96 96),Z2770,Z3931⟩,⟨Z622,(R u6 Z1921 6),Z3095,(R Z4009 u60 60)⟩,⟨(R Z950 u91 91),Z2170,Z3384,(R Z4111 u100 100)⟩,⟨(R Z1213 u96 96),(R Z2431 u112 112),Z3778,(R Z1213 u96 96)⟩⟩⟩,⟨⟨⟨Z35,(R Z1453 u61 61),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3840⟩,⟨(R (R Z417 u89 89) u105 105),Z1704,Z2805,Z3957⟩,⟨(R u7 Z701 7),(R u7 Z1977 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z4032 u20 20) u26 26)⟩,⟨Z1057,Z2276,Z3579,Z4134⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1496 32),(R u113 Z2623 113),Z3884⟩,⟨Z474,Z1763,Z2847,Z3975⟩,⟨Z792,(R u48 Z2025 48),Z3292,(R Z4053 u26 26)⟩,⟨(R u70 Z1102 70),Z2363,Z3658,Z4157⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1538 32),Z2736,Z3917⟩,⟨(R Z579 u92 92),Z1883,Z2896,Z3995⟩,⟨Z876,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3335,Z4086⟩,⟨(R u71 Z1153 71),Z2394,Z3721,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 (R u28 Z1604 28) 32),Z2780,Z3935⟩,⟨Z633,(R u70 Z1940 70),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4013⟩,⟨(R Z999 u92 92),(R (R Z2194 u44 44) u59 59),Z3390,Z4116⟩,⟨(R u57 Z1234 57),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3787,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1462,(R (R Z2567 u52 52) u58 58),Z3868⟩,⟨Z451,Z1716,Z2813,Z3961⟩,⟨(R u71 Z723 71),(R u71 Z1994 71),(R (R Z3236 u59 59) u64 64),(R Z4038 u20 20)⟩,⟨(R u6 Z1073 6),(R (R Z2301 u46 46) u61 61),Z3595,Z4138⟩⟩,⟨⟨(R Z190 u100 100),Z1514,Z2678,Z3901⟩,⟨Z501,(R Z1795 u100 100),Z2854,(R Z3979 u12 12)⟩,⟨(R u1 Z806 1),(R (R Z2062 u100 100) u112 112),(R (R Z3314 u96 96) u112 112),(R (R Z4058 u26 26) u53 53)⟩,⟨(R u7 Z1116 7),(R Z2377 u112 112),Z3670,(R Z4161 u53 53)⟩⟩,⟨⟨(R u7 Z295 7),(R u27 Z1547 27),(R u113 Z2745 113),Z3921⟩,⟨(R Z601 u5 5),Z1895,Z2906,Z4001⟩,⟨Z894,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3353,(R Z4102 u100 100)⟩,⟨Z1163,Z2420,Z3756,Z1163⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u1 Z1647 1),Z2784,Z3941⟩,⟨(R u6 Z644 6),(R u70 Z1947 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4018 u12 12)⟩,⟨Z1004,Z2203,Z3425,(R Z4120 u60 60)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3816,(R (R (R Z1318 u89 89) u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u28 (R u27 Z1330 27) 28),(R u121 (R u113 Z2525 113) 121),Z3828⟩,⟨(R u1 Z373 1),(R u65 Z1679 65),Z2794,(R Z3946 u20 20)⟩,⟨(R u70 Z670 70),(R u7 Z1962 7),Z3200,(R Z4025 u12 12)⟩,⟨Z1037,Z2252,Z3481,Z4126⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1479 u89 89) u125 125),Z2586,Z3877⟩,⟨Z460,(R Z1743 u100 100),Z2836,Z3968⟩,⟨(R u71 Z732 71),(R u71 Z2003 71),Z3257,(R Z4044 u20 20)⟩,⟨(R u70 Z1089 70),(R (R Z2325 u105 105) u125 125),Z3641,(R Z4150 u60 60)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1528 u96 96),Z2691,(R Z3906 u20 20)⟩,⟨(R Z525 u91 91),(R (R Z1823 u44 44) u52 52),Z2859,(R Z3984 u26 26)⟩,⟨(R u113 (R u65 Z834 65) 113),(R u57 Z2074 57),Z3319,(R Z4078 u100 100)⟩,⟨(R u71 Z1139 71),(R u48 Z2384 48),Z3708,(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 Z308 71),Z1576,Z2766,Z3928⟩,⟨Z616,(R u6 Z1912 6),Z2911,(R Z4006 u53 53)⟩,⟨(R u27 Z916 27),(R (R Z2166 u105 105) u122 122),Z3378,(R (R Z4108 u53 53) u100 100)⟩,⟨Z1196,Z2427,Z3763,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1450 u61 61),(R u121 (R u113 Z2532 113) 121),Z3835⟩,⟨(R u65 Z396 65),Z1695,Z2801,Z3952⟩,⟨(R u70 Z679 70),(R u7 Z1971 7),(R (R Z3209 u122 122) u125 125),(R (R Z4029 u12 12) u60 60)⟩,⟨Z1048,(R (R Z2271 u100 100) u112 112),Z3519,Z4130⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1485 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3881⟩,⟨Z469,Z1752,Z2841,Z3972⟩,⟨(R u48 (R u32 Z755 32) 48),(R u48 Z2016 48),(R Z3261 u125 125),(R Z4049 u26 26)⟩,⟨(R u70 Z1097 70),Z2360,Z3653,Z4154⟩⟩,⟨⟨(R u70 Z277 70),(R Z1533 u96 96),(R u113 Z2727 113),Z3912⟩,⟨(R Z574 u92 92),(R (R Z1875 u5 5) u53 53),(R (R Z2885 u52 52) u64 64),(R Z3992 u100 100)⟩,⟨(R (R Z866 u20 20) u26 26),(R u57 Z2081 57),Z3328,Z4083⟩,⟨(R u71 Z1148 71),(R u48 Z2389 48),Z3716,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1585 u91 91) u96 96),Z2771,Z3932⟩,⟨Z625,(R u6 Z1924 6),(R (R Z3099 u122 122) u123 123),(R Z4010 u60 60)⟩,⟨Z981,Z2188,Z3385,(R Z4112 u100 100)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z2432 u112 112),Z3780,(R u57 (R u27 Z1229 27) 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1454 u61 61),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3854⟩,⟨Z421,Z1705,Z2806,Z3958⟩,⟨(R u7 Z706 7),(R u7 Z1978 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4034 u20 20)⟩,⟨(R u6 Z1063 6),(R (R Z2297 u46 46) u61 61),Z3589,(R Z4135 u53 53)⟩⟩,⟨⟨Z141,(R u32 Z1497 32),Z2626,Z3885⟩,⟨(R u27 Z490 27),Z1768,Z2849,Z3976⟩,⟨(R u1 Z795 1),(R u48 Z2028 48),Z3295,(R Z4054 u26 26)⟩,⟨(R u70 Z1103 70),Z2365,Z3661,(R Z4158 u53 53)⟩⟩,⟨⟨(R u7 Z285 7),(R u32 (R u27 Z1541 27) 32),(R u113 Z2738 113),Z3918⟩,⟨Z580,Z1886,Z2897,Z3996⟩,⟨Z882,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3337,(R Z4087 u60 60)⟩,⟨(R u71 Z1155 71),Z2399,Z3722,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R u32 Z1611 32) u64 64),Z2781,Z3936⟩,⟨(R u6 Z635 6),(R u70 Z1941 70),(R (R Z3104 u92 92) u122 122),Z4014⟩,⟨(R Z1001 u92 92),(R (R Z2195 u44 44) u59 59),Z3412,Z4117⟩,⟨(R u57 Z1235 57),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3789,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1468,(R u113 Z2570 113),Z3873⟩,⟨Z453,Z1724,Z2823,Z3962⟩,⟨(R u71 Z726 71),(R u71 Z1997 71),(R (R Z3237 u59 59) u61 61),(R Z4039 u20 20)⟩,⟨(R u6 Z1074 6),Z2304,Z3596,Z4139⟩⟩,⟨⟨(R u6 Z255 6),Z1516,Z2682,Z3902⟩,⟨Z504,(R Z1796 u100 100),Z2855,(R Z3980 u12 12)⟩,⟨(R Z814 u49 49),(R (R Z2063 u100 100) u112 112),(R (R Z3315 u96 96) u112 112),(R Z4059 u26 26)⟩,⟨(R u7 Z1118 7),(R Z2379 u112 112),Z3689,(R Z4162 u60 60)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1549,(R Z2750 u125 125),Z3922⟩,⟨(R Z602 u5 5),(R Z1900 u69 69),Z2907,Z4002⟩,⟨Z896,Z2156,Z3372,(R Z4103 u100 100)⟩,⟨(R u32 Z1172 32),Z2421,Z3758,(R u32 Z1172 32)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u1 Z1653 1),Z2787,Z3942⟩,⟨(R u6 Z650 6),(R u70 Z1949 70),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R (R Z4020 u12 12) u100 100)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z2217 u105 105) u123 123),Z3441,Z4121⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),(R u121 (R u113 Z2516 113) 121),Z3817,(R (R (R Z1319 u89 89) u92 92) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
