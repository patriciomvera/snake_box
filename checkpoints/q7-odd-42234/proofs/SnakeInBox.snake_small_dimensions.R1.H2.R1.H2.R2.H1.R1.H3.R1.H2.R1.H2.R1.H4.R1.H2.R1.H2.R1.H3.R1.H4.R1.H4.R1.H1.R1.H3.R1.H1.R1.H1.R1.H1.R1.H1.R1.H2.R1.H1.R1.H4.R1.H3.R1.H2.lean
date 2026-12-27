import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2115163 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1639370194458083372) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 3244363) (lf 15235113123) (lf 15235113123)) (lf 8523341871) (lf 1117012018828214424)) (node (node (lf 1433745) (lf 1153052362061512880) (lf 1433745) (lf 1433745)) (node (lf 101716705222821) (lf 3252619) (lf 101716705222821) (lf 101716705222821)) (lf 125908377247941) (lf 69825498701903)) (node (node (lf 2080579607) (lf 17249067233) (lf 2080579607) (lf 2080579607)) (node (lf 91277957943850287122169894) (lf 13422878792) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120410282221763) (lf 15504023779)) (node (node (lf 10805813403) (lf 3227941) (lf 10805813403) (lf 10805813403)) (node (lf 170427658059798) (lf 136350717116456) (lf 170427658059798) (lf 170427658059798)) (lf 14027432137) (lf 9076870068535266164902))) (node (node (node (lf 172037) (lf 15906676909) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 3359063) (lf 99517413499043) (lf 99517413499043)) (lf 4228358193) (lf 12765570287405265141786)) (node (node (lf 1450129) (lf 139654621749478) (lf 1450129) (lf 1450129)) (node (lf 58827831861283) (lf 3506559) (lf 58827831861283) (lf 58827831861283)) (lf 6912860231) (lf 1144037465621479630)) (node (node (lf 1261021641035644936) (lf 3350935) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3288703017) (lf 17046757502) (lf 3288703017) (lf 3288703017)) (lf 6241787981) (lf 59930430971941)) (node (node (lf 4228112411) (lf 3457325) (lf 4228112411) (lf 4228112411)) (node (lf 34638576050203) (lf 125356808634426) (lf 34638576050203) (lf 34638576050203)) (lf 14295916691) (lf 128108608659625))) (node (node (node (lf 1122313) (lf 16040911055) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 3514795) (lf 56628003282983) (lf 56628003282983)) (lf 97322144410151951708749891) (lf 53332555817037)) (node (node (lf 14161207443) (lf 1153058410315186360) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 12483338298) (lf 1417261) (lf 1417261)) (lf 12101532530700077023300) (lf 123710025212121)) (node (node (lf 32437673631771) (lf 3326221) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550840499) (lf 15033573472) (lf 12550840499) (lf 12550840499)) (lf 8707854109071898132676) (lf 1062977070778040516)) (node (node (lf 8191210140627843104918) (lf 3424567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911211163) (lf 126458065109076) (lf 105015911211163) (lf 105015911211163)) (lf 121510330785941) (lf 136904835670185))) (node (node (node (lf 1417361) (lf 17248936169) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 3457387) (lf 26940786663461) (lf 26940786663461)) (lf 46734412161093) (lf 123709890928845)) (node (node (lf 99516071190675) (lf 210015244632126) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 16644087928) (lf 12685025453) (lf 12685025453)) (lf 119311039013001) (lf 8302034753247350751392)) (node (node (lf 837756402579759250) (lf 3490073) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 99517816152213) (lf 119856968712216) (lf 99517816152213) (lf 99517816152213)) (lf 16040730831) (lf 13208337187768711561254)) (node (node (lf 2885984291) (lf 3391811) (lf 2885984291) (lf 2885984291)) (node (lf 103916399665325) (lf 128658162139236) (lf 103916399665325) (lf 103916399665325)) (lf 188022797254678) (lf 131407546245347)))) (node (node (node (node (lf 1204357) (lf 15906726061) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 3490127) (lf 55528088969251) (lf 55528088969251)) (lf 8523341883) (lf 52233044189211)) (node (node (lf 1695879) (lf 679987) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 3449251) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172895966150788) (lf 6376087583)) (node (node (lf 2080563219) (lf 2105593) (lf 2080563219) (lf 2080563219)) (node (lf 16040468655) (lf 14630838362) (lf 16040468655) (lf 16040468655)) (lf 129206509461699) (lf 15772475619)) (node (node (lf 10805813397) (lf 3227943) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280873) (lf 116560312827956) (lf 136901614280873) (lf 136901614280873)) (lf 1728595) (lf 57731273498697))) (node (node (node (lf 1220741) (lf 61030076833839) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 3490135) (lf 125905692598437) (lf 125905692598437)) (lf 175926021685296) (lf 121510733439179)) (node (node (lf 1812111379) (lf 3080313) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 1106053) (lf 129204361732267) (lf 129204361732267)) (lf 127007486173379) (lf 1144036915530023070)) (node (node (lf 119309428007063) (lf 3514795) (lf 119309428007063) (lf 119309428007063)) (node (lf 11879686313) (lf 11275477032) (lf 11879686313) (lf 11879686313)) (lf 7315628109) (lf 13134568226422340206628)) (node (node (lf 6375858207) (lf 3211569) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455804051482) (lf 139650460008506) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1744981) (lf 136904835915977))) (node (node (node (lf 79791760605864921497911300) (lf 140203773485287) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912598055) (lf 3424613) (lf 6912598055) (lf 6912598055)) (lf 15235326147) (lf 53332555767885)) (node (node (lf 1220629) (lf 17248919773) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 14228168788) (lf 3288703013) (lf 3288703013)) (lf 12101532530700077006856) (lf 123710025179345)) (node (node (lf 10404224882845128286226) (lf 3260687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824083) (lf 15436226662) (lf 12550824083) (lf 12550824083)) (lf 6376005711) (lf 1062977070777794724)) (node (node (lf 6509830175) (lf 3359035) (lf 6509830175) (lf 6509830175)) (node (lf 855787295844155546) (lf 123159932829786) (lf 855787295844155546) (lf 855787295844155546)) (lf 119311307415701) (lf 61030211084363))) (node (node (node (lf 1679493) (lf 17248919785) (lf 1679493) (lf 1679493)) (node (lf 57727649128487) (lf 3342701) (lf 57727649128487) (lf 57727649128487)) (lf 97926090784102505085681668) (lf 15101304989)) (node (node (lf 117110136283283) (lf 141304358953183) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 1187847) (lf 15906349229) (lf 15906349229)) (lf 8560262138234951729288) (lf 9445746396616225063072)) (node (node (lf 1286173) (lf 3244315) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 128653061865496) (lf 103915996881045) (lf 103915996881045)) (lf 14966972615) (lf 135805726957799)) (node (node (lf 3422871587) (lf 3195205) (lf 3422871587) (lf 3422871587)) (node (lf 12685107357) (lf 136354877866086) (lf 12685107357) (lf 12685107357)) (lf 136904298930389) (lf 131407411962059)))) (node (node (node (node (lf 1335431) (lf 15906726093) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 3260753) (lf 55528357437477) (lf 55528357437477)) (lf 8523341855) (lf 52232909905947)) (node (node (lf 927837191354318982) (lf 2023603) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 3187075) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4899528771) (lf 8523603999)) (node (node (lf 83573018345606) (lf 3162371) (lf 83573018345606) (lf 83573018345606)) (node (lf 12819226791) (lf 15301927012) (lf 12819226791) (lf 12819226791)) (lf 1053955576194228418) (lf 15772442787)) (node (node (lf 14832345237) (lf 3457321) (lf 14832345237) (lf 14832345237)) (node (lf 136351858458792) (lf 126455917625396) (lf 136351858458792) (lf 136351858458792)) (lf 5704933395) (lf 57731273269289))) (node (node (node (lf 73735) (lf 69826438291503) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 3440987) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1597507) (lf 122610245001371)) (node (node (lf 3422740499) (lf 141303956299961) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 1187973) (lf 102816082649251) (lf 102816082649251)) (lf 1646665) (lf 53332689952801)) (node (node (lf 119309428007061) (lf 3211529) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959857203) (lf 12483436602) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 130307766132963)) (node (node (lf 12819112095) (lf 3375413) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559987) (lf 125357748158536) (lf 105016045559987) (lf 105016045559987)) (lf 51132995510293) (lf 15638241481))) (node (node (node (lf 7379454313395251101828) (lf 140203773485231) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 3359079) (lf 127005338443943) (lf 127005338443943)) (lf 14161633475) (lf 123709890977997)) (node (node (lf 46732801122323) (lf 17181802716) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 15033475168) (lf 7315234853) (lf 7315234853)) (lf 119311039013063) (lf 123710025113761)) (node (node (lf 102815008792731) (lf 3178773) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387141674136125476) (lf 16644186232) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 7449731147) (lf 61029942616103)) (node (node (lf 87046200935750735069642768) (lf 3277117) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4094124085) (lf 136354072559706) (lf 4094124085) (lf 4094124085)) (lf 972894631594852500) (lf 59930564976683))) (node (node (node (lf 918828892453732484) (lf 15906513073) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920940892388331929636) (lf 3342703) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 117111478853827) (lf 1826911)) (node (node (lf 117110136348821) (lf 140203773386943) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 10201653272) (lf 3288719399) (lf 3288719399)) (lf 58829979623499) (lf 6778806339)) (node (node (lf 6241361947) (lf 3178785) (lf 6241361947) (lf 6241361947)) (node (lf 846776247694688404) (lf 102265856147496) (lf 846776247694688404) (lf 846776247694688404)) (lf 1712209) (lf 131407143526567)) (node (node (lf 11208532131) (lf 3211591) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 139654620758136) (lf 1564735) (lf 1564735)) (lf 136903762026649) (lf 1071986469458690218)))) (node (node (node (node (lf 1597603) (lf 15906676909) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 3424597) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139650796044462) (lf 104575551798932480008470554)) (node (node (lf 401425) (lf 135255098540210) (lf 401425) (lf 401425)) (node (lf 58827026571307) (lf 3383707) (lf 58827026571307) (lf 58827026571307)) (lf 6912811079) (lf 140202833862863)) (node (node (lf 18143619768341) (lf 3227907) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 15704580202) (lf 1450033) (lf 1450033)) (lf 5436448843) (lf 59930162520133)) (node (node (lf 2214846487) (lf 3244331) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399003) (lf 109963645616186) (lf 34638710399003) (lf 34638710399003)) (lf 6107586627) (lf 66527500509225))) (node (node (node (lf 1122439) (lf 17114718443) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 3375457) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 990912328639266970)) (node (node (lf 12013707411) (lf 141303956185305) (lf 12013707411) (lf 12013707411)) (node (lf 837765199746654370) (lf 11275378728) (lf 837765199746654370) (lf 837765199746654370)) (lf 57729796874311) (lf 1585320401457348640)) (node (node (lf 7969822186296669536392) (lf 3195149) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417827) (lf 14228267092) (lf 417827) (lf 417827)) (lf 15906513101) (lf 125909316706469)) (node (node (lf 14966579355) (lf 3506485) (lf 14966579355) (lf 14966579355)) (node (lf 103916399648923) (lf 139651399532616) (lf 103916399648923) (lf 103916399648923)) (lf 1531274456545656852) (lf 128108474212521))) (node (node (node (lf 368669) (lf 16040960233) (lf 368669) (lf 368669)) (node (lf 1035920284480454790) (lf 3506535) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 46734143692867) (lf 14832853205)) (node (node (lf 46732801187861) (lf 140753327849660) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 15436128358) (lf 11611234469) (lf 11611234469)) (lf 114912455598217) (lf 123709890896033)) (node (node (lf 102815008776339) (lf 3326229) (lf 102815008776339) (lf 102815008776339)) (node (lf 1387141674136010772) (lf 98966247473176) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 100949364644900102929465414) (lf 61029808136231)) (node (node (lf 1008894837821505680) (lf 3440961) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 33539064504349) (lf 128657893703776) (lf 33539064504349) (lf 33539064504349)) (lf 6376022039) (lf 13355938164705535475786))) (node (node (node (lf 385055) (lf 1153052362330144976) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 3424627) (lf 97318121824421) (lf 97318121824421)) (lf 125908377182403) (lf 53332690034719)) (node (node (lf 7822230220957885309060) (lf 1153061708313116862) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468971) (lf 12080701492) (lf 7449468971) (lf 7449468971)) (lf 12175328513094859710530) (lf 6913024035)) (node (node (lf 4093878293) (lf 3359011) (lf 4093878293) (lf 4093878293)) (node (lf 3422871575) (lf 123156577386536) (lf 3422871575) (lf 3422871575)) (lf 12396576851988690042896) (lf 9076870068535266394310)) (node (node (lf 11476983971) (lf 3457353) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 136903761928345) (lf 1941613))))) (node (node (node (node (node (lf 286739) (lf 15906726117) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 3342667) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341855) (lf 1117015867454455960)) (node (node (lf 1695889) (lf 1153051262549885104) (lf 1695889) (lf 1695889)) (node (lf 97318121808009) (lf 3375481) (lf 97318121808009) (lf 97318121808009)) (lf 7822338331541218279556) (lf 69825498701855)) (node (node (lf 2080579607) (lf 17249067257) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 14227767303) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 15772459235)) (node (node (lf 10537361557) (lf 3309861) (lf 10537361557) (lf 10537361557)) (node (lf 170428463366166) (lf 139649252048936) (lf 170428463366166) (lf 170428463366166)) (lf 15101206733) (lf 9076870067985174806694))) (node (node (node (lf 303109) (lf 1957999) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 3408215) (lf 125905692565667) (lf 125905692565667)) (lf 4228358177) (lf 122610379350227)) (node (node (lf 1712273) (lf 2039929) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 3539327) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98531217785703672605851654) (lf 1008928926708908190)) (node (node (lf 1261025489527685128) (lf 3416479) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11215841098488869093392) (lf 10200743953) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315529805) (lf 57731139018789)) (node (node (lf 6375596059) (lf 3522861) (lf 6375596059) (lf 6375596059)) (node (lf 32439015923739) (lf 126456320278586) (lf 32439015923739) (lf 32439015923739)) (lf 14698569923) (lf 16712016103))) (node (node (node (lf 40134926082057) (lf 16040911023) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912548903) (lf 3309923) (lf 6912548903) (lf 6912548903)) (lf 13356277955) (lf 53332555816989)) (node (node (lf 12013756563) (lf 1153058410315055288) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 13422362629) (lf 3288703019) (lf 3288703019)) (lf 12101424440460528091144) (lf 123710025212113)) (node (node (lf 50031738724379) (lf 3162383) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170915) (lf 15301640209) (lf 12148170915) (lf 12148170915)) (lf 1695823) (lf 1062977070778040484)) (node (node (lf 1318945) (lf 3473719) (lf 1318945) (lf 1318945)) (node (lf 102816351084699) (lf 128657088397396) (lf 102816351084699) (lf 102816351084699)) (lf 117112149942421) (lf 9150634525732254580904))) (node (node (node (lf 1679505) (lf 16040927441) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 3178861) (lf 22542605918217) (lf 22542605918217)) (lf 55530505183301) (lf 15101305045)) (node (node (lf 117108257235091) (lf 210015244501054) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 17046683653) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769540) (lf 9445746397716005191840)) (node (node (lf 981871590655615122) (lf 3522841) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 123155503644696) (lf 103916265447589) (lf 103916265447589)) (lf 13893198023) (lf 13208364209916567142438)) (node (node (lf 3422855203) (lf 3424579) (lf 3422855203) (lf 3422855203)) (node (lf 103916399665309) (lf 136354743648356) (lf 103916399665309) (lf 103916399665309)) (lf 188021991850006) (lf 131407546245323)))) (node (node (node (node (lf 1335429) (lf 15906726117) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 3178833) (lf 29140078338083) (lf 29140078338083)) (lf 69823216705583) (lf 51133398278219)) (node (node (lf 1433759) (lf 203416228479026) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 3473785) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172896167501956) (lf 69825364451407)) (node (node (lf 188435) (lf 17249018081) (lf 188435) (lf 188435)) (node (lf 11745452199) (lf 15033171975) (lf 11745452199) (lf 11745452199)) (lf 129207314800843) (lf 15504007363)) (node (node (lf 12684894365) (lf 3309863) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280857) (lf 119858847760436) (lf 136901614280857) (lf 136901614280857)) (lf 696403) (lf 57731273498665))) (node (node (node (lf 1351813) (lf 69826438324303) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 3539287) (lf 125906229469349) (lf 125906229469349)) (lf 175926021685280) (lf 121510733439131)) (node (node (lf 3422724115) (lf 25233924200) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 139269) (lf 102815948431523) (lf 102815948431523)) (lf 927851487757353094) (lf 1843297)) (node (node (lf 119307817394325) (lf 3547567) (lf 119307817394325) (lf 119307817394325)) (node (lf 797232803100295312) (lf 12080021521) (lf 797232803100295312) (lf 797232803100295312)) (lf 100344827939109294114947140) (lf 13134550210374361710628)) (node (node (lf 86441664369572614550798358) (lf 3244337) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11584834534455803985946) (lf 116561655005256) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 51132995625029) (lf 136904835915945))) (node (node (node (lf 110512261243017) (lf 131407411994831) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 3457381) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624729795) (lf 53332555767837)) (node (node (lf 29138736029715) (lf 17248919741) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 14630469637) (lf 4094042157) (lf 4094042157)) (lf 114912455614661) (lf 141302345490649)) (node (node (lf 10404368998033204142098) (lf 3293455) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 837768498751226002) (lf 15704342545) (lf 837768498751226002) (lf 837768498751226002)) (lf 7449747535) (lf 1892455)) (node (node (lf 2214830105) (lf 3391803) (lf 2214830105) (lf 2214830105)) (node (lf 846779546229620890) (lf 125358956118106) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510330671253) (lf 61030211084331))) (node (node (node (lf 1417373) (lf 15906709713) (lf 1417373) (lf 1417373)) (node (lf 26940786647049) (lf 3244399) (lf 26940786647049) (lf 26940786647049)) (lf 97926681079912863791333380) (lf 14832804045)) (node (node (lf 99516339658901) (lf 141304358756543) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 1105937) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769480) (lf 1859683)) (node (node (lf 2214830107) (lf 3277083) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571364) (lf 136349643374616) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714439) (lf 135805324288167)) (node (node (lf 6644097059) (lf 3260741) (lf 6644097059) (lf 6644097059)) (node (lf 12685058221) (lf 139653412798566) (lf 12685058221) (lf 12685058221)) (lf 123709622493337) (lf 131407411765419)))) (node (node (node (node (lf 1597575) (lf 15906726061) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 3342673) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866543) (lf 52232909840411)) (node (node (lf 1187857) (lf 1859795) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034107016) (lf 3219847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56629748359235) (lf 123710025195727)) (node (node (lf 86871620378758) (lf 3187075) (lf 86871620378758) (lf 86871620378758)) (node (lf 16040452263) (lf 15435874311) (lf 16040452263) (lf 16040452263)) (lf 1053962173398221003) (lf 8634112179769926238370)) (node (node (lf 14832607389) (lf 3522857) (lf 14832607389) (lf 14832607389)) (node (lf 136351858458776) (lf 128654940913716) (lf 136351858458776) (lf 136351858458776)) (lf 745555) (lf 66527500738633))) (node (node (node (lf 188423) (lf 13503516619794991923246) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 3490139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4765294659) (lf 999920078253867210)) (node (node (lf 82814444134824463330082835) (lf 136905775456473) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361715875) (lf 10200743941) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453701) (lf 53332555735073)) (node (node (lf 6789122479188201341064) (lf 3227913) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187619) (lf 13422362641) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 128108474425541)) (node (node (lf 14966595743) (lf 3391797) (lf 14966595743) (lf 14966595743)) (node (lf 105016045559979) (lf 126457259802696) (lf 105016045559979) (lf 105016045559979)) (lf 1531274456545771588) (lf 15638241449))) (node (node (node (lf 237585) (lf 140203773452495) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 3408231) (lf 127005338427555) (lf 127005338427555)) (lf 15235375299) (lf 15101305051)) (node (node (lf 29139004497941) (lf 17181802684) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 15301640197) (lf 7315365933) (lf 7315365933)) (lf 128107668906183) (lf 123709890961617)) (node (node (lf 120407194837147) (lf 3195157) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387141674136125460) (lf 17046683665) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 6375989319) (lf 61029808365639)) (node (node (lf 123705863954585) (lf 3350935) (lf 123705863954585) (lf 123705863954585)) (node (lf 4094124077) (lf 139652607492186) (lf 4094124077) (lf 4094124077)) (lf 990909030104334484) (lf 61030076801099))) (node (node (node (lf 253969) (lf 17248886993) (lf 253969) (lf 253969)) (node (lf 10920940888539839889416) (lf 3482023) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125907571876035) (lf 6510338139)) (node (node (lf 6641530511650192507012) (lf 1153061708850118878) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 11274616839) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 6778806307)) (node (node (lf 2214830101) (lf 3211553) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 109962437656616) (lf 846777897163456660) (lf 846777897163456660)) (lf 53331750412365) (lf 135805726941383)) (node (node (lf 11476967587) (lf 3227975) (lf 11476967587) (lf 11476967587)) (lf 516155) (lf 136904298930377) (lf 1071986469458493610)))) (node (node (node (node (lf 873787397950718084) (lf 1941709) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 3473749) (lf 95119098552483) (lf 95119098552483)) (lf 139650796044446) (lf 12765570287955625000986)) (node (node (lf 663569) (lf 17114800375) (lf 663569) (lf 663569)) (node (lf 58827831877675) (lf 3408255) (lf 58827831877675) (lf 58827831877675)) (lf 5302181955) (lf 140202833862815)) (node (node (lf 18143619768329) (lf 3260675) (lf 18143619768329) (lf 18143619768329)) (node (lf 26941189365801) (lf 16643981319) (lf 26941189365801) (lf 26941189365801)) (lf 5167996997) (lf 59930162520101)) (node (node (lf 4228128799) (lf 3260715) (lf 4228128799) (lf 4228128799)) (node (lf 33539064487963) (lf 116560715481146) (lf 33539064487963) (lf 33539064487963)) (lf 6107586579) (lf 15638257893))) (node (node (node (lf 1237127) (lf 16040943823) (lf 1237127) (lf 1237127)) (node (lf 2751782947) (lf 3408225) (lf 2751782947) (lf 2751782947)) (lf 5033746499) (lf 999919527894007962)) (node (node (lf 14161191059) (lf 141303956054201) (lf 14161191059) (lf 14161191059)) (node (lf 1053937981860438178) (lf 12080021509) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120453641) (lf 12986944728738600452128)) (node (node (lf 7969822190145161576584) (lf 3244301) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 417811) (lf 14630469649) (lf 417811) (lf 417811)) (lf 14832738501) (lf 130307766132933)) (node (node (lf 12819095703) (lf 3522869) (lf 12819095703) (lf 12819095703)) (node (lf 103916399583387) (lf 119860995244116) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237843) (lf 16712016073))) (node (node (node (lf 630813) (lf 17248936173) (lf 630813) (lf 630813)) (node (lf 1035923583082487942) (lf 3539303) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55530236715075) (lf 121510733455517)) (node (node (lf 83417800140907063963435012) (lf 2089087) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992683) (lf 15704342533) (lf 12684992683) (lf 12684992683)) (lf 128107668906181) (lf 141302345474209)) (node (node (lf 120407194820755) (lf 3375385) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447603) (lf 102264782405656) (lf 103916265447603) (lf 103916265447603)) (lf 14027448523) (lf 13208364209916567371846)) (node (node (lf 1008894837687255184) (lf 3506497) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 4094074925) (lf 136354475212896) (lf 4094074925) (lf 4094074925)) (lf 5570617367) (lf 13355938164705535475754))) (node (node (node (lf 647215) (lf 1153052362330144944) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 3473779) (lf 101716168335525) (lf 101716168335525)) (lf 117111747322053) (lf 6510338127)) (node (node (lf 1237015) (lf 1148553160883421374) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 12482723847) (lf 4228243495) (lf 4228243495)) (lf 12175328519692063703115) (lf 7181459523)) (node (node (lf 6241361941) (lf 3391779) (lf 6241361941) (lf 6241361941)) (node (lf 4228177943) (lf 125355600674856) (lf 4228177943) (lf 4228177943)) (lf 12396644407632502292496) (lf 9076870068535266394278)) (node (node (lf 12013854883) (lf 3490121) (lf 12013854883) (lf 12013854883)) (lf 516143) (lf 1117015867454554312) (lf 59930565189709))))) (node (node (node (node (node (lf 548883) (lf 1941739) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3490125) (lf 1351717) (lf 1351717)) (lf 4228341807) (lf 9150593986187708924056)) (node (node (lf 1302663) (lf 811091) (lf 1302663) (lf 1302663)) (node (lf 101716705222793) (lf 3408249) (lf 101716705222793) (lf 101716705222793)) (lf 8412634141899923931268) (lf 6376087631)) (node (node (lf 204823) (lf 141304358969569) (lf 204823) (lf 204823)) (node (lf 11879702695) (lf 14228185172) (lf 11879702695) (lf 11879702695)) (lf 129207314784459) (lf 15369789635)) (node (node (lf 12684861595) (lf 3162407) (lf 12684861595) (lf 12684861595)) (node (lf 1396149972701069334) (lf 102266661453876) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 15101206729) (lf 1908841))) (node (node (node (lf 565253) (lf 69826438324327) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 3424599) (lf 125906229436579) (lf 125906229436579)) (lf 4228259873) (lf 122610379350219)) (node (node (lf 1204243) (lf 25233924200) (lf 1204243) (lf 1204243)) (node (lf 10994736874783114616866) (lf 1105925) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007083520195) (lf 1144037465621479582)) (node (node (lf 1261025489527668744) (lf 3449251) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11879702701) (lf 10201735192) (lf 11879702701) (lf 11879702701)) (lf 6241755205) (lf 59930162274341)) (node (node (lf 4228112407) (lf 3506479) (lf 4228112407) (lf 4228112407)) (node (lf 94902964506261946789871642) (lf 128655343566906) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 14698569875) (lf 15638257865))) (node (node (node (lf 79790579942186610048679940) (lf 17114718415) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154436131) (lf 3375461) (lf 3154436131) (lf 3154436131)) (lf 13624713411) (lf 51133398294605)) (node (node (lf 14161240211) (lf 1121531562716496056) (lf 14161240211) (lf 14161240211)) (node (lf 3020251173) (lf 13422862408) (lf 3020251173) (lf 3020251173)) (lf 12101532526851584983048) (lf 141302345490653)) (node (node (lf 50031738740763) (lf 3211535) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170899) (lf 15302008932) (lf 12148170899) (lf 12148170899)) (lf 5436465227) (lf 1044961022799544484)) (node (node (lf 2214846493) (lf 3506487) (lf 2214846493) (lf 2214846493)) (node (lf 855787295844221098) (lf 136353669906516) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510599237829) (lf 1925227))) (node (node (node (lf 1286277) (lf 16040927409) (lf 1286277) (lf 1286277)) (node (lf 57727112241189) (lf 3195245) (lf 57727112241189) (lf 57727112241189)) (lf 55531042054213) (lf 123709890928797)) (node (node (lf 99516339626131) (lf 1720444884026638398) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 17046741118) (lf 12684992677) (lf 12684992677)) (lf 7969930299079227113608) (lf 9445746397716005126304)) (node (node (lf 981886983952629915) (lf 3162395) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447573) (lf 125354526933016) (lf 103916265447573) (lf 103916265447573)) (lf 14966972619) (lf 13208364209366475784230)) (node (node (lf 6644080675) (lf 3490115) (lf 6644080675) (lf 6644080675)) (node (lf 12685107381) (lf 139653278580836) (lf 12685107381) (lf 12685107381)) (lf 188022797156374) (lf 131407546245291)))) (node (node (node (node (lf 1597573) (lf 130307900350669) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 3211601) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705567) (lf 51133398278171)) (node (node (lf 1695903) (lf 2023651) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 3506553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 69825364451359)) (node (node (lf 253975) (lf 2105569) (lf 253975) (lf 253975)) (node (lf 12819226795) (lf 15033491552) (lf 12819226795) (lf 12819226795)) (lf 129207314768067) (lf 15504007331)) (node (node (lf 14832378013) (lf 3375401) (lf 14832378013) (lf 14832378013)) (node (lf 136901614182553) (lf 123157382692916) (lf 136901614182553) (lf 136901614182553)) (lf 6107603027) (lf 66527500755017))) (node (node (node (lf 1613957) (lf 69826438324271) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 3359067) (lf 125906229502117) (lf 125906229502117)) (lf 175926021586976) (lf 121510733373595)) (node (node (lf 5570207763) (lf 25233924200) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 1187845) (lf 129204227498147) (lf 129204227498147)) (lf 1035937878814244998) (lf 53332690051153)) (node (node (lf 101715094446217) (lf 3383707) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466419) (lf 12080783412) (lf 1466419) (lf 1466419)) (lf 14027432139) (lf 13134568224772871192612)) (node (node (lf 10805829787) (lf 3260721) (lf 10805829787) (lf 10805829787)) (node (lf 11584825526706189451290) (lf 119860189937736) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 51132995624981) (lf 128108608430249))) (node (node (node (lf 6198790635083801870468) (lf 131407411994799) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 3506533) (lf 96218610196643) (lf 96218610196643)) (lf 14161600707) (lf 12839352759550854397980)) (node (node (lf 46730922074131) (lf 17248788669) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267629) (lf 14630821978) (lf 7315267629) (lf 7315267629)) (lf 119310502125765) (lf 123710025179297)) (node (node (lf 10404369013426501156891) (lf 3326223) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1482805) (lf 15704662122) (lf 1482805) (lf 1482805)) (lf 5302214727) (lf 61029942616163)) (node (node (lf 6509830173) (lf 3440955) (lf 6509830173) (lf 6509830173)) (node (lf 855786745484361882) (lf 126458467762266) (lf 855786745484361882) (lf 855786745484361882)) (lf 990910679573217476) (lf 59930565173323))) (node (node (node (lf 1679517) (lf 17248919761) (lf 1679517) (lf 1679517)) (node (lf 57727649128485) (lf 3285391) (lf 57727649128485) (lf 57727649128485)) (lf 97926681115943859833552900) (lf 14832803997)) (node (node (lf 117108525703317) (lf 140204310388927) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 1187975) (lf 1433647) (lf 1433647)) (lf 8560262142083443753096) (lf 6913040483)) (node (node (lf 1946378261) (lf 3490077) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571348) (lf 139648178307096) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040845519) (lf 128108608413863)) (node (node (lf 6644129827) (lf 3342661) (lf 6644129827) (lf 6644129827)) (node (lf 12685058205) (lf 136355146301546) (lf 12685058205) (lf 12685058205)) (lf 136903762026697) (lf 129207851638955)))) (node (node (node (node (lf 1335443) (lf 1941733) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 3375445) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866527) (lf 50033349713947)) (node (node (lf 139273) (lf 1859763) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 3416479) (lf 1400875) (lf 1400875)) (lf 5302198343) (lf 140202833862875)) (node (node (lf 86871553228934) (lf 3195139) (lf 86871553228934) (lf 86871553228934)) (node (lf 16040583343) (lf 15436144742) (lf 16040583343) (lf 16040583343)) (lf 1053962173398212802) (lf 1876069)) (node (node (lf 1302559) (lf 3162411) (lf 1302559) (lf 1302559)) (node (lf 136351858360472) (lf 136351522422836) (lf 136351858360472) (lf 136351858360472)) (lf 680003) (lf 66527500738601))) (node (node (node (lf 319495) (lf 13503584176538449985582) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 3277149) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033730115) (lf 999920078253867162)) (node (node (lf 10134659219) (lf 136905775456441) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 10201636888) (lf 129205167055019) (lf 129205167055019)) (lf 57729259987013) (lf 1585320401457348688)) (node (node (lf 7969714099905612644488) (lf 3260681) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187603) (lf 13422960712) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 128108474425509)) (node (node (lf 10671579287) (lf 3424565) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559963) (lf 128656283091016) (lf 105016045559963) (lf 105016045559963)) (lf 1531274456545771540) (lf 136904835899593))) (node (node (node (lf 368657) (lf 140203773452463) (lf 368657) (lf 368657)) (node (lf 783718705347707014) (lf 3424615) (lf 783718705347707014) (lf 783718705347707014)) (lf 8338874188302428700867) (lf 123709890977949)) (node (node (lf 46731190542357) (lf 17181671612) (lf 46731190542357) (lf 46731190542357)) (node (lf 90673421238059478307651620) (lf 15301910628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119311039013061) (lf 141302345474265)) (node (node (lf 120407060603027) (lf 3227925) (lf 120407060603027) (lf 120407060603027)) (node (lf 1387137825643986964) (lf 17046839422) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 7449731143) (lf 61029808365607)) (node (node (lf 123705863938201) (lf 3375425) (lf 123705863938201) (lf 123705863938201)) (node (lf 4094124061) (lf 125359358771296) (lf 4094124061) (lf 4094124061)) (lf 990910679573102740) (lf 61030076801067))) (node (node (node (lf 385041) (lf 17248886961) (lf 385041) (lf 385041)) (node (lf 10920940892388331929608) (lf 3359091) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 117111747289283) (lf 53332690034767)) (node (node (lf 7822122132367603810436) (lf 1153061708850118846) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 11275395112) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 7181492323)) (node (node (lf 4093911069) (lf 3244321) (lf 4093911069) (lf 4093911069)) (node (lf 4228276263) (lf 116559507521576) (lf 4228276263) (lf 4228276263)) (lf 53331750412361) (lf 135805726941351)) (node (node (lf 12013838499) (lf 3342663) (lf 12013838499) (lf 12013838499)) (lf 4228341807) (lf 123709622395033) (lf 1062978719843958954)))) (node (node (node (node (lf 1089541) (lf 1941677) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 3490133) (lf 99517145063587) (lf 99517145063587)) (lf 139650795946142) (lf 12765570287955624935450)) (node (node (lf 1187977) (lf 16712130791) (lf 1187977) (lf 1187977)) (node (lf 58827026554915) (lf 3441023) (lf 58827026554915) (lf 58827026554915)) (lf 56630151012419) (lf 140202699612367)) (node (node (lf 18143619751945) (lf 3293443) (lf 18143619751945) (lf 18143619751945)) (node (lf 3288719405) (lf 16644104312) (lf 3288719405) (lf 3288719405)) (lf 7315497035) (lf 55531981545509)) (node (node (lf 6375612447) (lf 3309867) (lf 6375612447) (lf 6375612447)) (node (lf 33539064422427) (lf 119859250413626) (lf 33539064422427) (lf 33539064422427)) (lf 14698586323) (lf 136904835916005))) (node (node (node (lf 1368199) (lf 16040943791) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 3440993) (lf 56627600613411) (lf 56627600613411)) (lf 6644359235) (lf 1810525)) (node (node (lf 10403111059) (lf 136904835801273) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064430763) (lf 12080685108) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 57729796874309) (lf 1585320401457250336)) (node (node (lf 7969822190145161560200) (lf 3260685) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 14630920282) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 128108474179749)) (node (node (lf 14966579351) (lf 3359031) (lf 14966579351) (lf 14966579351)) (node (lf 105015911276715) (lf 123159530176596) (lf 105015911276715) (lf 105015911276715)) (lf 119311307530389) (lf 16712016041))) (node (node (node (lf 9887797121271134814212) (lf 16040960209) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583015338118) (lf 3391851) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734412128323) (lf 14832853197)) (node (node (lf 83418980732527781374738436) (lf 69826438225983) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218155) (lf 15704563818) (lf 15906218155) (lf 15906218155)) (lf 128106595131529) (lf 141302345441441)) (node (node (lf 120409073901723) (lf 3408153) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740197) (lf 109961363914776) (lf 101716973740197) (lf 101716973740197)) (lf 14027448519) (lf 13208364209916567371814)) (node (node (lf 1335331) (lf 3522881) (lf 1335331) (lf 1335331)) (node (lf 4094074909) (lf 139653010145376) (lf 4094074909) (lf 4094074909)) (lf 6375923735) (lf 13355929156955920744490))) (node (node (node (lf 9961593105864873607174) (lf 1071986469257216176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121824393) (lf 3506547) (lf 97318121824393) (lf 97318121824393)) (lf 125907840344261) (lf 8523620447)) (node (node (lf 1677910035) (lf 17249067257) (lf 1677910035) (lf 1677910035)) (node (lf 7449468967) (lf 12483354682) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 7181459491)) (node (node (lf 6241624093) (lf 3457315) (lf 6241624093) (lf 6241624093)) (node (lf 170428463464486) (lf 126455112319016) (lf 170428463464486) (lf 170428463464486)) (lf 14027448521) (lf 8781695141208057757862)) (node (node (lf 15235080355) (lf 3162443) (lf 15235080355) (lf 15235080355)) (lf 516127) (lf 1008925627771322520) (lf 59930565189677))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15906726093) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 3457359) (lf 29139809902627) (lf 29139809902627)) (lf 4228341791) (lf 1794139)) (node (node (lf 1433735) (lf 811059) (lf 1433735) (lf 1433735)) (node (lf 128105521225897) (lf 3424633) (lf 128105521225897) (lf 128105521225897)) (lf 8412670170696942895236) (lf 8523604059)) (node (node (lf 2080563219) (lf 17249067233) (lf 2080563219) (lf 2080563219)) (node (lf 12819243183) (lf 14630469639) (lf 12819243183) (lf 12819243183)) (lf 120410416439491) (lf 15369789603)) (node (node (lf 14832345243) (lf 3211559) (lf 14832345243) (lf 14832345243)) (node (lf 101716973658265) (lf 109963242962996) (lf 101716973658265) (lf 101716973658265)) (lf 8265082710607389065360) (lf 66527500755045))) (node (node (node (lf 1122437) (lf 61030076833871) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 3473751) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969645944864) (lf 122610379350171)) (node (node (lf 1543675923) (lf 25233924200) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 1089543) (lf 102816082665643) (lf 102816082665643)) (lf 127007486189767) (lf 1144037465621381278)) (node (node (lf 101715094462601) (lf 3482023) (lf 101715094462601) (lf 101715094462601)) (node (lf 11879702697) (lf 11274616849) (lf 11879702697) (lf 11879702697)) (lf 7315497029) (lf 13134568226422340206660)) (node (node (lf 6375596055) (lf 3178801) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455804051498) (lf 136351925076026) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 981901281160872082) (lf 15638257833))) (node (node (node (lf 79791760533807327459983364) (lf 17114718383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6912532515) (lf 3391845) (lf 6912532515) (lf 6912532515)) (lf 14161584323) (lf 51133398294557)) (node (node (lf 7748434236364146507923) (lf 1153058409375531192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234859) (lf 14227767301) (lf 7315234859) (lf 7315234859)) (lf 12101532530700077023240) (lf 123710025212065)) (node (node (lf 50031738707987) (lf 3244303) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824099) (lf 15435874321) (lf 12550824099) (lf 12550824099)) (lf 5436465223) (lf 1062975421309026468)) (node (node (lf 2214846489) (lf 3522871) (lf 2214846489) (lf 2214846489)) (node (lf 855787295844221082) (lf 139652204838996) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510599237781) (lf 61030211084387))) (node (node (node (lf 1417349) (lf 17248936113) (lf 1417349) (lf 1417349)) (node (lf 26940786663433) (lf 3309933) (lf 26940786663433) (lf 26940786663433)) (lf 55531042086981) (lf 15101305037)) (node (node (lf 117108525670547) (lf 1720444884026638398) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 139271) (lf 15906218149) (lf 15906218149)) (lf 8560226109437932765320) (lf 9445746397715736690848)) (node (node (lf 981886983818403986) (lf 3195163) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973625493) (lf 126454038577176) (lf 101716973625493) (lf 101716973625493)) (lf 16040714443) (lf 128108608643271)) (node (node (lf 2886000675) (lf 3178821) (lf 2886000675) (lf 2886000675)) (node (lf 12685107373) (lf 128658296356966) (lf 12685107373) (lf 12685107373)) (lf 123709622493385) (lf 130307900334283)))) (node (node (node (node (lf 1204359) (lf 130307900350637) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3244369) (lf 29140078370853) (lf 29140078370853)) (lf 8523341871) (lf 51133398212635)) (node (node (lf 1695919) (lf 2023635) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 3539321) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 43435608825923) (lf 8523604047)) (node (node (lf 87421443301523) (lf 17249018081) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 15301640199) (lf 16040452267) (lf 16040452267)) (lf 981897982156300482) (lf 15772442819)) (node (node (lf 12684861589) (lf 3408169) (lf 12684861589) (lf 12684861589)) (node (lf 101716906541208) (lf 125356405981236) (lf 101716906541208) (lf 101716906541208)) (lf 5704933443) (lf 66527500754985))) (node (node (node (lf 1105927) (lf 69826438291535) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 3391835) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 175925887369248) (lf 122610245066955)) (node (node (lf 1812127763) (lf 141303956300009) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 1089553) (lf 129205167038635) (lf 129205167038635)) (lf 1035941177349128326) (lf 53332690051105)) (node (node (lf 119307280490633) (lf 3178761) (lf 119307280490633) (lf 119307280490633)) (node (lf 434227) (lf 12482723857) (lf 434227) (lf 434227)) (lf 13758980293) (lf 13134568226422339960868)) (node (node (lf 10805829783) (lf 3309873) (lf 10805829783) (lf 10805829783)) (node (lf 11584834533905444192282) (lf 123158724870216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 46734814781461) (lf 16712016101))) (node (node (node (lf 7379382255801213173892) (lf 140203773485263) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 3539301) (lf 127004935774371) (lf 127004935774371)) (lf 15235342531) (lf 123709890978005)) (node (node (lf 46731190509587) (lf 15906611389) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 15033171973) (lf 4094009381) (lf 4094009381)) (lf 128106595147973) (lf 141302345490641)) (node (node (lf 87421711769747) (lf 3522835) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661720085) (lf 16643981329) (lf 33538661720085) (lf 33538661720085)) (lf 6375989323) (lf 57731273482279)) (node (node (lf 6509830169) (lf 3522875) (lf 6509830169) (lf 6509830169)) (node (lf 1548349) (lf 128657491050586) (lf 1548349) (lf 1548349)) (lf 990910679573217428) (lf 59930565173291))) (node (node (node (lf 1679533) (lf 17248919729) (lf 1679533) (lf 1679533)) (node (lf 10920688686960707141640) (lf 3309935) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 112713432342723) (lf 8265136760400524181660)) (node (node (lf 117110136316053) (lf 140204310257855) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 10200743943) (lf 3288719403) (lf 3288719403)) (lf 1663051) (lf 7181475939)) (node (node (lf 4093878299) (lf 3408159) (lf 4093878299) (lf 4093878299)) (node (lf 828761849185206420) (lf 98967321215016) (lf 828761849185206420) (lf 828761849185206420)) (lf 8781650092566125297862) (lf 131407143526599)) (node (node (lf 87650737709102135901454371) (lf 3162439) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 851282596235411612) (lf 139653681234026) (lf 851282596235411612) (lf 851282596235411612)) (lf 119311307448473) (lf 1071986469458690250)))) (node (node (node (node (lf 1597587) (lf 15906676941) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 3391829) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015844126878) (lf 12765570287955625001034)) (node (node (lf 270353) (lf 1728691) (lf 270353) (lf 270353)) (node (lf 25841543503907) (lf 3359103) (lf 25841543503907) (lf 25841543503907)) (lf 56630151028807) (lf 123710025195679)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 15704342535) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 59930430972003)) (node (node (lf 2214846491) (lf 3195179) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 139650057355316) (lf 1531963) (lf 1531963)) (lf 679955) (lf 57731139051561))) (node (node (node (lf 581639) (lf 16040943847) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 3318163) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5570601027) (lf 999920078253801626)) (node (node (lf 10403094675) (lf 136905775325369) (lf 10403094675) (lf 10403094675)) (node (lf 129205167022243) (lf 11274616837) (lf 129205167022243) (lf 129205167022243)) (lf 40136939708425) (lf 12986944728738600452128)) (node (node (lf 7969822190145161576596) (lf 3178765) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 483379) (lf 14227767313) (lf 483379) (lf 483379)) (lf 14832771277) (lf 130307497681093)) (node (node (lf 12819095707) (lf 3473717) (lf 12819095707) (lf 12819095707)) (node (lf 103916399648939) (lf 136352864600136) (lf 103916399648939) (lf 103916399648939)) (lf 1531270608053633044) (lf 136904835899561))) (node (node (node (lf 630801) (lf 9372022478413690945710) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 3457383) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 121510733455565)) (node (node (lf 46732801155093) (lf 15839494332) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 15435874309) (lf 11879686315) (lf 11879686315)) (lf 128107132035269) (lf 123709890961569)) (node (node (lf 120409073885339) (lf 3277077) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464594523139899412) (lf 92369177608216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 56631493189671)) (node (node (lf 725166411895472272) (lf 3408193) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 33539064504365) (lf 126458870415456) (lf 33539064504365) (lf 33539064504365)) (lf 6376022087) (lf 61030076604459))) (node (node (node (lf 647185) (lf 17248690353) (lf 647185) (lf 647185)) (node (lf 10920940892388331913224) (lf 3391859) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 125907840311491) (lf 69825498701915)) (node (node (lf 7822230220957683957892) (lf 1153061708849987774) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3154468903) (lf 12080021511) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 6913024067)) (node (node (lf 6241394717) (lf 3277089) (lf 6241394717) (lf 6241394717)) (node (lf 4228276247) (lf 119858042454056) (lf 4228276247) (lf 4228276247)) (lf 53331750395977) (lf 135805189808295)) (node (node (lf 15235063971) (lf 3375433) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 136904298930329) (lf 1071985919098699946)))) (node (node (node (node (lf 73733) (lf 15906676941) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 3539285) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196232862) (lf 12765561280206010400794)) (node (node (lf 1319057) (lf 17114783975) (lf 1319057) (lf 1319057)) (node (lf 58827831894059) (lf 3473791) (lf 58827831894059) (lf 58827831894059)) (lf 6912794691) (lf 140202699612319)) (node (node (lf 1261025489527685140) (lf 3326211) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3288719401) (lf 17046683655) (lf 3288719401) (lf 3288719401)) (lf 5436448837) (lf 59930430971973)) (node (node (lf 2080595991) (lf 3440941) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115739) (lf 123157785346106) (lf 34638576115739) (lf 34638576115739)) (lf 14295916739) (lf 128108608659657))) (node (node (node (lf 1630343) (lf 17114718439) (lf 1630343) (lf 1630343)) (node (lf 3154452519) (lf 3490145) (lf 3154452519) (lf 3154452519)) (lf 6644392003) (lf 53332555817045)) (node (node (lf 12013723795) (lf 1153058410315186392) (lf 12013723795) (lf 12013723795)) (node (lf 1053944579064422562) (lf 12482723845) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 44535120437257) (lf 1585320401323032608)) (node (node (lf 1269787) (lf 3293453) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 15033171985) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 130307497435301)) (node (node (lf 14966841503) (lf 3408183) (lf 14966841503) (lf 14966841503)) (node (lf 105015911276699) (lf 125358553464916) (lf 105015911276699) (lf 105015911276699)) (lf 121510330785989) (lf 15638012073))) (node (node (node (lf 1286289) (lf 16040960177) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 3441003) (lf 1384489) (lf 1384489)) (lf 55531042021443) (lf 14832853149)) (node (node (lf 83418980840616371454885892) (lf 210015244632158) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686309) (lf 16643981317) (lf 11879686309) (lf 11879686309)) (lf 128107668971721) (lf 9445746397716005191888)) (node (node (lf 120409073868947) (lf 3424537) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995733) (lf 116558433779736) (lf 103915996995733) (lf 103915996995733)) (lf 14966989007) (lf 108202919607636519910162470)) (node (node (lf 2617548835) (lf 3547567) (lf 2617548835) (lf 2617548835)) (node (lf 11658617006051033448476) (lf 126459138850916) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 188022797254726) (lf 13355938164155175485482))) (node (node (node (lf 1302673) (lf 1153052362329948336) (lf 1302673) (lf 1302673)) (node (lf 101716168335497) (lf 3539315) (lf 101716168335497) (lf 101716168335497)) (lf 125908377215173) (lf 6510338079)) (node (node (lf 1677910035) (lf 2105599) (lf 1677910035) (lf 1677910035)) (node (lf 7449600047) (lf 13422362631) (lf 7449600047) (lf 7449600047)) (lf 129206509478091) (lf 106993846205060452603936802)) (node (node (lf 85837127663781805736280084) (lf 3178789) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 170428463464470) (lf 128654135607336) (lf 170428463464470) (lf 170428463464470)) (lf 15101206735) (lf 9076843046387410583718)) (node (node (lf 12013887651) (lf 3195211) (lf 12013887651) (lf 12013887651)) (lf 1040447) (lf 1117015867454554264) (lf 1639370194860736556))))))
set_option maxRecDepth 524288 in
private def p2115163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b1c0778d931a9e36565618799098a33a424682390f01364e411883f15c636461ff88e09a9f00940118d4f15a61e543958ce91b131bac11c877a9a9f2a9400e870108fe1de43a285d1094a08942d0801a9a1f1e543c78ad315ae1c0423f87450ba208942d0859f0035340e1c588c299e70e2c4604c9d993a1d6a63ac92d1442177a612cadf1a06309455d81051566008c0108cf318ea227456b832f06aa26cc4db89b91246249c494898f149628746a788c70f0a32c456987b50f6e2b0c6c48ab698eb04145598c25157633cc63a88c099e7008c010838d156e0cbc1aa89b31372248c494898f143a343c6a788bf113a226c56b8ae304860ffc6794d4f8be2353a6acc83918b9343e011801f0f0a343a681cadf1a06309455d802300420cbc1aa89b1125a2a5c6ac8d8f8cfa362a6c6ca991489362e1ff88e29b13008c00f82430f2209ca6c3c67d1a96361664a85de9b072a245124d69985e177a6a6ca99144130960828ab3071635346c18c2515c6226c63ac8c30be235a2612c10515660e2c6c183ff184a2b3c2fb88c318ea35a65638d011436249c5258d7e984b0e2c6a58c25152e230c4968c751ad1360e46088c711362b8c1ff8c249a9b35646a683ff121e2b3c6a58a97125a29146bf4d4d9ab20414559838b07fe30944628c75158e340450a892d152e3532612c5f10bee2b1c5678d01184a352a687cd0f04e531d64488aad003a03bc63a836d05ca0dba6c0cc77148935fe3c287a30f5e2b5c6588ad29afb1cb45694d7b84561ecc3a14d79903a35de1f588d29ad70fb41f58d6a9aeb12643ad4d738e06226266dc02300420cbc66d4d7184561ecc6b7c70310061d0a69dc5491a7535b631e88d49ad7206c0384ceb848633aa4a6c07d124225326b4ca151a9d359e2c986730c35359644a87f09ac7285c54a8a3a9ac320bc46f4d5f87ca235a6aec81700e1264e49589929ab732f45224d5992062b8a6abccd118e132c601280231961355623f87409a67206c6994c9d993a29626a9c6ed0eb5354637687609a9f34045634d4d91c6243c33e8ace9a9719f44714d498ad622026a3c8df1a8b32f451c4d43862202426a0c925147930966128a969a7f1e8c45f4d3d9a72275a69dc54b11bd34e654a89b29a6f1e344554d35952a291a699c81d00e134c65468d2f94822582649cc9311c134b668f88a69a571eec45f4d2988fe1d12693c47b0b9934964de8d2395322752690c925150d259654889649a3f2a1c54489d89a3b06fc20e4d1b91c6155c4704d198c7a345e1e788d49a2b0d041e34d1380fa052c4a28d119526259a687c2430f462b5a686c8a9197e238a685c5df0aaa237a684c92d152e238a683c3e5078d34161b487469a07243c5674d01804a008467fc58b0b6d33f6493899099f7222c4d88a9914e933e64958a1e99ef20fc47a4cf5997a26c2645c0250042322a679c02300420cbc1aa837d19e330244d84cef9246294a676c67711c533ae3c78ce98046007c673cc8704e532be657899099cb0f944694ce386fa338665489bc99bf0f441d349bb925626ea66ec8151105336e1aa8cd99366335e4918cd5950a22a2669c929143933462db8ccf949629cc50d4ccd943a332e52089b899932a5450b4cc787122312662cc39136d330e40a88d29983238465fca83197b2a6454b4cbb98ee2a0a65cc025004632de3958cb5989a22aa659c4970eb532c6376872a995f29cc5454cad91c232ae54b8ca9925a329e54188a893132a044c449c9925a2722652c3311947008c0108354990f321c4c84ca188fe13b264fc79d117d327626289fb925227ea64dc80b11a5326625085df0aae1d6a64bc5df11ce32565128c9395122a724f9ca8113e5324637a888a991f12642624c8d8b261a1425085de991716342db4c8993f2321e4938a8b115532164968c83950622aa640c83f110131fe4558c4b989626ca63ec96b133729b44cd4c7b865e090c1aa876118f326c463bca9914a131d6448888f0b9e17441b6819318e714ec0384c7188ca1caa637c6ed0e5131b644d89050bee230a635c58d1115315e2988c5698d31d143a1853d103201c2633c7450e8614f42414c5f8ad6317a632c24f0f561dfa631ca17148e16dc39580c9040a0dc2630c89d1131317e18a809098bb226c48188f298b71c3400d4c598a660b74038498d9532263262bc53311a1315644b83b90c69314e15383c898a316cc246845708a9313e42288ff11e531365238c4b952a2a12624c10d02163102623c37d0eba31164e18c4394e6295a620c24704922ffe5ff8006987f03242da4c3d86a208143a34c3b82be18d261cc927149530de082837e986b11942d94c3384860df2618c5e10b6a30be6128a20985b248c4d983529857227c3848898985322343f74c278b6630964968a14981b001c10a8c0c984716942d1801a984319740384c1f87d2301260ec3e907ce01c260dc7f10fee0ba429980709833251448bc05d122e24e260bc911000d3056387850d0fe9304e38787110035304606c8c0f800e303602e8911152224da605c37d1506302654c89bc980f250c5488a0a980b204c40880709807142c34e8632980310244704bff80fa2454549894497fb251403e4bfb94ea2a645414bf9889211143f74bf7912e167c2d080ef003608741b74bf581de17425f9c029016e060c0b0807f00e1) (q (ReplayFast.packedGroup 6 0x28c050808100fe22a4541892d137a2a5c20e83ff06fa2384196833710462cc443e888111960f12715c105164938a641187789c4f0ffc1c14e258bc612dc0904e238396034c08f4e21800e261c70fca93122938760e68c19983201f270dc48d0bc5280e08285e2924313dc4908a029c330b3c164842e81bf254406f4e11820a0e023afc32f06fd1c8e50b82050e4638443af4e178fbe1f6c28e84f69c232d3470888bb16a22294541892d152e385447f8b549c2b20946c84e118dde028404e8289052608e445c87bf16a22cd44528a83125a2944707475f942e2d3405180a10e461d7c3fc887f1106208c3de87bf1c21384e6428a509c232d4459a8a170e461bbc705c8ab150624b45288d749c13034c1a94723840a028404e87850f0e1e24391829316a22cd41c485ed0bf22cb459c8b2519ff035c67f475f948e2d343778727169a1bbc10284571c122cd42328b390ebe2d444558a83125a294451089bd08b635d47058e0f89321d82706c3d10855382e41382051c161d644128b55104e208c5748aad012623e43388c490bc9382e040807f07e2105c7058b2d07ca0d0446a85c706e1382e5748aad01260cbc624837e8ebf028c050809d0be21ef45928881051a0a4c24c882304720e243af8b2d14ae0cbc082892713860e02704c74b0146028404e808301022bb43df828d09ce097400c84ae9c0f0cc41e883509c0b1bbc051809d0e5631c422b8b350f7e139a640c0a3014223fc6404e038f5a1de2700c93700b937fe05180a10f0a220a6fec6710dc937ee37780a301421fe4441883f0f0a1d6c5a44def8ce219dc6f74df98bf22c946fbc58b1beb035c2da4df38f2611943934df1996a1c9a6f7c633167937b62ef85b71bd7123422b84e6982f244c60b4de98932177a6f2cde51519379e3fc88829bcb334c2da4de3924a2a1c4544de181ae0d4a6efc4e7166937762328727199e16ca6edc07d1066252c51b8a6e9bb322642288dc50c5223426ebc29b0542186c30b8143028e13d42788c0e9bab331439449fd952227f26e9c4450a5e12226e8c59d0c69373e46a88d31b9b19b46994dcb8dda1bbc5f4883717d9372629c85350e81371e42182530ef5371662b850e9b8714fc6e0c66900e136fe29d84829b6b14ec2444db3908622026d8cbb90f2e2f926c9c815168935f63c2802b005a2b143c887971a9f2b6456a8ce98e021d1265cc0430249323e6478bb30f2e2df2647c7890f162dca610c65f18412fde2b3855b110126462538778826f0414559801d154a2ab465c8ce900a203ec6128ab715861e6436d8ac7026e353c55d80ef17ee04cc0e18023003e22ac5458927132200944fc84c5091a323c56b827304722a1c49289d9150624b454b837b1b2610ac3c183cf112a0db25fbcc25026e32e455b8ce91586353c55d80230f32007c4558a8b124e264413b802513f2131424684c90ae2323c56b831904e608e45428923148e2a0c4968a97020a2acc6c9878110fe2fdc6da4ce9984a04dc6748abb1a9f0094011802111522a1449189b3148e0d641aa83cf110e234c3fc88151af9343e3d2877a99d3309465c8ab7020a2acc011801f1b622b1c2f780ef19d222ac5418a85151624b44918927152e291c4c8827304862b5c3d28d4e99d32a9400e87851a1d32e66128cb9020a2acc1c38db3158604dc6128db1158e03bc6d88ac7004a008c00f88a919d22a0c5428a8b15ae24b44918927152e291c4fc87a71b7e2b4c3c9872f09921fe42b88d9310f136fe552801d0e0208ac1b78745068a0d0c23c801a9b7b0fcc2154dbb8ce2362a6d9cdb31576336c6124db9864e22026dbc883061221e26dac7f90e5e2b4a6d9c105156636cc2f78ac71b6230926d9cc25020a2acc07d804b070e04e40778ac71b6334046d7ccd7142d36b654288a49b572a7469088a49b5329cc4fc4ceb99822292674cc8f0f1a322209bcc25026e32e666d8aba97ef1e14011801f070e2adc13982430f362b5a09bcbf70f0a30940828ab3004a007c09b88ad150a2a2c4918927142e27e46808ac70bde2b0c64784c515ae12343cd88610f4e2b4c55b8cb919d21bac11c8782826f2fdc3c28c25026e2b1c36dcd991a0104de5fb8785184a041455980fb155a2a9400e80ef114e2a1c5458925124e28f44fc8ceb027204dc36d84dd1586014464787a715ad1b6e0e185d10baa167431e86db15962b3c6d3c6730d7133ae3c28c25114e2a2c49389f9020a2acc012801f070e2adc6758ce915ae08e4430879b0f4a2b4c5618cb9098a1bac6cfc48d0f052fde5fb8c25020a2acc4548a83150a24b44918a97142e340456385eb1b3e2b3a6d2c83f0ef5368e11c837c9b4310246a54d9f9b1e23fc5714c8f804a007c3c68c8e9b3b0bd42164d9b99922a126ccca1d1b2b229c4948a8c97ef36546128105156603ec5568aa5003a22a45428923142e340456380ef027204dc6cc805117ee17442e7853b031a01c411383eb06e536666ca8105156603ec61288a9150a248c50b8a83125a2a5c6808ac701de04e4523804b156e33ac56b8d4f9b26353a6cbc2e500e1365661281051566009400f8387156e365c67588a915ae2a0c5428a8b125a248c4938a97142e27e46c98d01158e17bc6ca4d97984a04145598387156e009400f8ceb11522b5c5418a85151624b44918927152e285c52389f91a02) (ReplayFast.packedGroup 6 0x3342733c1170e2a028c050805f1562399c3fc8909110638cc45987a30b8e03e407a835f002a005c05d8e758e262262733c0c901be2d343778e671cb22d02735caa313bb10ac495c92b13b9399e08b890901be2d3437780a30142020c0408e67152e24b44d88a451cd61ca43c288c1113a226c42b88809ccf037c5a686ef1cce1e143948a45125a29443dd8b351cea1e8c5a44e758f0a12643b087bd1ce7090c5944e678e2a028c04e808315da018c02f8ab11cce2cd42f680f901ea0d9400b88c10912227425784e69ccf037c5a686ef1cce1ca45228a4b125a249c52889b71cd6230444e889b16922d54738c4991cdf20943ad4e6b879e03241b283591659399e05180a10f122d244408c8110462d54732c67d11bd39662f985e9166a2ce42c5846519a21cb206fcb4d040a037c491895d137e39345a88e651cb22ca41098b2d1cce0d041f2836a9ccf1bbc1028e591652084c5968b311cd603247338b250be217e459c8b350b1611942db8a15125a29d47184e6796522cc473580c9020a399a735c205013e02741b7832d07e60dfc07d81331c7a2c92732ce4d16a2037c49189bf1cca2cb41c58b251cd62cc4736c3f3066e30da735ce4d16a2037c49189bf1cca2cb41c58b2507122ca44ae82050682041473380c91cd30f941b84e678242047c02181cf166a17cc5a04e65917a0814050809d04262ca41c6828d164a08e41978e109cc70cdc1bf4e6190fe208c72fc2430eb93966050809d0f7a0a4a726ccd701bd318e3c388a492c31e144524723904a1d722a7c7951155037e5a68a770e462ca42a78b5118c6037c1ca879511562a1c49289d9150624b44de8213165a1bbc1ad83cf040a38dc1f2888916620fcc490c37d04c210a206fc54f16a21c8c594879511562a2c49389f9150624b44de892104262cb453b8205169a1bbc06f8b2501de17bc1b88b35065a225c1a08e2d1662164c1f98b3d06fe0df42ed82630cb2393426240df8a9e2d443918b290f2a22ac546892912c22a0c49689bd124216a41098b2d041229dc1028b4d0dde2ba45568e5f06e20cb471685950b2e04141c080071cb2098c4888123122605cc06f4e5f8a9e2d443918b290f2a22ac546892912c2248406481051cb1397622d84910989396e2ca8c169cb3048408f8043166a179c6dec1cf1681318e490854f16a21c8c594879504262cb41028c63164a22ac5418a8d125a24a44de89611b7a0dac1b9832d019204141c08263024136f6490854f16a21c8c5948795040a084c5968c63164a22ac546892912c22a1c49289d9150624b44de83e5166236f45a085e7166a010c71e836f0192395e08281209c7b0cb40828e3b87e60dfa6dec3e516620f3c0e78dbc98c7027c04e807f15da03bc1b78133068a0452490c54f16a21c8c594879504262cb4104821114ee291c50b8205169a1bbc02f8ab11672162c7218e2d12422d046318e3b06de0dac23280c9079e2cd42da85f5164a03d405288ab150e2a34492892913b2258471e4c63969a285c53b8723165208441048213165a153c5238b510f2a2ce472186ef0b1638b41028ae9155a024c041806300be2ac471b8b251c7218f472b837118c603d422f8017014a02ec05b80070a222444489893700ba191c31c8b3c9c73390c71c85b508be035272bcb4d040a285c5238723165208441048213165a153c5a887950dde29dc59c858b1c5a390c49083e51662222c19f83cf1c6e2c944558a8d12522584543892513b22d0431e8e3d0e4e39563fc8e53921a234271ec20904222ba4556809308be16c40038911122624dc02e81cb1c7924863778b390b1638b410286ab0bfe24842da80c91c6e0dba490c6ef0b1638b45748aad0126192c02e89371226244471b8e3b08be248271bc1311c6d394648688d89c9f18f446b4e4d88ae174a725c2430ec139263258e478b1e16446074e4586860d1400d4e438dde1fec23387269c7b10bc13581249c731bbc39385b90b661fec721454f8e462ca41098b2d14ee291c50b82050a9e38e471e4e438b1e035271ecb4d1c762ce42f68b350f2e38f2720c7a31212230271fc9bd1532256a71ecb4d0dde1c9c3fc8e330cb2171c59e836f0b2638b271dc6ef0b1638b42db80c906dd38e65a686ef117622f46f387270f2e2cd42f68b390b1638e26f3c0a30142379a71ccb4d0dde16dc71680c91c6f38dc1b8454f8e462ca4104821114ee285c5a686ef15d22ab4049854f166a17b42f985f916722d04592846708be162c06a85b50c96017449b891312222486003833b111503565748aad0126033406a8c0e8a9f1c9422b87231652084c596820914ee29741028b4d0dde2ba455680a301421194231845b167217a42f88b41164a010c71c88bb117a22044118105039e048c4ad892d137a288471d888906761f642f080070a9e19cc490891e9c770e041bf824307fe2d246408b549c7317a4041807f00c6017c71c85890b262cf432c890911aa174c1f2835f01d2058431c8dd10a221a9c229889b113138e65a686ef1c5a0dac71bc3e51c622cc271ac7a3190138ce48488d09c630cdc4454e2d865a222a391c205014202743918b491c5a2d443d5828d052608e445d8389165a0cbc05180a1190222045aa882307fe38be1be8c93138138b63918b49040a028404e808100c21e9c1468239049e0aec3d38c8116aa))) (q (q (ReplayFast.packedGroup 6 0x5431185a69d57020403f8ea387ca105a73cc0a3014220e4716c80510fd37ee5a686ef01be0ee473c8729148a24b453a8a511496226c38a80a3014202740318ab1120632044408b4910461d6c2468499166a17b42738b390912111c2c584491c5a2262525c3b901be2d343778b551bf62d042f985e9166a2ce42c5846518e22914525892d124e288453a8a971436222c2d9863d0146028404f890f11021b9441186711d4537ee4848dfa9d4b208c43e4dfb969a1bbc06f83b916aa19f473c8729148a24b454b80a301423aaa6f5c3cf06a10ee606f8b4d0dde0ee45aa87bb1d4a2cd43948d811cb116ee34a86e4877322e406f8b4d0dde37ac39487f911a21eec59a8c71167237ec2dd83b90b262cf26f5ca45125a1eec3d18b3516923a9c2c4858b0b262ce41dc8b3c9bcf162c2d944b5896a1eec6f588fd1bd63ad425a85ed1672162c06f8b4d0dde028c050809d1bce1ca45228a4b125a249c5288a1b0b6e115c273848d190222045a488230eb53ad625a85f9164a037c3c28deb11363ad433889031902230447b8b4907e21e2c5948389165a0414197835519e20dfa75ac7851bd6226c25a85ed1672162c2fc8b2501be240c64088c116921e2c5948389165a041419783550bc23ac66a689b09bd712d42f68b3916aa17cc5a0867d1bd6028c0508eb09d5722046f6c82311bd37ae2c580a3013a2a5c54e892d124a28545128dec9aaf37ac2ef44bd891a139a25ac5bd01be2d343778b351aae2ce42f48b41096a162475587850f122d2473c8c8116aa19f46c78a97125a28e4522872d08ae12f42e98eb38c7a1ad2755cb35169a037c6ab8b390bd22d0437780a301423aac5aa867d1d4a1ca4522892d14a22a5c72c8eb191be208c757c90911013ab632c86329d572cd425a8593167a16245a680df1aae0ee459c4d5b9ab61ca21dcc89b0b7a1c5403f806300be2ac448186590ba6235424284450892005c31c889907720582754c6590ba512d65a680df1aae2ce425a8dfb8bd22d042f88b2501be2d343778dfb16aa19f47528729148a3a6e4968e9a9d4b028c050808301021fe473c88b90f46215c43f4dfb8bd22d0475280df169a028c050889b120623043d18b4909323a9c4968a4518de1fe443f88231d0637ec32c8a57167a249c3398a270bbd3a9e24c890311362d343778a2114a2177c3ad8671104623ca752c0df169a1bbc05180a1117622f46f388810e52208c522892d1442294453a8a971d4a2d5464086049d4b19f44458ea391ce0ddc2f044b5969a037c6ab8b390bd22d042f88b250dde1e143c48b4919022d5433e8e791d3624b4522872d096a177c750ca25124a3a7e54e8d8e9d3b073c0924e9b94423a5608285e09aaf1bbc74d45bd81be2d3437780c90b7a2c9474a8b391aae17e459a8e9b8b1611942db8a1b124e292c3968c710f0a39e64848de69aaf2d3406f85bd164a3a5459c80c90dde2d4473c8b410bea2cd42c5879308ca355a74cc793196a31c273cc6ab16a22d3406f85bd164a3a5473c85fa9d2f2a644d84e7989622d3406f85bd164a3a5459c858b019204c438a80a301420274576806115623a5c3c287950f0e39e45948b49052207c411a80e10036129427384571b5e16da74bcb390b161bbc5748aad012622945418a85125a248c5108a97142e291c74385b70e52390c31e864b08be1fe43fe805d126e3a0c4898b5513de19f446f85df105620942514e9581921bbc2f880ef0bde171c5a88b2d166a1e4c4558a85124626cc52387290ff23a4e1ac8e71879e235a733c389118118166ba8b488b7b16f447f8715022e399c2de8e7116a22d34377808100c2017c55888d50b8e2ce407c80f5002a005c05d8345016e0aec1e58b310c0a226444f8b49066e162c740c78717f7222c5fd88aa8c0b22343898c81107e1e9447986c10c0939c602f8ab1113623f446a85c701f203d400a801701760d1444c8e350e2539663c287a31ce22d222decb4d01be3a042de86ef022e399c72c8e931d2a23526efc0a3013a1e143cb8dde9d2b018c02f8e949d272d3437780df022e399c74085bd1cb2020c03f806300be2ac446a85c701ea005c05d80b70a221a9c31d4e599cb22cf473bc65311a93966051809f010601fc3038e590b8e1aa43724e598c0e2d540648e5916a21c54051809f013a020c03f806300be2ac459c80f50b1a005c73b8489166a1aa434386e50c7a16d450a8a1b125a249c5108a4b0bbe1ca4246878509cd16f65aa85bd167a24345a086771d253a562e3866e9d272424748cb511d1f22a4746ca831d1724b454b8d8a8b7b24342de890916a116f62de8cd799ae291a2dec8a31d02045c06f8b4d0dde028c04e808300fe018c394872d0f0a1e1c3c9845716922cd427385ff0d4e12942e385bd0a2218ca740ce67022e1fe47408909121a235c2e385fe9d13144431d4e8587f233b2740ce670ff2234a73ec8ff11a5399e06483cf1cce2d4473e87f91d020da41b283e51cf22cc44558a83150a2a1c4968923124a2a5c50b89d91d0a2d54741863d0b8e2ce4743c58b0b693a1605180a107f223842158823039e21fc4868b409d0723fc4684e819cce2d441e780c901be3a0273ece6716a20f3c06480df1cfa3a065968e7f99b20d6273ecb4d0dde0da41b28e791cf732d43944e79814202743c2879505262ca273bcdf308ca) (ReplayFast.packedGroup 6 0x2d44338863d1d753b6e1b28cf90bfe2ce45a885fb00fe19c431e809f013a2bb402f8ab1002a0d0c07b811502663aee4548df98b16028c04e8a83150a24b44918a21142e177c2d9848d08ae139c3df839089a72ce42c5863d013e027403f8aed00be2ac447e8e3d09a600541a180f7165a04540998b251bf217f2269c8fd1182225431e8aed15621ebc5a283b91db621245a48ed1166a134c2fc84db08aa2c9475d801a9db72254040806111ea1fdc1de82b89c7b225459c808115da22f471e85f919e60e3459a8edb1dba095476f8b451dc320543a14edf8b163b442328b490b661dfc50a8c75891a31d276ecb35112a2ce40418aed156200640fd84ab18ce1dfc5a28ed116913b6e0308ab103ea08ba71ecb390b162c942fe8edb165a0d045988e951db238f276dc58b1bf13aee2c58345165a37e675d8df89db328a452089c4924f02ec03f808306ca1a8c3138cf90ce218f44934ed7826204a40634ed39c620df453b8a95137d38de4968a7511151c4e00a80170e2524de5118a9514ed249e44c807f15da24dc5a888fd124e30ac3808c5b168a16f406383b9118204a408943b98f0a0ee2493c6eb1672162c0418aed15622d2471b87050e0e12bc00d8ed3166a17f424c85df1442289c4968927142a295c74380c9018e04a446087850f6e3b5673987609da7028c050809d0f6a139c39b88829c6f2d2459c8b451da22cd43dd8e369da3162c24c84650bbe30bc2d94e3781460274702844f0892139a702c0a3013a020c5768063156212bc24484e6982723f43c2878b11822ca473c838d071212d459280d7165924de59c8b41114617ec2ff88a911461bac2c580a3013e0274576806115622a0c5428a87125a248c4928a2114ea285c5238a3d0bc2177c74385b30d6a1ae407d80a7091a032422b84330a3e073406384e70266304c3c28b4d18b62d2449b801b0e0a2d147268e05046238dc1c84937969a2ba4556809303ba1c1c0038b45122239344898c6f126e1ff402e4c5b95da2ac43858c5a86cb2ce42c586710c7a027c04e86c106ca1aa45a888a915062a1449689231442285c74380c9026a3b1e74a8b249d372204441883f102a2d243c38b4499f32ce43548b5106ca19c431e8cf91681350674d8a8299f3027c04e8929164a04d40648c319152366c7434929839e22a435c86c59a822a1a354c08300fe1aa436288fd0d4d1aa649488c3010601fc44d86a70ca61aa2494c365167219c431e809f013a30c43628ec7165a3b445928135071a0324594832f125222fc44e889b16922d5412183ff06fa271c67c8e8692532ce47698b4504260d544dc8929143a3a1a769c58b0f6a1e7459a8b49093235a66b48e869da33b1c75f8b2c9d8f162c1c58389164a2ca408285e11442289c514892d124e24a450a8a57138a3b1c45f889d11362d245aa82431c4d3b1e7638b350f5e30d45a24ec78f0a028c04e87b50f522d145a486ed048616cc3b08457091a1392618c36501762ce42c586710c7a020c03f8b410d4e226c47e88bf1d8e2cb41c58389164a2ca408281cf0bc22884496895b0246010c6184ec7917e2ce404f809d00be2ac41a68ebf164a04d41c680c901ee02e45948e8711320cbc50e892913720d541a98213079e2d1439888d29d7f162c6ffc0d71bfd30c63dd8b3486cb2ce4338863d010601fc5768c310d4e3b1c5a888fd06ca3afc0894ec781f63b0e2c58ec2986303ec59c858b0ce230c45a88ec38bc232a66548a2098632ce431e86710d8a0d9459680fb0b163afc59280d718613afe59680fb1672162c04f809d00fe2bb408a832f002a02d405e80bf027a0e345948ebf138a24a451485e09d7f0204030838106fe090c1f883ff07e62d245aa8b31113a23d41e6884905750d9604f809d00fe2bb41b28ebf16a2044c1c5813c9d7f03ec2c580a3013e027403f8aed0bc228844968a15150616cc22b8113027a0e1c4558b290f0a1e6475ac4ed16690d9607d80c90b1630c205dc63d010601fc576806300be188c354866f1d6a24043608ec706ca3afc05d4e399a9a2a0a05dcb39111e225c71c80a3013e02745768ab11d862c9409a80c901763af4743801b1a060e1c50b844d088e2d44594892309ca2a1459a8ecf8f3222aa761cb39112e162c3388ec3078e2cc4766ce95145204141f98337125227141bf4ec3912e19c4040806107e23b0c5148929138a04141bf8e79066e0aec1e58b309d9724b45108ec89d873b2459c4e398b1619c404f809d02762c946ec8dff9d763a1a6ecc0c901ae0db459643658c46018c02f866f0d8201fc04186a912023ad459e88971126223c59c858b0ce218f44678ec306ca2c946ec88c31d2a2d44510892d150637fc4554dd991ea208c0418dd91d9228844968a151c7237dc5964e399446248c517858b15d22ab4049808100c20f941b18b3105721fd45a68dd71446248c53b8a5d144224b45228a150b66115c3a38b450dde31ac3ed833d0e3e1ff471c4ec98b163a52763c07f00be03140b14ec5865e0d4a760c4eb16690d9659c809f013a01fc57683651d7a3b026cacd9514510d9604f809d00fe2bb4760858b013e027406483649d87028c05088f110fd0d967438365142a04ec75bc92d01f63ada760c1351d7f030408a4ebd80be2ac405d80f69d773a6c50a4eb9925a3ade51085e09d633ac41a94eb58032)) (q (ReplayFast.packedGroup 6 0x321641188e08dab02ec59e80b90146027c36a8a1d16a2321476d8a5111fe1e145a08b551e3f19dc78ece8d11593c6e2c98de8990b1b546424ca1814602746504c85814602846424f19891a177a78bc90b0dcd39ce739875c9e2b22946cd85b2925b143c3fa46d5904602ec59e80b90146027c02f8063102a1b5441c88370e062d545a48a1d16a229445a0892d0cdd332e3d88d5494a324343734a1d902a028c05089090f5e220a496c67711be2a745448a87114a1e143c6874108fe2cd236ac81510462cf405180a10daa1e6c41f888316aa24244868b51168219dc76e46d5969a02040418b4910ae1bd440a80a3014223fc44187af16a21ecc5948785104624b21d0ca1d19960d4a066c4570b6502ee1d086d5167a02e431e8593019a2d442f485f70be62ce45928b3501762d1423285b3142a2a645108a511e2a2d543438e949e2b226c4798823107e2d2424c8c131aa53c4e54a829513960e9a726c1051d2a0ffc1b2ced906fd02ee0668b51074217a42fb8b2516722cf42c9808100fe18f41b28b550d0e37fc596841d020a3a541ff8a2314522a545208a2f138a186c1bf813f065a0cdc05d436587421b540668b510bd202e444d88f707e217dc5928b390c7a0d945988e4d165a330e1f28cc29d8f005400c85a69c9b041406b832f1d0e0dfc6048a1486cb02e444d88f7010201fc1cb8416819b2cf41d086d5017218f41b286870d0a1a245aa8ec7019931ae1e788d28c0b1bbc39440cd819a23cc44f8b491d3618124a3c37f18920df2302c0a3014239e443f8b4d0ff2205437a8b451c9a39ea066c0cd0bea2cd478188ab151629cc52b86048c03251c03e40cd90462ce4451859315d2028c04e8093155a2c9430088a9150a2a2c74d883f14ea2a545398b49142e29dc52b8e870b6631ac3ad875d019a115c219848d03d2001c27389190f7e2a045948947048201f2763c66307411816411883f14ea18123e9c4990bc50d961d08b3d0b262ba4049863d06ca2d544548a85150e2a0c54a8a891532285c5178a77153a288430b861b11be238c2ef85e105fe15540d2843b015e01f44a28a9312ce27fc3e9866316711f4e74385b302da146c0a484f9073e1f4c4454e59953a2a245128e949bdb1e6c3a0436587420d9436a8e9a86cb0e8459e859311562a0c54c8a210bbe1b5405c836509732cd42fa8ec686cb164c24c836487432cf405c805f00c62d0433783a10bde17c459a8b510b2619cc25c8b551e0622ac5418a991442177c24c88ff06cb0d945a48cdd913e23ca25cc5f116a217bc59a863d0b2619cc6c58a9d152e2a2454c8a25150e28e42ef88ad09721ad21d0cb4101722c9466e8b510bda2cd42c986731e262d541d0890916aa028c0508b490932177c5138a2914e6290452b8aa11bda3b6c43f87af100a2d145a686ed1cb137b66f68b548743242433985930146028431e8ebb0f46208c41b8883169a1fe440a88cf168a1bbc74a8a2314522a545208a2f14ba2a8430d87db11ce04fc14a83a107e20f245984f138bda2cd447e889b11e60d9641180a3014220fc53a8b490932177c5138a7314ae1d6c3c2878906c93c1e40a8e7c9d37028c05087851d3533767838b55164a2d0466e8f1195062a645108f0f8b263c363398e9499bb23fc05180a11e1e3c3441f8b4918c62d143d88cdc9e1f228c3014f078b8a18f47834f0d92c23b6a785c7b316513c2631e8a3d1bf13c1e5a0867711462c9430185931e122a2451e8f069e13028c04e8a25150e177c246896109cd3c1e33b8df8990b205443f49bd990a26f2782c1cf0d721b144564f038f0a1e346408b489e031ef44604eff99c20dfa51fca41147d3bf64548b509df7139459a4ef7813e02741c585f11ded3be60e78e950d72353451c4a75907e20e45a486f5169902e605c808300fe196433186a2931b222c139898d14e9392e3768e4a9def03bc09e4eb5814602743c287931d693bd637a875a9de70cbc1a84ef187e223d2774c0c91dd13bbe4de8a5106fa1d741f8882311e93bb61ca836e9dd70e4407783949dd3115c2e84ee78e262262772c21318dd36366c689bc925b22ac541892d14a2397a771c2130e553b7e40280a301423b6c411888312122d4476eccab07fe239276dc0a301422204464887c9d77028c05089090f462202748c7f90e4d37e60e786b899f3035c1aa4cef8dda397a628c24311161d746778a7693832a74493ca891381249654e892395122952489c21306a2331463846a99542334c2d944d3900a215a1b2ccdd168902fe38487ee8177341c59840b98ce2020c03f80b916aa1a9c36086a91d2102e605d8b390b1619c431e808300fe2bb4558836516821a8c67c86250c4e02e4446889111362d442fd85ff017e22a45418a8518a224b44918a21142e178474380fb0192134c06381dd0035134e1a681170b162ba45568a83150a2a1c4968923124a288450b8a3d0bc2177c2d98e87014e10cc00389111226254406d81730d7102fe5a8858b0ce218f404f809d11522a0c542892d1246288450b85e11d0e03ec0648df9026502e603f808306ca1a8c3128b3919f202ec338863d15da2ac4493889509a62d442fd85ff1db602e41a2801b18a222a205ccb51112a19c431e809f013a2bb455888a918a2006c75d80bf017204ca628c58b15062a1449689231442285c62885de9d77) (ReplayFast.packedGroup 6 0x27be54889ee9eb70cdc20483a89eb3167432c88d51ba23d5e31982e9030a315c0384d238c7a196435c841b8ce62e2a20cc41b01161062510c1cf1d2a10ac6918a209eab1e3424c88a51c721792649c4110d22238a52acc9314a93d4e255855d0ad621f27a8c66d0cd601c26e0c6671b813d3e33d86bd0a8e177a7a6c06d00de0fba7a5c787114e32ec3b04c6798ce3d2601687449e8f14e42c34ddd8dda37727a2c3371e870fcc1be4f418f7a399a79fca7711153cf625986b49e77087c3a14c9d808632726a1c03d1a853ce6423841311e93cde193884711013c9e01e831104a93bee014802d0ba13b6e5cd8b99173a39862c68c349c63084c2328cce9b2b1ebc3a44d8191a2220c0c98d6b85c20fba50cc21314323b926abcb1d0121309e00b80191d55295e31a863708a21442523c6ed0dde2f9a512c1850c7124de71889371d29250e5488942943333141a84a17888a14424f8cbd10bda2eb24d9c75b1b021c9a4bdc029031e34ca49cc88b126e177a48acad51ad62e3a269c029005a174a14bc3b916a22d1405d80b90146027431e86530cb22d0459c858b052e2d2426987850f262cd479a8edb16aa208c33e88df153a2a2450c8a251aae16ca269c3b916a202ec3298b490cb22ce42c580a3013a18f478a84d308ae11942ff8b350f4a13b2488cf3516a9134e5a480bb0cb22ce42c583b90ca62d045a8863d114a3c545428a871506115c233846508be2a545448a99142e26cc51e8a210b6a244433e84d316a9244659a811716922ba4051809d01262ab42ef85e10d6a1ae424680a70a8e05cc27384a30f5a27c45948a931272254c48a805d01b6001c10783db06660d42269c0b91e690a5e05d86591672162c1dc8b51168a2ba40498aad0c7a1e1c376829718c63c545458a8308be29cc54c84d2852f0ee45a88b450f0e365424680bb0cb20ee4329863d16a22d0461385fb0bfe2d1437687871672162c05180a1013a318c78a8a851516115c2338a9514e6139c5238a1714ae16d414b8b5511fe39e43df80df16521ca43fc8e60852f2d445a28c63150e2a2451e8a85152a25ec24f84a1022e19f42f086b50d72029c0e481cd09621bb45748093155a1efc2bc8b29141628345488a931222250c49c8953000e01f402e80db047a0834199829703dd3a9e1988350999f16cc667872a984f2d1459c86ed0f0e162c5748093155a318c78a8a8b1506115c22f8a7315320f0c269ca57144232643b08c490bc512d6622837c877302ec32c8b3907722d2450e8909168a134c44d8e79096a304c6fd44d38176196459c8a1d168a24243298b4107722d2431e8b5509a619f43dd8ed1166912d605d8659167228745a2858b07722d2431e889b096a1e143dd8b3508ca309c7534edf865e30da722c89b120622fa71ec7bb1e5d2a5e54c8a971b1d0f0e051809d091a126477d43b98772227405c83c311fa259a1e1c3b907862d043d18b550cfa3b7a6eccab115da3912611c8370ef10f0e05c80a3013e0f0c59a85f31e2d0f0e05c83b901761e8c040806115da020c2588837078529d65448a1887871c2444e8779095600642d1850d0fee18ec15c83c31131259e42488f287731e8c1dc889d096b242445f43b9913a02ec05c80a3013a2ac40318c23112622544b3870b0e022d142de83b90ca6196424484b51bb2230453a8dfb09ce377c79385fc9bb302ec32c8b39013e027446688bb0266376459243b998461c041dc4a499512292262dca99152e3642611c89d01762ac457680630c7a194c32c8b4118b628744848c81168a23045aa8a4b0cfa38f444c85a31846122479b8ddf18ca2ca279bc0bb0ca62d0433e865916723b6c411858b091a177c5148a411542237a62dc79d07730ee45a249678106018c62d870912cd257e544895e98f7084c63d4ee38dda1e2c7714f2d8dea209472f4f09924e0dfa4e3c9df138d3b061ff8cac94eb1d9c3b78eda92cf005c05e8e88928b1fb41e646d590461fc205dc0b90146027c02f806301761b54528866e8dab29d45a88663168202e47968f3516aa2cf436a8b4501762ba404f809d012618f42c986731d821e143d38b291d2e22945428a8715062a545448a99136628bc51e8a9d1e12288430b861b0d72238c59285e10aa202bc0cf816b05fe03ec03e8135128a03bc5498b2d12ce084c70381489e6b23fc41f8cdc9d8329d45a8866316822cf433985931e5a1b545a280bb0146027476d8c8110462d5446f8a9d1512289454385df114a12343c98ec09e671264798c5df0eb6310c5134f2f81460274576808309d613b423884ae9e5b29d45a88b490daa2d1437687870cc62d0405d8b3d0c7a027c04e85930ce622ac5428a8312522a5454c8b2514ee288444585e1065e03ec59680ef02693cae65f88de9ddf36ac4714eab8696226274bcdab11bd39ce05180a11046209443f8805169929d636a8b45017602e44848e7316aa226c47b88bf11e61e1441f8a750f7a21645a48b2911a60f3c7558b2d04260cbc12183511d2e3bba739c66316822cf433b88db12121b545a280bb1e5234fc5a486ed11be2a745448a551ce6134e05180a10102020c76d84d3110539ce3c287bd1ce534fe44e8d3e9e53028c050882310fe3aec4028b49104a2d32793c38d16513c9649288de9e472a2451285de9e4304d459249f99516010c53989f90989)))) (q (q (ReplayFast.packedGroup 6 0x1d1a7e8c30f0626080a129c2530f053f3e5d38e4b17e13f3615b8c050fe13f2e60287ee9f93023c2b28fc78fee2a4c15c4fc58f4a1de27e1c5690aca11527e0c08501121a8a391c6f50e453efe0dc81609f6f16f45a24f81948628b47a4c6ef0e4d3cfe0158f489c9710244714c6588120e9a609cbe51706392c5f54b2181161a9a58ec02b00520dba352c71106862262350c6a5011a1a8258cc089010a1a9a58ac86110d21fba588c1bd02292c36385877896130db41b983430461013e04e804e960b0024005834a960304145b04afd8ba206442e64af985ae1fc2554c015068a2aa257ac06d02c12bc6015802906e52bb601f803d0f052bae376824313c21d84566c5db07012a260f98a88955303a4552c36f06da0b941184a998f52231254ac33104260d42549c7ef05ba1fda548c1cf085d2a2616c822e950308446374a7f9136304a53ec32f1f6d28663c58a1894f70ee4719401b9592006a539cad114e529b65708a6c94cb2b945324a4395ba290a520cac5148128de55e8a3694672ad45194a2f95b228ba516cad5145928a655c8a2894232b045084a09959a282253cc89d18c902465588090940f2ac45034a05955e281201cc027007100be553802e93a700744e9405180563e02027c02700a10136013804c8093009c0274031812a00c2022c0950089011e04a8048806300c4023404580620112024c0310091024655480908027004c048401180220242007c00f0121006e582801a94e72c3400d4a6d963a006a532cb210035290e58c801a94832c0400d4a3795f2006a519caf1003528be58a801a945b2c4400d4a2995ea006a508cafd00352826584801a940f2bb400d4a0595d6006a043c08700350216042801a807f00fc00d403d807a006a01cc039003500be017801a93a72a9400d40898112006a01dc03b003501764e9805c800f274c003495993a6256203eca3700f9247651b891c927b29b449e491f94da247a48dca6d123527fe5368a1093d729b44f549ad94da26b249aca6d12692466540891893032a044c0495595022552499ca81126527965498a6493c72a4c4ff49979526265a4a9ca9312a526565488994930b2a444c2497d951225f24b6ca8912d9278654a8f3e88832a5422049df952a28ba4e5ca951395250654c8940939f2a6451642d593be0b52059c9df016526964ef89ce92c7277c4b1496f948225ba295ca410a55253e520894e82ff29040bf49a3948228ca4d0ca41145115665398558929729cc4a541ef94e607ba445ca7f1115267e53e888a92fb29e4445497994f6222a37fca430dfd1566503855892df28242ac452b940a14aa220c9e1088125b64f18440929f27942204301934a0c0216ac9a305a9252e4d082d49293267c16a41ef92fa07ba4a0c97903dd06ae4b781aa82ff25b40bf40b3929e02ca03ec94b00f924f64a4807c80bb250402e493b9276017248fc93d00b9001e48f8006923b2474003491b9236001a48cc919000d244e3cb891293671bb44d94ddd8f123772624c0331891310601a8c409f7b22a45ed4f53807e3d4a773c0c31dcd3d2e3768f4a9f431c0c7d04915902a245271ec5ed1c793e161c68f8499ef227c67b4d078682341a772c78b1dc93eee47f8e9a9b8f1c346e3432381320c8a0e8c09703a1037601080dc842f008c10b421980460862125c0350495128e01b84a288d700942354469804a11a2236c02508d931963868c64808f007c0234045803e01122bdc09b0af515e604d85788093007c02440db8042036a7c0c2d91f013d1e0518f469cf323fc73c4dbf805a36fa6dac02d1b6912be01f84ae895700fc25544ad807e12b2243c02d090d014601c80508b0f028c2c340f3805203ca07ac02901e903de01480f68657028419541d7813e075a026c0390099076e04f81da809f00e40274c5f807e317a089c03b0225044601d811084b700f412d4255807a095208ac03b0229120e016848281f300a407c4237805608da0ecc09f03b1096601e825884bb00f412e4257807a095a244c02d091112160168484891700b42454235805608d2118c02b046108ce0158232845f00ac1174a178a5e285a6e9c02d1ba53ee63db88c49c370e0c1bf82391112386c3c04fb7910e0ce410b87289f6b073c2154d0d8cee3432648c50b0c6529de54a8a7719213ece40288d29f6315b42af88809f5f21ec2b088829f5b32ac6a54a87950e2a247d5ca9d1a9529865398a609f532a3c45449b5951226d27d3c5931b09297654a8a5c9f4b227c47a4fa3913623d27d0c80d0fde14bc3a04f9f83720f1a7cec2af0789250e4a1807c9f370b7415d4f998a761d1a77ac4991de93e5e17f82fd06f91046208868311c524fe02e8a37127d3e563438f938b26177a7c8c8850e4d3e3e197810507023b642f24f8d86f6238270fce1f000d35966b283c49f170bcc178837c9f130f3c06483529f0f222474a49e9941a2a4c4f44f858f8217e44634f83904623742f2848d0ef93e060f982349eff07ec0fc83c49efb0aec1e24f7b8c7a1ae27bcc10516bd3dde16c83c49eeb091c37c875c9ee7209446f4c078af2301c03e4f718cee3a5a7b7c2b707893db61a083c49ed711cc3a04f698f6e23027b3c59317753d9654e88de9ec711f43a04f61879a0f140c28c1a9ebf1fe43f84d5d90323572773c0c51dcd3d7603e8943134d) (q (ReplayFast.packedGroup 6 0x252a819c6ed0dde2e444248b9293df2bdc55d85b50b66029c08c817308ca117c5ac80db170e17e44a888bf13de305c3c28f75094540be31f858b1136228c1988ff118ba40c44f0899f127226fc51d8cd30d6a151c81750318dda1bbc5be884916fd40be5798ab7164e162c2da85b301ae119422f8b5716e617e445f87a9128e2df2811c58b07e22c2c5678b3f16f22e3462e821306622bac4df8a230bbe3fdc4cf89791116334c4d18c3913760d5c30b843b203b0df411d900486af18f446888d50ff20f3c39685b106ad3fde37686ef1fed3fce7f19023203a3fcc4718a9d15362a8453a8d831a4228fc7de902b205e164c2ef85e1204222a45e2502193be322c31f85b50c2e16cc35a86b902e6029c21d851b08ca026c810502f91522f8a810c0372042407c5b7902d86622782815c8a917a1402e680858b2015408e7f18b9f17362ea455f8afb17422e145ce863f11c6408c2c68a9d1992277c6c18edb1bce3a1c30d86170962117c06c80d1204d40767f1901d178e2efc5ba8fef171140767f1858b203a2f4c5e48bcb15962c1c59d8b771716238c1098feb153540762c5902b15a62c3c5ea8b8f17ca18fc19888e3153a2a6c5508a751b0625f44ef8a3f0b663a1c2ef843d0c2e1ad428d84b301a24072815c58b20562e5c5b78b8d15762bdc59588e30c7e2a7454d8aa114ea360c4ef8a3f0b663a1c2ef85e10c2e1ae4232846708be05cc0539020a057228c81588e317ba3fc45c1502b8662162c54e8a9b14ea360c4be89df1916177c575900b8c7e185c2a689f495d72de4109900a8aa32bac2a88ff5913623da2a8cfe31fea2e7c5cd8ba9157e2bec5978ba1170a2e7431f858d204633244ef8edb0b663a1c30d86170962117c06c80d1204e26846a68aa11472238c46f86b90336154417f90299fd20522813c5df0bc2407c0cf89e102920ccc812c91912d1408e5cd8b9f173a163431f8b2f15f6288c51d8a9b0bbe178435a86b911c6237c2a3819905fe253449e8a1312d63ff430d8a3114ea3b6c2d984b108ce15e27fec199015e05ac0a4494b8ffa252a7facfe31ffa2e5c5c48b6f171a2e3c55d8af716562e2c31f858d1fea33244ef85b30c36185c232846708be05140a181472042177c4d08aa111c6237c205839f0aa22ff44f086f31c3d408669a854d203e278419e89191ffe280449d878b09f21ff4540501f8dda1bcc7ff4ffd9fc63ff45e38bbf1fde2dd280bc54d1ffe13e43cb84630a3a1cba7fec3311fc63ff45698b0f17aa2f945e5863f0b263fd466489df13c216cc74386170872034428d90190bbe405c80ec54d203711ac4f389ef182e1be4251501993422a8472550178bbe12cc80ac6b51472403e65e8e4a9ffb0cc47f18ffd0b1a403c5bc8b83164e2adc579863f1fea33244f085b30e3a3faa809ce4b2023278454d500f842616347f188a31fe22f748058ff4a01b315c22a853d0a762342805cb3f159e2c2c1988cc91a72278437886f3200940263fc88d0a00b0cc41aa8ea701b203441e783d71232235449d863d18a13fc62c6863f200a288c51d85df0bc21ad4612809b0a8e00dc109858d20121bc437989f5142a287c4e789bb0c36185c7538143028e14647f849f58de61bc437680370b663a1c23280d113e940262c68331200f222c4dd8a94a00b34e454a4fff806e15344fac4a3000e27d27fecfe317a62f245bb858b04262cec5838acb1fd63fd654d8e4a9fd70cc46648d3913c20d5475386f10de6036406883d7182e380466ac64918a3119c2d94aeb9fd623e44118aeb178a2e045f18bd1174e2e542c6833111ee227c5f486ed0f163142575cfeb11f2208c66a8aeb16e22e843ca88a911ee2a2c44f8c4319de2e8a575caeb177e2eec5c48593066222a447b8a85113e27843768bc095d73fd45b78b8f0f2a229447b8a8515162a0c44f8c4318122e4419b8aea9feb0cc47fa858d1ffe2f5447b88a9113e2a147fe8bd69fff1634198863f1ffe2b4c58788f71152227c5428a83151a2f7c66489df13c2353451f86f90dea1bdc74385b30c2e323435a80d10a3e400e27c9001923228027ffc3310db623dc44f88a916fa2a147fec6ed13c11b6e1988795042622a436d8f15150a2a0c546846708be332469c89e11a9a28fc74383510de6177c35a80d901a20f5c01b809b181d3fd65e58b771fea1e546d64cd59fd63fec66a8b9f0ce62e7266accd51ff3106c5c64cd586623fe466a4ffb977a19cc5dd4ff991f23fd42c689e11ff219cc5ea4ff98dda1bbc3398ff797ae21245ec4ff59796162c47b89e1113e1bb45e64feb9fc63fcc7f58b8117c62e9c7f78b949fd73fcc7f18ff5173e2e6c57d8b2f16e22e845c28b9d0f2a18fc2c688a51ee22a145418a8d1992277c6a68cbd147e3a1c30d86170bc2238c35a80d901a23faa7facff31fc63f927f9cfe317e22f945ee8ae3163e2d4c5c18ba91faa2f1c5e98b970426164c452863f06622a1478a8cc91a72277c4f0846708be16d41a8861b0de602a40b68ff187ae303a7f7c3f9152a3fb667a88e29fd7067c0a4854505fe3fa66888bfc9fcf164c2f04fe59956392a54ac3d115293f8e7f1867d0d0e2f227f1cbdd0ce62f4a7f0c33706f93f7e15487f29ec30adc7b04fdd8bc204145b44fdb89aa136c43e4fd9820a17927ebc1b902c53f565f2879517053f4e6ae80710902) (ReplayFast.packedGroup 6 0x1ed45c88499170d40fe37a8f32956f3f8c1988ab71792164c1fc83d111c62a744da897d1d4e1bac102903d902a1ebc3a14ab79fc60cc42d48ab707f20f446a5903b953a2a6c55189b5139624ac81cc35307523ed4215816b0152065c0a580dd206b25544b44ff988120dfa55bc3310b52164c81a8ab715e60fe41e88d4b153a2a6c55189b51b0625f44e5892b0bbe0e9c1d48fb5087a07b47fc4e599cb2392a81bc6f5104a278454d88dea06b164c19885a907f20f446a58a9d15362a8c4da8d8312fa272c4958ea706a6177c2f083a91f6a008c10380a7006e10f4819c143202d40be2b584aaa057171446850278e021e7444e8778932b07bc4ca901d972e2e348138b94932b1c547f18331132a2fc45718b1f17062f4c2c988a9150a2a0c69c89e11a9a1bac2ef85e1087a0f447038353040a081c053891d1dc240745f786ff101612643a3847f1771407637a879b17d526567f189951fca2e024cacfe3203a392c54e8d211f7a26548154fcf902a1d024caca9d1a4222a4551892b1f9e272c69c83310b522b7c58d83f907a23ed41a983a9074e3a9c2148143028e0784107831f01ba25444ca8c170df60a9280ec3311f9e27842c9900f9fca2f427e7c397150a2a6c4548fce83df3f8c0f78b7b171e2f941cfc3311c962a7455189b5124e24ac1fc83d112423a9a1abd00f150507be350839703de0d5c1cf4d238e522ff43fd8916873f3f8c80e8b9716de2e3455d8af716562e545c587950b26348c4528f71150a2a0c4ef89e11a9a32f419e833f0bbe17844718555034a102c1cf86010c4210ec48c501da03a3f8c8178bf1170640c666c8a94a05f3fbc5c0902791520fe4543501d9fc62f747f78b7886af3f8c1ab8bd316ee3fbc5c5501781ba246c4ab4b3d8f4623023d4c89d0f510d5e59e8356929708441e983210536252a809ca951705401e74a8b6c967b164c59e8b971a4640162048d4b20032a7419b897c9a472cac57b8b2d15762af42c986f10de61bbc5c983f91a962a6c55089df147e154431e8d231ea2185c35a861b039a0b0428c8ffb828e303a59ec59306622cf45c1901315e62adc19885a90de21bcc1fc83d11a962a7454d8aa3136a272c49583a91f6a3fe60a18147182e25447fbc0dd06a52cf61f98ff70662164c80382130b26228c37586ef167a19b41dc8ff911c62b945f78f51152a30144d888d3139e0b6c30b84ef0fe93fe637786f30de21bb42c98a9d153629246c189df0bbe178430d8617006e30940a39001202d3fde19885930b523fe471b899f147226c44d08edb1fee17827fcc63d167b1bbc59e82131a962a744da88d5079e3a9a7fbc8a3184a084c19885930c86190474a810b1d4e0d5406e83d71fe7255449d4feb8a523802537ca6f10651ea63d488be9db7026c04b86bc967b2fbc2a8c80511a10d5e5ee8b791fde2e320f7c55107e23fcc0f78b9f17362afc57d8b7117422e145ce863f0b1a19cc1ab8ba70f2a22a478a8a851506119422f8cc91a9a16d406c80d109f3277c30d90270c2d0d5e62e835717362e742c684f913ff0cbc4f044f998ba0d5c5ce8b9f0ce62e6c2c6863f144628ec2ef85e10d6a1ae4197854717362e742c68b9f0c7e38dc4cf8a1513463b6c2d9861b0962119c7fe896b13fe15e21abc6ed0dde2e8c4248ba483df07bc7fd8aeb06ae3fe427c8bc90b163faa27cc58d0ce613e2575cbd50ce62f2a1abcff906620fc42c583570ce62b2c5838b3b16ee084c802435786620fc45858acf167e2de45758c5d042626fc7fb8e37148a28544d883570b66117c80e46db967a004c0078011141107be0f786db177e2f8c5698b0f17aa2e3c5e590218662162c31f88a9150a2a0c5468cc913c235347f8ca3f0bbe337680d86b48db71b6c5dd8b89178a164c19888a9150a2784376902f19ba2f0236dc58b09f21b6c5b78b9517161e544528a8515062a346648d4d147e177c81085e08db7162c36d8feb95962c1c59d8b7717a2084c4548feb15091b6e198858b0db62e047f890039c6e329a7f8c6db0c7e1bb48188cdd20051b6e31f858b0db63fc2801c58b17d21b6c5be44f997b62e3419888a9150a27843768ff719ba2f5a1cdc9b1152907be1cd8bbf15a62dec5878bd5171e2f2c31f83310b1607bc66489df13c216d42d98617087e034428d84f90bbe353451c86b50a8a400a003c46b000e27b227cc63f0b66146c2da80d1087e2c3c569854d200507be2c583310c7e2d0c5878ad3144628ec2ef85e10d6a1ae42a38199206638dc4cf8979142a268c2da85b30c2e034421984b30a3e11ac4f389fd1286305c27c823f040e0a740f750338c7e1ad42a38b0f15a610f480d8a15139e186c30b81470a32400e81986f90dea400a819cf3517bd406e21e85470b6a16cc06884b30a3e406a1cdc3f107362dd45dd8b890b260cc462e902f13c226fc1be82431e6a2f02817c6ed0dde2f044248bc287370fc42c5839b15962c1c59d8b771716084c198900598ba280471b888b148a28544d883570b66117c802823b2047271c1be4a018dda1bbc5e68849179d0e6e2c5889b07e2408c8178b6f18ba208c819839b13df0cdc4f0439b96562bdc55d863f0b16288c51d8a530bbe178435a86b90a8e06644f78a151436334c4e7861b0c2e050c0a3843b0a32267c19e839b0746387c48c8bfd140224ec27c831b0422))) (q (q (ReplayFast.packedGroup 6 0x42ae48d891912d618040a590a985f20eba853c13f075142964a18bfd1c0241ac23385b8a147250c3008bfd1c0241ac22e909f123142864548a851a72422c4e5833111a623441e7863d07520e9c689909f8b2203446f2445d8b1e11742d9492195062a3c604892b124142762d986eb08ae1d1a69dcd3b0d69266e54e89b519ba422c1988ca3154624ac54d89cb1a420fe41e8909108520ea41d38ea706a60c7c13681e101a222940a58b1b12d225ac48c899b1fd20a9282eca1d16893ade75b813295e74174579509b88ca1cba82ed05d1b4131f60a58c7d054942663da88bea0bb2a7482e8aa2a12f17e43d45095902a2b527f4c58f0df625f2579c67d15e534f606b8fb51a7a0d4a632c711055a1fc2579c3f911c62a8c4958a9b13962a744da83d107f22bcc59386071d4e42446328fe8a127162c2f0509187a2423e0e4842a98cb0f5c19882c518c93fa654e89b521162a8c4958a9b13960cc41fc83d11fd210a41d4835300f626b6054814b12d626b4191508d8b1625f2845c33107b241e606c83529fd32a8c4958a9b13962a744da833107f20f441d483a706a610a4054814b05de3fa281dc0d320f240ea844c013001e00f2843c7db0a3a1f7a842c703101e1d1a841c5772103010c26450758e021e6c3a1503b872e40ec5728b5517062f1c5f8859d0cb223544688f57079e0ba483f8be5101641d41f74d238dde20b4691507786620fe41e89076a0ff084c3ca8c7f1d4d41f6109872ea0f719c47255079a0f2034a81ccaa312562a6c4e58a9d136a0cc41fc83d1207141e61cb903b16aa28945e3503b8cfa40ea689c2f91a2541de1a983a908523ed421580a902d60c7c06e89550c013d5e46a88d11eae18d281dc3310c0e0fe41e8903b11c53d6660288d2944b196446a88d105d216742698f59144a202c40f807120eb06140c786390ba641ce2b28a16944b196446a88d105d216742698f59144a063c0388c570c7202dc7df4a2585d2167432c84d30b9e174c2f6853d090a01c42228a24a0e311945c34de59bca22a2837c68d0d16413c37e8e1f17fa102c41688e098a3163459f8acf16160cc41098795114e2a146648d3913c233741aa86f10de603640688c171c021914628506d934a2a8a835c64b0c92245a66ec33119b933c61aa85af910a16bc39547cd840e083c723431b99e22a5216ac43f1536277c5518dd70dfa13c427987cd1c3e305c7008bfd07ae083c18d82d4a0d3163c2c88c16a083192482050678f2e31c261ac58d0c7e30d2832d04f13c2418e2cd8918a0c30fe4777502ba056229a82fc7ff00ba29a282ec9b5124e24ac1fc83d108523a9c1308fe0a0b70a944cd8956a0b32d1c5898c18a0af084c77450558f322ec2774cd351a721cac7748354a0a7411c3a15051904a3002827c6fb209b16644f0504b848208f45ff50498ae221fa4f3c94313cd411e1028e06a08b209474b50438c8241062bb86b4a05709b42145027840a1d22810c7450e820b9c117500f902a21e27f8cdc90b0d33761eb8357841e0d420f7c80b03de3d4446841ef90421c0c46982e505b61d1c3f887f508f2159c6e240d383de034c1ab439f8b162a745508a751b063fc44be43578e2a3f8c1cf835717e22f745718b1f178e2f4c8108b9686af0e7c7f183571fca2e521abcfe3073e403c66e83571f79337619887151c96164c54e8aa114ea360c690897d147e177c4548037178a2b7c66e4c75915231d45414cdd8c7e33721cfcfe3073e2f745e38bd3172e18fc2c583310f5e409c5f7902b0dea24e44f08e37091a12645118a3b142a2ee42f086b50d7216d42d985710232115c27185f916d940ae5e3858b17ba18fc5f5833116a62c7c57183f307a227b453a89b50b6640ac75349ed939a28c44cacdd7074d0e7e38a8fe30f5e409c1cf8b9317122e345c5858b0c7e392c54e8a9b154229d46c189df147e16d42d985df0bc2185c30d86b50d72029c21984f1028612cc08c846b01b625644f6439f8662409c7f1839f0b2626545ec903717ae1c0444e8e4b153a249c6c185df091a1dfc11c84091fc10e7e1cf8b76a057115c1028ce8932b0cc48138fe30b26265481b852b16fd409e381880b11a2234c3a0853b2033064c33749959fc6406438a8995113a1c042c985df091a409c3bf831304aa1c040f88ee0932b164c56b8e4b1b0a00dc1988bc10c7e392c54e8aa114ea25f451f8cdc81a707bc06989949973352c7da8ab792562a8a295ce4b0812090c82140d39fc62adc5ee8b8317a62e5c198859316aa2b943d783d101a62fac1808bef0dea24e471b849913622ee41a985ed08fe032445f888f0ba10c06381880b0e86234446982e51ea1034e2c983310f5e0f445a98b1f15c61c0444e88bf0be217b45b68bb9039e010c8158bef2082257c4da8d8312fa048c65c8ea70bbe1bec37e810301fe034c102820f091a125470f8c170e8a1d0c70090270efe2ff422b87f90c8213c42bb882304720fd418f829f0a560c02820c1cf07a2276451e8fb515221ae435e83f507ee0c8432186410aea3062815c80b20561d0255bcfe3156e2dbc5c690411715410e4e08fe0a083164c1fc8d4b153a2a8455189271b0628fc49585df0bc24104821889d1722090c7f0504396562bdc55d88bf0be217b45ac8b87039e040c24a86b9085a10ac321864105960c7c60c50418f3a) (ReplayFast.packedGroup 6 0x1d1c066ca890fe901ee03d839919562f145a78b1b15be2e0454d89df153a26d453a83312116266c1a78bd10b1a18fc4f086170c361bac2778147028a0b547f78bed17c6202c3fa8a89019a1d1a4cdc39900f632ac5e28b810c0e266a03dc3990b5201ec33b903880f70e6487f910117022f44883910b17d22d3c58d85a9154624ac54d89cb153a248c4da833119ba0fe41e8909120ee0ea41d384291d4e0d4c03d8143028e081c136826101ba1c8c82d510b97022a744da83d11fde3a9c5f182051dc31e6c3808ee0a1f3190c87c510997da1bbc5f15107954624ac882c3f922070f447da510199560e6287fc6070b5240e41ccc3991b422f6c7258fe30b3a19c432c8635027e0cc44548a8513960fe487ec3d1075143ee14a83a6a1f3050c30d4d9f8472367a87bc043098943d60dc80c6a1e306e431c50b3927a25da854c6bd0a421ae2837c4ef0fdd31460c180b701e52c2e87888a88c13272c4eb440d84862fa21cccda117b6392c5de8b79167e2b3c585833121ea2f24345868d18a22f5420690b311520e6454286450c12272c48b840b17fa42a447043998b1a2cfc5678b0b066222a484f8a85199234e44ef89e10b661bac837845717b2202c3a3820515123a9c3fa87f109de208c30f839911c143d65de8b3f1616181c20688a9150a34e44e583f911c2346c1e88d12a1e71bcc3788529181d344e198835307520e9c06881a31a2543c65468a3f1db50d3e33b8b0716762ddc5dd8bd107f20d3a877c80b11ad43b624684c6869f22a45428d39069d43ae10383549c13202c3a343d986620f6470450e9852a1fc2206c8a91896422a205c40d08162ff2873c575092a131a7fcc3371ff143963c7824321c7302c45350e18a5a161a86fc46109914376596800f0026004451b4f23953a126479150db8e02355286cc19f015e052a261c575092a130a86bc1a90cf62ff286ac6ed0f161caa869cd110295434666c8352a19f004451450cd802229b2865c9cb07513fce7f980dca193029c2cb85e0a18f20945f450c58aea1af272bc021003e395a861c47f0e9143064dc8d2f024142fe23f85cca17b081c60750bb8b2e02bc2f050b992d6052a859ccd919b942c64b28e00a093164406885b4a057310c4bc4d858dda244a685c68f1a1536062aa85de9a771a3c6c28d609a331a0469d49dd928642c45fe40d3872e034c4ee8b9716de2af45968d191712167432c8a251eae23544688b950ce241843ca89149a332e345b790b3172a0fe485d8b8f0b16346433e88e3153a2924551892b154228fc54d8a5d14ea0e5c85c88231b0208241088b2d157a40ac46988d10c7a308435a82e1209140ae5248b2b15ee2cb455d8abd0ff220146998b9302d21bbc721872712fa380422f902aa173360c2c585df14ea29245958af715760e5c6c08209042242e446988d1079e18f421584290d6a379c0e481cd063e151c2338c18a17329245958af7165a2aec55e87f9100a34cc5c981690dde390c3ec8e010e4e25f421a902b867e305a6c0cd8111a21fe4402902aa1471bbc5c94d81965a2af431e865f0d6a428c6998571170e234c3dd8d809a331e5c3c58b87172234fc2fc867d1a962d6454e8aa11546073c4938a3f12561ae468c90b8a1770e5c5968abd216e2e3433e88e3154228fc40a87af1b023ace46885711d6542e621482691fc142de46a88d310423082859c3f9216542d60e78b58819f250c5fe906b215637942d9846708be38040678e1ea1673eb45c650b19c02117470f503d8de61bc470f502b8c0a2e4a579c67d21252776069839715e62f745688b4113ba2ef42ce8659144a3d5c5ed86711fc927765ee8b79167e2b3c58583310c0e0fe41e889dd20562a547538bd5040a162c85888e1153a25f4375903ca1631ebc77090ad8e021c0c5eb90a1904a2f62815c3d107f20cc44d889b91a72272465e8cd313ae0ea41d388e111c610ac21481a305f2155c0b5832112862ff44b88e011a2207440a580d70b2e3a1c29285b693bb2de45ee83d107f22f6c8568e0713ba2a745518d21125640aa4eecb7917ba2f6c1fc83d120fe2f5459f8b0b11c2238c40a855707a222a48508a8f033a2772856c9bb151e3ef2855c58f0b22387a81dc1f905710d3e1a78e0695e740ec57980d2a13303640688e011276305c69ec933047a00c41394c6794d21ffa579caf306620fcc6338b6d07a234f2633c3f3170642b45f88b53163e2b8c2d483310c0e0f442c590b1211633747538353040a081c06890ab18ce2a545f24c678dd60e5c3d7874310162fbc63386f5113a2faa633d09918ce005c00c85a31d5542662fc9098a1570f44198897d1c6e27344ec8a150752424485550b187a20cc44d889b91a7230244e48cd313ae0dfc1be83a9212210ac214810b047605ac19090aba156052a857ce37148a1ca2856cb53163e2b8c198860711522a145478cc91a72272c495908b19ba0f447038353040e034485583f32122052c1d450ab92d225ac48c891f0c92117213bc095013209da851c4650f2e16cc4428c708f9b0bd417e82708dff22a45428cc921450d3e4548a83197a238c340868311c22a1469c908b139633241038023066242ac4e58cc9041e081c10980230662192483587cd127e2ff44f0882d10620be437f8439074e0d3c2db50a18c0e4282855d09f2156163c2d9843913c1)) (q (ReplayFast.packedGroup 6 0x6dc20b51ab865a0034005800912c6271c08f837f01ae0fcc55e8341142144fe47e8ac1065a0fcc89f867123532ac4006800b001204141bf89c513423a54849859300362894504513f95820fcc44888fd11820cb462e88230f0a00340058009020a0dfc4e18c431e6a35643dd8a2f227e2b728d3c1db03ae1b348d2c1b111ed465e47e8029004e00246369197162204cc8cac1b303b12c761c5919507da0f9431e86590cba0ee432988cf00e200ac004800d004e00a458e8ad11592225444890ff11862b542fc8ac508ca162c2d98a15197a363c572919716221a7c8d0c1d90265465e62e88f7062a105c0dd81b10265465657888d507723082407c2150c092036407880d00e1444612186f70702042c48c4c73879e0dc2212c243020a12643c880431406289c5158cfd12c6271c13a8123084a0e0a60ec7bb09d9304e24f84a117fd22c61f583ed00e10c0646988d107d60fb46394121913a2fac45a88b1116e22345aa8ae50242115c60e8b6d071a2e0c121830118262f948888bb908fa20546cbc8d311a21d0c0c98d96a2232f1c22b84b109321e448ca87610ec61bd44118bef1f42202c88851958b16294c52c8cc913f626846f384c10bbe18f42b886ad23290c065f58b830486115c1978b5515ca465c5e9859318262f94180847f17de2ee437a84990f2227845298760983b048444e8beb116a22c4448810508ae0cbc60e91a1178e162c06b91910b6e468e50a8a1f1812258c1bf8423023d46865f286ed16aa2b948cb8bd30b26467c5d48dcf23370f9c1f4919aa33f0fcc8ced12d06fd466e7a880710a7a23428cbca250cb2235446883e707d214f40384c1d820a115c1978b5515ca465c5e3830108fe12045f78bb90dea12648cc859317a6289460e90b6a333178c4f08a22a32f04141978b5515ca162c06b91910b6e0f3c1e88a1511a623545d48c091aba061c1bf83f1078d465633886df17b946462c580d7074216da8c6c58509d5461e22184aea2731614374512d93c226fa84cc323085d304e5f586ed0e2a0cbc5a98b1f1706090c109878b21aa29145278c771812264c609875d070209cc24c84a11f2e0434082912c82430cbc44e8beb116a22c445b888d02422e0c84c8ba922721fe440a8be507a2286289ccb83230e2fac121832f11a61d041e78be506a21e2c4db8cfd188609cc8c68c12a133223445a81211706461c44e8beb04860cbc1a688b116aa2d4c58f8ae515c644e446988d10e820f3c1f383e90c7a0e3c5f28351184237047a88071022e1e2c4db89b91fc62f1c28b8cfd19a6379c76882711d0e117c1909098a27304845c1832f113a2fac5aa8ae50ff244e41e783e9143235745f251398242223445a889d116222445aa8ae511aa44e46e78bc6824322745f588b5116222dc448888f071a048289cc7f90b160cbc1a68beb16aa2b945c1919117ca1bb489c8ee4a3231d146ae8a892317061c1e55187840a084c8c84121865e0d345aa8ae516da04148c391951752465c4ae89bf06fe0fc48c58bc70242047c2118352a32f2db48c3834d16aa2b946648d3906a60f3c46988d50c7a465c6fb8bc6a32f17447a88c5105ba0f2a8cac32f07e60f448c9c37f185b30b44df51918e8a2f928c7c3f3175104862c589b11372353469785e3024246362468499008213a45dc518b8ba217346288f5123130f1c16d83cca30f032406b85d1178d461617b81e705453e6e68a83cb061a3e6a8c1c22b0e8546061bf916d07fa250a8bfc72922fb221c1a8517ba2721c9a8bccb410022003c53951778de60ccc4be4c0d841a3032611c709184545d6379833313c145ce01b891722dd45c66048e3706fe0df437b80fd02023102666c353199a16d28b7c55303522ff28b6c37f05f60e028b5c5950922178a8b4c0cb066a0d4a7e3c8951f8d459e0088013007545963458d60a2c720dc3bd5161805200b42ea515f88ae17328aec4811bd9456e04d809509922cca8acc81511a1455e40a8e52a2ab163430d5153816a03ca8a8c90d11a9453e06b90d0a29b312c1a9514b83ca08628a3c0d1123143064e68a9d228d007e010801f184a328c8608ab2a293258c5155147874e1f2c470514599a6267a8a1c4cf088612128a0c59d0c9e173a89fcef51589327e44e8c9ea27b112c2b184aaa27733342db5139987225e289bc21304e544d613b821316851b9e23084c0817302e43735133805200b456486630ba902e604f80a301721ba2898c6ef1c6d1b9e04f80a30dcd44be01b80330bc544b64a1892f006144ae02e8a12a25315c4374512781ae16da892c49922471d6c44285dea11f423c5fe492184723f82069c0d312122482890c63d1ce1447e19f83a8a23b073c216511b8df208f43ae5119888a407629784849243248480e5117879e3d6a88ac3f91f69436e3cf90da9243034c4848920a227073c06e4f998e063e6438187470e8621843d8911197f2120a490c07b17062fc419883d111522a1469c8e0707e62482887c49120ed44360e6817b0d71442e2ce86590b9d440685981d0a1ff1d0c3a387b5090543c62ce8fe2a0ef16542ef49f79a9a27da03dc0d3121201ea82dc59313c1414e2c585de953317e454c5039939e28e24cdd0f10c650e664018740869f255406e407b87322a744da8d2100f62de45ed88a70f0a1e543c78bd517ae1c0440a905285ab) (ReplayFast.packedGroup 6 0x2b04448832d112e2abc5538029004e00740348eff11ee23cc41f8847108a20e4517809115ba14440ca81b1037606dc31d8133141228cc2c9810506fe26fc4e289cb13420e9c1d485e305420a7c0a38c129dff472c0328029004e00245888eff156a04e409986cd8d9a46528dec84723793bfe006800b00120d6c536832d020a3bfa8e5c341158200340058009112200a401383f108122b9447a88f7107e211c42288390ce228bc0488add0d3e06cc0de86f5141204cc2c9893714654726834897f042d47163bc91bf8efe210c12a51b58de21bcc60b513b88ca31c41aa8885227546ce1d085b8a3630e3446151a98de21bcc607513f917e42563d791b115a927d624c899f1342280a1adc9f5112200340058009121642541ad88c30bee28cc46a83cf065a225c006800b001204148d98abd06822b0489f83f315ca46a41bf86870ce226fc50489cb0c6a04fc7ad51b3879e225c2698ac9065a00340058009069a3ac41a5867118aa46fc50487a98d0e2b921adc9f51216425446a83cf11a21fe444b84d315922244196800d001600241ad8a37236a19c48d98ad51d622ad42fb838d117e28a43c2821314320d4456c89b70f5230e4562846520f93ac62c580d71d623a528dac009001627d4485909511aa0d6c1a5800d236a315450451b58016002400689f51216425446a835b146e0cb41e7889709a62b248d98ad5236a28a446887f914322b641c785f71a7d46d62c5832d001a002c004838d069628cc8df8ae50d0e393284ac9f512162244006800b001242545208d2b8be634aa84ac9f50cc62b244858009001a002c3298a0923662b542c5863d11220cb423285b3142a30246a69095117e17dc3608a331d2a1a1c57288f707e230da84ac9f50cc62b248d98ad50c7a46d43389094a36b46d445e87850c7a27d43318ac912160024006800b0ca628248d98ad5112247148e3cd3f15b147162c584650b66285463b86ed09323b443ad8687104623cc57251b593ea198c564858b001200340058653141218f44858891065a2254034802b1182230c2fb85f30d8228cc56291b515aa43fc3ce88cf101628bc5788add146e1bd48ddd1451bed46d644888c1212a1a1c57291bf227d402e09e8139035e07627b4c8050fdd27d67b48ae515a20024005800d2376402c44b89f50cb23bec2f88a091466164c8da49f5921227d28e1c1cf1bee46e66b186b893eb2b44564858b00d2019433791bb001a002c00489f5146646d61968e4ca12b3b448da4b1da12a43fa4facac90c7a0cb4033800d0016002458e89f5146d468640590fe9ed32b44004800b001a46ec805863d112222540328029004e01a447e91b923860d0451b8b111ed24684564866f1d7e1a7434f8ab50122104c8ca88f5026a215445e85f9145e3cfc5628ed115a946867b4900b0012002c00691b911fa2b448dd8891065a225c44a86591df617b42f88a09117a2b1451985931e7e041474a8ad51456271c1c0837f04720fc447a88230ada12ac3bf8a2f09321bb43c48f309ed3470c8058009001600348dc8b11068228dc47e8ad12376224419688c111861e148e28a2f234219642f685f114122b145198593093237a40828f8f1456090c4e38ab906fe3da41f88ad511ea1bb44118f30a343002c004800d068228dc31e80650052009c0348ac90cde3afc34f91a11569471647e88911679470e47e8891238623d441f80090016003480591b915a246ec196889700ca01a451791c50d3e282433785931df617b42f88ac5146637a451589c7160a44fc08283890702090c51451c5a01646e447e8891238623d42b68ad123761a8c56088fd065a019c006800b00122c1458e8a3307e646a28e1d00b0012002c00691b911fa2b448dd832d00ce0fc40df91c30d462c1458e91a91465470e0df91c1811e105a8dccc5d107e317456891bb065a225c032800d001601a40048a2f2372282433785931df617b4562849910722b7437a8938a37f224447e88f718ba0c5420a91bd908a02428ddc00d00160024338867d0ce62b9450491b99206224444b800d00d231746ac88f7108e21142888091236f06dc31d51b58f462b628d9c895005a00ac3d78744a363003400580090f461ef43dd8a2f1452361456251afa092085410680d92357119c22f8c0ea01746ac572800d001600248d7900b146d46be568889709a62b242c5867d065a393455a80650052009c006800b00120e2c6c58a9d1542360c51f909301f604cc0e191af0d7218fc504500ba3562b94568889709a62b242c5867d065a393455a80650052009c006800b0012402c50491af236604cc09a88bb11a223543fc83cf236146ce44b8b11022a06d431a51af912e07640d691950c6927d633e858b154e00746c78a9d15420e7c53a8d8312fa28fc2ef86b50a8e27d2805c67d0b162a9c00e863f1b1e0e7c54e8a9b14ea360c4be89df2016177a81fd03f15b946b62b28638a35723f446a83cf11a21fe4568889709a62b242c5889100ca00340058009235a46bc1a083b1146e23dc5889195236228cc08281cf1d2a46ac51551b1865a22540148027001a002c0048135026622f42fc838d1e7e2b145148ad5042635f42328351198a1cba8d7c89100ca00340058009160a0d6c8cb913f146546b647e88d51122225c006800b001219c43398c5d11ee28241d883150c6a))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c4d889b91a9a34bc71243a181ae0e846fb5213879e242c46a5009a0121c9a7c7c4991f1d48463a2920f911a22fa906cc09147144ee10987972275482e1078916a41320ac4a152078f3633a2902c0a90291480e2318521098148064548e390bc547fe016802b0f661d228fec02d005219648fdc59d0ba5274648f89d0a3bf00b4013878523be35f28fcc49117fd47de004800d0016006c2f59132a3eb12648f9c6ed1271327e37786f515aa327c56c51f1801a002c004801b0bd244ca8f7c9c707010d961b28e94a3db304c37c89e0a3d71e0456c51e9911e23ca8f3cde9145d479608685e0a3a700340058009111a227c8e98a2ea3af1a7c31947e3801a01a43f18510a3a700b401587850f0e1d1456a51cb9c6e2a0a623c243188d42461fb9090a2e3003400580090c7a194c504858d0b6905d62168175085144c648088f2a0cb147c2908de69f673dd4215817702e63a1a7bac17d02f23a1a79fc00d0016002437786ed1486212456c4eb7841a42aa360c3b7057110de42a809086b7245c0d38bfc83670034005800906b629b4196843715ca22a45418c0907fe0dfc36081b302163cfa0d9c43715ca06cc004800b001a0ffc1ad8a6d11522a0c604832d06fa08e44488895004e00ac11d824715722b643d3828d10ce1dea360ceb715aa1b04564800d001600241ad8a6d11522a0c196858f0de238da79fc43715ca06cc004800b001a0ffc1ad8a6d121a2b444548a83181232f41968aaf154e007470f841111c2346c7cb8bfc9d6f2254016802b23953aa67c5832295e308541ed83508d830034005800906b629b44548a83197a10dc3608ae49067103c27bcf9711c110de47f81b2850f0ad43f841b39d6e2a0c21b889103662b9447a83f1065a30241be823906fe35344798671001a002c0048895155e2a9c00e810b021a0a1c2ef848d0f0628bc124824718250a1e44b802d0052003400580090b26162c5048ea9003506ce44a802d005606cc8e58ad4836706cc21b800d0016002475b8a8318123cfc65e8a8b1b522a1469a832d155e2a9c7ba83ff06fe0df414383411582362c6008d1b034e3e5c5fe894d14e213dc8e9801a89ef30247cb837d154e0034005801d001213dc5148243047620cc855913089ef2abc553800d0016007400487a7070e28bc5198247215645c2143c43703660034005800906b60e4457882870f7e1e9c5648ac5145e119437687270ff221fc2b884c10eb213da7bac00d0012002c4488437112a3adc5418c091eea1dec5178a8f125632f4196802700560ffc70a837d1486090c55c828d063210a41e78fb2a0b704d47c0c10514653dd61968f749e7f0034005800906b629b4448832d112a1e1479f8ad50f0e2b643bd8f758472316e1ff837c886f3adc21b8ae51046153662d8a8289ef302465e832d07fe0dfc2ee88e4886f208c006800b00120d6c5368891065a22545578aa7005a0074015883f108e211441c8a2f01222b7437a8195086e1d1c56a8787114e2a145458a83188630243ae875b09ee23dc1f88f7504920dfc0858c1289ef003400580090d3e416c5044437908e2114048819510722b740068009001620fc517835b14da208c44a87f910b23cfc56a878711562a1469a8f81001a002c004835b14da225479f8ad50f0e1bd44558a8b18861d745428d3518de077c3ad8a5d065a2abc553801d23ae1f6c3ec843705ee153428d8bfd0c02278c83284f6a3af0034005800906b629b444a8f3f15aa1e1c1968bfaa39720543a347199992278438c85b29d6f0034005800906b62c164548a6c8d9b164c30b41b3801a002c00486cd003606cc5728af1801a002c004835b14da22a45418cbd0d83474c6c541b395e222440d991cb160a00b401488970012003400586cd0036174c31e8efb06b629b44488065004e211447986710d821a7456891951412164c454892915063adc55a41b3805a00a444b8009001a002c366801b0ba618f41ad8a6d1122009c47a88f723ae211c422867115a202440d981bd026624a45194c7f98fe0d428f1c5fb02714786420877aa3bf161427646cd801a002c004835b14da1b341e788d3100a205456e8ad511521bbc1968a8523bb162c4f051db8f2a084c73d4b0581223ce458251d98d32313a8ebc89111ea23dc42388450d3602428e5c41516091b360058009001a2bc451b835b14da0cb4366914f14651b360058009001a2bc451b91cb0d9a2b928d2d195234a0762366d1d5001a002c004835b14da224419680650052009c4548a83151e30246a6892b0d9a04cc07d90930ce223dc1f8837e8d9b22440e1842b07e21b3447b51d5801200a4013813d23a304e40d78114a3970034005800906b629b4196914f156a0034005800906b629b41968029004e0ffc4548a83151e3024495837f08563bfe07d81c302652bc61a08af115820f3c8e58eff15ca47448e98ac9001a002c004835b14da0cb45578aa7003a22a45428a83151e33244e58cbd181224ac7ad83a711c2346c7f0837f085610a40d182f903ce02bc0b582c317fa245c4ee8d110c8a43628e9c897005a00a4006800b0012174c32c8663141219dc56851d1801a002c004835b14da2b04013802b1b162a7455189271a4224ac7f0842904720c641448a2904d222b28e7c1cf239b10ac6f1cde313b13bfe8e5800d0016002457883cf0682) (q (ReplayFast.packedGroup 6 0x6cc006800b001210ac3f183cf18612c763d3877a92b70f6c83549059302086221bc853086d1b5e445824320451b464c4824a8d8f0c5420e452186ca2ad4197800d001601a4004802b12b614842fb91d5071a28a43688ae51136241458e86c711e61b5c3758f3f193e2b548d08a428d8f0cbc1b28ab50a4200242fb86d115ca241444d88bf12b62b240148027162204d4363921321292c760d98065001a002c00483f107e623dc47a8a110d321a6c34a8eb092eb0ad420983cc8daf17dc482889b117e1e144798823188e471a368c3ff001a002c0048365156a14842fb91d5071a28a44ad8ac90b160cbc034802b121634fc517824306fa26fc4f086eb0dda2c7456a45a7826a045458881bb11ed14864ad8ac90d560d9455a832f001a002c0048a6d0b4e17d45628fa515ca1b444558a8515062a3c69c8c091256353c36e86d707f63e2c21681d112e625d449985208dbb0cbc1fe810d06fd1b5e197895b15920034005800914da0d9455a85a70bea1b444558a851a72353c5418d4d151636a4562858b069a2abc5538029004e35b44988bfd092a177c2f1854901f6042c26084c708c21164022825f072204cc36e86d7041e345c1a8420f955e2a9c00e820f217935b6197895b15920034005800914da0d9455a85a70bea3e9457286d111562a1469c8d4f150635345458da9158a162c5578aa7003a14844978933128612542ef85e30a92042c260846108b224ec70f83db04160d426a7c3dd20f114864558a8519922abc00e8521079e0f6c48b89011ad91b46562802d00561e143c9878d1a9d14864558a85151634e46d4835306a203445578aa7003a148470f8207041601143684521955e007422c84911bce1304262852124160112371caa7003a0dec0ef86e284d30c6411c802700561e14134828d15713e961b28ab50b4e17d4562895b15920034005800914da162c355832f155e2a9c1ff88a9150a2a0c5478cc918123534495837f1f66043448690df1f4a10ac21481d11f1642ca7d2c58b11522a0c6a690df150a302466483ff151e24ac7d9832f06fe04345578aa7003a0f3c1ed8fa517fa245c6b6c4611ada379a86fc68f092a177a7d2c8a9150632f460484f787fe0cbc27b46d1922e419486f45a792b60034005800914da0d9455a832f0052009c368888f0b4e3e9457283ff11522a0c5478c0912560dfc07d8135038610ac1e791329f4b1a547d283f1120223da7d2c9011f493f5e0e181349f4b0d9455a832f0052009c4548a83151e3024495837f01f604d40e1842b079e39da368c34d06ca2ad48ea8391001a002c00486d114d938364558e391bd11b4612f895b1592162c1b28ab5065e2abc5538029004e007400488a9150a2a0c5478cc91a7230246a6892b0da204d407d81151e1a45b41c085e10bc606541e7855306a60d4430080d103be2624609824a8da30034005800903861f8c3688a108fc70fcc70646d186ca2ad40e981c312b62b242c581b300ce019400580091fae0f3c21583f107fe2b9448087e302c60f3436888f9061e024442782ba8da300b4013800d0016002433886990da2177c048848d061e13947d28ac5093228ba3f1c9010ca61a5446886330dbe23e42b087e29faf0d9455a81d30386256c564832f036601940048fd708560dfc1be8fb3085a0f6c085810d1f1643cc8b99169078d45ce0d980650012107418683cb22d3058c899c90d1ced43ce0d98aaf154e019c032800d00160074004890111aa39dc31e8163078e0f2c20980910576150c61589dd048e28ba7ebc1b300ca00241f883ff078e2b940b189011ced3c3619781b3001a002c00480fb022a06d41bf81bb07e630c61e38a1095bb2abc553801d1bce1cbc879872a92b70d9455a85a923ed1ea63768a2e8dc745ac70f44d388be24621b2c009001a002c3718a6d12b62b441b2863d09a60f3c8a844d3865e2abc553800d00160074004914f0036458426985e70b1222a45628105150a2a0c69c8c091a9a45a41a8837f22da0e042f1916b1d2a077c70f916e86cb0024005800d0dc629b41b28ac901ae30c21b2c95b15a200340058009005a00a41b28a090b3a193c2e9436592b62b4408b834d06ca0ffc57287a90ce23c323d4c36507fe2b94004800d00160fcc50883f112b62b4408b834d1e1a181c4ad8ad1001a002c004832f0366019434c869b1fae02441e68593061e0ad474a89011f4a2b744d08a2f0dea267a1b2c32f0f5204142c983648f5319c43d4895b15a2045c1a68f0d8b52019c03286632266240426988d5111e47a41f791a711ee1b9420984150ac202424adc009001600343718a6d1e1a24a44ad801b22e347f43398a089e1b0024005800d0dc629b44548a831a9a18f4786895b15913c36006800b001247f42698a090b123c32862c67b21893ac67eb8091061e0f32371c6e315a20cbc0d9806700ca00340058009020a256c00d91fd1412164c3398e4d0bc22b94515889b11fa271c1bf83f107e623dc47a8a110ada3f5c35183cd0116389641c82ba92b704140e7832f155e007406b858b023e25744ad8cc91a7230246a68df706a60dfc8b690930bc6192432589b987b645ca371c32f001a002c0048105121647c406b91711d620e841a98e250ce218f44dc8a411a5e17cc08f81c30dc545c68f880d7020a0cbc90991a322e1389606b858b2322) (ReplayFast.packedGroup 6 0x5362118009001a002c059801b22c229b44548a8318122a3c49589eb07e22c4478688cd11ee223c77d40b380120034005820f0a422b4453688a915063024547892b084627ac3b28d4d150a34e4664832f155e2a9c00e858b1a9e05341c090930bc602cc86b846d12b603446f386e308c226e41a8414d8b160024006800b041e28442908ad114da22a45418c09151e24ac21189eb07e21d9436e8a8d147e35345428d3906ca2ad419781b3155e2a9c0328029004e007407d810b06f604d40a681c303b206b47a786b9078e2ff41e784c320d527ae2908365156a0cbc0328029004e0dfc07d8c9f02691d961b28ab5065e00a401383fb1f1645b421680fb1fad108e2908ad1001a002c0048a6d11522a3451f8a831a9a30241b28ab5065e0d342118ac90eca097c1c889eb1ada0fec11f837c9adb0cbc2908ad111522a1469c83571a9e2a0c60486dd151a28fc6648009001a002c1078a11155e2a9c00e8bfd0dfe41ac48b8003047641941be8381029a1ad24f5c58b0052009c33d8f4f1dfe424a1abc3db06ad1d9629084230bf62b24006800b001229b44548a8d147e2a0c6a68c09065e2ae44f583fb06fa09243b249eb95720cbc2908ad1001a002c0048a6d11522a1469c84231592353c2fd8a8318121b74547892b151a28fc6a689eb06fe0df40858d171ada091c3b2cad90eca19c479a47658b16177c24687649adb162c4548a831a9a2abc553801d0dfe19ec2ef8c13093638841254d1787b60d4466ec2c9085127ae29084230bf612c41978ad1001a002c0048a6d11522a14564858b1506302436e8a8d147e35341078a11155e2a9c00e80b302160dec0a685df091a1d948f68a2e8ecb2b440168027001a002c004889f0f5a139c2b886b50c7e282479a869f0d3a10dc04882510f0105361f888a9151e24ac5458c43150a34e466481b3155e2a9c033800d0016002433886730bba435c504895b1bce053456c889f11f610dc42a884902ba0aec1e6414d954e00740a686f90872387a0a6c7650ec2208c8e988fa81670cbc2908ad111522a1469c8d4f0b162a0c60486dd151e24ac6a68cc9155e2a9c00e83812126178c33990d70cf63444300814d13e602cc4ad8de708663104251495b955e0074357906b07b6130e70c835088db2abc00e835312b63a1a059c0d10165108e2908ad1001a002c0048a6d11522a0c60486dd1a9a0d9455a832f155e2a9c2f78ac504ca0fec66e84230006165c08583810bc2178c33d84990da21802211c5a911522a3c4958a8d147e2a0c6a68a8b1b522a1469c8aaf154e345c49890d717fa01142ba8495218a439c26186b50bbe108c3c985250b2a255c4f5846c9a2f16a45578aa712a6108c8628f5d1a2d108e0e684231fed345e4a985a9155e0034005801d0012345c06e835307b6245c8fe8577141219cc35e4d1780b20f7484c4cdd80120034005826507f614845688a6d11522a0c60486dd151a28fc6a68365156a0d345578aa70052009c12f839119ba435c5fe8495218a3bfc2f24cdd869a097c1c88009001a002c13283f10b5214845688a6d11522a3451f8a851a720cbc4a98d1719ba0f741a991712219345e004800d001609941f88a6d11522a0c6a68c09065e2a9c00e838122d6090c11d8ad91c3e227c2cb85e10ce220fc47d4cdd8a4222a45428d3900120034005820f14220d9455a832f03660194014802701f6042c09980dd03b206b41a983cf078d09962908ad1001a002c0048a6d11522a3c4958a8318120d9455a832f069a0194014802706fe03ec2d3826504be0e440998c9f838607640d88935835a30c22d3c3dd039a4732132c32f0a422b444548a8318120dfc085837d0b521b745468a3f1a9a2abc553800d00160074004826507b647f450485930ce6410c2ef8917127612542488bfd048a2462132c32f0a422b444548a8318120dfc085837d0dba2a3c4958a8b1b522a1469c8365155e2a9c1a985a70851083e2908ad106ca2ad41978aaf154e0034005800907e60f44107801b04ca17c42f78a6d158a22a48e68a8515162a0c54781cd039234e46d48c0912563a9c1a98fe106fe10a405382610b4f09a47c580dd12a2255c4a18935008a439a132c009001a002c22c826514d911662908365156a019401480270012226c47e91a50b4d083e107826515c2226c1e8832f11fa44fa132c34d00ce01941cb83ef07a20fcc1b28ab50052009c45491cd1506070c6048f0d0269083e1a6806700ca0e5c1f783d106ca2ad4197800d0016002413288a915c2226c2fc8ac5193e26fc6648d391a9e3a9c1a980d1232e23f41c688d5145218f46f3846108b2083a64fc365156a09944548ae10bf22b1444d83d107e60e5c1978065005a0034005800900563f8411c9197117a0e34514824315b233a456a89131e7e1bac3bd426587e60d9455a8a8515162a0c6648d391b52302436e8fe1193e17e4562889b07a23a9c0ef832f06a603446a7852115a20d340338065072e0fbc1b28ab5155e2a9c006800b003a00248cb88fd071a2354514863d19ba099411f826321ce277264fc3d1150a34e475383f3150630247f081df04721b741978d4f151e24ac6a6852115a2162c2d48aaf154e009c006800b003a00240158a6d0bf610a418c82c91f16098437f8ab90cf60a342ef87ad094228ba623c1b300ce002c71283cc9863))) (q (q (ReplayFast.packedGroup 6 0x6e41e64437801a00240058437145e019455e81b3005200ac1b7838b14660e24514806908b22b442f485f315922b142c5842488b30034004800b086e28bc0328abd036600a4015836f071228a4121838b146604141c1892708c110de00680090016019455e81b3005200ac1b7838b14660e245148069117a22ec45b802d19d220fc56a8105086e116456885e90be62b245628d7d08ca11b41c182390f0212ac34c88f288db010c4df89c3138a33246d48d2f1342379c8408123212618f42b881c31bf9116603481b3005200ac0328abd06de22dc45e883f001a0024005838b1466041445d843708b211864ec8371079e3ed222cc9271b06386a21bc3f119ed01a6004800b001a019455e8069066e108e0488a1086f728cc1b2c1050705099622f85b280d30034005800900d2083e1f98a1100ca2af4048c1b3005200ac734406980ca2af40d98029001a002c004802b012226fc4e18927138e34d46648c4313b22a3c4548ae106de0dc41c4838b079e28a4519842b08520c7c19081c7039e072c5688069121e477c69f8a2f04ca2b54376876106ca083c00d4365955e2a9c00e87610eba15545fe891708ce435439382090a5242ac2d94265805a00ac3d79210841f0034004800b1a7e28bc77d888f093222fc3dd8a40812300340058009012227646908b0506fe019455e81b300520034005800900560dbc1c58f80829b242469f409186fe03ec0328abd036600a4013800d001600240158371079e10ac0e1905a80d3019455e81b300520034005800900560dbc1c48a2904862b644878d3e80cb024457283ff00ca01a40a68aa3125627aa0a6c09115ca14846c78ad080d314845688091041e2b92032c52115a20244572867d07fe0d9455a832f155e2a9c0148027003a053413288a915c217c42fc8ac9158a162c03289bf138a249c6648d39134228fc4ec8a9d1f66424c86f90411a2e239407d810d122e04cc5fe81c31b390196197852106ca2ad40a6809115ca01a41ff80650052009c1bf80fb0266070c0ec81ad06f62a8c4958c3086f71484032814d00520d9455a8027065e024457283ff06fe03ec09981d9035a070c085837d0dba2b4413288a915c217c4564858b0bf22b14034867d03662abc553800d001600740048da111ca28447cb83c718620f3c4ec89b51b060d4486f85df03be47e2132c06901222b941ff852106ca2ad419780650052009c5418a8f181224ac1bf80fb0266070c49a81d8829b1484568809115ca00340058009029a09942908ad101222b9433e83ff06ca2ad4197802d001a002c004802b116e17c42fc838d117a2b245628a290b1635f41bd837f06fa042c1218ad919d22b5423282130846208c4728a9d1546292453a89b512563ecc1ab8adc88471e043bd848d0dd624e21bdc9c5124e268454e8de90bbe239456c848d10461e02132c52115a2024457283ff065e08e41be820f924e3a7a034c09115ca0ffc1b28ab5065e00a4013800d00160024107808b037606c40998069047209541be838d138e3ea45364069841e06c41b28ab5004e00a40dd8133011614840488ae515a2019c006800b001201a4195838d029b29b4059c8a9152e2a0a034c20f03620d9455a8027005206ec09a8133032a0234290809115ca0ffc568867d065e2abc553800d0016007400480b3158a05342f8838d11762b2451480690b16208c4728a9d154226d44938d83147e0d5c6a7837d21be410411f8c18841f14840488365156a019401480270012076408a841d0d8e04d4099808f060e0c44059814d117601a6059806915890536562809115ca0ffc290814c81671484568809115ca19f41ff8365156a0cbc1a68027001a002c004802b0bf217bc5368391159222a4146858b15061eb465e8c091a9a28bc472837d0eb2177a034c09115ca0ffc2908365156a01a4258858701662ae41c6814d84ca17ea059c34d04be0e4445e8880812314841b28ab50052009c006800b0012083c50880b3113605341bd89c5134210dc56484230b16104c20a8091022a04d409985f9071a22ec45e8ac504aa46f447986710ad237a48f5443781660d9455a85f108b1108e21b852100120034005820f142202cc0a68365156a00a40138461026a108c0994461886e022c059889b00120034005820f14222c440da8c4711f5108e44d88bb1f46108c47b443786f627144d085210012003400580b3029a226c1b28ab50052009c08a8135026617c42fc88bb15922b147d188f70b1610dc33891e686f71484004800d0016083c50880b3029a0d9455a832f0052009c1bd8135026617c42fc88bb071a2b145148d7d08da226c032806908c223541f88413082a19bc1be80910d3a090c479885315b111b62908009001a002c1078a11016605340148365156a009c1bd8133026a17e41c68a291afa2b142f88ac9117a22ec36e832f155e2a9c016801d00560f3c23083f1082610541bf837d0122042c121823f0a862b645fe8ce915aa40f448944619592162c44d800d001600247d188f7104615b43388423086e02445178851207d108e0d9806700ca002c034808b0d3e06e433783cd11a21f9415d437b8166226c0048115162206ec47e88f6829b226c03288fd234902ce004800d001614845688365156a00a40138a6d11522a3451f84230166006c8b0863d029a04d40e191710d71) (ReplayFast.packedGroup 6 0x2b5435388970c6a315456cc18502c12b5653283ff14e63434504499580122b445398a07005e28144e9863d1ea219641608a09132a373c73e890914ca29b433b859311522a145418a8d13be32f451f861b0c2e238c68c86b50d72068428c840102d630624cac009011219ac32c850f1412281c7a8863d15a229cc1968895005e28144e983cf07ce0b6c50887f514862b54532867707f2164c6a58a9b1396277c4ca4ad58012022433586590a1e22545038f5105b61fd452183e714220f3c31e8ad1001228245398891065a00bc50289d31f82164c33980671e6a0fc451789ed0dea25f2568c6631ca52b2616c82b8958b061c0b14ac1865e31fa55eca071a652ae64248782956b1c24558c89f0f052abe1b68371071208c2553c67d0d6927de48088d093d7119c22f8c0c93bb19644adc59d11ae3e242e9494f8e1220dc3be44fb9932127c27d894e8fcb1bb442e87e5126a256a4dcc5e30aa617823f2cc6f15021f924add04b17fa09c41668916926b09043e6875c922b040c2f0819d023d217610887e58412303a3b2c58b0b6e084c3ac845f06aa0d6444383351eea1ca448c82d312751d66106833306a91b8e082811e8d67366c2db45af8b1615ee06b82f08a431c2442682868987212447a446d91fe23d2231c85d0dc90bc63cb846519a20bc222cc4990847164c33985de86f70f441988a188367164c0d942f1842644ec4438c7084d32094470420f8ae2139a0e5c319085106ce34385e08237073c08f40918c7a4022034c68711c5019e47f88f680cb164c33985e08063162c2f1402d8c6615b43f7402b83360674471402991f6218447b4027866a2782006c2fb001900760f481df06a10036178842880171c0c704400983662ac4014802b00ca2af400e8ad506e2002455c891523fd002600680090016009c51782430845009e00e8ad5005a00ac903401d801a002c004806714da083c0328abd004e00ac4548a83151e3024495845908520c640488a41003a1efc08d829304720e1c1bd401d841e0034005800900ce29b403488a9151e24ac22c842b012229045418c0908da10a413482cd151a28fc6a68a8519922abc553801d1452072c18f8ac908c6130c55a85f515a207240188601127619ec29185290d6900c6006800b0012019c53688a9150a33245418c091a9a083c547892b08b210ac1348429059a0244520846d14520c7c0e58ac908c6130c2c58795151633f40328aa7003a24cc4aa803101b616dc392845f04e608ec48c44c38b16083c5578aa7003a04140e38e950706178c2a9823b12863fac4ee446d841e0cec085837e88c70034005800900ce29b44548a8f12562a14664820f1f65118619d859113c109a6006800900160244520820f00ce29b403488a9151e24ac22c842906322a1469a8423047209a408d8a2904c2090c3948ad90dd61bbc3d28a43106e1df426882c9900a21f20e5c06700d2019455e81b3005200ac2f78eec8237009c01587bf05190246107800d001600240338a6d11522a3c495845908522a1469a87930122108c17881cb0236118c397872703be0984376824b064626244d541cb801a002c004806714da1164048842304721e4c10788a9151e24ac2148319150a34d4013802b05920c846378ab915b21e9c146411b841e0034005800900ce29b44548a8f12561164214809108460bc43c9842b151636a45428d35155e00742308177122e26a40e583231592098484d4091801a002c004806714da1e4c10788a9151e24ac22c842b08522a0c6048a8b1b522a1469a8065155e2a9c00e82cd012205dc294893b1c02260408d838306fa0664443833b0672246422d872b042e09ac18f84c9098a151c4a1411b955e0244294801d041e0034005800900ce29b44548a8f1256116421482cd085605dc48b8a0d13521e4c5458da905e2072c1918ac904ce119426484c50d66151c2bd4091841e0034005800900ce29b44548a8f1256116421482cd0f2610ac5418c09151636a40328abd036600a4015842308c2118c29184c904ce024455c836f15820e1c19b8a3302360dfa230c00d001600240338a6d08b2108c3c9820f11522a3c495842b08522a2c6d484610396006a211c00d001600240338a6d11522a0c604820f00ca2af47f0842283972abc00e81cb122e26a40d980290056019455e836f00ce01a4178832304be0e542f5846d03922b420e5c069039a072c56885eb156911b60d980290056019455e836f00ce2abc553801d1c02245c4a1897313520c8c12f8267072a045c87381d088c30034005800900ce29b43c9820f11522a3c495845908562a0c6048a85199234d45578aa7003a11942dc85b302e622242c8858f0b5e24ec1be81df123111660328abd036600a40158c72886f1afc2a48578841f0024005800d041d019e0338ae5086e0ffc00680090016019455e81b3005200ac1b7838b14660e245148069117a22ec5578aa7005a0074082867d0d1e1a4456885e90be62b245628d7d0b16010c2128ad919d22b54232846d07060dfc11d823f0676180448c8e5d13ee45aa21bc3ff001a00240058065157a06cc014802b06de0e2c5198371079e01a46c58a9d1546360c495842b039e2b442f48ec91591019e03481b3005200ac0328abd06de22ec45b8067001a002c004843707e20fcc5088fa31e7223dc8de88390576)) (q (ReplayFast.packedGroup 6 0x2fcc59a83c31692028c050806311522a145418d35197a179437588930e021c2c5a28297090a1b842e688df1672208c5668df28bcb22a45418cbd0bca0a5c3708d8a9c533a9446f45e5902a2fcc1e18b490bca03ec4548a83197a2a1469c8cc9010201fc04187410e86115c1028e2b21ba3c8459c8479095638a406485cb1d2538a6040807f0106442c36d80bb0d0e173c46f888f1c513c8604f809d0b1616dc06480d71e4138ae3a1874108ae03ec04f809d044a3e0c59c858b0b6e032409a8e2a9f0711e450385a101d2173c88580ba8bcb179459c88a90b16020403f8083150635342f081b315e61b8436d8653168117962f28f2b8cb202ea566c7f910f9179682d83c316921b8465485e10bca12344548a831e5632f460488e31f0608e45664f8390463e0c3c0c88d0f01416e1e18b490f361e145f98b3507862d2414b86e1114a3cac5418cbd1a9a45ac2f285e12126162444285971672238c17f905b0f4e2ca282dc8a5150632f414b8a851a6a173459a8495168a2ba40498aad08ae1cac1048e1f19262ff25f9cbf319430a5c74786e18146027c338867d0dc22d0209dc13b027a02d408a4bf387862d24051809d0f3e328427584ed1672123422b8ca917e536be54688a897e7162c051809f0bbe19c433e8b410dc218f42e1cdaf0b650f0e051809d17e6170c82d8a8b1506310c6a683c31e162cd483b8b390b16177c24687b109d53c2e6a68cbd15d2028c0508093155a12646f485e51f8222142cb85951046209441788e30ec22d340d2880320963c2c43e43c3852e0f0a83bc74b0f623cba82dc8a517e71d2c051809d01061e143c690291669170e33e8b4100fe020404186870db6027c33880a30ca61b821e1cf71168219f45a28f711682318c5418d4d1516310c5428cc91a6a236c041807f0d4e1e1c5f98b2520f2416c04f809d0b120c046f485e107862cd407d85c315b9416e376915f0e56416c5a086ed0e9608341098b2920ee126459a87bf1e5d41de6a68cbd15d2024c55685df0bca1d847e085970b2a0bf44178d4b1232418e0d286009ee3243405c4bf3968a318c5418d4d150a332446d807f01062d04353907920c641dc8af811718c62a1469a87870dda020403f80830e4e1cac3fc81e30db6018403188d71ba22fcc1f28c5083c7318c5418d4d197a2a143c386ed15d2024c556859300d206cc7b889e10bbe0bfc08180ff03c6304a83cc08100fe020c0318b390b16177c1e184570912374c2d984470c7e18cc36d5077968a173c831cc631506353465e878715d2024c040807f155a020c2c485a10b3a167c18085e1140e1b6c08180ff03ba01a47b882ff1825416e596903f81de173a814c4eb230e13b26eac7970426375454a4f6d87ca3db2261c89f09852b364448acca03b2fe480e502397523cb45d246098c120e9a804c2b70fe93f4e1b7836b031e3f4a7fbc34106d63fae1f083e300e13f5e1a1870706de0dac3a18745031e14f47e9c2e900e13f3633e88df0bbe15542514fcb91220f1c1e6819305b601c27e0cc771a9a448a7d4c389071601327d2d15513462a827d1c7070e8d3e2629f819300e13e062cc90629ec30cf44f04f5d9eae19a46238c1f1eb30f9c46941718c42185c0d0817120513d5e46a88d107d2307a7a8c58d17f53d3e55e83ed11a93cfe2e9873f06e13c3652489b522fa1caa77fc5850bce1b7a77dc7a71ddb09443bd42f591c2346c01582f517f93ac601280230e5d39762308339123138962ce91ad1ba1358e06c8dfd1ac63a1a710cb250022004c0078a329c370cbc8f94e09865e0df26fec1cd0c961ae26e7c37d06fe090c0828b669b9b028404e828d117a0a222ddc9010b75370e21990768603020403f80830b1216742ef86730db5002600483009b8300248cd48b1801222c26cec00922cd2036004880c9b3700247ac4d978012365a6bec0091ead35b600490b69abb00248444d3380123f4a0f7c00903dd34660048fcc99a300247b040878012021a58cc009163131fe0048fca810b0024042403b801200ea044c009011100f6004803c807f002401f4aed80122bb2634c0091ea131660048d5c988f00246e04c318012373a610c0091b85307e0048d32983700246104c0d80123162602c00918d101c6004807095c3002460d4abd8012301255cc009183d16ee051809f0b7526560c98187079121be4488895157121b68d78e868f5300244488897112a00f401f8039140e26543fc8ae1181a28b46188c470efe28bc43785ed14da1e1c6318a851a6a1ea42e984e712f621b446a486f95c231fc46a886f121229b2437c00915c231fc46a8897132a303464f85d3007a00fc4488895188e1dfc5178a2d14821e243fc803918c62a1469a8c6f040a2af40788a371dca28a4437828c957b002455e899498ff2b8463f4c4798622b844ca8897140e311c46a8cd109b625ec2e94cd195c2311c46a8c7f981a26545038c7e993f14f42424c7f912e206c4bd84850ba5311e4348994986300244ca8a071a6600244ca889715c2173429e8c0d090a173c01f8039031e2354618886909d530c64368994981b20544ca4b058d0e237a572c5ef01e51ea60048891112a00f401f845709b61c9c3bf87a895c300244ca8a071b992b762f7813495ab14bc28746c185b61b024cac009010a0224568899511a2235c741890914da) (ReplayFast.packedGroup 6 0x78c82d8b3905922d4437580a30142027474c8b35059a39ec3c284e70ede243444042cd8e620a5c72a428985922d44398817d169222a45418d4d00c6078c82d8b39014602742fd858b0f4a12f42ef41fd9d062d520bec731168a0b245a8878703c62ce43758ae901262ab42c588a5150a2a2c5418d35199236a46218d4d193205f459a8c711be6119424c8de905a2379c2db875b0ec2178c901817b05fa0d6a0bec0830e9607f439881e300c6416c051809d09ce05f427241fd889e12ba0bec731168a0b245a8878703c62ce44528a8f12562a1466482970dd6024c55681fd02fa1fe446b83cf05122cb41f28b3107e63ecc21482cd0e4a379c65b852901be01743e28c668e4b05f439882970ff2235c1e78b4505922d443c381e316722294547892b07ca2cc41f98429059a2a146648fb30dd62a2c621858b1506353464c8c0915d2024c556845f0e4a0cfc4a3472583c62ce43988b4508be119c14b87f911ae0f9459882c916a21e1c4528a850b161bac5748093155a24ec7b0891885131cc414b87f911ae0f3c5a282c916a21e1c1448ac089f70b3421442898e622d141648b510f0e078c59c88a5150635345458c43150a3324546858b0dd62ba40498aad01be1c94168820d0f8a379c2db852901ae03640688b25127638042fa891913fa2d0431f84fa82fb1cc45a282c916a21e1c0f18b39114a2a1469c8cc91a6a1bac5748093010201fc55680830e4e31bc233845f01be1c443878a07014a0a240be90dc85131cc45a280df0e221c3c50380a5040a0b245a8878703c62ce44528a8f12562a146648ae901262ab41448b2910ba39e47d983ff16a90a263758731168a0b245a8878703c62ce44528a8b1886162c5418d4d1932302414b80a30142027c04e8093155a0a241c38b250bfe3a5408286710dca24045aa86911882389a0bec86d13d616c40be8ec484af240446a41fd8e9602040fe87bf04ad078e0f187e708ae0b245a88731168a0a5c37583c316aa3eec74187f91be1078e03187310fce3c8422b82c916a22d1437584db0bce2d040f180df196e22a45428a831a6a32f439687f9122a3eec5aa49158146028433e8e2883c70b245a880630e621f9c79085ef164a179c5a084db08ae2d1414b88930dd6028c050808100fe020c3848b4918c61e1c5428d350e4e1cac3fc8e7916aa1a9c33e81e30db6425443e47e78e620a5c5a288930146027404185d30b9a16f4384870f122a1f9c25784e68fcf1f9c39882971126174c5a285cd0b7a1c443878a0701c60b2430147e780fe020404187e70db61cc45a282c916a2224c14b85cd0ba616f43848b4918c62a0c6a687110e1e281c0718b250bce2cd424c8593140524563988b45052e224c2e985cd0b7a24544eec8051ca5245603f808101061f9c36d8731052e224c2e98b450b9a16f4388870f140e03a486e80e3164a0b245a880c90e122d246318a851a721d645468d2f150635345458c43014a1e1c5748093155a2d042c989150ce6177c6098e791b9a20c45aa47e78e620a5c44985d3168a17342de87110e1e281c0718b2505922d44041808100fe03a486e87091692318c547892b150a34e405b88950c6a18e43f387ed13ba234446b83310d960f3c5988b41079a0fc47da47318e021c0c39880a301420204041881510fa220c47f88568e630b245a8870116921c0c5a686eb014602843c28731114a2a2c62187b1166a12643ad8e6f10462d5447f887e9c57057c1e54e0588ca2cd26efc32f21b937363758ae901262ab43ad875d0932164c646849f166a24543df904b165131ee12e8288917744ac2bc4771941a15e2164d05d1e520ee4375808100fe020c03187150ee222ec5a482c90bda17a48408b35168203247db84990e221c3c50380e921ba37346ef87bd18f62ca26e6c083010201fc164806307723ca438a90811f6e1c443878a0701d2437405b88bb169217b459a84990bd22d0444987e71b9a18e452286db1a9a108a6efc0a3014221f441188390eb62d546218a9f1cc90b2645d8715014602740318b3920b60b2459a87bb1c090b263b88f291bf60b2479488b90146028471682c91e5222e41dc8a4b90b223423f0c58b1e650b2645d8b490ee23ca437580a3014237ec2c584990592208c41c87e11e622d54441867d121e2d02164c0a301420b2245dc7711e521c243d18c8114951dc638a8f2900c622ec2f68b351e421e243b88b4891771e1438a80a3013a018c82d877116921e247028b348ee31e1438a8f29111a028404e870d1d761dc43b78ddf165238ac45d82909c0b381422784e6a12b1fa43194dcd96921c44030834d0e2a08d479480810ff23b94594825d1b9942261e78358a103224c2f68f210ba541de2fc85ed01f1416e22484889bdf224c6f74f2992123ca27c1c15f0c713ca644688bf0f5e2d1444688bf0772224c03187bb166a3c842e68b3908ca3e0c5aa8d3f1692223445f87bb166a1e141dc88d11e521fe424c89b29f07223445f87850772224c37580631a7e1ebc3dd8b49168a2cd479085cd1672119446887f910b21c9c479858b148a19c46a68de89e4311242424a7f9c6a2d2450e8b4514fe37ea752cd3514453a4e2248c9e9c5701847a082351b99328619b902a97e727844df8c368bcb164c80880688183030408a43c387862d242f2879b19412b3619990ea8bcb)))) (q (q (ReplayFast.packedGroup 6 0x1e24393845702ee16242ce86db0d4619cc8f488231e6504063988b5511fe1c5414b88d10ff239e45a4810101be17b45a8878718dd04067978715052e1cc45aa8e7919f223fc46887f916921bb4051809d01061e14637872701be115c25784e481ab1c5414b80b916822ce43988b5500c62d24376810116a21e1c4558a8d1a5e2a2c6218e79169a390c051809d14f62cd41088c6f0e4e037c22b845f09da13943df848d16521d84540820904c6035474e42118e6208445aa4a7b96721cc45aa806316921bb40808b511be608463fc8e8282031cc45aa8e7914f629fc3fc8e450f0a1eec702872680c7040459a87a500c5024e7c885b280c708440498101166a1cc45aa889f022e1c5441f80b902fa028c04e80630ef212942ff848909d933e62cf847102ed024e05c8b4104222d44049873116aa227c0be808100fe020c08288a9150630246a68381065a22642ce80650db532d6197838084231cc471a8b5482ef17347db85d282031cc45aa88ff0e622d5471a8b51107e040405c8b410962024c44f871502fa028c050808100c6220443f87a70ff22ca40218cf90f0632d412a801903f622ac2428a851516332467e8da904e608442628b391be611948418176898b1cc45aa80b900fe020c262859d1a171a8c8f444c58e2a0a5c3988b55098a173267cc48d0086040405c8b4111562a2c5418a8d1b5235346978d41098d131661580de82031cc45aa87931c6a2d42049c73116aa227c0be823901261e146d240938e622d5405c8b4119f22cd411c889f02fa342c3c1877b091a1e9c3d18b2916a208ec11f804311562a2c5468da91a5e131c262857508b6024c6ad812281272ba40498aad020203f45ff4d5b817236f26a0c1051fb21ac4091430181720c045a04d0f8de6077c3944d0b8e6220fc5aa4cf982fa1cc45aa8239198f227c41f8d0e98f702e45a0867d1a9a32f45748093155a222419a83331a96237c16685e112320bfc8314c67802e03ca61dc4671e292cb629485230d7d29561658322940f1bbc73d49158dda1d723b7c1f104611cc63988b290ede27f45a4891516a215342a749fd87fe1bb43c5824314aa1d7248ac76f0e622ca41ff891501722d043cb8b35029a17e42f6867d164a2ce44728105153a360c84949158ede0ffc05180a11d761e8c484814d106e220c06f8b4d0ff21bbc6ad88e08edf1cc459488230ede2a74690854f16a2245475d8b48922b24247394911900a235a3b7c0b91b1e2d02398c0a301421cc4411876f16a21ef4757486d8b4a168c50347e785260a440f882348edf02e40598b408ecf19dc6c547318e623b045a8473187fe23843de83ff014202740408a9d124e360c398886d0fce2cb41c482930522087412e876f0ece2ce23f3c9270fcd21b605c867d16811f9e050809d065e382461b8239164a0e34148476f9dee2c947c38c368ecf360c3de809f013a162c3b38e950bbe17845968b25091a03ec6638389184616f40994767924e26d4050809d065e382411c828d052208141c68cf916491cc66c18a750f7a0ee446d871501722d0403f8083113a1a9c5a4867d0dda1cc43c48b351c7a2ce42c58e9520f217e45924731913a2d244918d830146028404e91250eb61d7459a848d047213ac45b82908e4b28e435e46e18f5631ea302c5930d0e37a22ddc8e3034a178225ec465097336646f3435b8aae3602166cd4d197a342a164c5a518750a26112837083c7100441888e082ef221437886f301aa16da05cc90d017103fe1ff8c368177143431940b9859a028c04f80bb0dca0b2446a828916a22d5433880b9165a0f947f28b3081730a245a88b45017623541e781e30ff202e465380ff1672179c59a879311562a1469a8d3902ee45fa07fc58b05122d44051809f01761b9433880b91a9a03fc4558793097103fe1448b510b16028c04f80bb0dca19c405c8d4d0bc223541e781e30ff22a1469a80ff08ca1e4c3978177900a037a07fca8d1a5e2a1469c8cc90b162ba40498aad166a17d459280ff01ae37dc2db83590eb2117c4f582131c3e05dc498804702490b2605d88d500fe020404180bb0b761b6c2c980a3013e1b941448b5103c61fe405c82c9059a2d147dd867111562a145418d35181235342ef848d06b62d3406f860486b7130c4248ab504720fc4040807f01063a8c6ef837c859b20540f142c983c6364c1448b5116923a6c03f8081010602ec2dd86db0b26028c04f86e50ce202e416485e71c1a2cd2164cb490dda01fc0408083017616ec36d859305122d440f187f90146027c372867101722ce416485f5166a37a47528df285930a245a88e9b00fe020404180bb0b761b6c2c980a3013e1b943388b251a8222aa144c0b90bd22ce42fb8b250be62cd40f180a3013e02ec3728671143a20145a284650ff22d3406f86ef0e5a3b2c52241e391a202ee32980ba82fb0a247b881e316721cc45a2835b166a119416682c916a2018c82d82891d6a05f45a48709169a0a5c3758ae901262ab45a088ad150a2a0c5468d35197a28fc72187270ff21ff47418b551bfa238c46f8e010802100c904435b851205f45a480630e62078c82d80a3013a13b43b384e4859b0a240be8b490e620a5c33886e112210a26031808302fa2d24384870b0a221cc414b82cd16820a243388def12210b360be8b490e121cc45a280df00c6) (q (ReplayFast.packedGroup 6 0x2d621c2c409066e0e126ccc10f0109364e16b832a9b03093c1474d5d8812356e4f08a9b11cd351617283c49a8720944fe49b388ca12643c489b29a83162c6ee4d0b866e2e1267cc5310a21331633986b499032e841098b7098f706ec20b4c2d8c7618cc0c38160982702f40b04c1180be003c6ce4b558b1e08346084b5188be251a5a6c1cf237237d208dc0d702352d262c589391116128424f89c7128d2d16197810501ae073c61b8e3f023d2d066168c36967313a4275853509110a460258290966b0c4c030c05f00c12cc6442901a80f70d3403d480f8ffa203a3c0c05f030601c23bec7810ef913e62c984f89653221c72e485d804621724f5c02313d52c9601b8c1295d3200c7cc407b91b601ea564c03520952ad656b90589533205c8ae4a818f162a0253dc43b1ffd10fe21f901e943b15b47e44a198dea39ba4e8c8431df5264601b916e9243227454c42538e1a094a436c71120111cde4248ab48243226c0904731861640ea360c7371d2507f60ff86c082fb07cc56440a180be00440078013145d020e4c8808180be003c009801115d901fe02f8d4280c300446ae405f81422cd402f8b450f62020c040807f00c2437402f8b4502fa0cbc5948b5111522a146648d3903fa2ce450c84571bce18f453d8083010201fc03090dd00be2d14102873f164907f639880a1166a017c5a2817d1aa902e669c8ea680c3018454e8d2116523bf2030c0611122223c5948b5101722d0402f8b4502fa020403f8083143a2ba459c858b11522a1466489cb1432115c6f385b70c7a18fc06486db03fa1d0c1b88805079e0f9450b8b310c720fcc19b90a683fb017c5a280b916821cfc46b83e5166236840fe406180c22ba459c4061943a017c5a2817d13a202e45a08b2916a222a45418c09150a33242c58a1d00be2d140508b3502fa020403f80610106115c2398de70b6e376431f80c90db6226443682250e860dc440283e516620af41f9892104052ca602f905c95d3017c5a280a1166a11fc398805f168a028459a817d0f621d0250ec05f168a02843d88b3490df208c6c843c393ca2ff2050c73110de115c02f8b45143a2d440508b551d063c0c31e8f2b09722ce2050c0b91682017c5a28a1d16a21cc425880a1114a2a0c65e83c315d2235c1f28da116612ba65a880b91e562ba21e1c05f168a28745a880a1114a2a0c604808100fe020c86e83c30f661e6c5948b4907fe090c70443c380be2d14398817d0e86081402f8b45143a2d4405088a5150635345428d3901722d04398886f096219f41e1910f18f617ec2e28b259ce20d42051c8d7079e2b02050c05f168a28745a88731014602843c2887d10463b02574c5fb07852ab60e48e1c94ff35145534a7b8e621d0a535ca170c6521be4378a1980be2d140be89d18e621d02437c05f168a21bc3d78b5090df017c5a2879b169212643c2805f168a05f43d98731165221bc3a38205115a090c5748aad15162a0c67e8c43181235343b08763110a221c37a86f906b61f3441a911114d521be05c8b4100be2d1433e88ad15162a0c6218f0a81e70054079473180be364a370cec711311ab626086ad1bd116f607784ed870e0dba272c1cf0dc50f7e44f889887730ffc70443618f361dea06ac1fb04a903060fd8898813f07c412a409da3de296a031c1050245017e3988b5501aa240c3988b5501aa226c0318b251cf2017c77b8d0314fe2ce202fc0d50e622d5471a8b491cf2017c44d817d1132018c592809f013a01fc1dc836116521e2c6fd80c102690ee606a873116aa39e41dc88d100be226c0be8899017201fc04185bd1d7a22fc2ce88591a150d863988b5501aa226c0318b2506bf0e34780405f81aa0ee402f84e506be0d843fc88d686c3017c3988b5501aa226c0318b2506c2240c681436180be0d0c04084e506c20f7c12a8b290192018c59280d51dee2ce46ec83410e622d542fc85bd166a162c3cb84650b6e286c61c87270dda2d24424886f08963f1a272c063164a035402f838b068a027c04e807f022a04ca262c21320fa3314753405f81aa0ee43988b5511fa23541e788d10ff2020c040807f21ba0cb438a806100be0fbc1a3823507be2ca450c8e3516910f7e06a8063164a028404e8081071a1b8414940d58e622d5447f80d4860307cc118429793a20f7a108c2b70fe103565a8873116aa3eec06a417781de0dc206ac0d516a1024e6648d350125037e1f98e6281ab03545a4873116aa32043d28b350142028c41f887f0ff239e45a686ef0e2a0a5c4558a851a6a1c9c6f9872908ae2ce406f85cd112e131206ac73116aa39e45a686ef0e2a0a5c051809d114a2a145458d351886035459a88d10ff21c9c394845701be1394276848d0f7e3b5206ac73116aa39e44528a831a9a2a1469a8b4d0dde1c5414b88d10ff21c9c6f98457167205dc24c830080c7035461c8a8b00c62d241088c6316a108463988b550e2a0a5c10880d5149e26ec0318b49010201fc04188d111aa1fe41e78e7914f6437419783511432037c59487bd1c8929ee3988b5504221c5414b88d5113603545228c0900c6045c1f28f4116622ca41f983371b9d084606a8c391516018c5a4873116aa318c4818b50820310ac21782f30645035606a806316921bb43988b550e2a02e45a0808100fe020c14b8e7911fe23443fc8101166a) (ReplayFast.packedGroup 6 0x2fac7078bb88edb1db4913c08f244b023420b522389b6173a910c7b109051ace35988a4a43f1bd43ae521d97861bd45e0521b8b162e6a90ccbe117be2ec424c8a189c4b084c5bf476d8eda47b471250c7a18e2fb28f3cbe1104a2f7a3b6c08f011a479c3b6841ca42f22945f4476d8f621a74422876ca3cf00646e991e7241148469088b96a407023c90151e78d3a21148f35215996e2f92909cbe916fa482c5ef521197e22e0c5f2920b842632da904c08f011a10724c9c32f1325481e33e8bd6a40b1c34630520384b6080a523ca4717c21bd45ef51ff868e47da8fec67d17b51dae3b58202a3f319f45ea51f7914222628f9c36b06e20e1c07a51f18dde32da8f7c63723db0ed446b51eb865e43923b6c73d0e0e0d1c00c84830a5e14d431b856f078212b43b68202a3cf18cc2ce8489090e14d4267856ea3c70fa403851df89aa14d424151d598820df28e9c0710a0a31fa0dac311083902f60da80bd0229471e377917a93f712642c584c113f6267a709c7871c26245205dc5a3017510162028407880e2ff28dec241237320a43ae5169802245a28d7c4651a6a33247218b5598e241242dc8b550b6539a61a08e68a35b0f945d451a78b3a389450b8638a34b44ec1b850d18ba6032486851a38cb216746b688d1101631640c2818f1c4a18e450b85d2a34321fc43c830305ae1ecc1954d81843a36028cdc5e715f9465e44a836ea3231c043bc87830f4209528c3c22706e545fe38087a10ef53fee0a18ffaa2df23fc8674afd8e021e7c57e446d908e11b2898c69922612c7641f8b1ca2cf459c8b75173860e21fa8b8c4ef0c2d454646890bd22a145be0df856d062a45a6007801314c9459e2b681bf062a0042171c88110f20b8c1955161930224ea8afc55d095519862f586610b9d457602791e29c1b1a5c706513f907a0c9c43e497f83be0bdc162897e8ea30be40f38751049544ee1a2834314c943d62c5893884031fcc3f782010571419641692088dcf419437348cf919e43d2895c0eb06d9448e1f28d5f21eb0db40758c1ea1e721d443482eaa1d7163431f8de4a1c3438431a50e78b3a3744870c63302ae1414038497f849625fc10c4a9391261fdc54987309f3b0f9c7ce42578cc6095a867cc31217a4312866c5ed0f763912862c8d311a219ac4584f25904a3c9439150bf91aa234485ec81b116142de54a86ed19f540be3bd902f0efd42ce1f983a685670acc00850a7911e11b284dc89704420fac1b8509590aa23d281dd09507d60fb481d5095912e0dc484085c118b2235a841c3cb036e058a840c89701e20dc22dfc8930e8e12042df907991ae418e1f4905d87ce01c282cc8d511a20fa462c4d298f7234a2825c4f1183140ee4498d32a03f23fc80dcfff186240261f38c689fff23fc7ab4eeb86d63bac1b84f5d921a3d727fbc49912713fae48686630baa173c374859f0b0a12126edc8e11a36376a27dc2d309f533761678cdc9fb30ce411d8c5a9faf2a6c4e58f5a9fa7058c03881b71f970f9c15583c49f9320ec41e800e9f8f3f1c387871114513f1e3f787f5061e20ec75a4f899f122dec3c78bde9f131e1c3ca8b7c80bf017c7c44fa980be3ea27ddc05f1f953ede02f8ff69ebb017c7ae4f5780be3d5a7cfc05f1fad002602f80089b83017c6e048b180be22c2406c05f1019366e02f8d9a9b2f017c6cb4d7d80be35f26b6c05f1ad9289602f8a249a67017c69941ef80be07ba68cc05f1a31334602f8cd098ff017c63f401180be0042007c05f001d004e02f801298d3017c6344c5980be3162623c05f188d25ee02f897a9863017c6184c2180be308260fc05f183d306e02f8c1a981b017c6064c0580be3012026c05f0099012602f804898bf017c62f407180be01c2570c05f15c12af602f8abc9573017c55c4ac587960f140db8ac49f33162c8014f918b1e16446204f718f0e085463782d306a13d863d28841094e1df27a7c05f00c2003c0098011007e1df2797c83f113e331c3bc84a700fd3cae37687870e4d3ca640287f28cb7017c32d865700e13c2e44b859f0b420dbc10e803a828324ec0a086009e070b9411a4f018e0a1c1c5364efd80be22c446982e706e13bee02f80132199355e02f869d0d3e355a77bc05f0456460c3a2853d1fa53b5665580689d97017c7f548bb8d6a443445d4ebd80be2af43f84ebb80be168c0388c1b0a0218ca231c85b08c53ad602f8013219d3abe0df8f9e949f125c2ba84c69327090c3c586ed04261cac5228a4f1812264c4dd837d04e210841a84ea3912222543bf8b0d06260952332c5cf0ba6179c242466180be198433280709d3b249448a4e9b8cae18e2749c67d1c9939e63fa87ef061e0ae2739c05f0022003c0098a109cbb1fbc72e87f29cdf223447a4e6387e6251a72ec7111cab0c3415c4e3d80be197432f88b11b3538d602f8f4f11a138b602f88151ec6365a57ec05f08fe42fc3a0874515fa14fc17380709c53090c3c887609c4f225444981bd21e938762b1844b0a1d383602f850500e219540a986349c0b0d241a38a3691f7215447d4dfb81f62bcc64a8c00982706d46094df5904a2e4a4c2c7bf052125fe4c2897e9be3187c30b81a3240937be42288f29bbf1efc4414dd9864a21fa6e7c6ef17f5373653a8de69b7b1fe42b88878850b017c142804c9b4b156c8704d9d820a))) (q (q (ReplayFast.packedGroup 6 0x29ac50e84cf0e661cf491a862f08f2491c1df87e924d6022457a47e9a1ce374415783b50fe21ed643282ea877f16741df88f111de1fc41de8898877f16748738dd1055e0efc3f888ed1ae518be53584cf0e6648d450e876d07e21e1431787e9037e49ac60187b508e649ba601c7e9037e287453584cf0e6648d4317876d07e21e149338e550ada004c57ac7af19211fa653584cf143a488457a462f899e1ccc50e8a6b0fd223c44778e550fe218bc1de8d728fd3287420a8a6b099e1ccc91a873d0eda0fc422b878501760b2457a801b011200f401f850524ce1cdc87f87b901423bec514858b21ca1acc196832f0192437426bcecb06e1133e267923b248e287426b87e924d629ac3b683f10f0a300c23887bb24dd300e923926b0ce216741f891191caa18e4411856d22ce0f0400987f514821bac38480a111ce2a744918d74899f48ec9238a1d09ae1fa4935859d14d61db422b88eb11e21a7434a8bf91caa133c03f924d22321cdc26d80a1145a1bb48f78a2d07e244723f4d23b0b3a2874535876d062a0c3491a8c031caa22540af850522320f2c26d85cf01ce417226bd23b248e167450e8a6b0eda0fc422b80bb0592439c6e88633010e28b404482af076a446426d84d70fd233ac3f886eb0f763bec80e8cd72381407677f911c99d72994043808907e21e1441187bb19d63bea3f4c76d14d6287416480bb010e02249238dd1076a00fc87382af007a167431984570f0a1cdc05086ed203a22343f488f3238230e454588ab1ab229b28e0c7850e560814879501d90721fc272ac7ef0fe6224c1e0863898070c545fc808695eb18cc31b889307821fd250ecaf51806491c5358733246a287420f4c91801e49ba50ecc03248e29ac57a8733246a1db46488a1d11d623c434a87f1249a0ae416b887e992348d46e88c9102c201ac72a87f11072107a601ca6b15ea1ccc91a876d203a06fc50e8013180540765358af50e661db405d8c038f62300a648c5a51922003a601d2672382120a57ad22f0eda29ac57a9247083e1db45358af5248e48bc2ce8c030026003c516807f007e1cdc05086ed07e2115c91188f111d61a54926901d09b644748f7c7bb14d944760099179001e1e1465b88a5151e24ac43f87bf063228a410990dd207e4474519501da03a47bc24252238b3a18cc31a91192452488a917c76d14d62bd4923859d062a3f7c80e84db09ae173c9148dd1245e106257acdd3245a3f7c57a92510c6628742b6905b23df01bc72e4af59ba62bd400986390912224c8e0c06f1cf13f7e18a8fdf1cb929ae3b68a6b0e7a49748e0926111a2235c1f383e900e214bc8f788eb083949be53286711dde29b2936c2c9247b48f43195261811e0c34183924b142e3e0c31c8087076a055c23b9260a4d7003c2b28f838b4a3e0a64ecbed176e2fa45c08b6b0dea209424c8c9c93f32fc45dc8b8317d62db424c89f91a6d43de5da8b7f17ce43dc5b450239746408c5b8526997520cdc91952678a5e111424152218a5e11149105265a28a379a8e0d1c10831498e5d38b9506620ea2930c2eb00e143de24c90f69caf2fc45f68bb717d209a424c892514312ace72b8ab2a3834704478925d0d3a1a5492688eb22e6105a92fd21b1d2a2d6a92ec08d142e48b2865d0cb150943f619890fca4b71bd47cc525981a62ea28f6c3d1229d32966528abea3831db48e085a30b4a492c0428416a38318d431981b72382285a535d23b23da29aa920c82511cd48f650b8445011132066408b849beb37d45c84a6ba476491c91e841f062a29ac920830724b1490691e923b248e107c04786a714d5133e2679240a4b349648d392292281496636486cb10fd29ae91d859d011e29aa920c443095548f691d859d234e06dc914923d0d3a23c44758695249a45cc009800f2482058292bc38706d9493626b85350b0d48f691d91a7036e48a42ce86330a5e111491e523ba49a374c8f788d111d648ec916841ca4ab2f945f786ef2421494e54d88e2a47749346e9876d249648ea927c9270ebd22be4578898a49b374c916876d249a107c6e9922d24a62bd49278636a4a71a7431992518b4616940444af58026003c57a8488a1eb126487a4ad995b2235a927c8eb11a149366e9876d249649343195229816e48a2926c307062a491443f88eb0831492e2d185a5010d491626b85350915490e65b9238a457133c22184868edb1db4915924700224914921922b23db47b48d352438eda48ac9238011061a0c542ce92430e0e11fc24087f1142e18cc0088419060e0c5447586952493161c43f5247837e06dc6e85243a48649163889234a487022c915859d003200548d3816124524906036923da4461212915c76d003248ac91e87070e7a4904008815d037e18dc50b8505244149061a3831105630ac4101523f88261054008523da4561db400c84891ba6121c03791ef037e0044158807f068e357c91e82030f7e08da91ec8932477235c1da8638a4732dec5ef8be104d2249479652318a9e2e0a915c76d24561ec4918523781a622b45d35235862a0c343f8523397062fac8728bf0a4631db491584d7003212246e9922d00da106400a81610c6e0044917c307062a23ac43f522b8032121c24187070e7a01b4297922b245b06fc0db8636a4570054008807f02c20c3431c8897040548a60c181609c1f) (ReplayFast.packedGroup 6 0x2fa44128ba70f0a1ecc94b8b80a46f3a0c94c80c311ae1e147299237090222c43d98cbaa46f1ec422b878525360f064528a83197a35341e0929d246e486a94ed051246e2e645d1867d1bd148de1fc92371c954a6e5f58bb917ba1ab65e388a5150635345458da9250e12e424c86aca533030c3cd80c31d061ecc46888d70f620f3c39e873308ae1e14430890d162a1fc4297850b24ce0a5416d88b10b3a34cc0c286350ce24a645d38bf1172a0fe41988f251c954a664568a8b150636a46218d4d22b6034c5cc8b7117462ea455f86710d4e06546f49125221e12644428597105e2b243b04cbb81a632ec45652979e5a24946005295974e2fb45c08be9178a0cdc79686f50b1640aa947cba917de2fac5c19287066e090c37a928f12f141465eb9051173d4a269448bf09c171bd470552938c6e4a4c0b0529191c64a4447752938b4a18ca948c8252519408e3388f1c997732ec811528f9886383a946c3f917454a2e8fe8bf0a5132e9c2048e56a50f162c5e346cb8d961b248d0d1a10fe14a1634b8637035a1b92941c0ed0b9d19860768660805b142c016528190463a5a93fc67d173d06861d683a70342052a93ece9516cd49ee5de8b8d19fe2d8a8ebc69f011a0ec4014888f23ae18d42978a171072054a93cc91f2171328e6518abaa4ef310c7145273872204ca921c4991c5148c619b8938a3ef2f046f48baaa3833b6c59f4217a2c2085a8a6c6b302f63c52576c08104a62bb2885d14d114d02d605a803a954b0e54552430f8fde0c3c3fa506198022e827e4c85105521fc250ec567142d030e061864f1d06432c830925d0f7e01b4037852f090e470431c88af13363efc88585511f921b2c50e51d18812362c83683aaa197224c2ce85511ba62c52830c0c3017e1e9426d864f1d06115c3c2855111ae2184486906108f6442c458818f07de0b6c75e86eb24222a1e1ff8a86a0c3193c2448dd300de18cc4cd8a1d943a0802792d06d074d0ace38882b30fe11c4e38882ad0fe9054e0a9815b0e2601c2685cc4d21a922be31992750c7102fe88c87c3106e02fa389cc65010910361978d0a8187115c3c288af0186224c2c488970b3a16946da8489090e374c036806f0a2e1e943df8a4711a2235c48683cf081a18dc3388f250e26362c54e8d21242e22941218b809e4b2d4c58f8be517522fc45ee8beb17062f1c91892151e2a2a1454189e10c96353419f927310b9103609f81610116021415e90cb04b61c4c10182051e4a10345c04f25948e490c65b92228e271c4c5f68bdb17d219f47924713914a2a2c5418c43197a0f043918ba3240e41821e0cbd911de352a061c64f0782474426d92770912374c31c806d1f7e1e9438980c3115e47da93bd1a7221649d60dc9228a4e7127c2ef51d18c9e0f0433888af0f0a4464242863900da235c09f8fbf079e47443d388a11dcd47468658d8b153a2a6c69089cb115a3d6c5d350cb97ca2ea45f89231066e0fcc8654aa9827a2aa48e843c18c660f046e9526197422e9464086ef0e55488e1fc8ba0a3834464242853b0c6545ce4558a8b1506310c65e90231b16102466bd2071a9609a45ec48ef87f22e92457ce830c9f19646da4561801e058220fc64f1b690f063199223011a285a1dfc21323e10ec666b87af083e335c8e085a308920efc93a865b0c9e0f044778443088a158420e87bd060e45cc457922f07611586209926124e631742b08012a4eb335c1df853b24df1eec245522f868248ba57ac7af15e9335e8e0841f0b460f04477926f0e7a0efc60d83e719ae39f420e4cd7861a0c1c17543c1889211142d187f5246a2fe41e0863b037e335a939c4130d3a004a937c3bf0cb247042248445083e0efc60d926f24e30abc3fa526f883e0efc60d853b09161efc3d292452382110c22285a308ae23bc1f392610f0a10741f8830d060e0bac102924317c62fc45f68b811a862fa2921ca4724864852934c56f00254986209841500261a74422856ea4bb1ecc3df8484a4a319f45ec48ef837e23ba923cb97065e48ca8e0c3bf0cb2470291dce57114a2a2c5418da9197a342487b923784d2481a8b9c08f22e548be1a38232992322543888c90a4431fd43f8850b104623848b451eb801e43740508eb523d629b226bc34109ad47be60d83e71ad947061df83bda03a36d21d8c3bd07620baa7c7c0d3173e2dc45d48b8517322e8c5ad82430cfa3e3a8d9c0d31ce52d3631288f10fdd1a9644c86a5068a021232acbdd178e2e5c5a68b6c883f107c20c44cf8caa01c220fc41f099e06fc34a88eb0d3a004c8b9d24d1805133e1df841f002e168c267511d978644745e35145978a2e9c5f68be9172a162c6f386f5066245128b3cbc5174e2dac5ca80d7066246ca88ec269178143fe0c8819306e1439e0828b5a883f0efc32c841f077e40763d88dbe9cab034c675cb9b24363c5266bc56d00252a1e0699269246e2a1c5cf4c91818e0212601c31522e5107e1df8659083d2bd63dd848494d704d41c74a4d8dd61e0c52344cf888a133c31d48ef811a06dc50b863a883f0efc29d8dd31b6a416c00b85a3099e194c31d81bf11de1a9c047841e943b023c35348ef8b46006400b88eb11de234c476c8b11d5521965df84b917c51fa65268c3919a61db654588a51bce2f12317c3371f31133e0c381b702c10efe1f887850eda)) (q (ReplayFast.packedGroup 6 0xc3c009403b9c6600ea05fc733113100ee1d880c3046e0f0c26d867100761e1405f81fd24ba14bc7c1863914da0eec3f9882310724aaa0fec0bf0762030c11b83c309b607f401d83bd0f0a0eda26dc86d0c621ed21dbc3cf076e13047c18a6d146e22bc51444c1912a18c44a243b791d214bc83140bf83fa0f0c3388237017e030c1d884570f0a121c1db925d0f7e14bc7c18a6d13a628145178a41145a229c5458a831b5232f46a68d8b14ca1a5453984991eaa443c7a584c10aea3122243c3471edd0ede0fe83c3046e030c1de83b108ae1e141db86eb112a0f141e38eaf0fda057c7e38a6d146e482c51643b7817e07f41e1823701860ef41d8878508ae0edc26d8486876f19c422b86cb0c620f1c1a4848683fb1ecc39e8733078608dc05f803b01860ec43c281fd0f620edc1a382b71efe080a1dbc02d076e19c4365852f0c62499c1e383c906920abc0388b190cc24aa2365cf830fde29b49408a64876f19c441c869f09b60acc5368a2f1452290424c88a515162a0c6218d4d1c5222146f441fd8e660f0c11b803b01860ec43c287b103fa23a4297863124ce1ed447486310ce20edc1e686cb055e06f40428071031e031a1dbc349076e29b453292810fe11b2e4748631079a0abc15a87eb00e249ac0c78b190d96173a474c63907761fd20fec03b0e6600b406188390d3e1a5426d87f10566493404381fd1ae623a48d047b5868e2bd226dc69f0692057c4ba926a878700ec319852f24ba0f0c1de8237018600ec87082af0c6a0574319850b017e0ec422b878509b60f146b2922f0f69136e1648c5505ca121c3888cd11fa20042243ca6d146e28b45178a29115a084c68543c3818608dc01d90e1055e1ccc3f8873d0f6a08dc061803b0c66142c31a815d21c20abc39987f1166a1cf4164878518aa136c53688ad150632f404387330fe220e453283ff244108de05f8e83046e3894523803b01860ec422b8785146619c48398639133633fc12f87bf24ba121c28b88d71b820f3c1dd8f5d10c221d412680110a86383c4598a47114a2a145458a83151e34d46d48c43197a3424495915b243232dc39382d111be0bfc7868825162e1ffc20183c29e1b2c4c5eb840312862ad44d38eb9839a0402707ce0f17e1093612683169c1f229c5418d4d1516310c5dc8beb15c62d4c33886a71c1e150c7aa910f189133fe51980bf1d0638941de878511ae19c422b83cf24aa3a345ca8bed17022f8c67f8be89d1b22b45428d35148e3a5c8a08df50e56084c5be882516fd28ce0618237068e00ec1d88fcb146539962c590369c4b02fc399873d046e1ecc71280c3007647fa712c0c300760d1c44c91d71c4a1a7434a88e9249a3efa712c3470c6628cc50b82ab240528ce31986350a5e055c0384237817e00ec061878524da19c48398f8314da28bc5218fff208a299205fc2370f361e943d380be8ed70f9c46b42378076030c1de87850f361e943d38487223212148d38f8300de08dc51983470e1a235c44c83bb0ed528ce22b83be89bb15a42b6878289b70aac101403b8b3a00ec94d87af00750ac65f58b83177210945b6403b8b4a167406183bd08ae1e1401d8489090e49146e9922b00da01bc26d84dd1466234446b83cf1d06432c3df8f5d10c2291c11b9211077e389445282b102ba18dc3388e8c8563167471285a501ee07641584e25948e48445c08be3172a2fa45f6928b19ff084c4128f0d1ec90ac65239211114a2a0c65e82b1171a37d473242b18b3a22945458c43150a33245418a470b12484c158856f1d7203ec09a92391d362b0467f821316ad0ac644b8893056208e491c8ac10e4638921dfca6d146e28b451483bf148528ce2ce803b0f4a121a457ca2d04262b0201dc0c30076136c2ce8f5d0bf515362a688a480771e6c0618f5d0b3a0ef42d287b1090601b407b858908ae1e144578a6d0072006c51b803b010a1acc06b81d9026a28ca457c59d0186235c46883bd0b4a1ec4241806d01ee14d4933873d0b12115c3c2886d1d061ecc430804f115e19c48ca8f77026a03ec75c8a83115a485c5db8bf117da1bd44128f329d7319c475c4f7793f20ffc91d48af809e16741e785a501ee12b444b88930c6e15bc0ae82b103b208e408a81350b3a27e445988ad115e2a145458cc91b52310c93d90f70e46073c5b34af5856e0f321dec0c307620d041de8af50a76172c32d8ecb1eee135a91cc3ff24714aae74b8a64a55319c45368a41146628bc0828f54877b0ef457a529d86e204c41b5514197c6479c74b4fbf80220ac47e8830510fd3a6e5e08b751a862f0a158c2b100212bd66af80c291670ffc72b48af87fe473220fcba116e2264c5d140c381861e8c20f80c3253a167491b8e9b0f762bd488c806d00de14ec45788b30c6618e44cd8fbf0d4e0054773808f10764502590c08f164141868f39060a2830ae43f948af8b3a22bc2e7441f81864a742f49141246e107c2ce87bb223222ba72fce5f16dd4a9e2ce88af234e285c952c08d24514a8e94c8b6e9d370ec4061929d246e3a6a950cbdf16fa2a545c84e9b8b3a226c3dd8af5120600a488c806d1d3623d434f869d108e158294fcc0925314a76061923725371eec24352378f5e030a80ec37106d60e2c07a40c3818648dc32c901ca533090c7a2523781861e6c7419299018648dc5f8929797da) (ReplayFast.packedGroup 6 0x39e258cc33721fa38ec0cf80af18812bd66008c5295d3023434b8a56896b298454f42598e7620540518259096a1c0c3a3822d044a306c73c90ef0a0a22c225ac4b5102a028c94b44b5902a028c57287b30f0a45ca12ccae5102a028c3d9873b0f0a12d440a87030e8e09644688d6d05ca306a25accbb09692b9640a86531ca528de2ce8bf48dab273454e83a711c20a5436a473d8df2444239dc73b017d12d62068be917da2e045d38f2d0486102425a473587fe2fc22aacf5521262f02283c32f24b50a9e34e8dee814700b405187030e8e0afc10382598e061ecc4308a890fe1081e8f788d081471e143d987b101461bac44a87050e0e1cd412c8bf1040e357c734863d0cb203245e392871bc9081e5f88bb9115a2a2c6218a8314ca057c39e8b9717062fbc5f591bd14ca029458f8ae316a60f3414a8207248e090c71483fd243e15542498bfe84b3028c3d887b30f0a0a9c780815f146e341c1f88e56814700b43c28747040a0afc5728b9717d62fbc5f886f504b2088c60d80a284b31e147ae8bf10f6600b43a382bf172e22b45418d4d1516310c3d88bb917ba2e0c5f58a89045e0b9446b8d6d12ea18f432c887310c229945e385a3213e09647e1850684b32a2411782e512ea299439e82588a0f10c45718b530a86141c2b7848d0ec24a1c564867f1bd12b960168747057e1ecc3c282a7146f2fa45f68b81172a090c796832f188a316a517ccbd19ae34224bac3491c550afe6af822d18350a9e7ae87b10f661e1415f4259845e0b7c54482a702ba096215fc2bf240e3c7215fc3ff057d250631a863302ae140403848658b3a196c2e98ae50b991fa601687468e7b0fc492342a795120a9c1174651801e3bea143c83d050d133e32884ce8c47351411743c38a1620ec3f743b18b9a174c0778602847b20947984207840e0ccc11e8940857f2c645da8b7f09323b3c8728a8b110e49da153c2e50791030e2d1801302ba18ea016c02d0cb202fc29d80c30f4a122a061c79b017f02fc061873d005902fe0618623005a14ec31e80bf0916122422b8785146e23fc3df8009078502fe06186231ba600b429d84890b4602fc31d80170cbe0a9c0b0808b0ca6306c82d863d057e25d460a42bf89161efc244801908ae1e1452382bf0fd20ec400488b121e608143958864876339548a242a78186188c6e9802d0a7612242d180bf0c76057460d83e7091649148a183b10f7e0a9c469476d97d22e044c98be28787291c3f483c310ca12e43da872a87872fa45c08be31dc62e52153c861054e0f0a39ec53b145d188e016853b018628bc57a9237088a168c00b80c3017e00b431e83b10cbe194c31d8c1302c206b431184730bf6005c22b87850f6628dc47f8e7d009e23e400483cf104603dc09a916709721db45e04623818600b457a92370e7a00642228c1b002e197c2d180bf0c76058404588a10c462ba460a873385b6234a311c73d0e660afc29d862311da43cc0044c558812463a629cba5175238545d14bf9809e49ca58cc8a5104a330257ac73d018602fc016853b0f62499c24185a3088618ec0c3815d00e20f9c6b6887310c20a9c8794ad984862dd23b6cad914a6310c664876c95b32b6477a8bb709722eaa56ccbed09722f0a26dc4d706820b6426d4a738dda35d251bc83917f128ce37a8760854f0a9c9344a2f8f5e49ba4fcc2db0fe902fe01680bf0f5e14ec3dd86590915266e5cc8b7325322eca3f6cbe31a862e02224c8a5253e2a0a09ec3e718a502fe3f6802d0ca6197c60d80c3089202fc313853b0c7a0ec409e47ed805a194c60d80bf0d3a1a7c47f924d0026211c6ec413d8ce2115c3c2813d09161e943df87ed13364a545f8499b914a2a0c65e846f09722f1a3f6ca4707ce34549088e8d24722fa45c08993172904f600b867108ae1e1423987b30f3617ec8ca87ed009e0f9c68a80f7072204f44fc8f1d1939188e4508eaa889302fc2248019005a189460a86231cf225d616d8b1511a5188e1578c1a8187196401640bf805a189c311853b0c7a0ec422b878501863eec3278c1b0cb202fc4ba8349003612e45364975868e0aac1e64945948e29244918727243123a64748f49172523a67a4907d16fd22be5da8b7f17262f0c2d78b68805b38cc016403b97622efc87a8bde805b00ec22285a30c6600ec22285a3002e00b431c899b15b11fb63f58a83114a4a223f5ccbd1a9a11bc5dc8beb250e37a2330c89f212918c67088b5e8aeb0fcc5d0446fa522237a016cfff007615d423784450b4618e40ab86310d96357c224802d08ae1e1433087a71eba055c8ca9255009e005c07b86710bf602f409a8f1d17c62edc5e28b81172a16bc5b547b59712084c5ba46cb91ae11d482e4661807611142d1863902ae18c46af8449005a19c421884570f0a291c2ba851708de11d446b83cf1eba198456f8b1b169e2fb45f88be917c62edc5e28b9517b6209446f8a9d15362a845248a3f18e2203c6fe820d1276118448c4661948e19c44538a85151a34d451f8f1d16a62b8c58f8bef178e2f945cb8bdd242a37f4407820d065e24ec8a3910a876f0edc5da4575807611142d1863902ae15d2318c4770aeb417446b43c3878643ca26dcecb07890f0e91783c4877b3dd414b42598026096418b43b797862f9c11bc58b1bd107f62af856d10fd00b62d1899b005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234415b88610fe1016e4a989e500b5033e06789dd23f91e0669a89e11d6e1caa399c329100a030c1f38a18819f028c01380cf19fd086e1e88428819f19c40678153900a00b42ce86591ba218cc46b80bb11a247ec28288610f02054c1f39228819f033c4ee9206819f1bb44ee8785114a2a1440287bf0436033c449858911a2235c4f08861162a1fc428282db1a1601c41f4867d097b2e7c1988b8c823b19f45d740cf914a2a2c621811d14e6033a10dc9dd100a1efc3c28c1b0436224c3148b150e661fd210dc63d114a033c33e84bd1779047633886330a0a20146858635027e229406786ed04362a2c6218d23150a34d46588da913961f1446e8557106204743418e9108ca3a646f9915b05a224f44a68bfd20d6255c534805a9d2318d409f8b9b21fa2e2208ecb9f21fa2e3202dc6ed114a2a2c6218d23150a34d46588a8d147e36a466484651d3237cc78a85b90ffe1644855805b0aee2cb410684c9023a036a067c6710dda086c5458c43150a272c54188050f8a2ebc5d58b99019e18cc2828d0b170e0cc471b8e9111ba175c3ad4e918c6a1fb609f90fc819f2e645418cbd1836300416086830d022ccc3768a8b1886348c5428d3519622a0c418894d17fa29a40678b87066238dc2eb90ab1aa2077c687872b0a4e1ffa067c83111ba0b04599825f069a033a10dc805018632ec1f38329055e086c3f6897500353a367258b849caf026c04a8499098d391e54e8d83046d383e5418d4d046d2d562328d3519922d52705c5b90b660364723402b901200aa50cc2af12ea086c5364723950a2a2c5418d3514ba310c65e8723143209a417d85531322124c4cb89e31c2e10248c287fd058a1ca26a1cbdf23ce2ec47058be0922b089c8f943c3911216448e481df03c2245446e8831075e0e9c49e816f21710ace38883c3002220f4159421b84360ab41754045808a132245dc18b0dc90a1e282886c81871c3c28683c3050e030a3f6c2eb12ea081410d8e99148100ae1f08329055e089c17540278056201401380a317022f8c6a18be88edb37f435a89170a8e14ae50686568057028c0138be900561fb45f6402b805a009c5c080a317c61f0c7078e570056196446b8d0b23f62e540c78fef00e20f9c5d3402b804e2fa472b8b810a56009c05187c3005a383c0158b951cae12c44ee8bdb17022f8c1098bc517d22d3c56f87350eda090c19789fd1c12119c41789bf138a34e451f835506ae16c445d402b9162342c4698c1b10c20abc6328c150055395e4ee928a9a87350c5f64cd1865e25f2543c711068e3342295c52b174d195e5fe857903921aea015c97514d9009e05187c30056009c32b87850cb220142a8802d11ae342c8fd890d031e01c41f38a869cab2e148ed8b708caf201c282858108f6195c2a04e33812e02642164027804e38ae3c28f1c9c4b034c5d04e11801e3ad2707c8050a0a160432e85409bdf16042a04c4b98963e748f14d0b9162235a625c3c7078a055c6a240278056342c4ee920713ba009c33e8b78819f1a0c3408bfd12a62a3c4958a83197a2a146648def019e41ac02d80031896036c8524def91c220c45fe8943122e269c6ecc32302e9009e3c288a713ba009c33e8bbc98972a3451f8a851a6a073c59686bf0a3e3caa013ca8f12562a3451f89dd100a009c04d809701322cfc35f863d1ce210ba013c9dd100a1e1433e8a8b18861bb46918a851a6a32c43e28027171a19f462583f107f22e7c1a08d5f1f3a306a6e9c5790d7d09061208831122935ce294872698971e143768a8b18862a0c6048c4a9a8b0abc0384d23806e00d43b04d0b814600ac67fc9dd23f132ee60d90e093bb194c4ee4c538a0a1502015c78500563c7205fc78508ae3a4405f4935922e0a5c847430185b20c02015c9350056327492840cf8d06033a625c2430ec217741c149358056028c6258b7d17be24d41ff88e3153a34842a749358f0a314c49a4c9d8ca624348a84935948e2f7c4528a85150632f46048a8f12560ffc5e08fd91269314e867890d240d24d6470882d1a36332469a8e4308c224d43fc87fd193a3ecc55a49359c86346c56b8b13168e3d24394845f10ba24640b48601183e3272015c0a3148e1e146298b4b162e2b6c5f08be717262dfc8ed82130ff2229c0168a851a7232ec5e180278426229c5428d350e56117c8ed85271516310c67e8935151e24ac5418cbd1a72009c4178cff080600aa67fc94314c61ffc02c8f71066a1f92015c4fb0ffe298c5338943127e00ac66bc3dd0855009e10988a7150a34d4395845f1516310c67e8935114e2a2c621911b0eb61d745418cbd150a3a5c47085530352264456490ab004d314e0518a470f0a312c5be8b9117be476c10987f90ffa229c0168a851a7232ec5e08b9116fa229c5428d3917be084c9508c53174532ee32c91fb11ae03248444c53914e2a0c65e8a851a7234d456b8b13168e314c4158cbb11c6100c6918cc181b20f741ac4cbb9056229c547892b150632f45428cc91a6a2b5c5898b4711ba32747d98d22993b00ac341842b17ae0f3c3298e5098a73a5c0ebcf5d240d06b60d6818103ad312e3c288ad150632f470a4c13974620945d242599896381a051c25917e220540518c5297eb2fd46094c5397d61ecc5c18ba90f0a1122609c22d183643ba5fac2e510161c0c11288b10a0a) (q (ReplayFast.packedGroup 6 0xb2622f85ab13c20cfc19e8c16850f2fc431e86590cba306c32988b105820112126c0bb004e028c5f5828701760fa41f38ebb004e306c1648a6520c6206c01683e5014616746e888650c6635f41dd83b502ba1f0c27e886110ea09348b44287a0c6206c1f483e71d76306c1648a65050e0f941de8f5d17b902ee89980bb0eda195e32b88d48edb009c0518be517d61bb45f8863d0cb2306c16088bb00890ace3c288a5151e24ac5468a3f1516310c58f8ae316a612c43df8b83237a0acc3c081cd07aa1afc3b6842a8f03380448b8943141a07246e9404597ba1e145e388a5151636a45428d3919922ea458f8ae316a62e5c92c83d10662412454a8e0721161efc8a789eb041a2ee43c080451c1522ee3c28bf1178e22945418c09058218f45d48be517d61bb458f8ae3069a22ec3e18bb904be119474c8f15231e47240ef8fe091771e144528a8318121efc94c8b828edb0fdc60340bba266009c5ee8beb014602ec0618553077a30c432bc86911ad0ef65cb878517ca2fbc5f888a7150a34d44078d3915c62d4c5e38e43077a192c49d86570f7e1ab65dc84650d59195e5cb8be5163e2b8c5c192550426117c2d88acd06aa0cd448c43bd97e22fbc3c288a7150a34d45f28e43172e203c5468a3f1516310c67e8d3919921bb458f8ae316a646bc82483bc8aa7357c4348f568187009c5f780a317ca2fac3768bf1163e2b8c5a987850c7a196432e8c1b0cbe194c5e382c117ba22945428a8b151a34d469c8cfd188628fc72180c3172e427c8d783bd97721efc5c19255042646f422f82b3198205fe48b87e5141a19fc32b40c38f0a009c5e380a317ca2fc44528a8519920d040618d1507960fc416c84d7019216d42dc888908ca2ee43df92328187009c5f580a317ca0e5c5e382c117e21e144528a85199234d4721834d01860d04376813f02be05fc48a87c282ff0d343c288a5151e24ac5468a3f1516310c1608397163e2b8c5a984b10f7e2e0c8de82b3077a07340bf842b01920fc426d43bd9c02245c49a8943141a06a432b42b3904e1d6c2a9876c81872b8c5a983bc8177201405d8c1b0186218446940bb859202ec53282b7068e121c1e581b702ae2af415948b3868e0f2a061c2af018631944ba8a6490d7194c468873390d622ec60f47238ca63d5a36bc32f0dda084c796805b14a515de18683c688170cc471b43c3938e0e0a1e0c3370dad075e32c8c3102a715444688c1f12f606148d391fa823b31448fd40cf8426016c6d64093802645e202dcd351a7233c44f040278126016c01387bf0f0a22ca02dc05b0f0a408a02dc093004e1efc051805b0f0a350a02dc7850146009c3df809300b6075c0678ba302a62f9c5d98a47178222945428d211a6a37cc08e83c085f70cc41068b551c92278208ec7f91746243464e88d917220f3c198928d2181033e04981d7019e20944b08a83197a2bd2067c11d0126075c3c280a3004e1efc02d8ba5019e054e2ce8dd11afa04fc4b08869150a235c4e59116819f2e94523825f17863a644528a85150634d465e8df305a2392c3fc8bc315b62d2c3038e5317b2054c067411d8126075c3c280a3004e1efc02d8bb5208a291c08e8b99121a32745c38331114a2a144f085891af9075e3c282fb03ae3c7217dc7850146009c3df809300b60b2417d83c3081616746e886331afa0574434886110ea235c1f3906307760ed4452894109fa2a0c65e8f7314860934008440ba08a291c5a58b1715b62f0c74c88a5150a2a3469a8a3f1be61fe41688d5f17263d745ec90410ffe2d54533864b127d0f0e3c2904517690bee3c280270f7e024c7ae88a515162a0c08e8a2f1886237453941538c96192482f405b948e097c303863d0cba306c3298659058222945418cbd05f641845468a3f1506302465e8a8b18862a1412f860702a6348c06791c11ee6238c6b08bb517b22f0c5d2805b0815054e69a825f168e2c4c56b8bb317ce2f0472184651d322d5478a91c91112077c62d40cf823a1c8c5458c431b522a142328e9922b63c540a988891a4634d465889cb17b22e9406786810d060d341e142fb914a2a0c65e8a8b18862a1452e8a47072e15dc5a18bdf23ce2ec45f08bd511c2487c3ad8f730d020bec2498991132e278c8c28e168aef2a3451f8a83197a2a2c6218a85199234d44988cb11a4615dc8e08f73176a2f645e1904108ca3a645aa85b9040a1ccc5c94931999234d45a38b1315ae2ecc5f38bc11c86119474c8b550b7208145c887338192135a2bbc11d0aee1c8e5e18b3702a515de5458c431a462a1469a8cb11b5233242328e9922b616e478a82050192222473480cf02a7209439140cf999211942dc8bd917262d5406b8781008b15dc49880448127009c3df80a30f0a201401680cf13ca2fa45f18bb70dda054c3998ba70126254c54e89b518a62e541988a6d12b62f12629c805005a342c71a887318a529b6198908c92a71ccc4a940938cb2024c5e24733900a00b47158cff100a38ac83c4153804e1efc4f28bb717d2033c0a98bc50e66391c4a9ce4b174d024e2328b4f15be1f1431e8c1b0ca60b045ed8e4b153a2a6c5508a75012628fc2dc90410d7205cc82f4733900a030c3998c1b19760b24449895314d938ae60d86250c4e286267fc5050a8221cc4684a1987ce0abc9388895079527960678e2a92a7) (ReplayFast.packedGroup 6 0x28c103876501461ec4013873b0d3a1a546ab8847102a23fc7418e7d18361974170924890b34a645f447c391fe075a3c0c4990edb4a646228e288ecb028c0138765040f205447f82068ecb028c3d880270f0a1cec338869d0d3e1a5440a88ff1d0639f460d865d05c2161c452887f15162a0c6218d4d1046211c00780a10022004c8928a408e77028c3d8873b004e205457288ff0bb63a0c73e854b1836197432f82e105ca161c3a3887f111a224c38288470052130428891b68d5b2e6c56c8fe08c632f0456c86308147009c1da80a28b63306c40e8f588147028c01388ff03ae2f145d38be917c61bb45a78b1b15be1ab42d8867107e60cdc5a442c9900a0b222d8c8ff03ae2f142c58ca10b611ab6051802711fe075c5e28ba717d22f8c3768b4f16362b7c1f883370d5a19c45a4472b861a3ca431285508d5b009c47f83f103ae1e142ed84690c7a306c6bc8be90dda2f142c58ba7066e27845298a23137e2d3c58d8adf228a32645a845db91fe20e440282c911e516c63c288f9104635d43ae8bb704861efc5c04561968e395c59945558bba1d822a9c011002628b21dbc63d1ffd028e01380a3076b3ffc60d881d07ce39f21bcc32f21a10bce3b68bb0850f005c288417f8ec20de471b40a3804e0a1c0518695019f194c23440a3804e0a1c05182f309621efc06786710f0a22945418c09150a34e40eb8a4702fe1ab41db88a5151a28fc8e08a831a9a2a2c6218a851a72332469a8a4717422afc57d8ba3174a2e7c5cd921b076a2dc45c292611bfa390c64c87fd237a1d942d8878082ff22945418c09150a34e40eb8a470c7a306c1608d7902fe0ede95092a306620edc7cc8bbe876f0cc47cc83b682ff22945468a3f23822a0c6a68a8b188633f45428cc91a6a291c5d08abf15f62e8c5d28b9f19d62e6c90d8b71170a37f4233845f209232648de817e819f0bcc3df8027050e075c3c288a5150a34e40518a4708d2306c6bc840d019e3e645df8b89076f2a545ba40cf881a2e845cd8b71019e2e12179c027050e075c3c288a5151a28fc5418d4d18122a2c6218a85139634e40518a470f861584338869d0d3e47041db85ab05e616b4356872b0eda443c2aa840d194627847cc85db17822e241f985530ec2209c58c476d97be08dc5df472b97562e1c391c58b08151ab674190bd0cad16b65d18b99243637a2179cc1b103a0bca2d5c823108e0284008800f002629045398a2c8ac3009c14387c303ae1e144528a8b1886028c5238469183620746bc840d0a960bcc411856117be35d45d84561914a2a2c6218f990aa72f045398baa8a9702340478845082e23e227ec0170032114c75544c18ac2004c744446988d2223c6be446991e62164741444196f64a645d04407a5322dea1dec29521650ed65d08ba30dda3952051c80501450bee2ce86352452174a051c0a30f7e009c41c828705f60b241538e8305e7306c32e832924910b2616482f285f7194c2a8428791fe009a051c0a3004e1e144568a851a720a1c179cc1b1d050a1e013883918ca0a1c47f82c9054e23cc47a869f05e6189474142f39fbe4374009800f1ce63f1c54a8a2c859301ac41c888d1d7a0b6c73e4287804e20e463282af182a1fc43f9850b050e0fc4209841523d50a1e44684c1005109ae448836c8147028c0134267912203ac92b40a391fe028a104c0d113d506960cc81d082a739ac134411f8dda31bc4f58726818717bc2e640bf911216d2051ce3d1c69016e1138070808b06240c5836c804f009c02d87bf177201143388bf117d61e14051859d0cb2195c1e780bf10d200b44528a831a9a030c5cb90d1111237a2061c0a30cb2195c05f8869005a24342ce805b0f7e0ec205fc65902a5028e0138beb00b61efc5dc8bf10f0a01145e386711c1e22aa02dc02701462fc402287c3050e2f742588b830ce22f945f586ed163e2d4c3c288a7150a2a2c5418a8d151e34d46218d4d1a5e28fc49580bf00b616a42ce86590ba6195c2e680c9079e17bc5b681cf239e2a4485486bd024a047c0d282f304d6099c395875d1b86152c4f3846880b7028c0138be517d61bb45f88b830f0a1f0c14388a7150a34d405f8d39178e016c5d49259152a1db4629865717de0f3c4588e430412206c2c084ef0a81016e01380a317e21e144538bc70186016c5cb40c3808a0f942a98c1b0c4a189c061881d14310a1e5c18be50f0a22ac1438a84856725ec4684287993a2e5c4868d39152a1c8c5d4424d815a037202dcbe51706084c5f586ed150a0cbc02d40bb8bde40fa022c02701462f945f586ed017609341438ba9079e2fc43c282b3172e0cc483f88a722162e0c54280c91a6a34e405f8f7123f62ea45cb8785114e2a1469c8e070f7e2ee458f8ae316a62f1c16489dd17ba011432482fa85932ea41988b1f15c62d4c5f789e10b5a46ba159c02701462f945f586ed0176093414383cf17e21e1464e88b117ba206c01682b323f603bc5b688a5039e2a3c495918f08550ace05d88b1004e028c5f28beb0dda0934143881b005a2344439854109de145c6298bef193a2f741a68ba9079e2fc43c28bc70d5a08265ee8785178e2294547892b1516310c5428cc917ca1bb458f8ae316a61efc5c1894b237a0acc325906b1c0224ec4aa82c9242a082483485b713c20cfc42e80db0882073c24e84070855))) (q (q (ReplayFast.packedGroup 6 0x177a36ac205169e2c6c22b89eb17c620543a4464f8b2e22a45428d391c0e2a3c4958d3507a20cc483f8f71041a385c4a889a71d720372314c78719aa3dc482f811e8a7310344be44e18e06202c3a08d610e8511a61fc8c0120da43f21d0ca4713c10a16246820e84ff39b45af425b97522db49438337225a39b210fcba3173e486c10f4203953a29d461f412d8ca614e452b412788ca266a07cc46901ee242414280c10e061c4a060c8051212234c2a88c1b05b630543298d4305c23ebc257887b107a0b9432780c11f0a17e412d88bf118e13a4446888f1122049c09687f5040618b40638038818324242a8880511a6306c16d8c150c9e314c20686531a860b847d784af10f620f444182e5079e197c31e80f913c63154060888d0fea18b40698891111e223443d88231106305427088b709d209fc1018039018e03ec47e83a1171a37ec5cb43a187423c2436a44e1918e138414940c1918222fc1c784e1051a0974314871101810a166298909050a194c52bce7711a23d345338c1e8c6f24246b688150e2623443828c1b05ca0b846ca91df11050a16629890908d203dc14286371a8617e445f888d0e261b5e7c286d7148e10345fb8abf165e2e8c5cd8afb175219f41ff8b488c6f24244688d7d11aa307c40d888f0b460614460863714ae0e344ad808f0ab60b8a6a1c65d0cbe306c60f88d31a4b0b845104bf79f0a034a36bc6d717ad28864418faf0b0d0a16629840d08d2242407b89e318aa0a146b688150e2623444468c1b117e0b8417285fd110613546ca428598a6242414280d31442350a142c90911a235f446a8c1f1036223c2d18185118222fc244863714ae17f45fb85630ab60a142734a21948e18f432f8c1b183e0ca4469887b079e208c6928b8d16b22e5c2c5867d144134961d088e1184b423454e49e3973e486c5d48e9316b523f65de8b8916be440c6928ede88d3317447e8ff5062a105c23481b10ca6118c741478186a6102c4d8446998a6176c07b889b11fa22fc4608c5d1fea0c541f888231146181c20b8195036e11a444985890e2630941c685f90f02278c5d18ba1170a2dc44c9846517311c4e38988151b2d278e523840d1b3a278c5c84d9d948e103420589b12542278e4f1888b191e271c20347818f022f02612c40d0bfa38b4523893117362e7c5c28b4516b524c68ce8c251ef236741e8893116ca2d8c59189dd081625f450a89d51362273466a8fb31a2e49e487e4b4192ca052a498c3d1168111a615385db1afa18ec498865d0cbe11a42888c1f0032114c4768e7c94334a645bc43c39bc22d8a1c2cb9b17822f1c5af8a1917562dd456c810509320e141e189c3110a49da70bc5971cb5383e1128f9e8e8b08ac77b874508e644ea705c53b0e812d0606b8b40843f2e9433e9036819b087c0664df38bee35ca6e9c22b071236f67cf8dad85260a3c193825c9b0f081477940cd8e06200c3a0874324ce03326b9c38d118d087e38188030e821d0c9338229043e39e26b0d267061f0c3c0be87f49a872ef45e38b8916be32861fc9105156e352a498c6350c7614c42888ca1126127ee2c586ed13f5350644188811012215a4fdd02b13f5348e5d985f916cd341619b912d253133fe19b89e1137e03fa678c58b19d7392c8168a9a9983162c658d0011c9527ee2c586ed12f230e4232878914e627ec39388231b7903d605b818301e923161c688c4987f0cb44448c3f06d931ee59285de98f32ee4512c6ed18f11e065cd8bbf0dda1e0236bcbd5177a2f745c68b7917b21e2c36b48b98a7e14dc441486b8f222dea07bc0a3019e167451286591172173c6e885cd030600b455e92a6819f028c43588fd019e028c3de80f698f311949324a6b97222e245c78d41170d1cee63c8ef288d33b9c65040f78e76028c4358c5d11fa3fd418a889b0f76176c02784690cba197c20b8c7b036206dc65080f7196222f45354cb1918604cc2fe4ca1802e16944ad863a94cf06140c58a570c6e156c372486b81461ebc0518a67121621aa533c0a30f7a028c3dd873b14ce2e8c5f58bdf16fa2e449038fee94cf028c4848a6710d721ac8994a678146242439d878514ce389264ccb7306f62e1a533c6ed24b2299c069863d24362e645cf8551093219f46098f3098fb2e5c5dc8b83250e38c2533d25901a62e6c5cc8a67173d1cee62980a28a73242c3298e7711a222c42998539250a1cea632cbc315e62f62629c9091af2306c85f4c07a17a23525aac6f516a340ac6ba4b19841a22ea57ac46522f50e865e383a116d9044e08980c68aa7003c2a94aa981de0e2c2f88aa8959b3ba452943c3940604141e18a2a952312646c34a6d95363682533c67d1da129961e88912943310245cd4a0d9bea2e5a4f3cbb5104a2ee24f2cbc3104a2f1a4f1c9791116310c4e38d7513351e065d5878116e91c4e40f865d11a118a660d862910261c4a104c0d90411277608580d1232526464e683a88447208411187468e472df45bf86f516ea1c8c5b74975973e2e6c5c2811b16b5256e2b3851092a7341446b494198b2235c3a382e507dd24d661b8b68926300643828eaa85f7196417d4915830a01c245dc42908560bbc0cb8c7c90eb14143f748738a4a35ca432cb8f0dda2e4215cc2db0571217637b86f91c3e2c9486b85de8ecb0cdc731473b80da14fc94940a3804e) (ReplayFast.packedGroup 6 0x4a2c5f48bc50b1634ec7258a9d124e360c2ef849f07f22fa45a78adf066e398a52bc22b1b79033e29c80cf148a2e52527c1cf1cda38fc3714a4591fe35e460d8a41980e3a0a1ccc703073127960e781cd01b526de53a85b4928b17e45b24637866e3fda29cc539019e314c31b88648a73033c29c8c5317211cae6298b848a73033c29c872a92633b345b248ef92a2036a29cc0f90ce223bc6298b971d1a162c29c8a9c91df03e4338889b0d3a1a7c6298abb16562bdc86e837b07e210345a4472b819e314c5c440cf8122033c3958695174e2f142c58be90ce23a5c6758bf08e5702445f4872b0dea2fb43768be30dd62e9c067834d0c0e295c6ab880b1f92306c74047619812353436e8e090bbe091c592472b81222f145d380cf17d20cc458d8b4f15be19c41f98b4883db1cac2364091812223bc3b040cd83da0332477c653121618dc2a88a46819b24c44db87af019a23bc4a28bb4936f488c5d889459c8e238a498cbe517de1ebc06641ed900607b23b0c0cf01221a54338876117822e8c6788bea91d31ef46b94761819e024434a876117520d34329890b11a2235417483ef031623a45cc87f9173618dc4028ba1182626ca474c90b0fd51d8606780910d2a19c43b0443d887a22fa3b0c90b0ca623541a688d105d20fbc0c58169079e0cc431b88050ec21fac47448fd928a2a72474c58b133e27844d08a9b046e2ee44f383f911cd1fae2f991388ec30cc45638b03178e2efc4f283f911ce2a744da892712fa30dc2ca8597043d1b5e0828b5c887b048446341ed921e1eec2c28db6818337845b24091819e19c43038091110a221c0608b1317ae2f0456b8ba307a21b5c5f5928d1c96358c54e8a9b1b06272c57985df07520e9c21e90bb21b207b481240c18dae1bb41a68637148e38943de80c08e4722047a3887a8daf240c44d86eb0c6e291c41c8551100a2d3447a4091819e02445e0858b174619c436b8ceb17d51b5e34f869d01422e8c1e8833117ae226c5e0837b07e22d145b3863706be3aac5ef8b7d12262eca1e1cdf716d9096e007801304b50dee481884711e9098e00780130022290212dc0110035087e7798353041a405a048c0cf0ce20d3412d8b9b173e242431b8ba106f6087c5ad82630b5a2e6451184650f123b4469a8090843f2e7c5cd8ba912120d348e1863d0aa2103410f437b9742226c34e869f1ce611b41f88b4516b63aac1af8b9908ca107a131c6370f76030436b425b819e23f4338834d04c62c8406987bd04b6242431b835f1f0a223c62a80c10fd6350c4ea88d111aa0f4460f81850c72159442b8f470396220212dc33104b630946c542638c6e033c44d88fd07863aac1af867111fa1a7434f833107a20dec5878bd505e62ec45698b4316f6358c5118a27145612643c88cc91a7236a4621892b06a20d5c3738761212238040068263149e250a1bdc903191e0dec31e865d0cbe306c7688587183e2dcc73e8a9505c226dc43f8c430b550dee647834d11a215441bd87f9148a326423288e88787162c1e1437b869a23442a887f906f61c8a1e1c3d10662181c498840b078524c6198834d0816275484883f3126123f631b8671159223f45e38eb1124a392a31bc9090f5e18dc90787129d6324241a68bbf01a61ef47c28bab018227945394ac995921ebc31b8e4495931a7c34e889b12122b1c5de8b37066219c45df88fd1d562eac24c878906be2dd454a8dd5136e26c469c87f918863f044eb88d11cfa16ac6a890910c4a306c16d8ac91e522f0a564c7571272165c4138ac886bf24241af4eab8f7617e472248fd869a0fcc47e411fa092047a751c01700320d2a1e1c9b107851d5e2ca849f12711abe65a87570bc5033e35780f917d2033c74bc6ed1d2d033e35780f9019e3a5e5728be2819f1abc07c8ba7178a2fa4067865307a20cc42c5890d13f638dc5db89b10b0a378436f85f516d53a4e1fb90fc9d23036432585b49d1303642da46af869a181c07c8ba714ae2f6c5e285db0d5d2176442885c9cb7005472d473390d21cca716c7b11c5929ce3c48a7299231c3c6484e81900a3a0a0f7d1a303dd39de4868d79188e42fa731c37f021a042c8ea47e58f161f92689c5571a251ac604b86b091db418c47642f581320bd2598c0371661396e7e981669a77128469d4a7d9d6229f26a1c6531a851cce02f87329caf008c8e44e558682448a724c06f1df9358e3258d629c7b0d047cd454b91fe152a120c78b048138ee32f8f5689b701bc26d4c9191263242715c6f52379381600c8ea29bf718fc6624d9d8f4a3cba6b6c32f1c752c7644f8b1c91f7227c47d4d198e22346262ac39718a9088e38382229ac315a42554a998e022a6263dc3411c092b562228ad480bf0ba402f4c1587ee07248e64bf781b2192c7434afb812e026421746b183921ac463d46ff8cfe18a60e486b8821318a47b8800302121bfa533c6ed1d01295e56f8b1b17d22f145ed8b9517e24a2c2c5833107a20fe47258a9d15362a846c1897d139628fc57986f70df2498c6fe90d9217640924f1c8290492487a36ac67d1ee51abe07c80f711fe2fa45f686f5172a0cc42c589e11446102c4d889d507a22d3c58d8adf06a63a9c6a780d10daa451431e86af22b22f8a357c64906620f441a980d11a9e3a9c2c58a95042a08348358e011352305c080849f0d5e)) (q (ReplayFast.packedGroup 6 0x2914820883f040e098c7a7855308ca1e143d383be80a30144164813c8343202c3f48d6e827b214447f81ec80a31a743e1884700a2024444d837b12061e8c18883071a7e1df439184d11b6504ee4b288890b2e385c15081a080a301443e1813d019e028c42382ed0ce223fc52282530b1622a4541813b1a9a2b6c5a58be7174a2e4c84983f302161d8209dc7c30ce2211c02880a3027a033c47f8a4504a6162c09d84b1150a2a0c5468a3f23820c5c37a839305ce3534829849f0942162c8978cc91a02302469a82ed050e1d945c242879bfa1bd4205828717410e4e5c6840b173d0c5e5418a8517222e8c198840b07421bac3894253958e2c0c5de8bc3243a2f045cd8b8911520cc45428a8d13c228fc1298bbf05cf403c40a8eb284a70cc41e888a9150a34e41a98e07151e24ac69a8a830f0e2a544078f830c9e269c12942878f0e390c407805d122e284c5fe8579180d094e0e7810084a32f5c3c68bae8277291409d42359fa22ecc3c98bde827704f402880a3108e1a7447f8723064e0c1c853846d111a1c4c09d413d882604f47ff405180a21e6c44f87010d3a1a7c62f846c80a3291402841819952414a028c89f0d3e19c43e18181208a42e40289031113e211c20682350b16368c23686eb1b3908d62069031174e2e945d086ef1f31014644f8dc7064e0944028905d07264002028c84700a208d418b82e711d621ea0c0c89f0d3e1a74129924b1f7e42f409dc7c320624304338840d072204ec457818117c62e3c8f68b6483031bbc2c58f99126e2daa09dc04f0f8617ec34f869d027607640c0818900da06348ae8639050e2c42860cba7174a2e845cc8c810dde3a62818cbc517362efc5c4903116e942f644f90b9882611b27dfc7a71f7d42ce7668b569b3f162c4938d8312fa0df482986eb1b3d368e1f98939111612344e38da30ef942967a28b9ea12b1bbc205508f879e3bca09ecc1b0c4e04f2844cbd7177a08dc5d75085865e442a0adc01702b541b61a98b6ea0c33e244534d319a6222a2260c04b15b9056e0ad84c0a0bb094482dc04b051941163d280a2a08320fc815c7a50ef940965959135164d408e02590288ed715d45c7416180e21dac0b0428b87260a2a08ec06d0a0202140b040c38b3a030c08e4fa3844a3e8a7c1c6ef1f06102a292c5250a3e1ad2786c4a508a915d62ba8f0ca02f1c2c3868086a0031eb41454ff7845a421208ec59d023a18d27f7ca7317a91dae32c88130ed51d5e37b87569fbf22241d44a7180920a3241aca7110693f4e5c890fd17453f463c3878d1761302e45483f318153f2e62c807111ae0b943a14c0d8776303446b4f2b98c631347954ef7870e3bda0adc15b19f13f26385870d01093efe44f885504a21dec7df877c9e5f227c3858f2e9f8f1e4c3ca8b729f870f6c48f4fc1839a10aa1f0c34109ae0f8416c83ca9f7f1c2c2554fb9907e31727dbcf9b027537563778dd49f3f1a7434f80129d7317c475c4f9b83b206240c685ce959b1bb41978e2904262b327c1c20d1c2d3dfe1f98e729eef17c41c74f75a2321fcc88c86c10fed3dbe2f891b091e30274444842489fb105c47881b70c7613f467c4f65866e0272527cbd516ca293c5d04f63a5422e8a6dec5ed1b793cce04e8499110a280a04ec4990486041404e8e289ddb1e8c799484d909a3bb27aac4ab166904b6485812c9e972e6c90d8b9917422e9423291c69e8f21343fb4f33907e3d3a129c019002212ac42a8252818303045c74f3187162482022c04503b123ee20988fa9e5f214c2548778891714ec2454f1d86020f2a660c5690ada1de21e6ccc107991b3e18483050ef51b2636486cf117d3c3676f8b649e132e5c76f8b6c87870f0c5e340c1977e3b3c0604f018da622fa77ec2af10121fc2155c2ab07953bee2d185a51dd1317e59a807f18be1dea25ac7d9096a238277acd8f17793ba601e803f0efd3b9e1a392049d9f0cbc5c74e05894a381263ec6ef18f92cd63bf8b350ef1158e2b385630ef131b61c58c6c85231f041c68290991f126470d49e793ce2eca487c90f0f7a37ca066c6f50fb5024656488a31d9e0244066486b991e21ac5d84ee397622f7c9218b7a915f22bc5f04ecf9eba2b22435c86b17bd3b2e4478fbb0c6904860908b969d7726c47794eb9871a3ee275bcadb162e2d2c60c4eb595a62c3c5a18c18943328645cf4e9b9d362efa2bbc57707953ac6441887906120caa755c65f183d3a9611a8dac9d2f0ffc1bf4e81973e2ef45b18b8d07a2378267cc63b19f218d2723c2290e8536f63e088be8a7b14f42454db7919a418c2828f8288ef11dc3a04cd199a22a72269ca7512fa16cc19d833909a535ce44d89031e8135a619d89189a87162c6b44d3b839e2db2678c8171ec533ae035822d18090afe1c582be8f6f1edc1c48ef6857f0d047658fb706da08b40758070805b1c0c40582bf0e8e00b43a14cc1a3120aea64cceab071d31c620a88f6984b0cbc6f04c0783921af208dc11b2292424a5a6cea518e12d1619783ff1cc52c862fc88c58f822312564c8a3019e16c648485b11ead1cae47188df07e2208c54346b18d621ae231bc20906a114e6086810b17fd03e63768636819b1cac62980f90d2a1a4c34b867117222e2486e85390dda1bd443280cd172514e607c8695172e19c46608b88819f14e45d380cf17e2) (ReplayFast.packedGroup 6 0x3c258803f007204f43d78f7121ba374c3d78909102a0d8c241853500de3ac21b1c7410e922234460836311a53dc67b8863d121245627b8c0110026003c00d803f027a024436d858d01421ebc48488151ee23e0e197888b24ca26ec22b8749040a423c4694f71902a004c37586f50e82193c6df85509e6718fc3398ebe996b090c19781051e663b6465a4f4f8be63d3a7b3c6630aa13d3e3dd918c9e870f446c24f3f84ae198c17489f69e63198c2e74f1d9b1645a277fc8151d053b7e3cf877c9d6737143f746fb9eba28422cac5950df627824c2d06321dd23163388b34850f17c402588c51f0a0e344478fb7011a022c8148877130a0a1c1494eab8e1220dc77e4e3f8e4638fc1714e999122223c0788f3e9ce714ec1b890ff0b9619ba733c4f3104e1f624fcc05f03261c3c3a3853b088a27e40384e638b3e11e42e9805f0e8d390659d805116a538fe2c3806f0655373614f83a681030f540404dc78b623f8a6d1cb631cda2e7a6cfc70d1f92405c0448f4e9b1319f46c78a9d124e360c6be4d578e16355a6becf8701fd355e22191c4948318f44818a4098a732f43b3435d86ba314c67cc34112123d5c1f288d3183e43fc0c38f1c98a739dc1ae889d1aae33e47988c531fc635f44068ecd173d20366be8fe31b122e6c4068b9c9b133f8c7664d7d9fc631845b68b5b16c62d7c5b28b61066e363c2f28a9d0dde367c41b8b689aaf314c3db4d518b162ef267cccf910bb0e2c42e4cf99cee17f40a64ccfa50e01443db46c787960f140db86c699530fc41e28c60980f12ac8af808f180d31861ff918e985b3f848738382984b2db47668ba8980f2104171435d86ba0894770435d92120d723dbc58b1ecd0d763db87010f46227473388c1180e110c2268ce906ba318260ccc551fc11ede38087a3113a3ba41a287b7121222fc6038c19099a3f3a60cd15f0956306412a91e098331b3c6d94c078e0246fc31b4bf79b9a28f209ec89d0c6e210409e4b359b160ffc9278a9c962f2e341ff875e85570d1c1554b118f26229a57cc8d51026311a574cbeb048632d2572cd4d08b1125e40a8cca86b308141ac44938926125c5ff4adb91a623441f38c468dfb1bf44f04a459dbe38fc2724a4380be43123d5c89d0f56230250cc895112e1152353c6ed1cf51a8e35180510d4d26e629f866e930f18fc3398285950a2a0c5468cc91a9a28fc6f384230d6a115c14242b197722db45c1889d17d60ac444288f092cf0cac181830707890bc61098ccf05e2034406c91a88e8b1f041c4874491d7024442ec89d1c81203631f8ef8901330c442d88d68937092c4c3898b1c3e01f42ca867b0936177a3f4cf0916da249c4ec8fb48f871c0c4068747045a089473c853100e11a564868efe84a719643318b9d0cee2e7a0cdc2390ef906660cd819906fd01463e182530122014434a8fb88bb7202457c887a84a7094c02886950bb51e7644f8966854f1e848c142538f3a094c3f482a684b7065c0b5910084a7096c12986510f3a2172457cb5b184a2e12327c013001e004452143b58f9e0e9a12dc79d10ba1fa412980510f8622bc1da91d915ca2914050825b0aa6193c3c38c82915f014434a8f348dbf17d436f485d80a21a543f488f70ca606dc9168c5715d120664f08d8906f9094e028869504a51fa644780510d2a194c6be479d920e0142051c58b18c62a145418d35199234e46a68f7117ee335434e82c9183101463e180a3012201447dc4765936a3bca3b0d0ff203904760078cf9185a003c08e85108e2740d406d46b3939643f234fc81910f918de380879b0ef1169e1278b1c89fb28645eb43d786220dfa18bccc91a7218dc2d941f983f2095212cc2591151028e05180510bb50a1e0f8825c840f1bbc01b413b9276380448c869f021645b2084cc17123238044b4829b07ae052c1d640f784561d22067c2d90575028e10387c301460ed406740a3840e1f0c143805101ee2f0c56d8b1716962f645f3858b148a028c4548b93150a2a0c1978d35199234e46048d4d17ee1a741da8ba509fa3d0c6b68be10492042207bc207076a014407b813b062e1bd4522840d1f3113f62a58a4511fe1c4c446889300ce13f447943178b1623fc5228317115104ee3e18607158e2c0c5de8bc1243a29145c488a9065e2a145418a8f1a72272c604892b076a2e6c1f98fe12532102c1e885a71a2e086c12483230276269a34ec4a10d3900de1978f98806300dc01980308d3f250c60b810b13711a7633d90528c9f003c00980111ce6154c86e858b212a290a2fdc4650f263a643598205074b032473443a18e1a093c8f042878f860a1c048885500a231721c9cc431aa10dee5e08c63177d0d86380836084a73cd4129431187e62e7a173cc05045201c2164c67f23c90a1e028820704a7211c05188ff04a647a4183887b1d5635f2129c84711fe23e2103c0511e6907b61e9842905860e92040c3d3122d01463e1869d0d3e01440408eed012104f63ce870116690206028869d0d3e02040508d5701261f0c34e869f04b600447cf800f140a274c017867111522a0c6a6909320a6128424f87c304b6291486e88a9150630241978e63021a042c5428d4d07f621748ee408180a21a7c34e889f1aae1f0c12d813d1ce60cdc7cc86eb107e020209ec69f0d3a3e7c0308011001e00fc39b87c304b6)))) (q (q (ReplayFast.packedGroup 6 0x28c44e38cd3150a185c70490491156318c2788435048e1e3400341a38022004c007802722d2014436d858d023a19441f18a0513a637944548a851506332460485b30346284406f83371fc2069c05389e106c610e405086851881068e08e865111522a3c4958a8318122a1469c802722d2014436d858d1bca032400983e3072e0914215842902e606740d18cdd1de6437463d83e51cee495c04981cf1c41068e013916900a21b6c2c68cc90b66277c1f180130022003c50289d3005e0b2c0d18e01127625944a18df11f1610d459442cb804e45a402886850db509161cb811d0ca222a4547892b004e45a402886db0b1a37940648245004e45a402886db0b1a04743288de502f222a45428a8318120f8c0098011001e28144e9802f0d5e1a140d14245879e009c8b483e300260b041ed82cb21ba31ec21692571c42073c0498901188e23520d1c58d199216cc4ef845d0a36187c6f880a9034625a4688891917fa2ca4122837c8d5f37940bc88a9150a33242d98a83181228144e9802f052e38041978e09213e27840f58439182d0f8e1f8802722d201443578f7f21ba003c1f18d07100a058c0c38d5e8d5f0fec1fe86ae8307060c56d46af804e45a4197811d0ca2014436d85930d5e1be6050836320051abe013916900260044007832f023a194402886db0b2628144e9802f11522a1454189e11812353437b86f9191a2ff470f810b0d5d0f8e0098011001e437463d83cd02c601ac1f18f7c8d6735346048c37020a222419d8339164a178a0e5c8db1141009e3928a8f12562a0c65e86b30126047446d83ff0e760284134864f100a1bec411802700d21b6a013c90d0ca6009c46c887b079e072a37dc0130022003c60086fa8e770ffc39d47cd902221d239dc725150632f40088013001e00fc03087a7190a1df2392c11d11521942359c11d01661942354c3ff023a32b432846059e2222a22d5c6f523950d8e44f86eb0022004c007803f00c21cdc3bf864f0f421bbc51642bf865e2fea148c7d31c7234da0d5c7a7129d060e55c8af8820705140e383f70d12040c35981aa82c30cc485b411d8022004c007803f007204741318f4f01261eec35182bf0bda4334274916908f60a44504859d1f36060c0b0923c8307004c008800f007230442e58add1b1238820b0c59d001e37442e7818302c10a460098011001e0afc08e82630f7600e401f85ed09d211fc7a78093219a45a4275857105221d9c54e8aa11b0628fc7878aa71c4218f455489091eae46ca15fc0110026003c01f8039023a098c7a780930036162c15f85f91c4214e48b480510db618fc1b142bf8022004c007801b007e00e408e82631e9e024c3dd8b3909d604f42b880911c8a1b6c8b4863f14fe1d9a148c11d04c61eec0088013001e00fc01c8061057e38842fc8f85052221dc27542bf8022004c00782bf003600fc01c811d04c63d3c049853922d201446b986db1e66437229cc1051d422bca15fc0110026003c01f8039023a098c7a780930f7617b486684eb22d215c41ff867d050e38840e78d090e490a1e3dd8b21113a0a1a08ec0130022003c01c811d0d52154c4818e210be20afc5148eb9121e0e3439d42bf823a240c71085f1001e0044009803f0d52154c09e80a109321ebc2d5916907fe090c29c876d1c52284452c8a5b1342271c3028e091412437451b8481057d14e612187910932004c008800f140a274c01786eb110a221c37c86f50dee316c32789c3138a200c67e8c4313421d0c3b185e321be08143e68538884b23c444284248d531aa471089038b5645a408e80130022003c082890903ae1b6c2c9868703663b346c18a11153a3d743b380928d532424354473b911e3eda354c00f0022004c08e85f10e2a00e469f80a10f121bb424c86a9111e23a47088aa9159a4372354c11d0be234fc05084990b5645a41ff8f6f1a06384486e82431c52311470445ab823a12c40098011001e014444d8eed12061b6c0508593093230c486783cf21ba0cbc3548a2d0f121bb42d58e211ede384471482130e7516ae2588a03020a289c5158c43138e16ac778837e8d53240c867889b0f5e205472288c111a217a42f88c690cd60e3c1948a2086c719cc77c411d802600440078363145a04743d180a10dda1ef4708801b08ca12643b68a11132633e486e411d921204722bdc58d0d521d9a08ec0110026003c00d8363145a11942bd811d0db629940508b4d22d235cc86e832f13f6006a5a6c0130022003c1b18a2d003611942bd811d0db6299405086ed0f1200e467790dd071236b41028b4d0c0933be2bd811d0db6004c008800f06c628b400d846514ca028419789fa94cb16340088013001e00fc030889d0efe3d0437590dd11820cbc1c68e371c422854893411d8022004c007801b007e018402880910b6245a444e877d18461dfc5088f7f1e82208c449833721ba230408e83d1071a19c471088e719ea37822bdc0130022003c1b18a2d003600fc708857b1412014404885b106ba22748e28a1121ba10343758a648af7004c008800f06c628b4708879700361194258858d0af6024c71f863f104616cc50a8cbd18ee1d9c8b48eed19de02822bdc0110026003c00d858d1c223d74508857b1b0b39dc86e457b866e004c008800f06c628b400d857b07a238846c285f71a7e02821b1c0110026) (q (ReplayFast.packedGroup 6 0x350445e80390fea143c00b801908a223b201cc90b100a154433386690ca6234c62382e105b6091441d883d04c6003c1e78039019233ec1a940398e1e1c4401c8e271e2e074c0d681af1921098e48588631e0109163f98ae110fe114c2bf850e8347242c2a88c47100a234c16d86531072226c8ec81a283df249c4be86ed0881068e4fb87f10fe6199c387850e834324c45d04165a44e23d42b688f6823b31a42e0909a822702340b2811280c3242403040b78b263be2050cb6717d62f0429c8bd680c302842d8806081430f9446988d50a7e330c1a080150126366c0388e3d016e3922049c06b03222aba030c3e511a6235429f8cc306822b1416e8c6900e21d840c881f3155d00e60448087010a047200dc34107ca006a013ce871775006e8418f6c802740bc226877e80232e647668b5c801f024c8b480510db60044009800f007e00e405080610e6e227c0138e11023a1944820883f04c618dc5268799145a22ac5428cc91a7223fc0d090dd217e433c31e8e610035068647f8799065e3d44109835100360f3c618409391b600e405080110026003c01f8725150632f41ff80930e12068c2a9880b0d52208c57687f1083a22440348a0903421f34625817c83471c945418cbd1b220044009800f0346098c01c80a100c200fc411902a83471c54049803901421c24007801100260ffc3928a83197a236c25881a300361ea43548823083a201403487ef1412141488c8f1d189619c417d41a3812600e40508465106e047432880271c221e54049803901421c2400780610022004c1ff8725150632f446d803f0efa2bb420e8891100a01a425c87f10fde282431e85050cae312c15c4093801e01840088013007202841ff811d004e1c945418cbd007e3644411877d0f0a1e6c3d28a2d04c601a46a58a090126243464e81d7077e119400d4039823a19440138e110f1e00e48b488ad1506302465e8a8b1886090c1ff838318b6221c2aa8d8a8073009c708811d0ca21e3c02886db11562a142c98d39002600440078039145a047432880271c221e3c0d190dd065e22ac109835115162a0c67e8c09048638242108270834734d408e8651002600440078039145a009c708878f03461fe44028c6f0c9e081453b832d11fe42fc87f8c1e8347004c008800f007228b40138e11023a19442a78a831812068c08e8651004e3844007801300224a6450883e5068239a46af8eeb019218f46f2801a8347004401c802704620fac73e4039834600e40e3c3e51e0d00e60088013001e00e400d80510db616340138e11023a19443c781c7012618fc78a8457114a2a1486e832f14ee193c405870303de1d1c287806f045d07be405870305a9071e7ae81a38026003c0088a11023a19440138e110f1e112201cc0271c220474328878f0026004400788ad1506302494c901f142100be664909d13c1009e0088013001e00fc030802722d200bc2a981a3007202820d1c89f043100e608e865111522a0c604803907c6382412382490ebe3534542802722d2004c008800f065e00bc2a981a30036014436d8a0513a61b74646810b164a3124211904f0126193c48081ee80730044009800f0346006c0178553004e45a402886db023a194486e822b00722234448889f0b7a02847108593020a0a446948262807301840088013001e00fc01785530432028408e865111521ecc547892b15063024017855321ba08ac0088013001e0f8c502803913a60184147828d070e0c64710842d038e04143598249070508663d087010efd07ae085849a805f0044009800f0346006c0139169023a194438a80510db600e403088ff219e30c4781802f18d2198c1708093051a22a43d387bf150602845728262805f009c8b480130022003c0d1801b11fe433c86e832f023a194461883cf07c6014436d89d3005e3ffc2a88e8314223d343278c1f12f61bbc0c581eb012622a45428a8f1a72272c4f0904f12560d4c1a883a90b363ed4106903283d71bbc08e86510e2a004c7f586650bce1624131840b0f26320a0d1c02722d2014436d81a30c7e024c6c2811d0ca222a4547892b150630245428d391992009c8b480510db6068c32386450b1a0f8c12f80130022003c50289d3005e0cbc704875f1a2e24ec4c081eb06aa16dc0ef8219021627aa0f5c02722d2014436d81a30c8e004c008800f13a6281432283e3023a19444548a851a722a3c495832f1a2e245c4d48973150630243af863f04be035c0d28ea90859068e009800f002209145088337004e45a402886db023a19440d1858d07c628144e9802f11522a145418cc913be278460485b30c36185c375836308723f84277851b014207ac37686f51ff6154c32782c1101639e2122c11d0ca2068c013916900a21b6c2c6825f0026004400789d3005e0e5c122832f06760ce46f288a901922a145468cc913be34bc2d982cb0c36185c516816d086a1194594891b182e25a44ab892f0292036c02381c7033e048a122c013048a31ec86e811d0ca2068c013916900a21b6c2c68de5115203245418d4d07ca495c74a8e20859743741158e68848b0474328802722d2014436d858d0df2009c8b4811d0ca2068c02886db07c6004c008800f13a600bc122864f11fe20e40288805059623d46e28e7d07663ca2165c88d1d6509162c686f512fa222c4cf926513c2) (ReplayFast.packedGroup 6 0x231c4608beb16da17b42f9888d199e02443a28fe317ca1bb449b42098b52082404887c1172e0c541e189091f090f0e5e98bdd0c7e2e5c2d483c2862b242c2f9843c841316a43d5892112162f7410486550c7e23ac5e942099242018461241b7977a2e7c5eb83371449007e484801e81970f2c1e281b70839007e2d880610c7a0c543de87b70196007c5c6832f09fe0e347c287ab175e2f5c8448ed114462f5453b828f17b1007e06583150f7a097c27285b100c21edc31e801f16b22e2c29c81051e1e073c5cb8a231456360c72289df12c628f42fe81230d6e12c428d8047172624cc50786170a3213cc2bc401f8b621edc31e839711460cbc75f801f16c22c8c57784f9078610f42fe851b16d214b45b286ef133e334c4d0904905920822296ce2d102a1bac7c142098dde267c9328e3719a6268c23389b10b6a3a448aa820902920d447e1896a8a37201441c88d310f2160483144f9865e1d9c2bd8d63166a2a7454d839f08be042c6c1846509f1139606585b10c7a018418a87b70f7a0e5c1c68f8506be1eac44d84e5172e2ee45f5832f1bd23b445118be514ee0a3c5f744e5885e2e2c5d68bcd065e3b4481b8bcb051e2f3a217c767153a2a6c5508aa314ea26d46c189df147e24ac8aa8617238237f435a86b90a3213942178b9089cb0ffc1978b351916345c8588ffc819716c431e8061062a1edc3de825f072e2e245de8bbb01960e347c2835f0f56226c8fb8bc71b062a743b340cb865e2ef459b8b0316be3de474a81cf1c9a288c5158d83087a277c4b189c7147a17f427281231c461b748b686b70962032c023892f12ca250c0a485450c31047e664811f1d0e1fe46358316823f34d4664811e89ff2e346ff8b6289731054209800e88832ef431e8f8516be1edc77c43158ce2371c44d88f311ee0c5420a8c4f001d10be11b8b8681cf039c04243279b160a165f58b8325322ea2135cb75177e2f04376878b0e5107ae15b88b283571bdc826414f894a11c42714089975e19dc5dc40878b4a168c042c0850112021c007410f8d0e164c72c403f8c06175201ec805106e1e9c01e887b065221e419387090e962fc43f887ef0a5a369403881eb08821de43988e3b1c3900f619387a7106e1c2440287f10fde00f44e884410ef2158c127844b001e00fc087806f097209f428d84aa821f1e9c4028709106e1fc43f7803d08821de412789d10ac6003c01f823917e201c477e8ba900db0cdc605403f889600fc384806d00d6053c70e87311df6197c6db863506923aba01ec709100a20dc3f783270f4e2fc41428bb91b4a21f489f8319065200f4036826b172e22a4547892b0356418c46b81871f761074046810e84d701b444888b11a1643fc0c8828104d5043e0368891111e20144548a85151e332449581ab20c63abc0878cbb17ca2b541cc41ab9752318410d410f80da224444790631d5e235c65d863d0cda2f4c7308bc6807b201441b87a7064e1c243f782851b4a21f41948319227e2ee45f887f100e2474c7d085310a0613fc5e98fe30d422f9446b84ab001e164c58883cf03562a0c547824f0e623534495803d181a0ecc21781c30382043c8034285864e2fc44028709106e1fc45ee87a70e9607ac1428b6d0096146c1948efd05b22ea4630905b066e08e4671451b900a1fbc5f8807123a614bc2968bd31fc6139c2c98c74850b2fc440287f1050a235c16d91d30c0a2f4a142c1cf100a1fbc31e853100e20ca477e887d175215c4736920d0d7d07ae5ee806b03d62db4082828511ae31a460d8bc71fc63b0a142c06d079e0fb48318c610fd107ae035806d17ba097c5a98b1f15c6012c1338b9711522a145418a8f1a7230246a6892b0dba0a1446b83cf20c62ea460c80df001a00740f5428597ba18f46348c1b178e2f4c7f1828484cf01b44588266897320dc384880710fa14b43f74327921a1e9c41b851b064e12e4007857f100a21e225cc51b065220dc3d385550e12154c0d5877b111e12e47b44555900e160c43c45538a360ca43d388370e12201462387f10fde21e446c87310a5a418a28dc7a7106e201443d44b99c1a38721e1cccf078630bc803445d9086210400744519f2e20ac30044418e12458a21cc7b711b63f8c0d0832f069a362c54e89b512fa3a0437680a1113a2032210cba31cda2d9a1f1c70918fd0a2e82d828a877f03bc2f58f30836701a464a81b286c70834001875906a205e47f942fb9c3e42ac21985b685bb0e1c02587b904563bdc7078a5719d222441a284731dd10b563438fa68597237c17f88e28573164c5a8429195b6316433483e911a908f6343823c851f1c0c405826391a21d040e9c53b1b2d06be46a86691b35060e5bb8a95179500e648581830aa239dc40286670cd2311c32988d305ca0b8416d8245104620dc0d780391722074c43185851ade2e1c5c78789081a2d420e9ce7703462e5c48585510ca62e2c3318b89100a199c33488d3188e0b8416d8245106e2e4441d883d0c7a35043d787bb171e2e1c3438ed0835f194c33187b68073242c73b8183081a242c40285510cce19a432988d3188e0b8416d8245107620f400781a31cee060c01c888d116a04843fa84191106143c36186d913c2005c4df8167038206b607d8e968073242c40285510cce19a432988d3188e0b8416d8245107620f441b81a304c6))) (q (q (ReplayFast.packedGroup 6 0x20fc22e8fe30d4207041f88c97022b2e0c5f28bc717de36c463e40d581aa00643858899089a471206ac4ab01aa224c3868ed70109035644c8ec72389024e44a8ea3095640bc3bc831301a9013648488bf001220746348c1b04c62014610805f0c7a307c40d80611e8233cc04988db02ca333c2fe804d0a26225444b8343068a021408a8d571e190456523832d1116267c4e38cd3134213f43188de7071a115c2468a1881270d745238fe30f6e0134196812a809b43fc04981f70dc101160048c1f032220746348c1b04c6308402f863d10361fe4448889b113a3f8c3db8045022a024c1c5836d0226028400c804d116e122460e4115921201144408823001220746348c1b04c62014610889b113a224460f8191030e017c3fc81ad0f6e3f8c1318a470c7a242400f8115081a25f44cf8133153a268447384090b590116004881d18d2306c3db8263100a308444d8fe3113a291c4488c1f0322061c02f863d10361fe448480450376161c04780a103b2007c099840d057a25f46548a9d02b507663db889d148e226c43592091f7610349478c612022056a050c0610716044c1c281a10142377400841bb801220746348c1b0f6e098c4028c2111363f8c44e8a471122307c0c8818700be1fe4484857d022a06b4049838b06da006402688b7095e13a20d6c7b711363f8c44e8891026a0f1c1e583f1052a06b429c8b96835b2274523889b02b62a7454d897d14ba0cbc5c98a0d0fb5056e44d8fe3113a239c0ad882517ae1d9c5e6415b97b21d9c5e74135948e1034095c97d11162a744e38326824310249204115803e3e1406b8113081a25f44cf8a9d1342497c93e840924823f72089c38906d901163db8c2111363f8c44e8891032206340c3805f0a7a36d426a84d9002e006446380930242011400f88e908721cea022ca47071e04d407d811503763eec2068c6103de267c71b8a9d134226c44738c65104a3d8a004c2631212234446981930e4a056c44d889d008a002429d807120c60b6c17282e1081a3184441887b1f5e208c08981d70b8a198c2e58fe315aa09744638a210fea048426c885711ce0a340458a9d071e076449381ad15b9044e29d848b01221614337404582b6227444d88910e4a242446888d3032618f413181fb00de315c45c86670cba19ac29b87b710f20c2426880611d620e244638133022601140ed808d0256215c187836e82672ea406b8be5178e2fac19b8c788227226c0308c6110462424468866b0cba1edc3338fe3113a2244447863d04c6239c54e8a9b14ea360c4ef811315ae2f045ef8ba3179a414c2f0810b1cc2185c21f8cb08227018448488d10cba199c7f18c611046239c54e8d8314ea0e2403088d10cd619743db86671fc6315c46981930c7a17846f485df01f61234806811301923a1c2208baa82270c241b7830f043a0a0c42b80850266044a268c90903263ac400f83ee83f7056c44e889b0e4a242446888d303260f3c13180711162418c16d82e505c23184206888310f63ebc41181fb0cc6194c36985850f6e231c090825d050207bc54e88e7050e0d2c376888b13c2271c5298a7313350d2e3438bcc850f1a1c5e541ef881a26d40f78f628503243c538425d8df6097442b8019125907ee484887b1046103444d8c61113a223c1318a2103f619bc7f185ed118e174409080c911ce2a744da892705020a1c1a980ff16b10a062068f63186641b20fdc89d1212075c564415b8e4a242446888d30326230445f828100e222c483182e1110621ec7d786d3104628842fc85ed09a21acc5648c2310861dfc0ad81fb11323bec53c838e83f707ec1a5415b8472014400a85a502b60954630867101ae239c54e892718591c9648488d111a6064c4468893117e0a0403888b120c60b84441887b1f5e1b4c51085ed20ee13443598ac9184611744218fc91c4e056a140c909032601bc333866b0a6e3ac400f8f4107dd098e48487af102a1c94131888d11822344469819305c201c429d85371b2a0a047584263902a1ebc484826283a7074c4684725902a1ebc48488830e721c9239dcb9716b22e2c5c286871d991ce640a87af1212220c44688bf11a2234c36988b90326288403884d505ca3652392cdc91b2d1bee189830510f51be63d88cf08def11e43a346dd8cc6394236dc8d51372234a36cc41b0cfa01445cb46c3921637ca359c8d12032234a357c7011bd91aa6195887c8d330d0c1a280848c0b18141f583ed18b21952302c9010c09195662389f68ca339cc46b464f94d2200230cccc3101638d464d800903261f0a302c8d311aa208462340e581ca02122f9c6990be515b62b686a287170e2c89545f38d36003a2e0c459177916c61a48084895712ac8af8d48837b15a40de800e8b470064386902e8b031ce42e9457f907620f400745638f1624ec69e91aa8aa7179c6674545913a2cf229ccbe517d614b45c1428b8f7e0a2a296c32f1dca3634619451b86820f2a27cc3371da513963f885670fe910f63f887f70a66143a1e1ccd11b150e362ef85e30ce62c0218ac0ed0326173a104d063121219ac7ab411b8c7e2f4a06bc3c3172e035c5e387c10bda242421e40d78f820f0c5cb831517ba08241c68b6d01ae29140828c611b8e046a104c5a911d616a466787c107862e5c18a8fe304110f0e3e0838900c22ea448487ab1f0a) (ReplayFast.packedGroup 6 0x2dca06ac58901aa1eda096c0450dde01ec5d240a193c22a6c0508ef50f2e2bd2090c909009a230400f90bf00760e3a08dc8db1212007c7ab8c6082270fe45ce40d78076242400f90bf009a23047bb88be818301a45c540a19a962de2026c03b0012307c484801f11aa062c4bd90bf1eae20143fc8263111e226c44e8c61009a075c2e785ed0bd2174c2f8886b0562115c47e815a809b103444e8a471136318404887b712fa222c4f08979153a26ec4e38a5318723d8c142815b0fd621ac4cd8ee30e5227ec3da403b8012307c484801f11aa062c4bd90bf1eae20744028263081a00ec44d889d18c2291c05080910f6e25f454e804d01ae1fac0ad404d80122014484801f1eae00ec44d90bf081a098c40e88d512f6028444e8a4701221edc4cf89a112fa2a74630804d0d863f8c0ad91f72112046c099404d80122014484801f1eae00ec44d90bf081a098c40e88d512f6028444e8a4701221edc44589c7137625f454e8c1f18c2062c1e781691e12056c3db804c8143227444785cf0bda174c45b85f10092327c00c8ea480772424004801f11aa25ec85f8f571036098c0508589007636f409a403b818202842c48009183e242400f88d51eae00ec402835f217e061440d826301aa06b2063c0c70109035656486390c6a1594288870b184d03060508909117e007c7ab8009100a17a43db812d0d2e024434986c908ba36e400740a18012307c484801f11aa3d5c01d8c61100a22fc1af90bf03160f3c0b48263014234ac2f4804d01aa26c2026cc61081a1fe465180c1009a04844be888b133e25e44e689c7134230e41d38f0904fe00c4089820503c20b144be89cd074e0ea444589c713b2097c3fc84f906fe24d411c819f015e0a0418c8871084e1b9404b86712356356c8bd845113121d42050c0091212007c46a8f5700763184402835f117e42fc20683cf04c602842f680d701aa26c4740804d0242401206ac40d181238dc06a876a8143242445f835f014217f2090c04501821bbc5b48de11785044e3968ea720e102860048c1f1212007c46a8f570076318420c880506be42fc206818b030a25ec40d826303ae04d47f186a11126167c2d08085022207040898a4701420532089c3a11ea902864be888b133e13e454e89c7134208e478489350b46048493e403b92120d7c00f90bf1eae002460f88d5031625ec1e7881b100a1fe4131805102ca028408a803b01264334411885f107e012452381350b1205341f98112829b2e145d08ba3173e2e745cc8673191d04d62e98c9f1e42309a089c40d0225049e5c6841b1d9a2d62089c97d111613e44e68a5f12c626ec4e380df047200d41d483a7156624d4580828d03ce1f6414d820509ea13c47fd8ea716550286050846318b902862f986c91e6d019e23685f300cd00ee46d8ccf00a224240b2840d04c604540498823107e291c44589bb138e013413f83f3081a222c4dd8e81138e00ec31f8b8b16021d7a026c8af173500ee206888b13763a044b18ab3133e26844e3897d14be28f4518838d06fe1774093401f801220744848c2118d200ec42f804d113623d44798093060e1a8c195801f02c901360048c1f032220746348c1b04c62014610805f0142007c089804d06be06b2089c01f18c21edc31e8263112222740898a47081a25f454e815b026502861318009100a20746108c1b1fc631a43db803b10e2307c0c8805f0c7a1fe4484814d026a2c247d4804d116e0cac448808f2052028209acfe30f6e18f40c681d9117e06ec09a41d9948e3f8c3db81fb03b22e5a0fdca470f6e278452981d9171e2e4c5b78b910f163cb20ecc9e1144607645df82f3237625120ecc979187207643da826a83b3267c6698979187237dc932846503b23b9469141d996ae17e45b941bb9122259a0c6c32d12ce10320a6c009103a308460d8fe318d21edc01d885f183e06440c38909113a15140a6835d06560c1c18283030d9e1df44ca8893112a1c2c6cf848d018e3b5c07d85df1456258c0698974808b428c5c7403b801220746348c1b04c63084022804d00760d7c00f818d035b1edc7f1873b087230920c6c009100a207460d8c6904c6308401d801f008a0134484840d06be18f43fc88db0376333c08a8093104620fc52389e1111625e44be895d137e288c51d89bb134a29845188ab31d02049c33886d91fea0fc41bf89351602439c3ec861321f9049e92f8fdd01be1f6c0198b011bae026c04b86b6812723d40df88f2807701140268909118200ec64c8092822b003c351884718b9024e4848045007606ec049804d001220744028c2100be307c3fc8723108e003c1318c690c7a29ac4358c1b12120cbc0c6811517822efc2968b74822b236c6678a470c7a04547fa8415035a27849328aeb137e049a08ac671037e04540d641bb9f62313a0d6ca4713c2222c4df8a231376266c11b8f62831b31a41f8846d07e63d2c08ac187132a0f1c0ff82ba80770024402826301260114026881d18d2306c610863d0ff206343db8fe3022a29ac74d832f07fe291c6ad803b24ca11944f3418d921222fc460812b8bf20e3a094cba906622e5a049c045009a24244608009183e06340c3881d18d2306c1318805184218f4049838e81ab1bbc49a4093917e230484b81290f6e035444a889701263b9c1a491c5010a123425487231046)) (q (ReplayFast.packedGroup 6 0x1e8c3de8263171e2dec5d88bdf196a2d92014c11f009a00243dd87a30f7a098c484803111360224014812702ca04ac73b8a41022a03040498465104616cc50a8c77181229cc2104127805200c444d85a900121eec3de826312123d7467c85fd071e230a014c031113600243de8263024e3d7467c80110ce200a462784150229049e0448031024e04ae08f80090f461ef43c28263002210343388c5d1ab2208c5238e3713622d447b14127811200c444d811f009a00243dd87a30f7a1e14131890918da29040b281150126208c41c8a47018211942d98a15024e31dc5398bcc81832bac06041278b5211940db92650ce61f8419b8ba28113047c00487bb0f461ef41318bb116e62ecc37680891a0a2e6207cc3f309f1022600487bb009a2eb43de82631eba33e45d78673002100c600487bb01f21e8c08f87bd04c600c47ae8e7701a900c600487bb009a03e45d68bb90f46098c3de811f12122ebc044863f024e33e40184127975e2ecc5d886ed16e62b0c5cc8e4b153a2a846c1892312fa28fc80a8241067e0cf435840f9823e013400487a3024e018407c8bcd17a6044c73b8a91179103e6093812b00c2047c02680090f761e8c3c289091cee3f8c0968beb01f22ea2096c12d17ae1bb424c8ed1047a18f471a8bd8825b16a431f8e61142a32f46a68e850b5904ae030804d00121e8c3de826317ca2f7c5d08bcb080e249c54e87671cee2f52093c11f009a00243d187bd0f0a098c00880d71fc63d74343812081af2f2c5bb8bcd17a62e2c197824301ad047e026811f0f6d035e06b8c5a823f162402680090f761ef402787a30f0a098c08f85f11552164c0088bcb175a2ddc5c58bcd0bae2b3208fc0090f761e8c3de804d111222142c98bad16ee2d8404e8bcc82370b6c170824481af270c6218cfd137e34d437682431c52084c89b84b721a900c65d88b8716e62ecc5dc832f0426090c1ff8c5b0a5a26fc3fc8d391bd6234a008c04d00121eec3d187bd04c60044050840d00622ec45d68bb31336164c376912c80630044050804d00121e8c3de8263121200c45bd8ba117962f7c2038499138a1db44d08a4708b215443318bd480630044050840d00121e8c02687bd04c624240188b9117462f347b183f30b260f444d889c9139e38dc1d386eb148e0a542a888050fea18f48b8403184c600243de804d0022028401884990dda38a45bb8b6f0123164c647403194a634e4018859300732e2c0c18b9c806329644d08de8802300243d1804d0f761ef43c282630f6e00445df8bab16ea2f048fb824309320e4c5134011921200e47ab863d00121eec02687b70022045c3d187bd0f0a098c0188aff15862ec45c38b7316662ecc19789930dda33ec233821306ae353c1aa811f01a2263c2b14031921200e47ab863d00121eec3d187bd0f0a098c0188ad3161e2d0c5c78ecf16f62f7c17984991446289c5158d43199234e46d48c43138e036437383571dc61cf449d4031921200e47ab863d00121eec7ae804d0f6e1e8c3c284651bce285450d8a1f1a9a30e46d489bb006215846f480091afe119402687a30f7a1e144848b9116fa0cbc83e83570ff20bc428b86b2807301343db80090f461eec3de878504c6103401c80c101222e648fa8ba281231edc04880d50f6e030420691f508ca10345c88b7d1ec60fcc1e889b1122613144e486eb148e1fe41d3883921d103065d08bb117be101c76c8de8807300243d187bb0f7a098c08d80d704c600243de87a3009a1edc0908c6103de2a7447389cd0f760354048840d0022242423280c10bee230c01c8127083d00e600487a304c637d44328038824f323c56b8b4716262f345be8f631fa60f444d88145028e0e9c4898d4d207a0be486f8bfc81831edc090809108ca07bc54e8c610182323c5e6803b17ad035e13180090f7a1e8c02687b70242318406b4121972e2f945d48b8302c22faa06bc0090f461eec3de826301ae046e5bd8ba105e62f7c76c929881af098c00487bd0f4601343db87bb01aa02440f78a9d11ce208c4e6878501ae2dbc5c2886507822e4206bc465081a107c6478b7d07a243ec232888d122613147af8a4681ab2ec45c38b9916e605845d94091977e2e6c5ba8bc102c22e22026c0090f4624240eb8090802300243de838f0f461eec1318909009a230c447889b056200440508f8f003f30c433182b31e6100463db801f00220e5c7ae8f570c7a03545d58b5f16ea2f0465a8b8881ab10bc27f404d80121eec3d187bd04c601342fe87b71eba004600881a1081a03545ac8b5f16b62d5c7a18b6681ab10340d08e95144634e47b186ed013a42cc5b8404d80121eec3d187bd04c6228c2f480a1009a27c45bb8b61084a2f32026c04d01aa164c0a640d58b2642cc0938ecd02c22d9a050c909041230c2026c1a10b262f2a01dc63f0af5007e5e58bad16ee2e2c5b085af1775002601d8909003e42fc02688c1117e04ac06b8909009a22fc460803b0012007c85f8f57100a1fe413180a1071e17dc66780d5172e2f945f78ba9177237545c140d5881a098c4848165022a024c411883f148e21ac71b897913c23d2c4d88c43137e0fcc7b18ee3133626cc35640a182362424026801f11aa42fc01d8009100a098c06b88db117e307c0c28f5710361fe409085f71c4a103409680d5014238dc5c38b990736) (ReplayFast.packedGroup 6 0x1cc03a807700a63ad412f8095013622ac5458a8d19fa36a4697902504ee1324102845708ca2cdc22883710ba6017c87f87ef0fe214c416d807088a3025c06480ef0dc62c8a226c0950136112664484c6886f10dc35c4441935e0c8a21fc59317a110e658d8adf17fd109616891610849035e66080d6886b1c241c2442f91522a3451f867d1db5109e5458da922b5109638d914a883f056c1e541838cf2060a20dc6f3067a38da203c895065a30f2202c0e30ba10e4e00c871107250f8e3818d6f10160c3c3a08ad508fa11cc047817d07250f067028698876f0e145f543a1839e048a1cdc2db0fe50e4e3f887f50ace143a1c7c08f01161a8c47d40b78ce602da1c6c58d14ed0e2e8838e8487131c2c3868084870b20dc3f843738e2a228c7ea8787007a2faa1b4c36f06d20dca1c0c6850d1218021b4c8951cc61a621aec35d044731a41f5822286bb07ec1ae8c5901e20fb42e9873f08f208f21aec36906ba254c0c6c70703190da60fd85d306bb120468542238cda31a462c822d04460dc444a86f70d31088e634822d0cda31642e58222860b01841a0830518d21964464822d0ca20dc4111c74704460632182c34103f6357c62c881f01e23a6426b858111310bf633a86410ae61ad207fc2fd17162dbc0048b9501fe2e443c78b59060a2e3478888aa860b2e443c78f5d08922e1217ec0ff172200245ca8b6f00a202843c7824316b222ac5418c0906c903fe17e80ff16b204147368b85060a2e5c05081b2860b227c1ae8b8d12020c14429885506bf17cc638800e86bb164c36c83b71df10bf60048ce1172903fe0048b9516de2e2c6708b59020a2e540288b9706ba208c0508b2b15762bdc07f8fd90706222419d823905fa22a45418cbd1a9a0b3464985e317fa123470f877d22d641145c3435d91b602846564359999e27ba1aac44320410d2e37a8d048693229424c8a8b1506310c6a6817f0fa50d161ff8068864f16146ef43138b262fea184c907060b3ce417cc5f311e50bce4548cbf16090bc622e807f0ef90af64e08da085770ce437e42b38d2216ea158c5f311f10a1e19b813485071e942be887885030ca46ef427f8d6a1ae42918aac815b02b4889426b8a761212131c90d1ecd0976346840311c509160f8822e831b1c1404241218242290c71a4165974a00240b28051173a164c5d389011cee1614206818d0be6211c1228ba104ba04d45b8425d8f7e3cda122c7b1201d063673b8b85031a3cd45cd8507174505965cc8009174e01445ce8ba50b26059433189f71cee20542068ba10dde1e4c5fd416580122e9c73b8051173a164c4808ba5170a091444f8165081a019c79a81d9107e1a6c5b8807f026a0d845d0424597362e640288b9d174a2e8c37a878d065e3d4208dc051100a20e42a88669188e199c08d81ae848321cc61d423d8d320dc2104c46b13d215e20ffc793162231347a441fba076089407441ef866a03441aa41d9913e3cd43d3883f19ee059404985f301ae01fc79b870b0efa16148af41d7866e246470f8601080a37320ddc4b30b6504ae010812a836f422c68941ad865e27720d1c6f51ccd068641b83e2831b198c34a416780a22802074c59f02cd0216074808482b3056404240e381c60212070c0e10109057e0af8084818b031404241678b420212052c0a50109005e00b816682c7005c0b14111802e044200ac01502c5060e31f862882d349f42f08de90dad020e426808282ab055404241618b16170a0adc3470b61053646b8749079e0d62041c00f1096020a00dc19118d2196407482d9003504d63ca8dce82670cbc376878b20ad04b604580ca8257186c30b816d086a303a093c12107ce2ae463488d0824323543368d9a823f0cbc1098e371d7504561978213215d035e0df8c5e81ab2f5c8508bdc818311743be40a187fe2e5a04ec18f05ca0da41f74089879615dc15d4061a0b231a44108f58809b213c428800e807319dc7b9403189e6412a014c1bf02ca1a8a008c331133d002608f80090f761ef402787a304c600c401480a11552035401480090f7a098c3dd804f00622aa400880a100c201343d1803916f62e841438aeb17ca12640d18a470ed900e601480090f7a098c3dd804f00622aa400886710f460284030811f009a1e1401c8a7310463174090868701ad00e601480090f7a098c3dd804f00622aa4050804d14a6296c69c89c7007200a400487bd04c61eec02780311552004433887a30142047c48486870ce6048427e8c5d0cc6292a014c0610052013400487bb0f7a098c5df8bab17762dd437684991c521db452c8b9b13423d742e04061805200243d18bc101421eec5d9826300621ef40278aa9013a00a400487a3178200c402687bb0f7a013c1318aa906960042018c02900121e8c484803100c2433c5e0406180622424867803100c200a400487bb0f7a098c5df8bab16ea2d7c5cd86ed1ec900c6014811f00121eec3d187bd0f0a00c404480a117562dd45e08b5f17121ed456c86ed00860cbc4c64089809a00243dd87a301122ecc008834b013b04ac5f5408980121eec01886ed081a047c3de808916e627d45ab408980121eec01886ed081a047c121808916ba04148968380811300c4376840d011202745ac4089801200c4376840d023e1e14109808902c22d6a044c24300862632018c0090f76))))) (q (q (q (ReplayFast.packedGroup 6 0x6da1bac03312350d7e0198e1e8657014c01989ec862b00cc48c430f8066305a184c03300a62ff2183c03300a61802181c0530066250a17cc03300a62532179c03300a624f203ec03300a601f2147c053123d09de029893e80bb014c02e426f80a624ea11ec053122d08ce0298e00845f00cc1cf42198066014c6eb41cb80a631220d8c053188105be4928a7282b31e446ba41519f8e41545bd413d87ca462c36d40e5866e2e9a04fc7bf09c5020e3d68709010501de1d383af02de436203ac699112e17bc0778450806b18f46af403380ee00d4019838307fe2c7c0288075160d01de4e38a8f00ed01d60048074813717ac4808f3f0cc6095c1df85cd062a37041f740979b5633b203ac593225e26845468074812b430c1148c6880ef002403ac8a9163501ce38387050809019e19c8d6880c71e946d9830719ed015e20a83c5078e054424381590e1e015c55e88390fdd017e36c8b8c80af0adc157815902a2140c038405380a60dd202ac89f04e9014e454826f151e24ac5418c0900a608e47a28e33061e2cbc09e827516a5014e0338b3300ee01d4039805700a6015402f80e51569017e03180671666072c04a809b00be004c3c284488027224c009405f80c6224c0e5805f164e12343d3877e80c7019c599809f167e072c02f8b27012a01dc03a807300ae014c04d805503623ad43c9809711522a2c5468da91a5e456c2b084c700c6115c2468b230bd61e9c2d1877f0e1610120d8c0671666072c02f8b27012a026c4548a8b1b520864263878d168e1c048bf8b1d104606c45a9421980be2c9c246849904322d1a0fac2230ba6120423c88b10479019e033826e83630ffc7198ab711c1019e02f8b270396019c5a381f503622d4a0fac5850f5a241c41f8f3705f1019e45481cb00ce06c47208a8d147e07d20d8c3ff0465019e02f8b270f7e24340338b5307fe38cc11789d50f0e32f45a18e15051e2d2a033c05f164e1efc2c2890d00ee01d4039805700a6015446d80671cee3cdc13a83f1082e2cac2f98b2f023638cc0d88eb713aa294437a8553081509d648383091e7221141af418d831a174a0e5c07700ea01cc02b805300aa09d413b8ab5039639045978593066e0fcc71989d9124e34847a288a70e9e25f20e5c2771146072a13bc275165e227c5a98409046509d609e823284df2cfc04fc09f161508ce6f18e32845f22ac68f8e32827b34c46d7807700ea01cc02b805300aa268451f83ff16a6390444f8ab500c62c8c09e81f512022b6a0facb3f0ce6470209ec593111a017c5938ae700ee01d403980571556014c02a87f903ea221c197833906ee0cec59585e30fa6127c599891d05ba260c09e8eb483eb299c5a1807700ea01cc02b805300aa200c75b85ab115104f602f805518c61e1c5428bfb1a6a29f2072c78d0932113204fc6730cfa390204cc5bd043a03a204bcb3716661e4c4528465084d017e0048b4f00e601d402a807700a6015c02f8ab50f1e026404a8243190e09d202fc375012e2cac1c2809704be017c0fa822f05ca027c3cd889520421cfc0e98e7d121a10bc5a9409f812e2cac02f825f070a07d4119409781ca0cac02f8341165e026404b809f07e634b4216412588e21732072c009169e027c59188a7151a34bc031c095012e018a04fc05f04be1e143cc83c11665017e02f8009169e0494102805500ae01cc03a807700a609dc75a405f86ea017c5998799024a0814181405f824a1c04102825f0132025402f86f901ca2d3c04f889f16a622a45458a8319fa32f413782391dbe208c22e88df11c23004582867107e22cbc59d815d1d95027e12f812500be1e7c3808fc50efe210c04f40e58f3e1c0444e813d0efe022c04f405f894a129c246879f024a1c0402f86f90a220394447889d113e1dcc5a78b5305e6060459b919b08d64702179c6710d0e19f459d8b3f0c66161426782df0d3d03961ba83e321b63164380847f094a12343cf812504be0bcc5a98e41198e164c0f8902101ca03a42e98187240203ec06342f385e6179c217c42f167d11ae36288a885e72bf42ce80e9167607c41b0882305e50f8e59b858b091a1c040928205013202544548a8b150633f465e8d4d04de178c11c8361198e208c7c68b52824b04945958009169e0e1602a807700ae01d402980731dc23ad410982778f2a09dc67e8a8b0a9d0496092837580122d3a195c85d169d049619580c900aa01dc02b807500a601cc02f8eb70132025404b83851d6a1e54377854f15162a345478cfd1a5e24ac13a8125164603bc59b8e3306ea0ffc7a88e40870b1c040648095012e22a45458a8d1b5234bc0928b2301d631643a3874308ae1e143cf915a865722a4547892b18e62bea187c3ff1c650c0e4538caf04ed017e1818b430e12017c405874108ae00245a7832b005a357c31e822302c22cda016cd6f005a33ac4058741061e0f8c297926718d2342a016c02d17e90cae12f805f06062d0c384880b1ade2a241c2430380be097c0048b4f0f2a0c0c47f8b530132025c4538a8f12560ffc21643038e1220dc40287f110f6176c181832a80bf017c3d18b4e88c70b6c623405f80be1e1404c809512c22a2c67e8da904ea08e43c28709012a026c41b87a50f0643b4599445188e2174202fc79b0f0a1c244478891113a1da45a7805f0f4a2cca02fc05500ae) (q (ReplayFast.packedGroup 6 0x162404d87b68517165c4f0426d845614e416e4261821610120d2c3fd0611065e687833906f905ce1e88331153a2a6c55189b51a42272c4958e0706a6229c1d390fd0856345c214826d02e60bbc0cb89ac82270e5c0048bd1022622a208dcf991775044e5ce8a85151e24ac5418c091a720f440048bd10662069433881131e6a046c5e68bc907e6066435890e50cf6345c220842882272e7419883d1150a34e41a98a8f12562a0c65e89cb17a6044c3488429085643f40b982f50152434a08dcb9d121a19c45418c091e6a046c5e68bcf01be1bd42ec840a834b2e74542833107a234e41a98e07151e24ac5418c09197a2b2c1308e4b17922f4c486811b179e16547a280df0fc639b40ef810b02e606941ba897684c32e740048bd107a20d341f98337159622a460a8a8515062a3c69c8c091a9a24ac70383531e8a345c2148205219208e40ef8261001a0c645bb832309360a2c4d3874b099e13621bfc45f0e3a00cc71b41a9821a0dfc0d48ec28acb16dc8a680da818719c47f1865b0185152e3cf8701102a3552073c0e90b9a173c23d80e700e1137e07485aa88a719842f9443fa2de23fc80d840c880f16842034361913e0d8220ac709113e170a039c5ef00e5104e15081d687371e6c06b432b87da105a099d0cf08262e9c7a6866d0be231a417082db05ca0e6c67b8be9082a2fb437a81fd02650ae64cf897d13460cac87c85bd0c2d07f60fe854a82670fcc8678cf717d22e54198805117a204cc411843f176e28843c282b8887f154c0288bd1172a2f8c18d8b81051608e42c980f886370c6c42c4133a14e21ec43f85870f62137c3df8be302662e0220ac8391cde3af21cdcc6905b60b842f8866d219e104c7a683cf00a2489c20a883907363af42298dc4882b2fb41f885f10c7a2e9c9138415001e06fc79a843f17d21bd45ca8ba7066201445e88adf12fa13f4195443f80a210fa20ac3f1172a211c601887b0b0e1efc3d887a509be2e045f1910917d204cc2c48d04882740247ff43b3882a104c0078845100a1adc627856507661fca35bc805111a1fc41d9c3b311a51ace41f879b201d04f685f805119860f941a08e7d0db6233c09e90ff070e0c021c6c38d17891ac612483fb06f90666547892b150630241fe8199085514e629c9196869f0cbc5428d3906a62a3c4958a831812345c3af8fb504de029c1a746a980fa26ba0a6c5d30192053234dc0eb0a723012322c4f10c8a185a34bc78709f633743534695866a0522349c0a706fd1a263f88d9310fd10be23287971e9107be19787570dda386c10989e112f2222c71b92650942263c5118a53187226ec50a8467059207bc748842e8ceb414c6808b311bf519463cb8e3082db02a40b68148831306240ed463189ea13c414d84d28c53119c3228de68c472a6c4ef8a9d14ea191c2da816d0c350e8612e82cb06110bce17981d0861711f411942f385e625da15ec2bd1ff104ce1978133186507e6028870910921dec3bc84a7094a10f418581f88087010c1d044a9803212a444f9190888b022c20a83cc86871c14222874085130d0c1444613902e382a300c0d101b2134a2fec9e3080917e65d78fef17ad17de16c8c688be319b460f42ab8cd631a432c90631cb60aaa039c47f1996224c03943938cd631a432c82ad072517b644985ce8bd30fe42f242e38c7a0582031c7a5107e018c17145db9d3a23822ebca890c45170e3ce80d709850be617c883487db023c04586a2832306441f6836c82ff222463b8d4d02fd00c614f829b006117064f9830687370e6c72e45bd87ea00c22ddc66b18d2233469240958f7219b462c80948b6303bc63488cd0b59047608e80e88ae7090c2b945af811e211435445ad870e461a2d5c0850b9d169646492831579168623c815a827303bc1c385ef009602ec78581388b3f1c2c78645818cd6206c23d8dee8133225c04c457b97b619c433b8ead17a10da6077838704560da22b3c88f0ace03a2220c07d088115ce3b389c118b5159e12785a280d701ac34f82df1809158e04e87468ac32e0c7428b708aa71ec4861454f9d1a2e5a2a2c5ef0ba914f65c58f6d173914e6382870701c114b65f88be51c262faa295cd8f1719141e11788e289ff039471b44fd97b64a2c339805117a113a6310861d089a190c13744e3839a07245a0823282ff05fc2f14133826626fa26ccbcd1bd22eb226ac3dd1f81134e187823288730c0c11940678b260f0a019c03300cd014e0298438884b014c21243818066014c1c0427f8066014c13f41d78066014c0eb403180a600cc018412b8066014c09542fb80660bea040c05301010d8e0298362892700cc029849289a300cc02991aa893700cc029849a8213014c019810884b700cc029825a842f014c10b413b8066014c09d431780a600cc18b40a38066014c05144cf8066385a10fc033043d001e01980068993014c82f44c780a62d12262c03309a512ce0198053128d12be0198e56895700cc029852a8917014c0198dda891300cc0298ffa890f00cc8da447d8066014c832414180a600cc0a0446d80a600cc5a4445180a63e4214bc053052d05c6019805302e111360198f8085eb00cc17a44498066014c4f5442f80a600cc3f2442780a600cc8c0440580a62c921f1c03321550e7e0199068870b014c8354383806640f20dbc0530066) (ReplayFast.packedGroup 6 0xb763d982e683eb088c0fa42098a3e0822028c05105b913462c6864489531e1c3534217811e12a20fcc89f03f100860108600804b009426840238046085a1f0c06f07c1001e01280068d6723fc359402d8e0600b2212c0230849004e44780128507210414143618e122132136c38704d90d1e41f836085570d1c155437386e60a2a01ec3b300790a9e38082a684a3094436246fd9faa0a2a37dccdb0d8518ce31980268c7718ec01341d787a23c92004c00903ad1bde00490c68637002418d4133801204ca1c6c009071914b6004852c89fb002427e457b801215ea27fc00909fd00fe004803e8de7002455240e580120392029c00900a51b9e0049108807b002401e46e580122162371c00917f11b860048734876300241d846db8012498a36bc0091dd51b4e0048dca872b00241ca46c980122e02362c00917b51b0e0048ade8bff00242ff46b780122fb21c8c00907211a4e0048bb68c070024301464180123ef22f9c009178916f60048b948b7300245b545a7801222822b2c00917d114c60048be289bf3f9c2c980b12176267c4d1861a84d703a404284df04d61742232c59b0b1a0cbc560821f841a11344d58101039a073c10f43b3900a39f447f855108ca20141d9883900a2064c1f782e105b607f475e870f1b8a3ca2232c80511fe0ecc41c8d7911a638d445885bd0a623972225c4ef0c3910f63c984651e2904ee37886f302750c3602887090f3a06fc2f9807f061a1cdc7a3844b087915863df9022812300245db8b9501222f8a29fc335042114f60048adf174e2fb40a38143042113c654e8d2120c113a6454828a860b0f9418244a7866e467a24dc4990b2624e220bc3f91971105624481f285e7014401341f389d2190430e40318fb600c43ec417593b22a740ba842d1a36097417940cf83e6033a027c04f20150ef6197821e874314fc29887f2865715bc00742d585aa01a217ec331028a25f44c842eb8392100c21542cf80122e9a145c00917e1084627a84f109a5075e4548a8f12562a3451f8a83197a2a144e58023042a08341098561042231846768ba9007a0f4487e8bef2122051c82781d705fa1222108ca83197a084471b86ed17d64a346764211951e24ac5418cbd150a34e42c6844d0b32166c4d5835f06ea255c1088ba907a204041a981cf039a0372108c67719da237c946882f0741039e63480e683ef0ca4175417ba1521ae4119817b07ba0d4a0fac5d303ea120439f8d0a824b08f43b841138e22084205fc405066a0a2a013c00917a2009c09280b3179102260558692804f009c5e58113171600245e8812517922b2c0448b9d017e0f3c458851703ed06364498223090206320fbc8a9032f0cdc1f98a8515062a3c4e58c091256037c1d383a9085610a416180af09c502fe7838bd28113044c5c580271796071c5e9402780122f440138b6111522a0c6048113171602241a08e6d173902260048bd1024a2f240138b6111522a3c49581cf02262e2c04483cf07ca10ac1f98b9c8113126c0898b8b17a604940048bd1017e1e143c38795179a2ddc47f889f107e169c79a8cf71af242fc36d841501260fb40c38089082d02fe5e980bf0936044c5c58bd300122f4409288ff1cfa42fc36d880521fe2f3c1028a06804f049424d811317162f4c0138b9d02cf23fc09e4027804e126c5dd800917a2059c0928bc903ee2294547892b1506302454289cb1a6a2b2c19b83f301be10ac21483a9074e065c0e680af058622ec72184e283ef00245e881250936044c5c58bd30f0e2f340bcc83f113e23fc79a8cf7027a024c195416789362eec0898b8b00122f443fc81670e3e1c5c7cc8161066e18f46af8b9c82cf2f4c0898b8b0ff2009c0048bd109362eec4528a85139605e43758885110e1bbc0b38719179e18f46af87f1077a2e720bcc49b0f6e00245e888a5150a044c5c58bd313c20cdc5ce87f907ca39f208dc26f09a225542b240a7839a10da013c3cf17a6009c31e88ff11a9009e0928bc909362eec0048bd111522a146648027014e1edc66a40bf8ff239f2013ca85199205e401340a789362eec0048bd111522a0c6048a850226045c56582cf08ca2eb405f829704de255408d80db014e037a08dc00917a222a45428cc9004d02fe24d8bbb00122f444548a85199234d408983cf17a60f4c1698b9d03ee032405f811a83ef2e2c5ce834105821c54734925706021dbc5bb82310a7a2a040fb923f179a214c2538ab0859f332469a85b30b7222142c880db12ae0a3c16782d30e59196e07792568b4f1c342d3449b97a6126c089cbd302262e74197865b02370ecc08d86ef179d196e5e9865b179a0e6c5e5466191ae0f3c868439b8e02227c79a839b0631196e5e9865b065e1bd40898b9d023700245e8901f0235196e0898b9d17a60ecc5e745c3824e23242e145d991ae170e6b282af18d116f647a8c5718510ece41c88ff100a39f41d988f520c60fa44468c5718fd16ae19a83148b4308e43c290e28a73369443e44d98bde039a267d0f11d1d0aae33682aa893745bc5c544418d062a0c65e8c0907fb20cc245431991fe33da092c1251cee2e2a0a5c3f307a20cbc5428a831a72272c6048d4f1ada3d141a9801d075203440cf814b13c225a42c78314824b044c7ae8b9c81cf03a409280e680c71614483806285df03a409284de85bb))) (q (q (ReplayFast.packedGroup 6 0x150c45886930a2a1602158c9df139619dc415882d0f961f241588643047a0c240a2862111120eba13ac61b04ea356a162c8890c2a0eba15cc7df0c2e0a842cc8414856320ac41687c90c3a05140a1843885070514184423993be272c87c81431fbd07f63fd87fd04de08f437783a707521f4414f82a1028a1224226830908b6123c4b641cb85160b3c1fc87fd0ff61bbc36286c30b7a0cc40e581fd13960e9c87e87cb0c1a356a0fec28b059e07bc36241cb87f2072c0f7ca9b1d09072e19889cb13be0e9c87e82190542166424441bf8ff223fc0df85f3186204cc74141bf8d6e072c27e86c505e618fc2c688ff0dde1fe40f788f301260fb4007855f10f207f42de81bf0aca3b4434987bf04721b220f7c6c505e618fc2c685a911fe1b0c3fc889f1d0639f42b281931da2181c349853710f21efc0fe86c903de16f20e5c6c505e618fc35b87fd0ff61bbc27e8847108a003c0e582f30b261adc3618cc913be27840fc8e870b66455419682cf015604ac09f81dd0889072e4238845001e1b14179863f0b261adc3fe86ef09fa1b0c5118a3b09be072c38f8de724ca285419689cf0c2e455409f8275088a07746fe821084eb0b3c19e853c839720fc2b282f309fa288c7c9849f0b2617846468a5310461bbc36181cb0eb908e617984fd0d8a18fc2c986c303dd06fe36282f30c7e23fc79a8319107e0fb40df800f0506157c34988790ca21e9c36441fd85e6164c47f87fd0ff61bbc27e86c50d861fe48b790bf11a617cc31e83cf07ca0b3c0fc8a3b0306039415c41f993be07e427a861683f3277c4f09155067a12220f4c63d119a30fa036c85300da18da0cec907056101b62ae806c814f24040f4406d854e1e6c67585ae80a3029c0fc870b033a2e3444f85bd04ea2e140288b1d047201b2028c19d171a029c41f81f90e16006444f85bd16de018c5c3879900a21e6c1aa863683f3029c44f819d171a09d40fc81d900c507e60ce8b8d120e029c44f883f0b7a2e1c0fc8b6f0f3201443cd851f0c6d0146053889f033a2e3413a83b30b7a01144568051150907e6053889f033a2e3413a81d883d3227c22988f680a306745c680ff00a210344f041c59092227c4809131061a130a0cec1c5033a16f4179859311522a141d9804513c1071617980a70b7a07145c3879f0a962e24454863f151a28fc36c8df916b207a42c68a85199216cc29289df21d61c540ce81f91726413c15d86750c3507a60258986838b071417983b30b7a067440a8b8f008a1e4c18941c58db216f423581c50d6a15c4053883f05e60ecc0ce85bd11fe1acc43c80450f0a0c4a0e2c63d1d05067644485bd014e2aec17983b3172606745428a83151a277c51f843f171243ac31f80ab03063cd433889290c2e186c6fe86b501b613d42b889510d6625941878b8f083605220cec8a90b79029e1d982f303fa23fc5c985bd17222e3c3c38abb114e2a145458a83151e272c6218c091256029c444858d1712407c6188b85079e120c1f992991e8a091c1d38429089a0a6c4d58322814f06742de8b9103fa2e3c3c388a7151a28fc5418a851a6a07145c98865157629dc0f4882710520c2418183071416029c7a48729058a2e1480f837f1711029e3fd87fd081a2aec11e8f5d203e2e345c48385014d07a62de8b9103fa2e3c3c388a7150a2e4c1798a77033a2a3451f8a8b1886297469a81c510ca2aec7098d5303d21fec3fe82c5170a3d7480f8b8d00be2e246fe8dfb09420492162c397081907a60f48f490e52068c3ed843305ee0b14184899706be0cfc151419d8b7a2e440fe8b8f0f0e229c5468a3f05e606747ae901f171a060c5c441c585e616f45c881fd171e1e1c4328593069106760fe8b8f170a0fdc1798145172616f45c887871576229c5428a8f1396277c495819d079e0f4c1ea81c5111216342cd83af17120a8412b8211171a19e40f941c597262e442068a76833b0fdc0a283ab075210a421582c30542222419f81c5033a084431041fd97221a840fe44838dea00348dc42e18dea209c65941f7845207da0fec1fd120e2e141d98b930dea0bcc40a8f071dfe19545688f4d0cd20b841728b890b1a34145b787b3064e0b743a48705090507f62de83b317261bd417988ff102a3c1c77f8f4d032622a403886071ad62a2c17281fd1886154c5c385bb0b0e1e343d9887f1046397a350cb910e2a16f47ae8eff203e2e3431e8b8900be22a40c084a109320584546849f147e082435a46758152001a337cd99001d197e16786e70b2613e232ec3310f0107560ea8c1f11a1007e2f5859d003d04ee442813a86c719cc1b140a3865e028a000c333000105fe443817e83eb07ec0fa421790a6085a303c6070cdd005e3038016802b181c00a41638c0e058a32cc6071d8d144e30385128a1f181c28745158c0e145231cc6070d41009e31c80268c6b18d4013415f82be009a0aac155004d189631280268ca7197c013462d8c5a009a313c627004d055e0ab802682bb0574013462b8c56009a322c659004d140628080268c47197401346018ca6009a285c50b004d143628680268a0b14140134087810e009a2cec59d004d04ee443813a86c718fc33a410986620422000c00106c50c5e18b8ccc83b3241c0ec451f980e12b21bdc58d0c4507f647f81fc84c30434130401f921a007a173c37b0be5) (ReplayFast.packedGroup 6 0x38243af84d507a21ac427d9091015e091c21483a70fa201cc02e83230d26148c4d3849306061a044b7408f91b61b8437a85310d8a1b0c3fc83050b7a135427d8c3300ba1b2428b908720c60a5446b81f718d1022e13485b9000614c446d87f90e02152c0a08ee115321e6c831874111ae11e4634815b05be0b64065808b078a3d4c04782f082830b3c16985bd07a20fe43628ee1040a05046a542eb8d261b14361910f20861222169c0ef03e909a6001853103761b1435b87f905d616f41828223059e09a42b28a991a1509a61fc81cf02a609a41ea8aa105a628fc59642eb8d8a236c18682eb0dc23ed2175c2f7059e000c36281cf0d861fe41768e7105d6164c322430d80061b140e786c313b628fc1ff8cb9165a0bb217bcca10d890b4e36182f705a6017217bc3f90d86017488a82c70c110bb61ed83dd00b90bae3fc85170a4614a428e906311ae191433b86bb2072185a162c65304050ac60af8026853b0c141f2836d06d603d415c426d9e461b520ddc1bb0be6000c29880e5065e0c142de41bf84da1b220ddc0030a620cbc2de81bb0516071c07241bb865e16f400186c51d3e13f444486c50ff203946af81bb0c7a2a9c54b8a388377360c2ef854714ea357c31e85b30376370c10441918a4614a42938bf7154d017602e864e80df1e143cd82b0808710c4187401582be18ac382889880070a7419787f90d6e1fec3fe81bf0086000c14e86e1059e0a2c2de8d5f0322005473480c90ff2357c31e88890d8a26dc7d54015859e16f41f2832d0d6e1bbc1b3808b057200540c3813f0c7a0a2c362806f00e2188c33b8fa50ecd01be14584db044e1074176806e802b061c00a82210407188c038406f86760ce43648187040a18f438a85a90d8a1b0c118806f0c0e057c218803306be283c13782a3039a2a745508a49147e419c21b419180060b3c3fc8d5f0c7a0f940df8043053a1b842d4832d06d60db40c8808b057203d410180710c46058c00a80e08573146c2bb80ce84070cec19c832d06da0dac14586c50d860b6411080cb01c20bb4218835f04060a8a158cf2d0ac90a8e2088d1b0611022e04580cf02590a7602186b7037e0a2c3fe87fb0dde1b1436184fd0b1625f451e8a9d192637f418588de850716f436188e11a360a0c41681c919ae08ca141c41108fa2382001c4fd0d6e06fc021828300060a2a0ebc40903ae362a0a0c7651539000e3fe87fb0dde1fe40a082a11962000c20486c50d8616347258a9b1542272c51f83a7075e0f3c46b863d09c61ae20a0c409053a20ac41687cb19621b0c2c8858f073e0c54119814107aa474214ec6c50d86356c473839f154208cc51f8dfc85070e5c072427f81ca3572021c5f3037e1fe40218079017b191446b8715017a032414582cf07f20f3c3628d4b153a2a8c4da892b04fe03bc0fe427f879e44542dc42778c6649d40134275a0e6285c9528634817b0a2c32288d7079e16742e985cf01820b3c1fc80bc818341cc2979119143a18d46858fdb030a35aa05ec6450b3a009c2bd813f1fae238a03cc64511ae0f3c2ce828b0e2a1b146af906307d201e42dc84fd03de1a4c0b782750ba6446423a8633004e46546b0815d02be02f437187a7049e030213ac28b01921b847f681fd9d8a16f20b7c6b70aca1bdc0b786d483df17bc69340798dc201e20e5c3cd07da18d203cc6c519720a2a021c5f30d6e06fc14587fd0ff61b143fc86770396010c0f7840111ca2a8451f807904ea37e4176800f051619dc20088e50be62a8c4958a9d136a0b3c35b86ef0b7207f46af83e5068205dc63482d9025909d6362828b0cee10044728aa312562a8451f8a9d136a0b3c37781f30b7217cc145920903fa357c1f2834102ee17dc7b641fd8cee1b0c2de83c300021354226826e83e737e43624079851619dc20088e5153629744ef8a9d059e1adc361863d0c86357c147826f0b7a25ac32186ef00f2182c8bb853f12f901e603c87df053a11340f9869512f907be02185f303960b3c36281bf051619dc35b87fd0ff61bbc36187f903de13cc46f8a9d153626d452e87df03fa18f432188d71abe09dc1e785bd133a0a8c19981e106a107f635b84f30cee237c54d89df0d9907be02181ee839307340e4843883df1b140df828b0cee1adc3fe87fb0d861fe40f78d4704fd07be33b86c30c7a190c46b823d079e0c2420181c91cd62392021c6c5037e0a2c33b86b70ffa1fec36187f9105620b43e4804303de07f430e863d0c86238c46b823d15460f3c184892b05d507f6362867713be494a0f7c7c9051620b441586c50cee1b0c201847d0466190c30e89df147609fa021c6b70f9206fc145882d105617cc0e582cf0ffa1fec37086c5051619dc36187f911c62a7454d8aa11546257c4da89df147e24ac0218d5f0c7a09fa021c6770d8616f426a81ef04ee08f40e78fb5135e0c2421683cf033e0c8c46b80430c7a12aa0f7c6770002135411e826f0612113417591210c2d072e36281bf0516072c0f74081874e0ebc0408282839706fc14583f9072e1b1433b86b70ffa1fec37786c30ff2272c4ef82b103961f4416282750c7a183c46b83cf0755072e0df828b07f21b1433b86c30d6e1fec3fe82b111ca2a7452e89df13960e5c37787f90fbe0ae414f82a10c7a190c20a81f311ae08f4218814507460e7418481cb03fa)) (q (ReplayFast.packedGroup 6 0xed65ea8f2b17ad0e8e1d89081183d07ee07783a2831b22c41f281fb103e12040c685630ba500fe01f85cf073b111c64f42bd86da08741ca41e78a0a09da0b7c5b90b2613f47664013802604843e2826322de2014362828b0dc205bc07781e70c7a1914634866d119a16c43b3867705821b2454e8a9b1542249c6c189cb13be28fc7ec82bd01ca0b3c3728709106e3af414a82d9075e1b5c17587a507810af61a082af07c21b1c09f844b1e51079e07786c51abe342c46b80e5059e0e8c1e784fd1b420af454e8a9b15422a8c08589271b06272c51f892b06fa3d6c1d3842b0852079c0e682c305d622ea0b7d16f0516004c13186c5027336242dc402b900a0e4c09088cd18d20d0401586d700361bca009c39d1cee0ffc1ae86e70d8a004c31e864518d21d9c33b8a9b13be36242c985e50b72186c07280ef027e0f82009c6c51b1e2a745248d890b7203bc001835d0a6242fc1da881d183e21a4465885b002601d405d85ef027213640bb8893111e1754364820503e2115c397877b0f161592009c5310d2605bc13380e9002607c4840426781de40fc2e98c9f0032110c586889104ce08c494e43b58d6e1b146c78a9b13962a746c189271b1216e407784fd07fe236c1ae85310d86357c68588d701ca0b3c28b83a3079e316c3498f5b074e443c0f3829b091202f204bcb63012e2db21d5c57f1e510e8e23d8544873b45bc145437f87d616b215fcbe50dde0a2c2c482be86534214145427f8cf20c220d2c3fb034907e63e280030d861f6431887da80a709fc167403180a61594623881d0cce24340188701023f1e6c6cb403183f2014c2b286010cc6311c40e890d06fe17cc2c680e50f8a1b9c71b89b112fa297c29882cf00061b0c08a908b023e208c22e81950061047e40e890d10f60ca408f41f9988e20744868ada822b1e143d381150d91014e41286f50c02198c2f9858d188e0b0431e87c500061b0c1ce897d139a297c3ec80cd09ea3d7416783f903f20a843468052873b311c40e890d15b6311c167833106ff35dc2de43698d2614c43c4882516a90c86238859e851f19341478a3485d3234446a82e90c6618d462b891480a70b3c35b80030fb60a7c3ec86c3006213cc29e83d5223e014a139c2430f2238a4715827304e212ec19081c90d7d03de3d980f686cf1bac36987f086af055c1aa8d1902bd0d56286870f0fdd092620788310492176a1a4c8950e1e057c1e5433d8e12212c19e43478ce218ca19fc33f0fdd0d0e3f78efd067f1414038433d8a161fba19dc5050c650c960ab802685db164c58282cb05663f341ad85c085af057c31a41f98b1a0fe44738a9b13be13440fc42d18d0e08da13cc61b027e3452134c4eb0ad640a2037c7b30d9100863d9806e800700847ae800281970b5c19280ca844b162c2f9406f80de1b22010c0030ff22434010860111a1008616782690b7a0f441f980e5044a17cc35b86c30ff2163417682790aca1bd41c684ff05fa19744be84a709f2294c4d880c901b2273407d8249048e3bcc36d83a7040a0b4409f87cb061a1fec390802104661d6c24e8302861b14c43d981f70e86224c44a8705018d09e6176825f044a17cc2c682cf04d216f41e883f301ca000c35b86c30e960764145830d205a102c4be84f9153626c44e68ef3074e0b444bf87fb04f10c3616782690b7a0f441f980e50d6e1b9c3e78ee1074e08143b289cc85db08942f9858d059e09a42de83d107e6039435b86c9023e0d2c2b28ee1040a3bcc4d889c9076a102a08fc6c90be6163416783d10a621b9c08f427987520e9c0a281430f960a7c11988e70d160c0a134ce770005095622b86ae848b1bd424c9198844b000c3fc8ad08377235c04ec09d0ba501b62b286f500d9017627e849b0d25000e02e828b000614c4035808b91fe3bfc0998f0680d71adc03585650dea017414582f30376000c036c6c50be618fc2c6856509fa42349328757147a24e46fd849909420822035c0030a621c0402e828b113e1fe4036879b20ea0d1c41f87410c6e01ac2ae808a80d701ac43e8279048902be2238c2680db000c298805d05161fe41538701113e1e6c83a8347107e1d0411282550c6e01b4367887d0117132c7f8405d800606ec35b808b0be609a402e82cf015e1fe429887010f361d0422b84fd0b16379c1868a14815f1b1436183f9015e272c536405d80ba16f404585f30ff2162c01a80030a6209a438087f90f361d0422b808b0be606ec35b85b3142a13f4186419186820f946af82b90c26061c303405d80061adc0dd808b05da1b242f986c509fa162c0c8830d142a26c474886c306ae0172186ccbd1c6e1f1c46f43058d8a1b0c27e850685db09a400185310ff20a9c2de825f0116236c37085f30d8a1b0c27e858b1ac6352c0c883c3153a0bb4212876485ef189c0af88d70e0a11dc83142d38f6607dc169815702be1c141a1874105ba14ec31942d38f6618d431d86530c460d0c288895b00e2156c194869e84d306ec04586b70aca09a42f940af8ff218f4294864b11ae0f3c05783a6858f4164469862320c509a627e8e6483ef1c1c79d41418e0a11e43a040af858e0172047c7010f42391a045c0030d6e06ec134808b0aca1bdc70a8aa312562a8454d8a5d13962a7449385b90a62236c36286c30ff21b8404782cf25321b241b485bd08d2) (ReplayFast.packedGroup 6 0x4464013401f857e2fba00dc6630036095c4fb8901183e062c00f85e72271007e331801b13ee095c4bd8eff04c60f3c009809900ea007a04cc66313ee17ac04c809a80eb006c1318f5d02ca004c3318eff13ee095c4bd881b087e0f3c02888a9150a2a0c604876b20fe01d42c489e1148e1bbc0ec8b7e80eb22a45418c090ed61fe42e9866508ae1b040578f2b113e108200fc2f30d6e164c028832f0d261b0c48085b9020a007c82c81651cda0fcc7668103137e271434289cb13420ea41d3916b028e104a00fc10505e61adc2c98051065e1b9c1228bf30aca0fc4053401b8cc6006c2f5801f121a16140ea86e8808b049c0f785a520f1007e00d85eb022e004c3318263121a3d7400f840d18c201143618693051616f435b82cf07a21aac0348687153a2a6c54f8aa3166a249c4e5892b0216316c87e83a7085600340a1825b05420a6c0e18211105612548948558808b3d74630801b003e098c331804522ae01d2022c90d0cc645640098f5d081a007c13185eb0cc6011406585cf0baa0e7472940cb9eba004c206890d019203b460f86dd079e35ac88583530f0a26c443d8cbd10dd011602285e48183446479087f48037198c009890d1eba032c14585b90b7a006c08288c50181032e630801311522a0c65e8c091e12238c33880690183167417440498b3a063c0c2803f81e2174a00dc28b0b72043c1674013a2de004a00bcbdd07f22e7a009c017116219ac0098049031a145c1f583e5079e318400d803f115202ee5428a83151e272c65e8c091a9a24ac034842915c62f945d48bdd06e60cdc0cc83a70b2619cc11c8bfb058604ea01fc8110cd616742828633004e0fb40dc857f0401006e00b83e518c222c4335801b03f6004c0c6803f1daa01d65f28ba917722fbc19b87930b26373a01fc017116219ac00d8013009203bc0c6851707ca0f3c2ce803f0ba6206c06086330ce222a46308a83197a032c6c58ae3032e2ea2024c017116219ac00d81fb031a07fc729403f8cd6167400c81e70b9d006e8b7801a805706ac0d8401b802e0f9463083cf002639dc4548a83197a30246d18d4b239e2db200cc59d007e173a00bd16f002e006403a865b003603bc0fa83710602048400980b700921914634866d0cd623240b184351f1222b45418cbd181201a41424017803601241118c690056025c34c916f002d00ae8b7802a809b0d0402b804d1df900ae00d802b0093244400dd16f0032004c00d80ef0bde01d432d817706ba0c0410280490c8a04742e88457016e3b540a740b787e23db463040498036006403a8177040a03bc1ae865b060217bc00980bb0baa17b4177888f0b3a115c0f8814f1952202432b80690ef613c200dc111003639dc322863d002601244548c61150632f460480691b4602dc5b6414f97de2f9437e91f08223006400d835d044e202432b81110b9e174c23884cd0d320dc41b68395043a09ec3be85a71ce9044644b80e9057a4202078c02720e618d204fc26720a22f62042c59300d21a1c1f882788037004c4548e7715062a3465e8c09147e03c431e86450036368c630867300d2044200dce7701e219142e385cb023a19ac31e801906820aac00d80850dae1efc0a785a71132113c04f8571044103c60788227983e235a110ca83151a32f451f8cc503b72f645ee8e1517ad053e0a783210afa144a0b4cc1f1abd00fe2ce827704ea173200cd16f007e31a400c82c1044619ac33686450cc618f4009816901de0dfc0a8816318c222b45428a83151a277c65e8c091a9a28fc0348bdd15c62ee45f28ba90ce6164c37f8337208643e409d831282c70d047ce82af07c204b490481630a1e0eaa0b4c03f003231a440983930446198c301801704d5044669d86b8805731a44098393010a005e33186450c7231a4336816903b6088c01581110832005c0e041698e1e15fc63f8ebd0a120aa40074019a2de00fc1118c690c8a198c31e8013003203bc1bf8151115a2a1454189df197a05a4630806917de2f945d48b830b260a1a0b4c3e109b604fc1f880691ace2f72065c8e317b9025e1b8822101950126111866b18d20aac1134019807e198c33681db044619ac63486450c7a004c31c81690092172c24280190222110c1138c610832005c0e0845d051a19cc0658891161a1e1478280968197032c1b8428d875e2f72113c34109ae032e11386f28093004c01f86630c8a088c0b48603009204742e880c901960a320b4c8a915162a0c6218d4d064a19cc2c98168864b03542fc428d98c2293c4548a83197a3534034828d0f262ee2065c34101950a366308069012e3c3c5ee40cb8712047444c85f118d2198c15580cb0036021436b87a7051a1ddc3ba853908a900fe488916f007d099e33b846e807f39dc01f41ff81de17ac1df8099873a175201fc35d0026235c3fc803f17ca2ee45f786ef0f2607fc73d8457040a0e8a01fc35d11ae235460f80f1007e21a43fc801304ce223c0749081013208140f881510b46291c73d923884cf0d7446b88d5183e03c401f885b10d220743fc80130762099c22b9119076a22a41928a83197a0f141a3846e807f180c01f43af98c20fdc5678bd517b22ebc5cf86ef0f260cdc4558fe50a9a2fec542868d0d16184441689cb075e0c1c150844c87ef318468643c598c233b406a8d90864b0c941e0c6771d1d)))) (q (q (ReplayFast.packedGroup 6 0xef2022c5ef002616f416783d10c8a173c06481fc800b004c00d800d000212c44548a85150634e465e8d4d008a02640348b05194a488c00b82ff11ba277c725825d0846164c1ad9175000a02fc17640458026006c4548a85001a2a0c65e89cb0c8a362c00fc67100be49fc31a83f90fd90036009801b003e167407490f103ba0aac0228b9705162b8c5f28bdd11522a145418a8f1a9a24ac21180bd17de0dcc40288d702260f3c41188370afe0ca42968beb032a43240068404808b007c00d90f10b120e5c00084b1002601142de85310d8a030c009801b000212c41cb801f21e201142de85890dce0f0a022c59d01d20774447858911522a1454189df197a353416682cb11c6237c1598f951fce0c241838005026e0d7c4f980b109461d4c4f0401f8026006c03a8be509d22a3451f8d2f1506353454289df1a722f745cb8001003e02f45f786730846164c57184b1200e0cbc2f7804515e218f46d38cc5039a151c09285190c2d02f62c98be50dde27fa00fc01b17ba2b8c0098b970b52191400f80bd16da073c197810515e2388c00c40c191c6237c1f888230bb101d600d80750d8a14c400985bd000213f4060803f0b26030e4028d89078616e437586d30bde3bf408980e6818301d400086e7002616f40608593003613f41e140c180361b1432280bd027101d60818074800b001421d8170817f1bb405f4075800222a45418cbd00e902f62f781ef0b9e418c0768226817300fc32280130172418c1f4847b03de174c62880f3039502e6322822702ae0f1a04dc07d14dd01d600d801f1b1500fe322880511ae032c831401f8c8a004c338863502ae089c1f3906308f6030a000c013003600042ce801f00ea162401f8693059e1b141fc80d3152215943d38566807f00fc2ce401f8036000487880e90b12224c009809b172e0a2c5f28bb911521e4c541801f1a9a0adc4028de9076d026e00d809b0d8a000400985bd0d2603a40ee90f10b3a1b0c3708d4b03660b54197810b153a2a845518491136a28fc49583151a2e410c26a826e8137006c2678000812332ac742403f9d1e19dc56784bd17aa2e7c5c68017007e0f444538a8515062a3c4e58cbd12560ea410d842b028e184417a8383205900fe5ea8793175d00ae5c68b1701fa0cbc1ff84f7077200ac24540198d7242a414740018026006c0008019007e01d65cb828b02522ea45f28bdd11520f445428009017100fe00c80010026006c01f880500ea16f429882cf09fa0cc41e883f91c96179454d8f1306cd01d600c800100cf22a45418cbd18c201a201fc00100260064081809a8033000400d80130c8a00fc00c8b9705162b8c0948ba917de2f945ee8bb911520f443778793182a2a1454690d117f6442c69a8d391396165451f84572232165c70387270c6608343fd8671221a042201fc6450002006c0098551100a235c1e78f4d00ea0fbc6b582db05ca03042e985cd019209dc301850d025e04c4071871115c2218414980d319020b3c73f8b8480331914000801b0026006430180670b7a14c416784fd07a20fe47258a9b017a272c60f86db01da04fc01f40678036000432280190c0622a45418cbd00ce174c88c8dbb0c65019e009801b0c8a00642e480ed183e362c322805f24fe0cc43304001803600043228c690122019c1458bdd177222a45418d4d08b23aac5f5406798d20abc2f886450036004c07785bd0a6213f41b3806681df191463483e719562c14034882307e2170a048c00118d20b04322863d0036004c0488b9705162b8c5f78be517ba2ee445486ef0ce61e4c2c98313150a2a34199833513be28fc6b386170d7205ac10840918002191400d8013012216f437384fd00cd024600081030c89000600d80130002201446b83cf20c60fa406580ef051613f408780c90ba644640d080910ac9043e00d86c5002607f462989b081df032c31c88a9150635340778bdd177219cc22c859317d620dc0d08113021e401c88c80e30ba503be4548a83197a032c0348b0507e2208c543810f02b603bc2e785d30c06446429a8f7503420ad41dd84ad018e15bc33740ef950e038c077410f8e1e140c3f740ef8c0606246288c6722a617340e091190a6a3dd40d082b5095a0caa065c505004e01e61ab815d0afd0006009801b00020a2c2de86e709fa019c000801b0a62032c60f80788003006c00988a9150a2a0c5468d351a72353451f80ef172e2b8c5f78be517ba2ee43778793101e0004339904300ca164c189910f016245d418a826f07ba4434762400181de2fbc0098b97003622a45428d3517ca2ee43c9880f17ba2b8c5468a3f1506353469c85a90196089c1e790630a2e3b1406485cf0ba6180c88c81170c660004338910f221a432426940ef81de040e4548a83197a0d12077c8a9150603bc2e991190c6619c474540ef8036032c113906307ce0f3c60f8f57002603240778103223203c4365863302ba038c33883ed001e15b42b488a91506043c3c2811102a1040e07785cd026204bc06488a91506040c087878502a21f9c43b88670a8244f428080e3022304441ff8a2e8223093c3be410f91522a1469c8eef1d8a0282081c37900bd03be3018c5101e21732065c15701e2174c2e680ed0c0502be4548a83197a1a1c237409b851616f416786e7066217a204cc6870a9d01d60c781850ba6) (q (ReplayFast.packedGroup 6 0x12d454e897d027e13bc2c486150c8a009a00fc0010e0200341458017059e0fe400985bd07a20cc435b801b0d8a000427e8d4b082e2a7454d8aa10b72360c4e58a3f0db60e9c09f829b05420bac322859d01e2174c0768940802f00341458001009e1a4c40a801b000200342b286f70d6e1bd400186c509fa1b541368a9d153616242c9892314ba19146ba81590fb21e1436484ef028207dc158400d802e00040068eff1e0e205463482e50aa5003600683b3002d0036009801700a2006c00f88a9150a34e46528a8d147e2a0c6a68c090052003417980010b523bfc7838815079e16ec3d9899b0ce61164002904317460fcc1a7400d80a20bcc56784bd173e2ebc5eb825117b20f4445386f5150a2a2c5418a8f13c234e44e581ab18863024495859b1c0e0034170848306120d7c0ef90a4805300043808017005223fc54c811e80532054000401fa03e005e000801b00262054015801708fe332c0398553112606ec31e809524b2034c1298b9f12522d6a00bc02b008a000440a80290026006c2d48017003e2b8c5ee8bb9175249640948beb0f1a0f4412f87b303ee34dc8858141014a2a145458a8f1a72272c0d58c431256381c00682051ade2fbc53b848305c20c1c03e8955062a26bc056820b2131007e65380130036000462984bd173e09441e8807b114e1ecc5428a831a7232f41a8809f040a35ba00bc02b008a000440a80290026006c38a86450b3a235c1e78f4d002e22a45428a8b151e007c69c89cb188624ac5dc8ba924b204a45f5878d1c0e424412f87b30cc208146b7804901e22fbc038813f09060b8416083ad060e0784482401f8026006c0148045005619142ce88a9150a2a2c5418d391396310c65e8c091a9a329400f8e4b17462e643c69125221e20bc2634017802600ac00088150c8a235c7a6859d008a006c5ee84bd173e005c330807b02e6238423c925d1c9642b47e58671030a18d2015c04500022054009805f005611fc66587b100e6154c44988950e0e22a45428a831a7232f4604814d012a175c1f880691e1100ae02f80450052004c000802b102a19cc4548a85150634e465e8d4d007201840508703102a238c58280c10e560fc441183cf07ce418c1f484071a663e843d985d680c300e44548a831a9a32f4339806117d62b5c5d98411160a0304395859306b6443c1659063119a03a41838481011e198201cc8a91506353465e86730132027401c80a188b22ee204ecf1b176902664548a8d147e2a0c6a68cbd150a34e43398beb15ae2f9c5d98411160a20ac8218005221e0b2c55a830705820f6c63488d720c61204047835121a208142df408f866616aa015c05f008a00a4009801b159e2f745eb8251114e2a145418a8f1a4234e465e8c091256459412e81e300fa26bc0ed87c500560cbc1ff90e502ea345c191405f808a000440a86450b3a235c8318481065e1982022c01300362e5c5c68045170a0244022801b0002004c40a80290c8a167446b805f08fe02742a9405f97222e1c3c688ad150632f402f854e808b006c0008013102a2e345cb8029008a19dc0478b8719961c0c5068edc811f2e5c5c8878d1e3d011600d8001002620540148b91171a2e5c322859d007e235c5068b93079e01145c38ccb00e6225485a80b907e2054a022cb970f1a22b45418cbd01422382014c01b00023b841028029009e011412c807597520f045cf404f80021e6c40a81411dc22a642a5801320c6056c46b8c690556023c16f82d90bae04b47a9920905e100a600088150d5e2a64009801b172e2e340148b8507f23434022c79b102a05047708a990e02152c322859d11ae3f2c1728049030a10d441b86351ac21cc43be40298002152c00d801320c6235c634866d0b8a172c04780ff0722013a006c1451d25000602280290aca004c0008051001a0b3c00d853106361b2400985310dda0144167833105e623fc61881331d06307c4bd818b02de01742c984c101f6129a022c001076600042d4801b00260bcc028800d008a00041d9800d00261034014801b0002014417985a9148e01d404c88a9150a34e46528d3915e20bcc2cc859b0b522a3c49580bd07a2381c54a821e815b073405640bd951e24ac69c8af117461e1c179859911fe30c41e78ac10426119204cca47200501d65678b9f17b22f5c18883d10f0e442c56088a7041a2a145418a8f139627848278c09125643f42cd830f07ae1f8c0a1895102320932022c8a9150a34e46528a8f12562a3451f8a831a9a2f545d08be10ce600142c983311c0e0f44205859506a60794864830f12a203740e78e1902f500a6000801b001a006644f88ff19ee00a479a400da03e0002004c1c90d7e1af4321823d04fd00160e686431b4d0006009801b000200340028b97051604a45d48be517ba13a45428d391c0e0064004859c8033004c0948b9717520f4400d84e9150a34e41a980c905162bc47038a8f12562a3451f925904be2f74004909107a22b8c2d486450b9e17bc5b681cf22060f6400c810107ea19ec3544005801a004c00d85a9000a167487884cf0d8616f429882cf0d8a392c1fc83d106620e2c54e8a9b0bca26d44e582390de243f40a383bc800b004c00285bd001a0b3c1e883f90662006c36285310d8600042d484fd1c9632e454e8a9b0b7226d44e586db008a179411c81470de2) (ReplayFast.packedGroup 6 0x1b142f985310c7e163414586770d861b844718cb1153a2a6c5508a75098a277c51f85b512d245540c1816c808f01040238001044900ae44486c30b72073c71786b10056091c1f189a8808f010414580730dee1b9c02385bd05163344029404780020044020828b00d61adc37380730aca1bdc14585310002014c4fe8a9d15361b244be8a5d065a039406683e5008e0a541e5815701ea05a404b820280e7010400085f30b1601ca03ec69901c20dba039c0410022000403586b70dce01cc29880010be60044362807d051614c400085f31b162a7454d8a491b0625f452e9053091a0a2c00886c5000217cc57980b1065a1d2c36180e51d920ce41f285b9008e1b24217869314f61e943ee87d9052a208c7b6812d036a1df203ec5bd05161b8419789e11c6e275c54d8a151362345c66a828280e7010402cc01109f90106454800100b22f1c0088bdd17ca2fbc3778a85151a33244ef8a3f0082163431f8c350c5227842da8073065e2e5a039c0ab17ba18fc2c6834d00b637f46fc8617012a1ad202dc67317b9010602c8041172e00045e38bef040e2f92021c6ef13dd010603e8041000201640088be517de1bbc02186fd150635345428cc9178e333c4f0900701320122021cbdd178e2fbc5f286ef199e3b0c0248be50dde2a144f080b1069a2f1c571839705760ddc039404180b22fbc0208042808f0d041f2838724ae39541b580eb0c46016a021c001178e2f945f5878700222f743778ae3199e19fc54289e11516310c541817f08c20aec2fe4041800201645e38be517de1bbc542846115063534664801117ba2b8c66789e1057600dc33d8049066e2e5c1f2807d0bf62ee43d280410dfa01cc1bb81a5016e178c1af82fb060210c406491a480832ee46678a8d1a5e2a0c6a68a8519922f745e38ae304be02645b685ff039e041409185e30082011c2468b39008624ba04cc38703d23952039ca8519922a3c4958fb319aa34d43778073052e473c08d409589e615e406d89591425023e4ef85b502da4552045c30f11de16da02cc0591d1d0206197900280b319f40088bd917aa01645eb80d50f0e153203ed0bf1af20b1202cc01117aa3b04348868f105a11f446e807d1316378c4d3801100022ef4040805901161e546ec408b914a2a146648fb28103269c4b8874b0dde2ef456780810f2a19047cc802b15060ce40e88c0904960d92040c6ef114a2a1469a8e43046601ce3fe8cdd0e5101a6311833a80c3202c3f887ef1512499c005405f8df62aea029c6e111c1013e82c82c70ca63162022c45f004a0c54244864707024552018c78d064e2eaa013c58d0c8e3a22008c90d004e0a2c3708031100a004446880450c01004673b85bd065e201400085f3121a14c403085650dda3d74167831b0d92013c2c6801112fa268454e868705a2239c34988230b0a1efc43c4031804e0a2c48686b70062456401386b7000217cc14586e700be159437b8f5d01ca0b3c018890d0b1633fc02983690b7219c42c286de80bf009c29886e705161adc37080010be61d2c7ae80e5059e162c4f08e371116267c4df89b1134a268c02f8e770b7a0f443af83b921162a5487e83a7003a436414f86d112d1017e2c580e5059e1b0c343805309a220ac416808105361f5c10c86210c8e051418540459cee20144868f5d0e06326c468805f1e9a01146234061900a20dc38487f100bf24342a88463035d00fe65e8c0904ba0ff2013c90d007e201473b80271eba1c0c64d88d11e9a311c30082db008b0b9427287f513f2143a013c03f1cee000402288a9150a2a0c5478d35199234e46048d4d12563d74630840d00be2f1c5f28ccf17d62e5c68b83730dda06a4120802680bf31845418cbd00d2013e48686010aa1011601f8e77100a1f14000874b106e1c243f88295008a31844548a851a72007c01e8be51752404c5cb401f950a2a0c4e58cbd1812364468d840d009e007c419809a809f2e6c66f8b88808b1c2441b8805121a148477e8c4711b2418c2c185550f4e1a2201fc03f1eba00040228bc717de2fac37a8048808b00fc7ae8c61000222a45428a831a72272c65e911d11c636446098e77015e0114506403f807e2054486879b0e02074c35740498c5e2ea201fc0011cee00fc5238049178e00dc5cb4049800239dc4548a83197a2a144e58d39007e362c1ff911d11c23d745068c13015e01161e881b6807f39dc000803f178e2f945f78207172d00fe73b88a9150632f47ae8c61081a36446c588230ce21a1c3008a8318122a1448688d511a20ba43998589111e206201ccba9005a35bc8238b96805710b452a842a8053151c2a48180804f2ea41458ae318c23ecc19b813b1f31007e348810d1d85006e55e833e802f08b41d24013810e0b5a006c9bf150a15d463184208003003400d80010116000400b801310161c0c6654013801a1adc0068001002e152c2b2847f0516006c36280130b7a205424b87b100e6224c2dc81cf09fa1b5454e8aa1136a28fc7bd814c802f004c006801f0036000400b828b059e0fe42de83d10d8a352c54e89b501a61ecc6b782051d4d007e00d8001002e1c0c405800d05161b1400985bd009e159400f832f0ae61b243d98d6f0e8208a42408c691309007e2ce803e802f003414580130b7a000c35b8017059e0cc41fc801f0aca1bdc60086f508d2))) (q (q (ReplayFast.packedGroup 6 0x8a423982dd1d4e05544d8801f197a41ea00dc001000e201400780170026004400d80d30f6635bc0fb808704521384381874108e61be416e8155003e19c47478cd90071006e0088c6117523eb45cf40138e06201430c802d0f622c5428292671a163fdc00d400f802614c400085f30516001c40287c50dc2003c2de832f006a005c16783d111c6075c54e8a9b15460a544da89cb12560d9c7798d4f1a2e3d6c2308b18802f001c4028021000e201403c906303d6021c00b80371a3a0ad41a49234806f418c1e482af0036235a00bc80500f2418c00f863b055e143420f400f80260a2c0038017059e14c400785650dda039437080010be6004436286c30f8a00d44718cb1153a2a6c5508aa30b1e164449389cb147e24ac60c8ff90d6237f4123831512d2266403b90d903da0a9201ac01300b1008e2ab82f88043188c28280cb10da021a00fc0690c6a006e32980708027001c3e280110002004c5718bc717ba2f941b988a9150a2a0c5478cc9181224ac00d8beb0dda007c6308ba90d2e306494c82470056052c0108cd5004500ae0e683d50855008e01184c909510086376839f095e298c2548cb708ce1ffa00fcae3002e2e5c19788a91506302435880a28037001c008803d001e010492c4013800e1f1400880010076007c0098c610036008420688a91506302465e8a8500be36442088d1b005600d401b89e108a20df2009c00711522a0c65e83ff100a238447188230ce20d5408980130ca6188c038834320c60abc1a4401f800200ec4548007100a1f143a588370e121fc414a804118c2007a020c007100a20dc38487ef0a0a0d5403c852102260d0c0ad9063078e34743298012807722a45418cbd1b160044000800f000e005c00d867d004100de3aa874d137a3d1201acba1157e22a43c386ed150a2a0c54782491dde332465e8c0912561a0434182a30d2e0c1c1c2803317f6114462d403391120994019402b974622a419b84411fc900865ea8b9f17ae0cdc3768f9880372ef41738a83197a36845cd4017900a01e41f28d5f0a36194c3118d44801f001c4028011106e1c2419e8f6906aa1fc428286991162342c32986250c5a006c1a182ad05b20aa420c8371001e038405a81890381001e0038011000201ac2f986c50082205400b858d0c7e0a2c33b86b70d861b84471803b153a2a6c550845714ea277c52e82bb147e1abc2da915509a2185c0c185650dee02a409584f309ea1bd43ed835f05320c2200bc0070082205438a80110dc2012454e8a9b136a249c4e58017059e039401085bd01a60f4487e8d6d06a20d4c09f80fb040a03241864021800e1adc14580010be6012454e801701ca3fa4167804112460084551892b1b06249c53a8a9b0dc2004436286c3102a0d3401586c90dca3f6406f86af08ae13f47d98d7d0b16042c045402b84be0a9c1158d7b0aca1bdc375889513c200ac34d84ec802f010400386b70516012454e89230042249c4da8a7515361b8400085f30022005c2de83b9065e00d436482430aca00dc8ee4035865e013c40a871503ee00d404382f7060a025c72740178082001c35b828b00922a744918021154228fc00886c5102a0d046af80170c7a16e414e8df9072a19c401a4049800e0a2c0088d8f0d8900562c68cc9011d001e00a8041102a0044000800700ce2f1c5f78bdd1752163431f88a9066e2a1453b8cc917d609542d94047977a02445cd4007802a00444548a83197a001c5f7876717b1001e02088a9151a28fc5458c4319fa2a144ef8d391992005440a8715002200040238ae3178e2f742c680490c7e0aec5f585b31bca1bd453b845701921184196832f172e0f946af80f71cd20ae40c38b83040a04fc303861f0a2e13d42798273000d011e00a88a9150632f45428d3919920044000804700921d9c03940498b1a010440a801100023b843cd87010d5e08140c884570b6618f431f88d7211e2e32023c7671779005e40a8d5f0ca6188c038822d0d3639a200ac01500222fbc0598bd8802b005437a804700822054008801715c62f745f588a91dc21abc542820508ae34e40b0863d0c92235c1e7917d032e46b45cb4017802a011c02088150022014c3578457002e22a46308887110a20540088a85150633244e58cbd0b6636446c5863d0faa49fc46b83cf074d005e44288150022005c4548a851506332469c8cbd0a5600de44288151dc21abc102845722fa44842d940179abe18f432986231bca005c0384015808e01040088037012a00540248b96812f0f3c4668ef301e2409a024cbeb17ba22a45418c09065e1ac46a68a8b18862b8c40a85a70d3a012402780972126060411b849f04c22ee425981dd0f620fc4043809911321c140af83cd078e0fb44668012813322547b5815a812f2fac33880351706090c3c78ae90bba28ca01ac81505a61ecc0fb8086802b02544548a851992010440a80010b4e00d402484570682357c7d1863d0ca6188c00a8e8700e203241f0409591522a1469c8cc9008220540008ee10d5e081422b8035172e3bcc1e782e311ad00d666785b3006a012201bc011006e014e7478053240d01ce5eb80539956385201bc047008202cc40a86af08ae004400088a9150a014c01b8b8c80a7354466485b313c218f419b8d5f173d011e0008bc7002202cc5de40418082011c37380010022) (ReplayFast.packedGroup 6 0x224c44a870d0e16031c1f686a3037a157c7b08fb109ce09f4793400f81b20f74666400d800e0ecc003800111b6002c028800d199e22a45428a4713fd003600180070032001c44f800d0dd6221c18c8f3507e212e406b85a109b90036000800711b6333c005808100a1000e00383b3000e0bcc00686b70dce000c0058051065e00042f9858d0a621b0c0078565071a38dc4cf8979137e28544d889a314c21ac4013862903460044119823d084e0c0c0d2819f020e069c1be8621048e0842008c21507b63bca007c00d0016001c17980010be60144053805507e20b3c1e882cf0d6e1b9c197858d0a621b0c32f81ad13c238dc4bc82fd0cba26fc5118a151362298406c86291d4e00740fc82151f2e0d6c21c400d800e0ecc0078a470016001c028890111b600046678f5d081a2784542800d11561e147c48235009617d42c28f3704d21584912819c801f001c179800f0b1a071402a800b081a029c913889f120220fc79a81d9012619c4031807f02a222ac5428a8313c2353478c8a4c801f001c02a800b081a236c0008ccf00022efc00381c51786015409a81d916e9002e00383b3000e0bcc0058e77001e004416780e50d8a00042f9863f0b1a13f477c85b90d6e004c2b286f5069606fc02e4013800e39dc00c801180161b14003801105e5003e00383b30016003c3648531000e0bcc00085f31cee1b1431f858d0d861adc3738013059e039407c84a7133e25e4932823b047e042c4d1894b08ce0112009c00705e6002c73b86c5002300042f9863f0b1a13f477c80110b71003e0058e7709fa003c00585310aca1bb473b86c5000e0bcc00085f30c7e163477c85b90d86004416780e507e611b2007c00b1cee1b1400382f3000217cc31f858d09fa3be42dc853100261a4c0258387113e1eb46c0801510921c2404183610ef6380c04684a500fa1a94007817d15261fc4299850e802b002c73b86c5000e0bcc00085f30c7e163427e8ef90b7214c4009869300960e1c3d68d810dce005416780e524622784932848d1476115c1078dfa802b0e1c1f28341071e495c1b580e1019e3cbc25c8f6c8027002c362800705e600042f9863f0b1a13f477c85b91da205e42b24011800e00040b3400b800e0ecc008800705e600542c6801300161c544548a8515062a346648d4d147e16cc33984231bf63cf46e18029041100460088007002a002c3028bd917ae1bd47cc8337038e2e7a008c0070016181417980150b1a004c6f280c900321c0430283e506820e3c1ef8e6905120ae406780c500223db200ac013000e002c30282f311b600045e18bbd000b22a4547892b151a28fc5418d4d150a277c6908ac7199e0aec33982c9084601940028d670d6a185c085854709ea08441af83750612069427d8cdd053225ac18e894907a60522009c007001618f477f4011842e12e2005c0070766002a007c3e5000e0d0402b82f30002227c3848c2b0106013432c8230801739dc00382f3000223fc008800b1742003c5df400b800e23fc0088e7705e600040058bc3174a003e454858d066e2a144f08019148d002e73b800711fe42fc31e834d001e001c179800b11522a14179858d0085002e2c6843d0dde2afc5cf88a9150a2a340058de4802342fc1f2834119ca307c87f81870571003e00386ef11b600044548a851506353400783591735003e0008bbd000e23fc179813d1e1e2d7a005ccc9057611844f08a3f0c5216cc019845f141e0dd421b895713c9001e00780110002005c38a8015000e1b0c362828b0be616f433b863f0ece0cbc1174007802a001c00b8703001e0044000801b178e2f745cb858d115218fc5428cc91a7216cc22b800b073208143d887b31de601841e78012802b001c00b8703001e0044000834d1ae2007c362828b0be61b8436486770c7e1d9c2c68a9d15362a8449389df147e185c0f984ef1ed220dc2bf86e50029007e00380171ae2003c40287c50022000400d8bc717ba2e0c2c688a90c7e2a145458a8d199233f46218a3f0b66060c22b800b0d5e0e641028beb0f0a1ec41218bb919ce09c425b84bf063e1d8c01186b48037040c0074017801e001c40280110002007c00b801b0d8a0a2c2f985310cee18fc742858d1962008454d401b98aa0e5c00d8bc717ba2f942c6863f11520dcc6f28a83151e3c54604841b1256119c044802b004a0f4c05d401b8f8a0e5c4548e8f008e19dc2c68bd5066e006a00fc01f0d8a0a2c2f985310b7a1d9c33b863f0b1a2a6c1e1802193be1bac369906f0c2d007e3e2801f15c62f1c5ee8be5172e13a42c690eb0c7e0dcc1978a8501b2034418b8f1508920f6c23384c90466121c73d401f9d1e1f1433b8bbd17aa2e342c6832f1152006e1ff8a8515062784376803e802f003c0088001069a005c362828b0be61b8416786770c7e16343b383e506822a6c55089df147e186c0f9813f1a0e15dc20e8015832a2a744938a75153616341bd85b5002a02243894017801e004403a800f000e2014008800107ca357c1a0863d002e006c5e38bdd0b1a24a46f28b6d019239a492b830107961b1c0c383a10c0d006e00388051abe18f41f2800f115232ac54289df0109005e007801100b61a1c007401390c2326a007c007001e1c0c40280110002005c009801b0b7a0a2c16783d100f61ecc0fb84e11ade1d0404386f9040a)) (q (ReplayFast.packedGroup 4 0x1c5417988db000200344548a8515062a346a68a3f001200145e1400d801e00440068003000e3bfc31e8f07079e20541d988ff001601441798013150a22ac3c2878d0f1e00545ec8bb516fe311c2c28280802b163437a92651116115c4dd8d870e91004e0078011000e0bcc2c680031dfe18f478383cf102a002c0288d391de60814017400d800e0bcc2c680031e0e3bfc0c9863d102a23fc006800b00a200045eb832f0522311c6b582e5005e2a144558785180a220c3a487050b0a36fa008c003000e3c1c77f8193102a0ecc47f800d001601440008bbd17822f0c14881651ad60fcc00889bf150a1ab401888aa80230cbc46d8ccf14ed003e0058007065e0142006c0030736001a004c32f199216341b189e08007000c00686c50a6200042f98007001601441798013076601ac35b8015137e28ec2b2863f0b1a377437686c3065e1ac44bc888b001e499453089bb08ce068c008812500110056006800707661adc009800b00a20bcc0008565065e0e32009c007113e000c00680010be614c447f8319107e3cd40498013137e001c179800d07660c641f886e7107e227c47f8093000600040358f350be61634298800b00a20cbc351856906fa04540cd401385e619c4362863f0b1a33244ef8c350b6616d48aa869308ae032409f87a51b3a) (ReplayFast.packedGroup 2 0x30e2a001c005805105e6000400283b30d6e0cbc004839b00d90026003800b00a2001419782f307661adc0018eff0c7a3c1c1e7881511fe00042f9858d0522311c16782e51dc215941a5806f0029001600180071dfe18f41d9800b00a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115163 : (runProg 6 (evenMask 217) (s2115163,get4 s2115163 0) p2115163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h43 h44 h56 h58 h59 h61 h62 h64 h91 h107 h120 h122 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115163 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2779 u56 56) u62 62),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z837 65),Z3665,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1543 32),(R Z2273 u107 107)⟩,⟨⟨(R u71 Z302 71),(R u120 Z2910 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z988,Z3854,Z988,Z988⟩,Z1736,Z2390⟩,⟨⟨(R u27 Z480 27),(R u126 Z3293 126),(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1132,Z3956,Z1132,Z1132⟩,Z1883,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z661 70),Z3491,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),Z4045,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,(R u120 Z2049 120),Z2645⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u126 Z2797 126),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3716,Z876,Z876⟩,(R u32 Z1589 32),(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3050 u91 91) u107 107),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1022,Z3885,Z1022,Z1022⟩,(R u43 Z1763 43),(R Z2429 u107 107)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3328,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u32 Z1174 32),Z3978,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1920 6),Z2554⟩,⟨⟨(R u7 Z700 7),Z3531,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1442,Z4083,Z1442,Z1442⟩,(R u121 Z2100 121),Z2677⟩⟩,⟨⟨⟨Z141,(R u120 Z2838 120),Z141,Z141⟩,⟨Z905,Z3763,Z905,Z905⟩,Z1661,Z2331⟩,⟨⟨(R u65 Z409 65),(R Z3100 u122 122),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1057,Z3912,Z1057,Z1057⟩,(R Z1820 u44 44),Z2462⟩,⟨⟨Z583,Z3380,Z583,Z583⟩,⟨(R u121 Z1249 121),Z4000,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1952,(R Z2588 u122 122)⟩,⟨⟨Z735,Z3575,Z735,Z735⟩,⟨Z1468,Z4117,Z1468,Z1468⟩,Z2150,Z2693⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2890 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z3806,Z952,Z952⟩,Z1704,Z2366⟩,⟨⟨Z450,(R (R (R Z3233 u59 59) u61 61) u64 64),Z450,Z450⟩,⟨(R u70 Z1097 70),Z3934,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1843,Z2483⟩,⟨⟨(R Z627 u69 69),Z3437,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1303,Z4023,Z1303,Z1303⟩,(R u71 Z1994 71),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3623,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1512,Z4148,Z1512,Z1512⟩,(R (R (R u43 Z2193 43) u44 44) u59 59),Z2727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2783 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3686,Z849,Z849⟩,(R u27 Z1547 27),Z2280⟩,⟨⟨(R u71 Z310 71),(R u57 Z2928 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z3861,Z998,Z998⟩,Z1744,(R u43 Z2395 43)⟩,⟨⟨(R u43 Z487 43),(R u126 (R u120 Z3301 120) 126),(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u71 Z1146 71),Z3962,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1890,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z670 70),Z3501,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1416,Z4052,Z1416,Z1416⟩,Z2064,Z2650⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2819,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3722,Z884,Z884⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2307⟩,⟨⟨(R u1 Z373 1),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z3898,Z1034,Z1034⟩,Z1784,(R Z2434 u107 107)⟩,⟨⟨Z563,Z3337,Z563,Z563⟩,⟨(R u120 Z1202 120),Z3982,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1925 6),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3546,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1451 u61 61),Z4089,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2117,Z2681⟩⟩,⟨⟨⟨Z164,Z2843,Z164,Z164⟩,⟨(R u27 Z916 27),Z3778,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1676 65),Z2340⟩,⟨⟨Z421,(R u126 Z3198 126),Z421,Z421⟩,⟨(R u6 Z1069 6),Z3918,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1825 u44 44),Z2466⟩,⟨⟨(R Z601 u5 5),Z3386,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1261 121),Z4004,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1967 7),(R Z2593 u122 122)⟩,⟨⟨(R u32 Z749 32),Z3589,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨(R Z1478 u125 125),Z4132,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2158,Z2703⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2896 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z958,Z3817,Z958,Z958⟩,Z1715,(R u126 Z2371 126)⟩,⟨⟨Z457,Z3243,Z457,Z457⟩,⟨(R u70 Z1103 70),Z3940,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1849,Z2487⟩,⟨⟨Z633,Z3445,Z633,Z633⟩,⟨Z1312,Z4027,Z1312,Z1312⟩,(R u71 Z2002 71),Z2625⟩,⟨⟨(R u1 Z806 1),Z3633,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u126 Z1517 126),Z4155,(R u126 Z1517 126),(R u126 Z1517 126)⟩,Z2261,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 Z2787 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3692,Z858,Z858⟩,(R u27 Z1553 27),Z2289⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2938 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,Z3866,Z1002,Z1002⟩,(R u43 Z1748 43),(R u43 Z2401 43)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3317,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨(R u71 Z1153 71),Z3966,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1901 u69 69),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z677 70),Z3512,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1423 u91 91) u96 96),Z4057,(R (R Z1423 u91 91) u96 96),(R (R Z1423 u91 91) u96 96)⟩,(R u57 Z2074 57),Z2657⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z3737,Z894,Z894⟩,Z1640,Z2317⟩,⟨⟨(R u1 Z382 1),Z3085,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,Z3902,Z1041,Z1041⟩,Z1799,Z2444⟩,⟨⟨Z569,Z3352,Z569,Z569⟩,⟨(R u57 Z1223 57),Z3988,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),Z2568⟩,⟨⟨(R u71 Z720 71),Z3563,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1455,Z4106,Z1455,Z1455⟩,Z2135,(R u120 Z2685 120)⟩⟩,⟨⟨⟨Z190,Z2847,Z190,Z190⟩,⟨Z931,Z3784,Z931,Z931⟩,(R u65 Z1684 65),Z2357⟩,⟨⟨Z431,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z431,Z431⟩,⟨(R u6 Z1076 6),Z3924,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1830,Z2470⟩,⟨⟨Z609,Z3412,Z609,Z609⟩,⟨(R (R Z1291 u28 28) u58 58),Z4010,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u7 Z1974 7),Z2601⟩,⟨⟨Z761,Z3602,Z761,Z761⟩,⟨(R u32 Z1482 32),Z4137,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R Z2167 u122 122),Z2710⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2901 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z973 u28 28),Z3825,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1721,Z2382⟩,⟨⟨Z466,Z3257,Z466,Z466⟩,⟨(R u7 Z1116 7),Z3944,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1860,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z642 6),Z3469,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1320 u122 122),Z4034,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2011,Z2633⟩,⟨⟨(R u65 Z821 65),Z3644,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1534,Z4166,Z1534,Z1534⟩,Z2265,(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2792 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3710,Z868,Z868⟩,(R (R Z1582 u91 91) u96 96),Z2298⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1008,Z3881,Z1008,Z1008⟩,(R u43 Z1754 43),Z2416⟩,⟨⟨Z528,Z3321,Z528,Z528⟩,⟨Z1163,Z3970,Z1163,Z1163⟩,(R u6 Z1909 6),Z2547⟩,⟨⟨(R u7 Z691 7),Z3521,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1431,Z4078,Z1431,Z1431⟩,(R u57 Z2081 57),Z2667⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2834 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3758,Z898,Z898⟩,(R u1 Z1650 1),(R Z2327 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3095,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1051 u69 69),Z3906,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1805,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z577,Z3373,Z577,Z577⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3994,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1947 70),Z2577⟩,⟨⟨(R u71 Z727 71),Z3569,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1460,Z4112,Z1460,Z1460⟩,(R (R Z2143 u44 44) u58 58),Z2689⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2886 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z948 u91 91),Z3791,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1695,(R u126 Z2361 126)⟩,⟨⟨Z440,(R u126 (R Z3210 u122 122) 126),Z440,Z440⟩,⟨(R u70 Z1089 70),Z3928,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1838,Z2476⟩,⟨⟨Z618,Z3420,Z618,Z618⟩,⟨(R (R Z1295 u28 28) u58 58),Z4016,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z1979,Z2613⟩,⟨⟨(R Z789 u96 96),Z3616,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨Z1487,Z4142,Z1487,Z1487⟩,(R u43 Z2183 43),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z2906 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3837,Z978,Z978⟩,Z1727,Z2386⟩,⟨⟨Z473,(R Z3261 u125 125),Z473,Z473⟩,⟨(R u7 Z1126 7),Z3948,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1875 u5 5),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z650 6),Z3477,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1336 27),Z4040,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R Z2034 u56 56),Z2641⟩,⟨⟨(R u65 Z830 65),Z3656,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1538 32),Z2269,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2780 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z3670,Z840,Z840⟩,(R u32 Z1544 32),(R Z2274 u107 107)⟩,⟨⟨(R u71 Z303 71),(R u120 Z2911 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z989,Z3858,Z989,Z989⟩,Z1741,Z2392⟩,⟨⟨(R u43 Z481 43),(R u120 Z3295 120),(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1139 71),Z3957,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z664 70),Z3495,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4047,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u120 Z2051 120),Z2646⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3718,Z878,Z878⟩,(R u32 Z1590 32),Z2303⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3052,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),Z3886,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1769,(R Z2430 u107 107)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3331,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R Z1186 u56 56),Z3979,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1921 6),Z2557⟩,⟨⟨(R u7 Z701 7),Z3534,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1445,Z4084,Z1445,Z1445⟩,(R u121 Z2107 121),(R u120 Z2678 120)⟩⟩,⟨⟨⟨Z161,(R u120 Z2839 120),Z161,Z161⟩,⟨(R u27 Z907 27),Z3773,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1670 65),Z2333⟩,⟨⟨(R u65 Z411 65),(R Z3101 u122 122),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1060 6),Z3915,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1821 u44 44),Z2463⟩,⟨⟨Z590,Z3382,Z590,Z590⟩,⟨(R u121 Z1251 121),Z4001,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1958,(R Z2589 u122 122)⟩,⟨⟨Z739,Z3577,Z739,Z739⟩,⟨Z1471,Z4118,Z1471,Z1471⟩,Z2152,Z2697⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2891 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z3810,Z954,Z954⟩,Z1705,(R u126 Z2367 126)⟩,⟨⟨Z451,(R (R (R Z3234 u59 59) u61 61) u64 64),Z451,Z451⟩,⟨(R u70 Z1099 70),Z3937,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1846,Z2484⟩,⟨⟨(R Z628 u69 69),Z3439,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1306,Z4024,Z1306,Z1306⟩,(R u71 Z1997 71),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z800 1),Z3625,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1513,Z4150,Z1513,Z1513⟩,(R (R (R u43 Z2194 43) u44 44) u59 59),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z2784 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z3689,Z850,Z850⟩,Z1549,Z2281⟩,⟨⟨(R u71 Z311 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z3862,Z999,Z999⟩,Z1745,Z2396⟩,⟨⟨(R u43 (R u27 Z490 27) 43),(R u126 Z3302 126),(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,⟨(R u71 Z1148 71),Z3963,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1892,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z673 70),Z3505,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1417,Z4054,Z1417,Z1417⟩,(R u57 (R u43 Z2067 43) 57),Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2820,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3724,Z886,Z886⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2309⟩,⟨⟨(R u1 Z376 1),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z3899,Z1035,Z1035⟩,(R Z1794 u107 107),Z2435⟩,⟨⟨Z566,Z3339,Z566,Z566⟩,⟨(R Z1210 u96 96),Z3983,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1926,(R Z2565 u58 58)⟩,⟨⟨Z709,Z3547,Z709,Z709⟩,⟨(R Z1452 u61 61),Z4102,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2122,Z2682⟩⟩,⟨⟨⟨Z187,Z2844,Z187,Z187⟩,⟨Z921,Z3780,Z921,Z921⟩,(R u65 Z1679 65),Z2342⟩,⟨⟨Z424,(R u126 Z3199 126),Z424,Z424⟩,⟨(R u6 Z1071 6),Z3921,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1826,Z2467⟩,⟨⟨(R Z602 u5 5),Z3388,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1263 u91 91),Z4005,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1968 7),Z2594⟩,⟨⟨(R u32 Z751 32),Z3591,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R Z1479 u125 125),Z4133,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2161,Z2704⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2897 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z963,Z3821,Z963,Z963⟩,Z1716,(R u126 Z2372 126)⟩,⟨⟨Z459,Z3247,Z459,Z459⟩,⟨Z1105,Z3941,Z1105,Z1105⟩,Z1850,Z2488⟩,⟨⟨(R u6 Z635 6),Z3446,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1317 u122 122),Z4029,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2003 71),Z2629⟩,⟨⟨(R u1 Z808 1),Z3637,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u126 Z1525 126),Z4157,(R u126 Z1525 126),(R u126 Z1525 126)⟩,Z2262,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 Z2788 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3696,Z860,Z860⟩,Z1575,Z2291⟩,⟨⟨Z315,(R u121 Z2942 121),Z315,Z315⟩,⟨Z1003,Z3868,Z1003,Z1003⟩,Z1749,Z2410⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3318,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨(R u71 Z1155 71),Z3967,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1902 u69 69),Z2537⟩,⟨⟨(R u70 Z679 70),Z3515,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1424 u91 91) u96 96),Z4058,(R (R Z1424 u91 91) u96 96),(R (R Z1424 u91 91) u96 96)⟩,(R u57 (R u43 Z2076 43) 57),Z2661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2829 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z3739,Z895,Z895⟩,(R u1 Z1644 1),(R Z2323 u125 125)⟩,⟨⟨Z391,Z3086,Z391,Z391⟩,⟨Z1043,Z3903,Z1043,Z1043⟩,Z1800,Z2450⟩,⟨⟨Z574,Z3353,Z574,Z574⟩,⟨(R u57 Z1225 57),Z3991,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),Z2570⟩,⟨⟨(R u71 Z721 71),Z3564,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1456,Z4107,Z1456,Z1456⟩,(R (R Z2138 u44 44) u58 58),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2849,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z3786,Z937,Z937⟩,(R u65 Z1685 65),(R u126 Z2358 126)⟩,⟨⟨Z433,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z433,Z433⟩,⟨(R u6 Z1077 6),Z3925,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1833,Z2472⟩,⟨⟨Z610,Z3413,Z610,Z610⟩,⟨(R (R Z1292 u28 28) u58 58),Z4013,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u7 Z1976 7),Z2606⟩,⟨⟨Z772,Z3613,Z772,Z772⟩,⟨(R u32 Z1483 32),Z4139,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R Z2168 u122 122),Z2712⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z2902 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z975 u28 28),Z3830,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1722,(R u43 Z2383 43)⟩,⟨⟨Z468,(R Z3258 u125 125),Z468,Z468⟩,⟨(R u7 Z1118 7),Z3945,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z644 6),Z3470,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1321 u122 122),Z4036,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2013,Z2637⟩,⟨⟨(R u65 Z824 65),Z3645,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1535 27) 32),Z2266,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u126 (R u120 Z2793 120) 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3712,Z872,Z872⟩,(R (R Z1583 u91 91) u96 96),(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3026 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1013,Z3882,Z1013,Z1013⟩,(R u43 Z1757 43),Z2418⟩,⟨⟨Z532,Z3323,Z532,Z532⟩,⟨Z1164,Z3973,Z1164,Z1164⟩,(R u6 Z1912 6),Z2548⟩,⟨⟨(R u7 Z694 7),Z3522,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1434,Z4079,Z1434,Z1434⟩,(R u57 Z2083 57),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2835 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z900 27),Z3759,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1653 1),(R Z2328 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3097,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1053 u69 69),Z3907,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1806,(R Z2459 u64 64)⟩,⟨⟨Z578,Z3375,Z578,Z578⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3997,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1949 70),Z2579⟩,⟨⟨(R u71 Z729 71),Z3570,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1462,Z4114,Z1462,Z1462⟩,Z2144,(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2887 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z949 u91 91),Z3792,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1696,Z2362⟩,⟨⟨Z442,Z3211,Z442,Z442⟩,⟨(R u70 Z1091 70),Z3929,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1839,Z2477⟩,⟨⟨Z619,Z3432,Z619,Z619⟩,⟨Z1296,Z4018,Z1296,Z1296⟩,(R u71 Z1988 71),(R Z2615 u59 59)⟩,⟨⟨(R Z791 u96 96),Z3618,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨(R u32 Z1492 32),Z4144,(R u32 Z1492 32),(R u32 Z1492 32)⟩,(R u43 Z2185 43),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u120 Z2907 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,Z3839,Z979,Z979⟩,Z1730,(R u43 Z2387 43)⟩,⟨⟨Z474,(R Z3263 u125 125),Z474,Z474⟩,⟨(R u7 Z1127 7),Z3951,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1876 u5 5),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z651 6),Z3479,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1339 27),Z4041,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R Z2035 u56 56),Z2642⟩,⟨⟨(R u65 Z832 65),Z3658,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 (R u27 Z1539 27) 32),(R Z2270 u107 107),Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u126 (R u120 Z2781 120) 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3677,Z845,Z845⟩,(R u27 Z1545 27),Z2275⟩,⟨⟨(R u71 Z308 71),(R u57 Z2926 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z994,Z3859,Z994,Z994⟩,Z1742,(R u43 Z2393 43)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3296,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,⟨(R u71 Z1142 71),Z3958,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1886,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z667 70),Z3498,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4049,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u120 Z2054 120),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2817,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3719,Z880,Z880⟩,(R u32 Z1595 32),Z2304⟩,⟨⟨Z368,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z368,Z368⟩,⟨(R Z1027 u5 5),Z3896,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1775,(R Z2431 u107 107)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3333,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u120 Z1193 120),Z3980,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1923 6),Z2560⟩,⟨⟨(R u7 Z703 7),Z3542,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1449,Z4085,Z1449,Z1449⟩,(R u121 Z2109 121),(R u120 Z2679 120)⟩⟩,⟨⟨⟨Z162,(R u120 Z2840 120),Z162,Z162⟩,⟨(R u27 Z909 27),Z3775,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u65 Z1673 65),Z2334⟩,⟨⟨(R u65 Z412 65),(R Z3102 u122 122),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1063 6),Z3916,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1823 u44 44),Z2464⟩,⟨⟨Z596,Z3384,Z596,Z596⟩,⟨(R u121 Z1252 121),Z4002,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1962 7),(R Z2591 u122 122)⟩,⟨⟨(R u32 Z742 32),Z3578,(R u32 Z742 32),(R u32 Z742 32)⟩,⟨(R Z1476 u125 125),Z4120,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2154,Z2700⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2892 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z955,Z3811,Z955,Z955⟩,Z1707,Z2368⟩,⟨⟨Z453,(R (R Z3236 u59 59) u64 64),Z453,Z453⟩,⟨(R u70 Z1100 70),Z3938,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1847,Z2485⟩,⟨⟨(R Z630 u69 69),Z3441,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1307,Z4025,Z1307,Z1307⟩,(R u71 Z1999 71),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z802 1),Z3629,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u126 Z1514 126),Z4152,(R u126 Z1514 126),(R u126 Z1514 126)⟩,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2785,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3690,Z854,Z854⟩,Z1550,Z2283⟩,⟨⟨(R u71 Z312 71),(R u121 Z2936 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,Z3863,Z1000,Z1000⟩,Z1746,Z2398⟩,⟨⟨(R u43 (R u27 Z493 27) 43),(R u126 (R u120 Z3304 120) 126),(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,⟨(R u71 Z1150 71),Z3964,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1895,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z674 70),Z3508,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1421,Z4055,Z1421,Z1421⟩,(R u57 Z2070 57),Z2655⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2821,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3733,Z889,Z889⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2311⟩,⟨⟨(R u1 Z377 1),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z3900,Z1037,Z1037⟩,(R Z1796 u107 107),Z2437⟩,⟨⟨Z567,Z3341,Z567,Z567⟩,⟨Z1216,Z3984,Z1216,Z1216⟩,(R u70 Z1935 70),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3548,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1453 u61 61),Z4104,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2124,Z2683⟩⟩,⟨⟨⟨Z188,Z2845,Z188,Z188⟩,⟨Z925,Z3782,Z925,Z925⟩,(R u65 Z1681 65),(R Z2354 u62 62)⟩,⟨⟨Z425,(R u126 Z3200 126),Z425,Z425⟩,⟨(R u6 Z1073 6),Z3922,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1827,Z2468⟩,⟨⟨(R Z604 u5 5),Z3390,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1269,Z4006,Z1269,Z1269⟩,(R u7 Z1971 7),Z2595⟩,⟨⟨(R u32 Z755 32),Z3593,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨(R Z1480 u125 125),Z4134,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2164 u122 122),Z2706⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2899 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z964,Z3823,Z964,Z964⟩,Z1718,(R u126 Z2374 126)⟩,⟨⟨Z460,Z3255,Z460,Z460⟩,⟨Z1110,Z3942,Z1110,Z1110⟩,Z1851,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3456,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1318 u122 122),Z4031,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2004 71),Z2630⟩,⟨⟨(R u1 Z811 1),Z3641,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u126 Z1526 126),Z4159,(R u126 Z1526 126),(R u126 Z1526 126)⟩,Z2263,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u126 (R u120 Z2790 120) 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3707,Z863,Z863⟩,Z1576,Z2294⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z3875,Z1004,Z1004⟩,(R u43 Z1751 43),Z2411⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3319,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨(R u71 Z1156 71),Z3968,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1904 u69 69),Z2541⟩,⟨⟨Z686,Z3517,Z686,Z686⟩,⟨(R (R Z1426 u91 91) u96 96),Z4060,(R (R Z1426 u91 91) u96 96),(R (R Z1426 u91 91) u96 96)⟩,(R u57 (R u43 Z2078 43) 57),Z2662⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2830 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3746,Z896,Z896⟩,(R u1 Z1647 1),(R Z2325 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3087,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1045,Z3904,Z1045,Z1045⟩,Z1802,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z575,Z3355,Z575,Z575⟩,⟨(R u57 Z1226 57),Z3992,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),Z2571⟩,⟨⟨(R u71 Z723 71),Z3566,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1457,Z4108,Z1457,Z1457⟩,(R (R Z2140 u44 44) u58 58),Z2687⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2850,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z945 u91 91),Z3787,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1687,Z2359⟩,⟨⟨Z434,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z434,Z434⟩,⟨Z1079,Z3926,Z1079,Z1079⟩,Z1836,Z2473⟩,⟨⟨Z613,Z3415,Z613,Z613⟩,⟨(R (R Z1293 u28 28) u58 58),Z4014,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u7 Z1977 7),Z2607⟩,⟨⟨Z778,Z3614,Z778,Z778⟩,⟨(R u32 Z1484 32),Z4140,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R Z2169 u122 122),Z2713⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z2903 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z976 u28 28),Z3833,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1724,Z2384⟩,⟨⟨Z469,(R Z3259 u125 125),Z469,Z469⟩,⟨(R u7 Z1120 7),Z3946,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z647 6),Z3471,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1333 27),Z4037,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z2016,Z2638⟩,⟨⟨(R u65 Z826 65),Z3651,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1536 32),Z2267,(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u126 (R u120 Z2794 120) 126),Z35,Z35⟩,⟨Z873,Z3713,Z873,Z873⟩,(R (R Z1585 u91 91) u96 96),(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3027 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1017,Z3883,Z1017,Z1017⟩,Z1758,Z2422⟩,⟨⟨Z538,Z3325,Z538,Z538⟩,⟨(R u32 Z1165 32),Z3974,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u6 Z1915 6),Z2551⟩,⟨⟨(R u7 Z695 7),Z3524,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1436,Z4081,Z1436,Z1436⟩,(R u121 Z2096 121),Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2836 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z3760,Z902,Z902⟩,(R u1 Z1656 1),Z2329⟩,⟨⟨(R u65 Z405 65),Z3098,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1054 u69 69),Z3908,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1811,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z579,Z3376,Z579,Z579⟩,⟨(R u57 Z1234 57),Z3998,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),Z2583⟩,⟨⟨(R u71 Z730 71),Z3572,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1465,Z4115,Z1465,Z1465⟩,Z2147,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2888 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z950 u91 91),Z3803,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1698,(R u126 Z2363 126)⟩,⟨⟨Z443,Z3231,Z443,Z443⟩,⟨(R u70 Z1093 70),Z3930,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1841,Z2480⟩,⟨⟨Z622,Z3433,Z622,Z622⟩,⟨Z1297,Z4020,Z1297,Z1297⟩,(R u71 Z1991 71),(R Z2616 u59 59)⟩,⟨⟨Z792,Z3619,Z792,Z792⟩,⟨(R u32 Z1493 32),Z4146,(R u32 Z1493 32),(R u32 Z1493 32)⟩,(R u43 Z2188 43),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z2908 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z983,Z3840,Z983,Z983⟩,Z1731,(R u43 Z2388 43)⟩,⟨⟨(R u27 Z477 27),(R u126 Z3291 126),(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1129 7),Z3952,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z653 6),Z3483,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4042,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R u120 Z2043 120),Z2643⟩,⟨⟨(R u65 Z834 65),Z3661,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 (R u27 Z1540 27) 32),(R Z2271 u107 107),Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2782 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3684,Z847,Z847⟩,(R u27 Z1546 27),Z2276⟩,⟨⟨(R u71 Z309 71),(R u57 Z2927 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z995,Z3860,Z995,Z995⟩,Z1743,(R u43 Z2394 43)⟩,⟨⟨(R u27 Z486 27),(R u120 Z3298 120),(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1144 71),Z3961,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1889,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z668 70),Z3500,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1415,Z4051,Z1415,Z1415⟩,Z2059,Z2649⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2818,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3721,Z882,Z882⟩,(R u32 (R Z1608 u28 28) 32),Z2306⟩,⟨⟨(R u1 Z370 1),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z3897,Z1032,Z1032⟩,Z1778,(R Z2433 u107 107)⟩,⟨⟨Z561,Z3335,Z561,Z561⟩,⟨(R u120 Z1196 120),Z3981,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1924 6),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3545,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1450 u61 61),Z4087,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2112 u107 107),(R u120 Z2680 120)⟩⟩,⟨⟨⟨Z163,(R u120 Z2841 120),Z163,Z163⟩,⟨(R u27 Z913 27),Z3776,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1675 65),Z2336⟩,⟨⟨Z417,(R Z3104 u122 122),Z417,Z417⟩,⟨(R u6 Z1067 6),Z3917,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1824 u44 44),Z2465⟩,⟨⟨Z599,Z3385,Z599,Z599⟩,⟨(R u121 Z1260 121),Z4003,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1965 7),(R Z2592 u122 122)⟩,⟨⟨(R u32 Z745 32),Z3579,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R Z1477 u125 125),Z4122,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2156,Z2701⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2894 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z957,Z3816,Z957,Z957⟩,Z1710,(R u126 Z2369 126)⟩,⟨⟨Z454,(R (R Z3237 u59 59) u61 61),Z454,Z454⟩,⟨(R u70 Z1102 70),Z3939,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1848,Z2486⟩,⟨⟨(R Z631 u69 69),Z3443,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1309,Z4026,Z1309,Z1309⟩,(R u71 Z2000 71),Z2623⟩,⟨⟨(R u1 Z804 1),Z3632,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u126 Z1516 126),Z4153,(R u126 Z1516 126),(R u126 Z1516 126)⟩,Z2260,Z2732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3691,Z856,Z856⟩,(R u27 Z1552 27),Z2285⟩,⟨⟨(R u71 Z313 71),(R u121 Z2937 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,Z3864,Z1001,Z1001⟩,Z1747,(R u43 Z2399 43)⟩,⟨⟨Z501,(R u120 Z3307 120),Z501,Z501⟩,⟨(R u71 Z1152 71),Z3965,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1900 u69 69),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z676 70),Z3509,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1422 u91 91) u96 96),Z4056,(R (R Z1422 u91 91) u96 96),(R (R Z1422 u91 91) u96 96)⟩,(R u57 Z2072 57),Z2656⟩⟩,⟨⟨⟨Z88,Z2823,Z88,Z88⟩,⟨Z892,Z3735,Z892,Z892⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2313⟩,⟨⟨(R u1 Z379 1),Z3083,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,Z3901,Z1039,Z1039⟩,(R Z1798 u107 107),Z2439⟩,⟨⟨Z568,Z3351,Z568,Z568⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3987,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1938 70),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3550,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1454 u61 61),Z4105,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2126,(R u120 Z2684 120)⟩⟩,⟨⟨⟨Z189,Z2846,Z189,Z189⟩,⟨Z928,Z3783,Z928,Z928⟩,(R u65 Z1682 65),Z2356⟩,⟨⟨Z428,(R u126 Z3204 126),Z428,Z428⟩,⟨(R u6 Z1074 6),Z3923,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1828,Z2469⟩,⟨⟨Z607,Z3410,Z607,Z607⟩,⟨Z1286,Z4009,Z1286,Z1286⟩,(R u7 Z1973 7),Z2598⟩,⟨⟨(R u32 Z758 32),Z3596,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1481,Z4135,Z1481,Z1481⟩,(R Z2166 u122 122),Z2707⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2900 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z972 u28 28),Z3824,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1720,Z2377⟩,⟨⟨Z463,Z3256,Z463,Z463⟩,⟨(R u7 Z1113 7),Z3943,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1852,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z641 6),Z3462,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1319 u122 122),Z4032,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2005,Z2632⟩,⟨⟨Z814,Z3642,Z814,Z814⟩,⟨(R Z1528 u96 96),Z4161,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2264,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2791 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3708,Z866,Z866⟩,(R (R Z1581 u91 91) u96 96),(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2944 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1005,Z3880,Z1005,Z1005⟩,Z1752,Z2412⟩,⟨⟨Z527,Z3320,Z527,Z527⟩,⟨Z1158,Z3969,Z1158,Z1158⟩,Z1905,Z2542⟩,⟨⟨(R u7 Z688 7),Z3519,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1428,Z4062,Z1428,Z1428⟩,(R u57 (R u43 Z2080 43) 57),Z2663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2833 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z3756,Z897,Z897⟩,(R u1 Z1649 1),(R Z2326 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3088,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1048,Z3905,Z1048,Z1048⟩,Z1803,(R Z2457 u44 44)⟩,⟨⟨Z576,Z3372,Z576,Z576⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3993,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1946 70),Z2573⟩,⟨⟨(R u71 Z726 71),Z3568,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1459,Z4110,Z1459,Z1459⟩,(R (R Z2141 u44 44) u58 58),Z2688⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2858,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z3789,Z947,Z947⟩,Z1693,Z2360⟩,⟨⟨Z437,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z437,Z437⟩,⟨(R u70 Z1086 70),Z3927,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1837,Z2474⟩,⟨⟨Z616,Z3417,Z616,Z616⟩,⟨(R Z1294 u58 58),Z4015,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),Z2610⟩,⟨⟨(R Z786 u96 96),Z3615,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1486,Z4141,Z1486,Z1486⟩,(R u43 Z2181 43),Z2716⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z2905 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z977 u28 28),Z3835,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1725,Z2385⟩,⟨⟨Z472,(R Z3260 u125 125),Z472,Z472⟩,⟨(R u7 Z1122 7),Z3947,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z648 6),Z3472,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1334 27),Z4039,(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z2022,Z2640⟩,⟨⟨(R u65 Z828 65),Z3652,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1537 32),Z2268,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u126 Z2796 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3715,Z875,Z875⟩,(R Z1586 u91 91),(R Z2301 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3036 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1019,Z3884,Z1019,Z1019⟩,(R u43 Z1760 43),Z2424⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3327,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u32 Z1168 32),Z3977,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1918 6),Z2553⟩,⟨⟨(R u7 Z697 7),Z3530,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1440,Z4082,Z1440,Z1440⟩,(R u121 Z2098 121),Z2676⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2837 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z903 27),Z3762,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1659 1),Z2330⟩,⟨⟨(R u65 Z408 65),(R Z3099 u122 122),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1056 u69 69),Z3911,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1812,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z580,Z3378,Z580,Z580⟩,⟨(R u57 Z1235 57),Z3999,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),Z2586⟩,⟨⟨(R u71 Z732 71),Z3574,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1466,Z4116,Z1466,Z1466⟩,Z2148,(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2889 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3805,Z951,Z951⟩,Z1701,(R u126 Z2365 126)⟩,⟨⟨Z446,(R (R (R Z3232 u59 59) u61 61) u64 64),Z446,Z446⟩,⟨(R u70 Z1095 70),Z3933,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1842,Z2482⟩,⟨⟨Z625,Z3434,Z625,Z625⟩,⟨Z1301,Z4021,Z1301,Z1301⟩,(R u71 Z1993 71),Z2617⟩,⟨⟨(R u1 Z795 1),Z3620,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1506 u62 62),Z4147,(R Z1506 u62 62),(R Z1506 u62 62)⟩,(R (R (R u43 Z2191 43) u44 44) u59 59),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u120 Z2909 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z985,Z3841,Z985,Z985⟩,Z1733,(R u43 Z2389 43)⟩,⟨⟨(R u43 Z478 43),(R u126 (R u120 Z3292 120) 126),(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u7 Z1130 7),Z3955,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1881,Z2511⟩,⟨⟨Z656,Z3488,Z656,Z656⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z4043,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,(R u120 Z2045 120),Z2644⟩,⟨⟨(R u65 Z835 65),Z3663,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2272 u107 107),(R (R Z2777 u56 56) u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115163 ok2115163)
