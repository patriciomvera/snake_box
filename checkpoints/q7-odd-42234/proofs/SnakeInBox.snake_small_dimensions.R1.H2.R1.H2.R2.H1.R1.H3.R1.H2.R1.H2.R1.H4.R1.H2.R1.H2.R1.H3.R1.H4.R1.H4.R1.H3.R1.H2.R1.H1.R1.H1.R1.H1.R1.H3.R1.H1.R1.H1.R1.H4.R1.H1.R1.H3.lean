import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2477863 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98966247473176) (lf 155653) (lf 155653)) (lf 4094009387) (lf 941365585509941392) (lf 3293453)) (node (node (lf 139273) (lf 15301640282) (lf 139273) (lf 139273)) (lf 101167352037526) (lf 8302034753247350751392) (lf 3506491)) (node (lf 50031738740763) (lf 34638576148527) (lf 130857655943338) (lf 3285391)) (node (lf 2886000675) (lf 128107132035271) (lf 811059) (lf 15436128358))) (node (node (node (lf 1351813) (lf 12080300084) (lf 1351813) (lf 1351813)) (lf 7449468967) (lf 16711950553) (lf 3277079)) (node (node (lf 29139004497941) (lf 139653278580836) (lf 29139004497941) (lf 29139004497941)) (lf 11584825526706189451290) (lf 1603340847750594596) (lf 3227973)) (node (lf 6241361941) (lf 1144019321196298398) (lf 68726792429645) (lf 3375481)) (node (lf 99517413499043) (lf 15705145547) (lf 208915598639164) (lf 12483354682))) (node (node (node (lf 237585) (lf 128655075131446) (lf 237585) (lf 237585)) (lf 3959873587) (lf 1558297154224209946) (lf 3227941)) (node (lf 47832447049751) (lf 68723570860085) (lf 1612349146651181094) (lf 3342673)) (node (lf 2080595991) (lf 55530505150531) (lf 7449960527) (lf 3383707)) (node (lf 56628540203047) (lf 14027432133) (lf 17114718399) (lf 16912449543))) (node (node (node (lf 385041) (lf 15034024008) (lf 385041) (lf 385041)) (lf 103366442524836) (lf 69825364451359) (lf 3457327)) (node (lf 84122774184073) (lf 139100905971869) (lf 136355080093896) (lf 3375461)) (node (lf 8191210140627843104918) (lf 127007486189767) (lf 131407411994799) (lf 12080685108)) (node (lf 1400875) (lf 14027448519) (lf 3227907) (lf 737297)))) (node (node (node (node (lf 548899) (lf 10201251864) (lf 548899) (lf 548899)) (lf 7315365933) (lf 1777813) (lf 3244303)) (node (node (lf 1319057) (lf 16912449626) (lf 1319057) (lf 1319057)) (lf 136901614297241) (lf 6778806307) (lf 3277119)) (node (lf 102815008792731) (lf 69823216672815) (lf 7315742797) (lf 3408241)) (node (lf 11476967587) (lf 7969930299079227113608) (lf 3080313) (lf 16644087928))) (node (node (node (lf 188423) (lf 126455917625396) (lf 188423) (lf 188423)) (lf 11745452199) (lf 16711884953) (lf 3522841)) (node (node (lf 10537345173) (lf 139653412798566) (lf 10537345173) (lf 10537345173)) (lf 105015911211163) (lf 130307766132901) (lf 3408201)) (node (lf 12684861595) (lf 21475344444) (lf 130307900350669) (lf 3473785)) (node (lf 810742502000967812) (lf 5167996997) (lf 16980484285) (lf 1106006))) (node (node (node (lf 9887797121271134814212) (lf 109963645616186) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959840787) (lf 1567303803656044572) (lf 3309863)) (node (lf 100615985504407) (lf 8389107765) (lf 128108608413863) (lf 3473751)) (node (lf 6375596055) (lf 13758963909) (lf 7449927727) (lf 3539327)) (node (lf 127005875298467) (lf 8707854109071898132676) (lf 17114833121) (lf 10200743953))) (node (node (node (lf 9961593105864873607174) (lf 136352864600136) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499191) (lf 12913288357382577569822) (lf 3424565)) (node (lf 88520954912905) (lf 1135011022429847708) (lf 59930565173291) (lf 3539301)) (node (lf 2214830105) (lf 1646665) (lf 140203773452463) (lf 12483338298)) (node (lf 10994736881380318601250) (lf 14966972619) (lf 3449251) (lf 15301640209)))) (node (node (node (node (lf 10872733828) (lf 126454038577176) (lf 10872733828) (lf 10872733828)) (lf 15906218155) (lf 120960776175764) (lf 3424531)) (node (node (lf 1812111379) (lf 15705309290) (lf 1812111379) (lf 1812111379)) (lf 136351858475160) (lf 7181459523) (lf 3375425)) (node (lf 1286173) (lf 105015911309471) (lf 59930565189677) (lf 3506545)) (node (lf 3557072931) (lf 8560262142083443753096) (lf 16712016089) (lf 17046741118))) (node (node (node (lf 1237127) (lf 139650057355316) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 136903761928345) (lf 3277083)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 104466155389082) (lf 129757943210148) (lf 3539273)) (node (lf 12684861589) (lf 21475328032) (lf 139104127590605) (lf 3219847)) (node (lf 3154436131) (lf 6241787981) (lf 69826438225983) (lf 15301640199))) (node (node (node (lf 1286277) (lf 125356808634426) (lf 1286277) (lf 1286277)) (lf 1387141674136125476) (lf 16980353229) (lf 3457321)) (node (lf 18143619768341) (lf 68723570810909) (lf 1071984270166769830) (lf 3391835)) (node (lf 10805829783) (lf 1026932878649892996) (lf 61030076833839) (lf 1106053)) (node (lf 1035927981061849222) (lf 6376005711) (lf 17047716088) (lf 12214255633))) (node (node (node (lf 1302663) (lf 1835094) (lf 1302663) (lf 1302663)) (lf 34638307581975) (lf 123160269275294) (lf 3408183)) (node (lf 7969714099905612644488) (lf 4228341807) (lf 13355938164705535475754) (lf 3457383)) (node (lf 725166411895472272) (lf 44535120437257) (lf 1144045712696787118) (lf 1089622)) (node (lf 102816082649251) (lf 16040845519) (lf 3383707) (lf 15704342545)))) (node (node (node (node (lf 303109) (lf 139648178307096) (lf 303109) (lf 303109)) (lf 3154468903) (lf 188022327394326) (lf 3227925)) (node (node (lf 10109040946669330530323) (lf 126459138850916) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 34638576115755) (lf 59930162520101) (lf 3522881)) (node (lf 2214830101) (lf 140200551833775) (lf 7315693645) (lf 3424627)) (node (lf 6778363941) (lf 58829979607107) (lf 2072701) (lf 10201653272))) (node (node (node (lf 4899151881) (lf 12214550582) (lf 4899151881) (lf 4899151881)) (lf 3691421747) (lf 51133398212635) (lf 3211553)) (node (lf 47832447000599) (lf 4094124061) (lf 61029808365639) (lf 3359055)) (node (lf 2214846491) (lf 5033746499) (lf 1135037413527748780) (lf 3441021)) (node (lf 6912598055) (lf 14027432139) (lf 1720444884026638398) (lf 15704342535))) (node (node (node (lf 1679517) (lf 138550948364346) (lf 1679517) (lf 1679517)) (lf 103916265447589) (lf 52232909938767) (lf 3195179)) (node (lf 1261025489527685140) (lf 139100906021045) (lf 136904835915977) (lf 3318163)) (node (lf 14966579355) (lf 56630687899719) (lf 69826438291503) (lf 1187973)) (node (lf 162730271342600) (lf 7449731143) (lf 3162371) (lf 13422362641))) (node (node (node (lf 1695903) (lf 16643981398) (lf 1695903) (lf 1695903)) (lf 1396149973036613654) (lf 15101321433) (lf 3522871)) (node (lf 1269787) (lf 4228309023) (lf 131407546245291) (lf 3457387)) (node (lf 2617548835) (lf 1477224663142154248) (lf 24696963180) (lf 1835141)) (node (lf 837765199746654370) (lf 5436448841) (lf 3178765) (lf 16912449553))))) (node (node (node (node (node (lf 286725) (lf 100065759117336) (lf 286725) (lf 286725)) (lf 7315234859) (lf 1008921229322190992) (lf 3326221)) (node (node (lf 270353) (lf 15435874394) (lf 270353) (lf 270353)) (lf 104465886920854) (lf 6913040483) (lf 3522875)) (node (lf 50031738707987) (lf 34638576148511) (lf 1941613) (lf 3309935)) (node (lf 3422871587) (lf 128107668906183) (lf 24831082546) (lf 15704342533))) (node (node (node (lf 1613957) (lf 12080332852) (lf 1613957) (lf 1613957)) (lf 7449600047) (lf 15101272217) (lf 3408153)) (node (node (lf 10182728842672787832836) (lf 128658296356966) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11584834533905444192282) (lf 1603336999258325028) (lf 3342661)) (node (lf 6241624093) (lf 1144019321196232862) (lf 68726792429613) (lf 3408249)) (node (lf 125905692565667) (lf 15705161931) (lf 1711436585126035516) (lf 13422362631))) (node (node (node (lf 368657) (lf 136351656640566) (lf 368657) (lf 368657)) (lf 3691405347) (lf 1810525) (lf 3309861)) (node (lf 84022336846697872777953286) (lf 68723570860077) (lf 1612345298024710182) (lf 3359063)) (node (lf 4228112411) (lf 55530505183301) (lf 7449960495) (lf 3408255)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 17114587327) (lf 16912539772))) (node (node (node (lf 647185) (lf 125357748158536) (lf 647185) (lf 647185)) (lf 103366442524820) (lf 69825364418639) (lf 3309875)) (node (lf 101715094462613) (lf 851282596235411612) (lf 136355080077512) (lf 3391845)) (node (lf 1318945) (lf 113263121064070) (lf 140203773485263) (lf 12214255621)) (node (lf 58827831894059) (lf 14966989007) (lf 3260675) (lf 1187930)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201284632) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11068532865973856059428) (lf 1810629) (lf 3260687)) (node (node (lf 1450129) (lf 17046683738) (lf 1450129) (lf 1450129)) (lf 136901614280857) (lf 7181492323) (lf 3309887)) (node (lf 10604478619) (lf 69823216672799) (lf 7315742765) (lf 3441009)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 3080313) (lf 16912449541))) (node (node (node (lf 319495) (lf 128654940913716) (lf 319495) (lf 319495)) (lf 12819226795) (lf 136904298930377) (lf 3162395)) (node (node (lf 12147957909) (lf 136355146301546) (lf 12147957909) (lf 12147957909)) (lf 104466222637226) (lf 128108474179749) (lf 3424585)) (node (lf 14832345243) (lf 175926021685280) (lf 130307900350637) (lf 3506553)) (node (lf 1026915284114751620) (lf 6241755211) (lf 16980353213) (lf 1106010))) (node (node (node (lf 1286289) (lf 12482953274) (lf 1286289) (lf 1286289)) (lf 92484965266054652776169490) (lf 15101305037) (lf 3375401)) (node (lf 86871620378758) (lf 8389107757) (lf 130857454854342) (lf 3490135)) (node (lf 6375858207) (lf 125907840344261) (lf 8523735119) (lf 57349)) (node (lf 127005875364007) (lf 1695823) (lf 17114800353) (lf 10201735192))) (node (node (node (lf 1302673) (lf 138551887888456) (lf 1302673) (lf 1302673)) (lf 34638307680295) (lf 140202833862863) (lf 3506485)) (node (lf 101715631349909) (lf 1135011022027194524) (lf 61030076801099) (lf 3359079)) (node (lf 10625473221738958618640) (lf 44535120453701) (lf 1144045712696983758) (lf 13422362629)) (node (lf 102815948431523) (lf 16040714443) (lf 3482023) (lf 15302008932)))) (node (node (node (node (lf 1089541) (lf 128653061865496) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 52232641372183) (lf 3490067)) (node (node (lf 3422724115) (lf 16644833400) (lf 3422724115) (lf 3422724115)) (lf 136351858458776) (lf 7181459491) (lf 3408193)) (node (lf 2214830107) (lf 140200551866551) (lf 68726792478797) (lf 3539313)) (node (lf 6778298403) (lf 1663051) (lf 16712016057) (lf 1187847))) (node (node (node (lf 1368199) (lf 102266795671606) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 1117015867454455960) (lf 3408159)) (node (node (lf 30238247673875) (lf 139654620758136) (lf 30238247673875) (lf 30238247673875)) (lf 1548349) (lf 127558718357668) (lf 3162443)) (node (lf 14832607389) (lf 4765294659) (lf 139104127590573) (lf 3375485)) (node (lf 3691307043) (lf 7315529805) (lf 210015244632158) (lf 15301927012))) (node (node (node (lf 1417349) (lf 126456320278586) (lf 1417349) (lf 1417349)) (lf 1387141674136125460) (lf 16980353181) (lf 3506473)) (node (lf 13745439023113) (lf 95509714816837451367415836) (lf 130857387475110) (lf 3440987)) (node (lf 12819112095) (lf 1630279) (lf 69826438324303) (lf 139269)) (node (lf 1035927981531652230) (lf 7449747535) (lf 17047716064) (lf 12215001142))) (node (node (node (lf 1433735) (lf 15301640278) (lf 1433735) (lf 1433735)) (lf 1396149973036711974) (lf 139653010940062) (lf 3424567)) (node (lf 7969822186296669536392) (lf 4228341791) (lf 13355938164705535279146) (lf 3359083)) (node (lf 1008894837821505680) (lf 1477224663142154308) (lf 1144045712428351662) (lf 737285)) (node (lf 129204361715875) (lf 8781650092566125297862) (lf 3178761) (lf 15704662122)))) (node (node (node (node (lf 565253) (lf 100067638165556) (lf 565253) (lf 565253)) (lf 4228243499) (lf 1540282755446259734) (lf 3277077)) (node (node (lf 1220629) (lf 128658162139236) (lf 1220629) (lf 1220629)) (lf 11584834534455804051498) (lf 55531981545509) (lf 3547567)) (node (lf 4093911069) (lf 140200551833759) (lf 7315693613) (lf 3473779)) (node (lf 6778429477) (lf 12175256455500821782594) (lf 68726792364093) (lf 12080021511))) (node (node (node (lf 79791760533807327459983364) (lf 15033876534) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3959857203) (lf 1558297154291458122) (lf 3277089)) (node (lf 30238650327059) (lf 8389107771) (lf 61029808365607) (lf 3440975)) (node (lf 2214846487) (lf 6644359235) (lf 1957999) (lf 3473789)) (node (lf 6912663591) (lf 13758980293) (lf 1720444884026638398) (lf 15704580202))) (node (node (node (lf 1679533) (lf 139650460008506) (lf 1679533) (lf 1679533)) (lf 103916265447573) (lf 69825364451415) (lf 3309867)) (node (lf 1261021641035644936) (lf 139100906021037) (lf 136904835899593) (lf 3342687)) (node (lf 12819095703) (lf 56630687883331) (lf 110621361574202983892762670) (lf 10200743941)) (node (lf 162730271342600) (lf 7449862223) (lf 3187075) (lf 13422960712))) (node (node (node (lf 1695919) (lf 16912449622) (lf 1695919) (lf 1695919)) (lf 105015777091751) (lf 15101321425) (lf 3359035)) (node (lf 50029725442067) (lf 8523341879) (lf 130857723322570) (lf 3309933)) (node (lf 2885984291) (lf 1477224663142137864) (lf 202317522370640) (lf 15301640197)) (node (lf 1053937981860438178) (lf 12396576851988690042896) (lf 3195149) (lf 16912621692))))) (node (node (node (node (node (lf 548869) (lf 102264782405656) (lf 548869) (lf 548869)) (lf 4094009381) (lf 1008921229187940496) (lf 3162383)) (node (node (lf 663569) (lf 15704342618) (lf 663569) (lf 663569)) (lf 101717107974297) (lf 7181475939) (lf 3277117)) (node (lf 10404224882845128286226) (lf 69823216705591) (lf 7315742821) (lf 3342703)) (node (lf 6644129827) (lf 128106595131529) (lf 2039929) (lf 15704563818))) (node (node (node (lf 1105927) (lf 15033860148) (lf 1105927) (lf 1105927)) (lf 11142328850567594852390) (lf 16711885001) (lf 3424537)) (node (node (lf 10182836931262867980292) (lf 136354877866086) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 105016045559979) (lf 1603340847750348836) (lf 3162439)) (node (lf 10805813403) (lf 1144019320927797406) (lf 110016824868412175078228012) (lf 3424633)) (node (lf 125906229436579) (lf 1679437) (lf 1711436585126035516) (lf 13422878792))) (node (node (node (lf 630801) (lf 138550679928886) (lf 630801) (lf 630801)) (lf 3691405331) (lf 68725718605901) (lf 3211559)) (node (lf 84023517438318590189256710) (lf 4094074925) (lf 1612349146650951718) (lf 3408215)) (node (lf 6375596059) (lf 11953832472922519257092) (lf 8523735143) (lf 3441023)) (node (lf 100617059360931) (lf 15906480325) (lf 140203706269886) (lf 17046683655))) (node (node (node (lf 385055) (lf 126457259802696) (lf 385055) (lf 385055)) (lf 101167217803412) (lf 69825364418591) (lf 3375413)) (node (lf 101715631349911) (lf 1135011022429913260) (lf 1925227) (lf 3424613)) (node (lf 2214846493) (lf 126457260597382) (lf 140203773485231) (lf 12214902838)) (node (lf 10994520702001000833058) (lf 16040730831) (lf 3350935) (lf 1835025)))) (node (node (node (node (lf 1335429) (lf 15033630744) (lf 1335429) (lf 1335429)) (lf 11611234469) (lf 1810581) (lf 3293455)) (node (node (lf 1712273) (lf 15302656100) (lf 1712273) (lf 1712273)) (lf 101717040857240) (lf 6913024067) (lf 3326271)) (node (lf 12483526811) (lf 96114251522628260181950494) (lf 68726792478821) (lf 3457393)) (node (lf 93469629776035) (lf 8560262138234951729288) (lf 3080313) (lf 16912523388))) (node (node (node (lf 581639) (lf 136351522422836) (lf 581639) (lf 581639)) (lf 16040452267) (lf 123709622395033) (lf 3195163)) (node (node (lf 12147990677) (lf 138554169589866) (lf 12147990677) (lf 12147990677)) (lf 104466222637210) (lf 130307497435301) (lf 3457353)) (node (lf 12684894365) (lf 175926021685280) (lf 139104127639757) (lf 3539321)) (node (lf 1026919682631049348) (lf 7315497035) (lf 139104060407996) (lf 1835015))) (node (node (node (lf 1417361) (lf 12482986042) (lf 1417361) (lf 1417361)) (lf 1482805) (lf 16980386013) (lf 3408169)) (node (lf 100066162565254) (lf 8389107741) (lf 130857454854310) (lf 3539287)) (node (lf 86441664369572614550798358) (lf 15369576645) (lf 8523735087) (lf 1105925)) (node (lf 819750800901554310) (lf 5436465227) (lf 16980582625) (lf 12080021521))) (node (node (node (lf 1433745) (lf 139651399532616) (lf 1433745) (lf 1433745)) (lf 34638307680279) (lf 140202833862815) (lf 3522869)) (node (lf 101715094446217) (lf 1564735) (lf 61030076801067) (lf 3408231)) (node (lf 123705863954589) (lf 40136939708425) (lf 1144045712696983726) (lf 13422862408)) (node (lf 129204227498147) (lf 14966972615) (lf 3514795) (lf 15435874321)))) (node (node (node (node (lf 73733) (lf 136349643374616) (lf 73733) (lf 73733)) (lf 15906218149) (lf 188022797295686) (lf 3178773)) (node (node (lf 1812127763) (lf 16913268860) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 106993846205060452603936802) (lf 3440961)) (node (lf 1946378261) (lf 140200551866543) (lf 68726792478765) (lf 3359091)) (node (lf 55528894275619) (lf 58829979623499) (lf 16711884985) (lf 1105937))) (node (node (node (lf 1630343) (lf 109963377180726) (lf 1630343) (lf 1630343)) (lf 8781505959783715651750) (lf 52233044189259) (lf 3522847)) (node (node (lf 47830433718291) (lf 139654889193596) (lf 47830433718291) (lf 47830433718291)) (lf 4094124085) (lf 129757741613220) (lf 3195211)) (node (lf 8117414157133615939732) (lf 5033730115) (lf 1067481769849749676) (lf 3391869)) (node (lf 6912532515) (lf 6241755205) (lf 210015244632126) (lf 15435874311))) (node (node (node (lf 1679493) (lf 128655343566906) (lf 1679493) (lf 1679493)) (lf 1387137825643986964) (lf 1135030266232406172) (lf 3522857)) (node (lf 18143619768329) (lf 103916399665325) (lf 136904835916005) (lf 3490139)) (node (lf 10671579287) (lf 47833655337027) (lf 69826438324271) (lf 1187845)) (node (lf 162730271342600) (lf 5302214727) (lf 17047683296) (lf 12482723857))) (node (node (node (lf 1695879) (lf 15435874390) (lf 1695879) (lf 1695879)) (lf 1396149973036711958) (lf 139652943691934) (lf 3473719)) (node (lf 7969822190145161576584) (lf 8523341883) (lf 13355929156955920744490) (lf 3391851)) (node (lf 1008894837821472912) (lf 12101424440460528091144) (lf 7449976913) (lf 1089626)) (node (lf 129205167055019) (lf 1712209) (lf 3211529) (lf 16643981329)))) (node (node (node (node (lf 1122437) (lf 102266661453876) (lf 1122437) (lf 1122437)) (lf 7449468971) (lf 1540282755446259734) (lf 3211543)) (node (node (lf 29138736029715) (lf 136354743648356) (lf 29138736029715) (lf 29138736029715)) (lf 11584834534455804051482) (lf 59930162274341) (lf 3178821)) (node (lf 6241394717) (lf 860289795624386718) (lf 8389501005) (lf 3539315)) (node (lf 55528894341157) (lf 12175328513094859710530) (lf 208915598770268) (lf 12080701492))) (node (node (node (lf 684626317392527492) (lf 125356540198966) (lf 684626317392527492) (lf 684626317392527492)) (lf 3557187619) (lf 1558297154291458074) (lf 3178789)) (node (lf 47830836371475) (lf 33539064504365) (lf 61029808136231) (lf 3178833)) (node (lf 4228128799) (lf 1613893) (lf 7449960551) (lf 3539325)) (node (lf 56628003266595) (lf 14832738507) (lf 1720444884026638398) (lf 16643981319))) (node (node (node (lf 918828892453732484) (lf 13422477384) (lf 918828892453732484) (lf 918828892453732484)) (lf 101716973625493) (lf 52232909938719) (lf 3522861)) (node (lf 1261025489527685128) (lf 139100906021021) (lf 136355080093924) (lf 3514795)) (node (lf 14966579351) (lf 56630687948871) (lf 140203773485287) (lf 10201636888)) (node (lf 19864535048) (lf 100949364644900102929465414) (lf 3195139) (lf 704529))) (node (node (node (lf 927837191354318982) (lf 17046683734) (lf 927837191354318982) (lf 927837191354318982)) (lf 104465954168998) (lf 15101305041) (lf 3391803)) (node (lf 50031738724379) (lf 8523341871) (lf 130857723322538) (lf 3342701)) (node (lf 3422855203) (lf 128106595147973) (lf 24696963152) (lf 15301910628)) (node (lf 1053944579064430763) (lf 123709085573321) (lf 3244301) (lf 17046683665))))) (node (node (node (node (node (lf 286739) (lf 109961363914776) (lf 286739) (lf 286739)) (lf 7315234853) (lf 1777861) (lf 3211535)) (node (node (lf 1187977) (lf 16643981402) (lf 1187977) (lf 1187977)) (lf 136901614297269) (lf 6778806339) (lf 3162431)) (node (lf 10404368998033204142098) (lf 69823216705583) (lf 8389501035) (lf 3375473)) (node (lf 11208532131) (lf 8560262142083443769540) (lf 3080313) (lf 16643981317))) (node (node (node (lf 73735) (lf 125356405981236) (lf 73735) (lf 73735)) (lf 16040468655) (lf 14564270233) (lf 3490073)) (node (node (lf 99516339658901) (lf 138553901154406) (lf 99516339658901) (lf 99516339658901)) (lf 103916399583387) (lf 130307766132933) (lf 3342663)) (node (lf 10537361557) (lf 4228358177) (lf 139104127639781) (lf 3449251)) (node (lf 125906229502117) (lf 5436448843) (lf 16980484317) (lf 704519))) (node (node (node (lf 237573) (lf 139650191573046) (lf 237573) (lf 237573)) (lf 3959840803) (lf 68725718605853) (lf 3227943)) (node (lf 84023517546408279781031942) (lf 4094074909) (lf 131407277777063) (lf 3424599)) (node (lf 4228112407) (lf 11953940561512599404548) (lf 7449927759) (lf 3473791)) (node (lf 127005338427555) (lf 15906611405) (lf 17114833145) (lf 17046757502))) (node (node (node (lf 647199) (lf 128656283091016) (lf 647199) (lf 647199)) (lf 103366241058964) (lf 12913148743045081579550) (lf 3391797)) (node (lf 119309428007063) (lf 1135011022429913244) (lf 59930565173323) (lf 3457381)) (node (lf 2214846489) (lf 126457663250566) (lf 140203773452495) (lf 12482723845)) (node (lf 10994736874783114616866) (lf 13893198023) (lf 3416479) (lf 1835153)))) (node (node (node (node (lf 1335431) (lf 125354526933016) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 1613973) (lf 3326223)) (node (node (lf 1543675923) (lf 15436873830) (lf 1543675923) (lf 1543675923)) (lf 136351858475188) (lf 6913024035) (lf 3350935)) (node (lf 12483543195) (lf 105015911309487) (lf 59930565189709) (lf 3482023)) (node (lf 1351717) (lf 8560262142083443769480) (lf 3080313) (lf 17046683653))) (node (node (node (lf 1122439) (lf 138550545711156) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 136904298930329) (lf 3244315)) (node (node (lf 810733705035423876) (lf 139653681234026) (lf 810733705035423876) (lf 810733705035423876)) (lf 103366643761306) (lf 129757943210180) (lf 3490121)) (node (lf 14832378013) (lf 21475344416) (lf 139104127639725) (lf 3187075)) (node (lf 1368103) (lf 5436448837) (lf 2089087) (lf 1835143))) (node (node (node (lf 1679505) (lf 15033909306) (lf 1679505) (lf 1679505)) (lf 33538661834789) (lf 15101304989) (lf 3424553)) (node (lf 1253401) (lf 68723570810925) (lf 127558852591782) (lf 3359067)) (node (lf 10805829787) (lf 15369609413) (lf 69826438324327) (lf 1089543)) (node (lf 1035923583015338118) (lf 5436465223) (lf 139654890193120) (lf 12080783412))) (node (node (node (lf 1695889) (lf 737366) (lf 1695889) (lf 1695889)) (lf 30239992635415) (lf 139653010940110) (lf 3359031)) (node (lf 119309428007061) (lf 4228341815) (lf 13355938164705535475786) (lf 3424615)) (node (lf 123705863938201) (lf 44535120453641) (lf 1076488969238724782) (lf 704517)) (node (lf 129205167038635) (lf 16040714439) (lf 3547567) (lf 15436226662)))) (node (node (node (node (lf 172037) (lf 138548666662936) (lf 172037) (lf 172037)) (lf 15906349229) (lf 188022797295638) (lf 3195157)) (node (node (lf 3422740499) (lf 17047486590) (lf 3422740499) (lf 3422740499)) (lf 34638710399003) (lf 1876069) (lf 3473729)) (node (lf 6241361947) (lf 140200551866527) (lf 8389501029) (lf 3391859)) (node (lf 3557138469) (lf 58829979639883) (lf 136904768684216) (lf 1187975))) (node (node (node (lf 1122313) (lf 12214517814) (lf 1122313) (lf 1122313)) (lf 97318457409680) (lf 52233044189211) (lf 3178785)) (node (lf 47830836387863) (lf 4094124077) (lf 1892455) (lf 3342667)) (node (lf 1302559) (lf 6644342851) (lf 1135037413930401964) (lf 3416479)) (node (lf 3691372583) (lf 7315628109) (lf 210015244501054) (lf 15436144742))) (node (node (node (lf 1417373) (lf 136351925076026) (lf 1417373) (lf 1417373)) (lf 1387141674136010772) (lf 1826911) (lf 3162411)) (node (lf 18143619751945) (lf 103916399665309) (lf 128108608659657) (lf 3277149)) (node (lf 12819095707) (lf 47834058006599) (lf 69826438291535) (lf 1089553)) (node (lf 19864535076) (lf 6375989319) (lf 16913465568) (lf 12483436602))) (node (node (node (lf 1433759) (lf 15704342614) (lf 1433759) (lf 1433759)) (lf 1396146124410372118) (lf 15101321437) (lf 3506487)) (node (lf 7969822190145161560200) (lf 4228309039) (lf 13355938164155175485482) (lf 3441003)) (node (lf 1335331) (lf 1477220814650114056) (lf 202317522370640) (lf 1835013)) (node (lf 129205167022243) (lf 5436465225) (lf 3227913) (lf 16644186232)))) (node (node (node (node (lf 1220741) (lf 109963242962996) (lf 1220741) (lf 1220741)) (lf 4228243495) (lf 15101272265) (lf 3227927)) (node (node (lf 29139004465171) (lf 138553766936676) (lf 29139004465171) (lf 29139004465171)) (lf 11584834534455803985946) (lf 1603340847750594628) (lf 3195205)) (node (lf 4093878293) (lf 1144019321196298414) (lf 8389500973) (lf 3252619)) (node (lf 88255274414894044026257412) (lf 13826097355) (lf 208915598770236) (lf 12214919222))) (node (node (node (lf 900799099506311300) (lf 126456051843126) (lf 900799099506311300) (lf 900799099506311300)) (lf 3557187603) (lf 1558296054712582170) (lf 3195173)) (node (lf 47832446984211) (lf 33539064504349) (lf 1612349146651181126) (lf 3211601)) (node (lf 6375612447) (lf 55530236715075) (lf 8523735147) (lf 3359103)) (node (lf 56628540137507) (lf 15906480331) (lf 17114718431) (lf 16644104312))) (node (node (node (lf 253969) (lf 13422510152) (lf 253969) (lf 253969)) (lf 103915996881045) (lf 69825364451407) (lf 3440943)) (node (lf 1261025489527668744) (lf 139100905971885) (lf 128108541542600) (lf 3228003)) (node (lf 14966841503) (lf 98531217785703672605851654) (lf 131407411994831) (lf 12080021509)) (node (lf 19864518664) (lf 14027448523) (lf 3219847) (lf 1187926))) (node (node (node (lf 1187857) (lf 1835098) (lf 1187857) (lf 1187857)) (lf 104465954168982) (lf 15101304993) (lf 3440955)) (node (lf 50029859659795) (lf 8523341855) (lf 129758144315562) (lf 3211631)) (node (lf 6644080675) (lf 110514274869385) (lf 24696946768) (lf 15435874309)) (node (lf 3020251173) (lf 123709085556937) (lf 3260685) (lf 17046839422))))))
set_option maxRecDepth 524288 in
private def p2477863 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x132a4e4c2fb04f1271e2428505093d0db61b680da814305a405080d8938b0bb414145dd8e62177246cc8d900d1270e102832893830d4c20c49bf817210624d3c9a709e926f621087e6937708e413a49b98142094a4dbc2b5065526d611d82b504a126ce0c7850311e926c62fc8048935f14fc3ff49ad859226ae35985a0935322e439249a7843a07924d2c5e70e6a230246ac5db11a9268e1ac841493430b242d0499f8a0e26762ce86b3927a1cd22dcc2f50b710b9e39786b285cb0b9c02b82e493370f0c1e084ae933300e406f4997923a1cca4c8c3610995260638786ac921f0d342084047921e011a4b0c2fb0b69252e0d784cc929306bc140467b8b3a199e4968732808f1e1c33d875f0162199c3bb85cd0b961e2c3c7804705da2642326c7370c99199e000875b0cf61d7c00c801705121d8c11c82550cce179c34987770b9a172c3c5878f05920bec194494585f616da3b5c90108291b1e39386c68d5f1d04361467b92921dbc4a280b10032005433d81df0c961abc2f8876b0e7e13644a5877e928b00043ad828b0b2e10bc3bb467b85da0bec4b2876283b71dfc330877a80031dbc05c876303b61e1c00080b112c21e3c2c587210e4617c42f3867b0e6a1ddc4a2831313021d9a4cac48b13270d6425f498185da17242e0878b0576167c14f85030a0e078427e878292c31dbc0ed87870b1602e43b187210be21cfc058894505da25824bac3d112e9251614181af1289183e36d85e580d2179430748e785820a720edc76f017202c40ed46af8036005432586530be217b439f86af0b6e104c1bb41db8ec61ddc2e6878b11ce1d7c21081da91cf006400b80150592095c023866705da179c32689930505076e2e5878f0b9a1e2c00d8019002a259447d82870b2e0bb40d781db11ce19343bf85e709aa1b8c4c04993835e076a4c8c2fb04fe1d8a4c7c5570b65263611c825492cf0a1c2cb46558bde1952327c7270c9d075631185a08003075400089670f0d262e281859e8cc3006c00c8920852f0d34257400183aa1dbc05c8763016200041768965052e1d7a311c8b70cd10a5e17680f90c460acc14b8660931315144c3c483097d26161ac89838906130a4c0c77b0a2e12924bfc4830a8a13024bec313055925ee4b7864c92cf005c00a89668c47006400b801501be095c4b9862292f308bc03e494992921e3a4bbc9730d2525d61e985b292e71cdc3334971927216ca4b7c7370dc525ae467864a92cf162c06f895b8e56253636e86268cdf19bc3a08690922b1624489c5e90e4918ae397862a8ea71c9439386948e9716dc1ed85b48cc30ab43b3462d8e6218b2303c51711e9177e2c5892f0b6d0c9e2a585b283ab1dbc05c8763122602c4000832705da006400b801503aa162c3c389650ebe253412b41d5803200540ea400192b61ddc3b780b90ec6244c0a0896b0f0e17343c580010eed011e00c801712cd00062e5878f01f2011c3a980010e9625bc15982bb0ece041448a82af0c5a0f2c0f085df0c0e01a42a685b5044a1d1c387866092df006400a81db12db194419485eb0d2d25ae489894492d3122c4b1c7290de213024adc76f016203e405c87630eee256c3c78019002e258c3c389650ebe17343c589678592095c33385e70d260ca24b2c28704fd258e3b7858b0e4217c439f89618b6e116c3b9495f857616824aec5eb0ca1256e4ad85cb0f0d1c562c186650e821c524adc5c90b161e2c39285e90d2a255c3b382ad12b30acc194495785760ca24aac53300b9254e39189518e6e1cd20eac7290bd619440ea494f925a19924a6c6670bce19340ea48e7803200544a581db11ce1cfa4a5c5450b6925262e58776928f179c37649458032005448281da923f247c32848cb919619ba4a1c53b0999250647182508cdb17bc336493f8be21cfc2da493d8bce24ee391858a927324bc2c549378b1a1c8c39b866704a924d6370891d8be22472483c90706ed24ce2a289318b1e16d4497c721125b1d0439f492b8a2e1dea494c8f70e41249e472858c924b1c94491c7270e15248624184a2923f1c3c394491d8e2a160a323c71f0c8d245e15a829a922706bc0a080b1008e1d4c00c801500021d2c3b780b90ec6243c3c381df0c9619342f885e70e7e199c4898767020a245c31682830796177c17683130c0e1e3c03482210b69244e47d89130ebd246e14d89198be219ea48bc283122b1d543a68311061e01f2489c23b1223006400b8254921f006400a81df120b2414328490d869a0e42485c653121317b435749078d5a24162f589038e52163a480c6c70e4e1d1247fc45906ba105247ec353099d238e2c688e30ccd23ee143828091f308ec160825091ef1d0437548f589061282475c3ef11d523ce0fb850091e3121428284f091df121428684ee91db1ccc379c7410de523ae119807c91d314f444748e78e82192a472c6e311c71cdc39148bf818202fc45f46f18e1e1bc2470c18f09691b9e2f586e691bf02e413a48dd85ba231a46dc4fd0a02085c1df805c91b3181c2fdc0490bbe17ea46bc53d098123562ec800a91a7002c02485d90e5e17e2468c721119f1d0433748cd8d86232e2f887210b0d23261a98414918f14bc296805c918b0c142da48c38a2e2306164859e917f06fc0e088bd801601a42ee87310c0d22ee30380689173167445bc5e90e71) (q (ReplayFast.packedGroup 6 0x160a308c71b0b05125636f849487bb1ae41ee460d8d760f72125c6630495089632f822484171974105414d8c6a0532305c6330299026630880988c07184c04c40698c1a01a22ffc60b00d1012630180488bfb17f402445e38bfe0122005c5e3001517862f0800a917f00a445f48eb890629021fdc53d13290c8626b8320818b00a4062416b810605aa051c0170145029600b80a4833f00640cf40c78052031a061c0290185070e01581c286bf00b41af434580360d121a3c01b068d0d9e04283fa8077005401d4365806a0d9a1b1c03506c500fe01a8364805f00bc01f4405811a1012201c08d080510060468400815f007c0574171811205c20bac08902e900f6017803c846f00d447540cb8062032a0e9c03303a5073601981cc819b00c4066408b811608da0d6c021035905ce044817283a300cc0e841cf8066073a1a8c02306a106ae01081aa835300840d444d184f206bc4e084d0952b016c1754a93940e16d2548c36b0aed1c3e13989ef0b691be638786f891fb06bc47e46698e4e19a237ac7370de92a3e29484fb077612ba546c58b0e6a1c8a545c159055918163028068951308440fd4a87877612d2542c2d10b412a0e111822104e52a0609082528c03012436c860094ff116c20a4a7d8af229ee48a870a94f3140c25a4a778a0e167a53ac2b314bd17762ee800a8d431c7c3504a7383ea0aaa34fc7310d3d29c60c582aa94df281c2bc4a6d9202275a535c6670b3d1cd639b87350b3d29a629d85c4837f06fc24784c094cf0ffc2404a6583ee0aaa531c9290b0d2986159859e93ef145c2cf46eb93ee1baa52fc5790b3e25443844a5d85620aac09488da94b7140c2bf4a598a4e13f2352c72f0d49295e25084a5090e0d12377c7270dde130252ac241060a0a72529c1c905050c861b084ce863f0c8403b831e94a311942db4a4f898a285650a86ee949b225c4278a4b85ea0ca2524c2ab055e0c440854a47845a07ea522c45308a20172521c3cf082929062c48929098528fe15d8854947b090451dc2ef04e51c5e38b858292f300cc4bc4a39847608e44194a378906121445146058e5e181251ac0690186182c3808620946708ec1284a3186260a0a517c23911bd22e6286859c8dcb127c45c86e4945b09742594a2b8e4e1b92312c7270c49288e11c8a2313411aae39386aa9453122c2a789f294471ce433982748cf31a6c33c4a158e4e1d142da4a118a2e16724f4c53b13d11cfe176827c8be3135426645e78096013c51184550ff6110c2f887ff0b96179c3fb87d70e4b1acc4af45f18fc6288c2218a1505661f7c22d85af0ff6013402585a10e721ccc39387410e4a1b3c39f843d0b6e03e417685870fee0bac2f88a1113a6259250ac7df0fc6116c2d78a230ff6110c50a87450e861c9c39b87250e6a1b4421e80f90be226843e78a290b161fda514c287081a098a50aca150b6d289e4668414942b0bb417a8a150fad2436046808712191c36387870c944b0dc40ef4a23889a1f9a510c2f50b6928762828a1c943f15141ac876b8ed616ca077c7f30a0a03bc50ec485094109c613884c49437160413946098c1201a2509c3590831179e50985c1088601bc027804b0ff611542e587f70b161c8c2f38735142e16743f9850314330e7c27d4a178a0e1672476c8ed09e126a622189a89427284c50ac9dd0559284e2d582b31426172c3fd87f7088626aa509c5ab009e012c22a4a118112021c1458429140919363268734941f140c2584a0d85821682505c5890a2e26a2336c73d0cda0942504c577140f1cfc4fbc7410e0d17c63e987ff00da01ac19289450e7e17c439985a105660aec4fb4a05815603da501c6670b6528062a2897093ff19540ef49fd8a7a122c25f49fb84720942147c28f01560a424fcc19b11e927de15687d693eb15142d945e98dde17a43a285b293e706ec26049478376160c26089470e2d27c617d894504e627be3a286738e4e19ca4f6c74513d71c9c37749e98a7e13ec3f949e7856a0a724f2c6cb0dba19da4f1c19b04ad27860dd81dc93bf1abc39049dd80d6012c08549d78172105a4e9c06b0f2e032a361c5f10d86105a4e6c53f0b6526f617685b6927b163c47284a0916f072426946e38a6a16b2356c8e304ad1a663a48651865617be2f786988c4f153c25f45f98a7e16d22f6c24104e917ae45b86e48bb30a1c13040ef927a03ba287c54f098103be3f987170e6a26f43fb87df0ca2176407787cb03361f3c159858d0e5217ac35687250bd21a540c981990dc612144e887fb05b21f5c4e68331090a1e4c3aa807f02d21f9c20f87db0072143a077c2b303361f3c24289d3031e03ba2ecc19b0f9e063c2ec87cb0bb702ac13345d983361f3c0c78267137a1fdc3ef858d0e5617b431387290bd61ab40c981990dc61fcc24287930eaa01fc04d89dd016a275c06f81690fce107c3ed850f93be002c2ec85db0bf201242878343093d277e19f835506ed277606d89d780721f6c20f87e68ca31f7c4de87f7031e066c3e789d70f96163439585ed0c4e1ca42f5865100d61e5c3f3841f0fb600e4132809b01b6032c05c87d30502276e0d781dc93b302e4177827493af02ac13249d582d20cc24e6c2490b0503be077828504ce27343e949d38ff62746286859e939f06ec26149cd85b21f5c12085829247248c31249cb8a76) (ReplayFast.packedGroup 6 0x1fb426a8b2f0d2a1a4c334895111f2167c0c78a0e941b15145498b628cff19fc5aa873c8cff19fc22d87a714192dd628b857e941b118422f82c1047628345a68437088a111c14e85fb0cba22ec3a4830696e7145c2bb4b718e66197c21d4b6f8b12247c0ee490b820603f4051437592160dd20a2cb57047629345a985cd0f821fe40a2460f891a1a0a233c60f08cd2db657a891c96d70f9c1b14b698d8e268a50ec19b14392d9e2d989cd0a8a228a30fc29b0c3e16225b2c6bd06cd2d8e042857c860f0c1c2a685b492ab14c44aa4b6195da066c3f44b5f945612825aec5270042008c25a4b5b803e008c22684108be717cc01d4b5986ce01243604b5784762d4c5ab87bd0fea051617a814496af16243968b558bde2cba5a9c2f5165a2b0c2db4145965a0ad434a86930d2219a4331892d057a28cc14e814505352d462cc85d2969f14742ce4b4d85862d2e28f859e9693145c2bc4b4784420772526ca4d10492d1626a84b0968706ec5544b41891e06d42604b3f87760d4259ec69f0bf6066452b4b3b89ae0a5a59cc4db069a12ca526ca4d112d2b9e0c78ae6966f12442f04b1f86aa1052583cb1f02d506160c28b06963310c43a04a4d8fca1eb411d829505ea0ad452686950d261a443348663125a0af4519829d053616dc0a2c74b0b6a06440a2821d117614fc58c46238c46283259ac51f0af12cce363841c966313542cb477588621dd2597c2f5165b0ad41944b2b87c2100a594c65703cd2c9e455848511392c961ce8440964719f42204b2180720dda58fc5ff0c752c7609380ae91a306ec2c488d115512a0611d8a809637149c2d64a81857e2a0258cc65903cd2c5e2f7832e962b064412a4b138a4e12d24dcc23b057e26e2588c1e109f92c3e161859f04060a6a560c5230e3d246e1208ac08daf1f3c00786d88283050404a81068cff08ec1608a0d0b3e0edc48d8449022e048414e82530cd219fa224c4490bc61b5a586c12111c7238c1294b0b801e1c5a48dc23b12352ace55980a2961317ac2cf4b0789d2079a582c017002a000406d4b0394660af4580c19111a52bfe0e181d692370af4101891b0cc92bf627681e68c231bc430843d987b2105257dc48510552be62a2882895ef14fc4154af58912121c2ee4af38a7e2242578c18b03f12bbe177884695db02040ef4aeb8442075a574c3370d05187e489867e818b09d4541861f01892b9e19e84b495cb1df4293853f0f092b8e29f889a89ef00e40ee43ad89e20eb427b4acb896612bc0c38aca95c314ac25a4adf8336238c5194add8336129256dc48f11792b662a2888e857b08ec15e4ad7831212d256ac2f50bbd1ed63f687b511b12b4e248868295a3122c3414acf837206d445e4acd896612bc565c21503510af615e8ac9832e0942563c1df03ba05e40e146a58d4a1a72562c9010b652b0e2f7874895830c1413a4abf87de0d8a55ec4d509952aee2138386957302a4208400b8146002c30d4ab7816209fa55ac10311a52ace30c85fc8fc71f8c00786ba9563120c24288830aba2212316c62d0209187e30f8608955f1a0c3a14aad90ee157443a462d8c5a22ea3acc2b50eb12aae44b887f08b621c2554c24104e52a9e1f183ed071d255e1778956954b07dc52e4aa390ee21d429e84f0954305640854a9f8072077a54ec34f09692a6e116823103192a660e384d28a1f122c28748e991d22a5e17a85b6948314f42774a19946e143424f48e9928a20ca3e3c485093d1f0e18285b688e7008400f826488df11cc03c846e8f7f057406547bb86920e223dbc8e9112100be043802e8f67141c28b889a8f5f202c05c88388f57213c2cf82c110490e0e26684d30706138a3d4c2c10a2e1e5c3d2c6230b3d1e8601a803309a51e7e24186828f3b13ec39b85388f3312d4398c1890e611e5e0cd88f88f2b0994131821303551e36212877589b2165a3acc23b033609423a8c2ef06511d36212874189b6165a39bc4fb04221402398c20d03511cbe12082ef037609cc337c66f06511c9e1a78a188e3f066447a40118ee2004238ec7650e391c6e3c6871a8e331de438c47178f121c5a380c7910e011b7e3c286de8dbb1db436e46d98ec21b6236ac75d0da91b463c086d08d9f1df436746cb8ed21b2a35dc7750d7501f63ac807c8d731d6435c46b58eae1ad2012c74f00491a3e009868e805f0074017403d803a00f201dc081004e00ea03ec75100f9003e007807c80231ea4008471d8f3e004238dc7c300211c663d780108e2f1efc00847018f8e004236fc7bb00211b763d280108db31e7400846d58f320042368c7b700211b3e3d980108d971e8400846bb8f56004235cc79700211ad63ca801080e701cc008407180e2004201ac035002100ce0198010804b0094008468f8e9a004203ac075002100c6018801080931a3c024468d8d1e1a32034c6d900d117fe38085fe8bc71c042f1400b8e02002a24ac71f0929178638f85e08c831c7c320461f8e3e187a30cc71f0c3117de38f85f68d371cc435a46598e62196231fc7310c7d185e39886168d0f1cbc34346578e5e195a309c7270c25026639380988d071cdc38b467d8e6e1b42331c7370cf90f763a083dc8cbf1d04367420b8d36082a0a6c69b0299197634d86828c531a6c31446038dba180a31ac6dd0da918ce36e86ca8b071c742c146138e32))) (q (q (ReplayFast.packedGroup 6 0x1e142c78721125a30a42e28bd90ef130a660f8790984f004c03d81cb18512b965728023004229e43c084b309ae014c00682b1184e07ec03d822918530d8c2694c27801a2d74612c71b183a008c01084b50a062a3260fc53f14412b960068021183a008c25a8503092e30942e287910b121c8c39489510e1a167c38d8ae50af130760108023001a12d400f82b304ce1b6460e86df16ba307a612c05115413076281805300aa139429b858f0e521c3460e4c23835e0a0a60ec5790ef214fc5f54a798046008453c800d0b121ca4386872312a230742bc853d0dbe2d742cf871a983b003400f80210566099c36c82c90b121c6c3948b5d0e1a3072610c23f0d05307e164871a983b1e1460dc53d0af1306610f8328982f060c0bc8250982b09143414bc18ec2007c0108bb694c3023c469476597862a32268c6730d8e1342009c00d00261d843b28a6104821b2c5fe871b003e008413382b317822f0c2cf4bc18eca2f043c882fb18171cf45eec5ef06512f065308bdd182a0acc00680130ec21d9412086cb17fa1c6c2cf8503004600846058bc0982b004c3b0801f0042099a605c00d00261d843b282410d962ff44fb871a97fb007c0108bf985b2099a5eec7790e72244c2c58c0a94c31de43b28bdd05f61e4400685c90e362f0c0068bf90e2e162c391895100261d8400f802114c2099a5fccbf90ec92f662358bd897bb004c3b0801f00422f74339869518252f760068c150d2a244c5ee876504ea004c3b0801f001a0084132828b17fa1b5260ac0130ec2007c0108c1392b2099a527c359037615145274ac9858a2b22608c2c50651004e0098778981f07d41584c0d87ae12fa605c5cb0f11302611484fc95cb008c0108ae4980f08cc1924c058ce6300e34a8b0098030bec5fdc749171317bc580c2c90651288e11c82f9018209d24dbc197160126b62e4871a88c7118c1ab841483ab0bbc4db401380261d74006842316b61c6c009875d14462de422182c90eca08e40118021135a1e240ea825103361df42c984b29447007c00e80f301ee1db60a880cc80271d943bc8a230886003411c8bfb0e2e300438d877101720b243ab874f0026162c391872112e6233c3578b8104a209d45c2827702f22de420c89d7083e2e243b68b830bb93006006876517f61c5c3bc82390b921e4417d85890e42233c5fe82749447003435d876514460bec3c8800d0ef22fec38b85c9135a1c6a511cc011806288c3c84c03801a2fec38b876512722512600c00d14461e445ffc45b0021288e3bc8765001a172438d8a2317fb02e40084bfb8ef21734210800d0e361d943b880b916f2110c5118bf985f6172c3c845538b9a1c6a185c5530c0905261858275029216da167c2cf1695277e2c589df08311a162f186848937126c3414b5b88462d6a5fbc42116b52fd619a839a97e7140c2d24bf18b12258e48e8720844f06ec4b185888117089c0454bef85da2fb622b85c482370cbc08d832897d717243c84ae58efa2b9425a4be9950615e23b5c4630ed52f9e15d859e9787008c0108bc297cb0674162825097c70c2454185b497c307d427e4bdf85f609ca5eec58b0e2d2f6e0cd893c97b311b403e4bd7890e122446a4bd58376075a5ccc51711822e6439c4bd385922f462a28a5e8f4b1e941294bcf8e72167a5e6c5cd0ef12f2e22d8790979303dc0798bc782a205ca5e2c38d16560e425e1c5030a2e2f0625a877c977f14ac294805c977b06ec2468277017e17825ddc28b177302ac1314bb78566099a5dac1bb06b200e44df86c912ba07725d9c3e106c92ec61ad835d11792ebe16f82e100b9160e33c8582975b084c09482ea97570ab410782b097530aec3974ba794f615da5d2c219030207925ccc2c903362e625cdc5170e861d1c4a8870d173615fa5d1c4850a7e127c5d0c57912de1c2249ac485126a287259ec367167a1afa4eac2cd13a92e7e13a8b85173b0be43024b9b8a2e167c16582cd057616745ac83b100ce0f341e783d307a211244d885790c561c2c38486c70cfa1104082809508392d662cf859d059a0b2c1d88b58973328ac3348b9789422e3e2c0825096930c4c15547198fce003c38c4a91891208f434146618a2e120c2a28661171a12fa330c545169216d45c782ed0b66120c28b8a910e161c2451589eb1226254447a849f0cc225fc2ce859f035e0ed409182051722161c30987f504d6093c3e887cd172b0a1c13e4b91805a2e42548c545169216cc1eb8a91005a16d45c7814b0906145c5b185770c0a1af45ca849f0dce1cec2ce83b106cd2e561eb8b93875e0d9a5a4c5450e8e1c345a44a918a8a120c28b8b930b661d143a38a2b0e1a2a4424f4b9386b21f742a285170af200b42a284830a2e1c2c38487071456254449688f5093e19842ce859f0b6a08141a18123171e2e462fd8b88971f151428b821f12fe2e3637585789717159c2e24b8987ae2e1e0a588ba970b09d410f827697070d5420c4b81813a08fc12948d78916235a5bfc4a909560f225bec00f00612dee22f898e81c30d3420880ed01c209fa5bcc01f004610425bbc08501020dec3ec4b5788be16ca506c44d111107fe0bd81ff03cd1dae2a583570ed519fe4668416828b05145ab8b5305ea19fa49fc93f0e6519fe5bb8a0d0cfd2dde11d891112e62d563498b2e941b1ea416087e9141a) (ReplayFast.packedGroup 6 0x6cc464879300fe163c394872d12ba17bc06180b7007218242a685bb043e0772061c0c3028e04ec19741b3919213243ed879300fe1d5406080bf0b1e1c8449688cf0d5e06cc2318b1f064e0c2445e44638bce3142184c3090a9a16ea0d9c24303662f7a193c92d064d09b63f585870e4224b42f38c5109921c8c3ed88c90d5e16dc2d98223028e25cc3c9807f00da01ac3aa806f08c6105445d860906aa09b43e98c530dae2a442f0819b011e08fc12a426d8f261d5405f826d16d9314e2c38721125a179c62884c90fb62324394895d0b6e0bb4058828304fe06bc14284f70f95311e4a287d2937b22ec16585fa921b0d8c26548c98bce314433f46c38d861c82264c5e718a2161c39086af082e313c4868c530b0e1c84357892d0e4625cc4b780b10bce31443f5808d0112021c26487cb01e226f419e88c9071126f604d806d00d601bc05586d70336311a264c0b10fde179c628808d010e02e43e984c918aa0e22264c4c9137a0a0a62ac37d0b6614ec26981c90d71314e2f38c51011a021c1c78353144d3146046808908ae12043f3490d989e1fbc26b890c989f312c5004c4d8d5e268a625c06b00da01bc624c45b0fc5311e251858104a931161b2838e97ff0aec4194bfd85b20aaa5fbc50509dd2f765ee87488f130a043c4827e97c307dc27f4bb384ca09840988bb2978309845dfc2d505ae01725dbc26504c212c42598131078a2ece10b805c975f17943824b87851600f2316c3c7026601720a1c4410876050c08b862c96fb1f4c007871c9477216451d884496f3006c00c84a496b712645c74b438b1223944e34aa5815a042a52ec23904e5291613e828112ab056c065494187222ecc1c648dd8a7a20aa46dc82910361cbc40e48d390ea2d0c425400d801a2eba463c00d16f91e8600689548f2300345df4785801a2a92039c00d00e501c60068070806300340184075801a01d2019c00d006500d600680348f0300343d0477d801a29123bcc00d14b90176006805c8ee3003446d4769801a231a3b2c00d11b91d861e283508ebb116c2d94757890a2fc23a7c3bb073d1c5e10681f888e7003423946d98256042a35dc2391281188e1e88b868b4b157426944738a7615143d086d0883706ac133427b8592169206cc41907ae105a03ec1b915d61302029c1990326234a028c00d006600c411c823b0e3a28c4365401f832a08f412a401d81720362009c62311f10036029877d00260034239801f0eba0a2414287170db200743c2848517b6143438d8b5b0ef1007600680530efa004c239801f0eba0a1436c819b05121c5c2c7872312e626d4365801d0f02014413d807d0abe134c266836109c501562b08be080a30034029877d002611cc00f875d050a1b640cd82890e2e163c3918973136a1b2c394895d00a20154156810b01920a0c0d781d680ab003435d841b0f220acc5ff80530efa00340098473003e1d741448717050a1b6420d87910336163c391897304a216045ed850304ae024c35d89b50e4224b433e87570e9e01542db85b305fe0bf429d84fb07260e7c21d844107960484316441b801a014c3be801308e6007c3ae82850db2066c14487170b1e1c8c4b989b50d960c4c39086af0e5225744b7801d0f0228740eb86df035e157426982830ee217141a980b108ae106a00fc47300262de43b0801f17fa1da45e0800d050e1c5c2c7872d0bde1d9452587908ecb1de42e4801e8043163c39685ef0661007e5bc8761003e00845db800d0e3611cc0098b790ec20a1c3b28716979b1c8c4a889f69797148c165859e96f300340678bcb0e3609342398bcd0525252e0aa80ca91d7116c4e646d58a76252a00ec47300a61df4009800d003a0a1c36c8bf70ef1007600688eb003a1b52475c779001a1c5c2c3872312a211cc009828516f21b6200ec779001a1c5c3b884b708e6007c01080cf0526099c15988eb06a60d6436e841f003923ae029877d0ee2161c39086af0e5a17bc00988eb083206bc058828318870bb41944c41835e30fe058828296f32d6c211871b16f2110c4d04c3b816e30ea0a6c10105e6053261dc45d082d008e0cc81d6803b014c011801d187530f62c9839097830ad45e04c3b89ba0e3261cc2f306511c563ac823b0e2930260e78231181130ce2a785b4985f0cfc24384a280fb004c188830f00f930b622d84169797014c5cc877c88e72f2c3bc800d08e61b64029877d17ef2fdc5cc871a97d70bb413f4bcb801a1c5c23986d90b161c8c4a88bcb0e36014c461877c9797003438b87710b161c84357892d0ef2004c35d8beb04fe02c420b85c917952fae00686bb05da2fac5e1c45b0b6d29e609e813f0b6d1e2611781ce80a7014c53c8bcd0f11014e0068a790f1230cc36c871b00a61e446178bc309aa2f4c368405380a60bb4616405394f21e24011802100a612d261bc53d186b0b2452f4c338026007c010828704c9014e61784d50026014c02a85371866164c13e4c33801a01540e7807b046208a4618c39f0a0130be0118021096530b6006871b1786004c0298051003e008418982e90ed2099c36c88c10e7a30ae2f78b2c98530ca4613c59f183b25443494a7994f20bb460e8c258b1e2f665ee872c94f3008c01084b50a0629e45aec53b14f92b96386857894f300346128a790f02008401184b309ae309c572876916ba)) (q (ReplayFast.packedGroup 6 0x7ac155404b809618b25c3c04b170d2ece0258bb29783012c5e04bb780962eda006c04b00191e8602587a08f23012c3c8478580961e12007c04b001d1df6025877c8ef3012c3bc403d809600f211bc04b046d0176025805c8ee3012c3b8476980961da23b2c04b0ec91b6615782ab02ae1b62647c889178622d2646c12d1771322e11d8bf098fb0a140558c7c836712140d94c89842a099a585c04b1615321e2ee85fb047a2b22642c04b0efa14da641c8f7119e273c2c08276990320ec0dd888e830306042c44c7f92722f0a5dfc04b177d31f65dc826518f7084c63cc13305d1185e30b86388717012c26c838b070e10c401e4c7785de0602627c04b0502133c62784cc98eb0c54155822d0b892a2e0af8a8a98e708c40e64c718096112c227805c8b770bec2dd4c6f8096003c36541f9845607e2636c3e7073d31ae2b485c498d3141c4154c6789ae1332594c3f906860dca0c0c72d0bde1c8446787230cc6254415d824112be2f9c5a68aa9053a0a6c1db81170a0e26c460c81811651258e12089629407280c2ce4c659442199e3338be698c72f9c3338a9698c3153c0364c5f952e207262ec81d0482206a46dc81d0576236a62dc51710a1316628b89a1104d231e02588c698af120c24f48dd91ba20a262ac3df0772100a629c13105d53146158818b039d1c6e025800f0e35313e0ad8236983b08c45d1c04b183928662828ba2828b16bc0a2456d89ca28622b5c56b00f615b259ec0851679312e28b8a5e80a700640294bb1805a2ec20a2c24d02892b3e0158ace81c3109c07047b58efe1ed25fbc48517ed189e24586268c470214311418584060612578c22915e11c5e0c487168da3012c00786d093232644624c04b001e1e024bcc04b12f130760078032975f0a2458c4b6d859227ea5a5c09d04a92b5e145859695271cc415549dd862609f24cfc2c10f491ffe160859e8ff70bec52e47f7840a075a3f9c95117cd1fbe15d8be7183a1d423f5c18903551a1616c85ac85a71a1416947e783ee13f22f6c2ef0bd91f7e11c82768faf12240bc84a08fa72ebc2ad47cf8d061b12372c4850dc91f2e2ac85b5043e02323c9c3510821012e02587e68d73136426545e792e6095a05ec2ff0b6d023624184c0811306b40c640878a1a12144e884a10566063c130407f830e06aa037c51b136101b617d848303762854260404f8a7e01365498578809701fc3fd804b0fae0aec02787f700da1ffc2c58793151a1c8c4b9804c80db013c3fb807f0ff6012c3eb82bb05ea3092035c11d0655013603f87fb00961f5c15d85e7011a022428385170fe61fac0268481080e12d40c78a330f9e069435c404d80da013403785bf09fa1c9c56b81f8809f172c04485e7011a1084240806f00d611d2025c04b08461f2c04387ff0b961fdc3ef807f0ff6161c39086af119e1c8c37a8951009e01b4035806f0fc602f42e087ef06262d2c2c087d30fe6275c4cf8507135f10d427740bd80fe1fec35c89dd055a0ac415981f7017a167a025c0870ffe1f7c2e587f70bce02340448481009616fc5a587f2810f021c3fb806f00d602242f3808d084212042d78474810f021c3ef40ef88ae25c2043c04f00da01ac037858b0e4224b462485b2809f2db43f9804f0fee172c4d7404f96da1fcc02787df009702242f3808d090201fc3fd806b0096021c3ff85c30a0e161c39189510b3e0acc625404f80fe1fec5b687f3009a013c2c5872312de254429b850701de167c3f582b313ba101c35c8ad7055d312e08582ac988f116c4d14b6d8a762d2e037804f073e23cc35c4b158512165a557c2cb169527a60c582b08db7059c19744698bca1b6c23449d38596147c5464465816e119420b43d987b60f62464c1a504cd1fbe176831311be1f4a3edc33d0966063c54f47938a0601fc54687fa8eab0b2c19443d187a20f6c2bb407f8fbe17343fb85c900fe312c3ff46a785f6237a03fc7ff00de013c03f87eb127227343f985270b660e7c4f4424b8a0615e203fc5870e4224b462388c90b0e1c8449685b708460bb43ef85870e521bc403f87db04961fbc1ac898884971ae44e98a5280ff1f2c17a82ff05fa0bb413485870e421abc49685850f2601fc3aa8369082e105405880b50b6615142a588bb0bca01a457a86a704fe0a4c48e835f049a002412548c9810e1f7a372c5051279187628184c992b216b2231c58711ca128a193ca6307f50c260b3832a84db25444af41b38a1a12820d8c4450b3903d628b86e481872abc5e140bd8a0e1fca043c4c90fb6163c3958633010e312c58f4087919202c4627858f0e5225740d984c90fb61e4c04480870eaa02f404d808f01e21f2c01c80c30c8e1872061c4c90fb62324058858f0e4202f46258327010e022404d80f10f9600e405b808f0e5225743c9807f0c1206c406140bd8b1e1c8423188c9189e09b42c7872912ba1c8c4b981b3092e13243ed879300da01ac3aa806f125a273405e80f50dae0c242f08495012e247207ac6470fa602c43c9875501ea1f2c05a80390c3b17840d88ac6817b13243ed8327125a2324058858f0e522574391897303661f4c3c9807f017a030c18487cf01ea1f2c05b80390c1206c60d881dc81eb0224043828501e90c2611e8b14817b1e4c03f80bd0c12153417e85ba81871e4c3aa85dd0c3a13243ed8327125a) (ReplayFast.packedGroup 6 0x14ec10c853f0a8a0c1c43b8875048208ec1368837104207241438a450f1a2eec0558761042e012c20843078a0621bc2db84610b6a14ec3a587dd0f4e1dbc183853f0a8a22ec43b887504da21cc2cf865d0e720a74309810315e909b629484d5157a1334636818b0a01086643782030b6a2afc43d82bb043216d43a5853b0fba1e9c3b7853f0cba21dc10ecb110535086629d80bb10f20044120823b106e2084143853f0a8a21dc43a84fb03921e345b584d284072afc43d82bb10de32bc05d8879002205dc3ee87a70ede1d143a189eb12a2198c333850304da168465a846108be111422384370b02090411d829f106e208410182870bf622ec10e82190a2e13044398b3110e909b655f887b0e8609b415d80bb10f200440bb8c63196a090411d883710420a1c28b8873034a12d42078264996b21bc22384450e86198c4a887450fba1e9c3b7829b053a184c58781e1020613a42fe88770bc213fc27e8487091a0fac43988750e9e32ce26a84ae995f02ec43c842110e12afe05d88790b9a21c2556c4cd157e133a30fc1a5096902ee2c5872d0bde2ab443e861f10f602ec42582bb14951976331865d0e861cf418385b7169a16842308445088e236264ec40f04cd2ab630f887b10de02ec42587dd0f4e1dbc15d8871155a12dc2c487230e521cb44a8870d0bde167c2d08b4d0a2e147422388730bc626c431d832905e20bcc30283cb0a8e0d942be833107ea0fdc0b5885d019e107c1a6803d07112ab63b787dd0176212c30f887b030220dc3598aac83030bbc0c04aad802221d40e4861f10f602ec42582bb0b3e29dc281851710ee2ab443984fb09a62cec5b54c9b83e6003a30fc0bb1096326c43e861f15ab0514410461f8176212c64d887d05ea2b5430f887310de1f743d3876f0b121c8c390872d125a233c2f78a9714420c1c3a58aab08c214fc2a286051176113443b88750c6e327441b824104ea1a0c57a832f023602cc0b54c9d8022072460980ab015a29143b4825b0b592b5605d884b031e2b5454d882095ab00440d0877d031e187c43980bb109621bc3ee87a70ede327417a858915aa1c8c39487210e5a118422f896f0e1a24b42f783070652046c302861d056e26c42bf83af094932ae0d082df04cd187e05d884b0022187c0d28821031e2a6e2c4872312e626d230fc0bb10962a74410823b0c3e32ac2938877153621d4656c48b17e12a6e30f8cab0a6602ec4258011153606340d781c9106e162439088cf14792a6e0c58a9b03f932ae2d6840b09692a6e03d8a9b194f134c26684d706c5187e2d4861e9917122c645461f8176212c54e8821056608ec00884b509620d34653818d03c2327417a861e994f06bc2c2858f0e42233c652883705de2972652c1c909c12a7665282df05c22a72652c2670fee10343d085ac99230abc550c15702151fde0568266817702ec439858b0e5a17bc39088cf0e522574386872312e6254400887f7194a21ec6538c910a06167c2ce88710566110c6568caf00b20f0c65582ad15421714658c53b0af132ae0088cab03e20c5c007846b1182208413380ab081205c42404caf80ba14dc0fb818d05560abc5a481af05da049c41b826714ba2082656c05703d632ae15582af19530c5c0854c918022162c391895112e61ca44ae872d0bde02ec43987f7194a21ec65384b5069e103c65488770a0e29dc46082b3192132a60fb84fd17c2158c1cf4ca790de1f743b7818f034a208416788c10592268428e81df06520cc412b84470bc604f406b863b02d5329664d87f69943135c4c84c9f896a0d3c20585ad17170b7416d805c8fef02ec439858b0e4224b4394870d0e461bd44a8801110de21f43fb8877139a14fc55585b5171607840c481eb1942327c43d4ca1942e141c21a84f2993f31c429f8a9d05ba092c2d64c99872a236254ec05d0f422a725c5c2ed00220aac15882b30252042c0aa8a7710f61e84316834f05f612d441b818705051fde43e886f017621cc2c58721125a1ca44ae872312a200443ee87a70ede07dc5c582ed0b6a1d2c2db853b0a8a153423088f309fa21d430285030f22149c294811110f631b42cf859d09a611140d787f713612e2e00881f705560ac43bc82b30252042c3c8807900ee05545f085730e9e294c25a8837031e069435d88208177162c390892d0e521c34008849701762e2c43e8c99194221dc64f853b0b6a0bb41588129021601e403b81550ae6294c651c2fb106d3286282853f0af1327e47984fd0eca085c1df8538993321f400882af0556055c176810b0b6a016429d853f0a8a21dc43a88f318da134c54c81c906492e2e5c58c9b10f52e2e05d858b0e4625444b785850a2e167c2ce82b3088621c415782ab1692055c0858127118620841338263031e0a44252842315470cf420840bb8b161c8c37a8951002221bc0f081f103ee21dc2428c9910fa327c43d89d10a1a22e427884f5088e11144388397073221dc28684850e42233c39186f512de05dc3ee87a70ede2a8c2a184a1040a26c430288d5026e003c5c58313106e091405d8b9e993f326464ec87d19371724438428f84c20a3c1334c99802207dc43b858b0e461bd429f801103ee21dc64bc1e111e1325624289d10a1a23b2649c5670b8a0fb42694b8b88d62e2a648c2671041082610483288c5b042c02e815705b6)))) (q (q (q (ReplayFast.packedGroup 6 0x20aa38ac4830e2938062e68896809f1414027466f8cde2972388c71106f1184630889929a1b343442c4dff8b9622526fec5cb109d37ee2a288b49a6701e46994df99a3e14f44574c3391f625940d782ed1866235a6b4cd6910b51bce37987069bef15246254df58a66068c25a4df3914628f442042e38f4216b425a821305c50c7603c831c9be30c642e24c6f8dae26d46374dc3876a370a6f7c827090620a26f6c2850195304660885868adf01e403b856e9bd718e40b54a41891629026f0c7911bc137a63b8820f05d1379e3bd87e910a2060441e4de58a2e2f9a6f1c59d0b420aec62d46cf801e145c3674de199c613f438b84b484df130c137891c9bbf15242bc4ddd827605aa6edc483127925865108961106537663b485ac9baf07dc0c64dd58cc221ea115c22b0559374e427823b104937460f082a09b9f021404087dd06b20de26e6c23b1239257e4af86ca9b97155c1ae84be9b93020c19743cf879e12fa6e3c00d0b5937160dc85590119370e1db849e80d71cb42f7872312a20b3403585a09b830bf42da47eb841a1faa043c96f12a2021a6dfcb110e8d36f6510881c922b1acc53b46f7922a1bda6ddc2bb14bd36e64538d9b8a8a366a6dbc4a90a522eca313c48d097d0f5e1e883d70e1627ac3134db592e625443ff88f90a062382138c35904e2284a6d9c2c104760a6a6d8c2c911c536be3048bbd891e2ef26d6c1b903b936ae4ad88049b53347c2da4d6f9ade22ca6d3c86b06b221ea6d2c311061e003a6d1c1a904262a4a33dc67b0b693686141871c94e7338c5394d9f86b2289a6cec647158d366e69285b49b330b244164d9785ea2bba6cac9a11055364e241899298bb317442c4d919092219451e88348bd717ac0d94d8f95ba1f1c4154d8d85ea212a6c5c3b70b3d362617788509b0f27346c2c9451081360e17d88409b0307ac0c64d7f915221b443e8847176a2062476c50711da29da2b6c8b1113a20b445582c90ad924d611c8934966f2cdc3044d7d8a7e22d26bdc2fb107d35e637a84f09aef0b2453b4d7583ee0ac2514c83d05f628a26b9c95119e535c60c784a48adb15b42f589d09adf0bec4214d6d8a7a297a676cced001d35ae27d8d350ae501b6453889f108a15140364d698cc221426b2cd651169359e0a288268e5f216c454872f108d359642d88a91752211a6b1c5eb093d358628b87ee947b06ec51e4d5f85760b2440e4d5d8b4216742838a3e95872b0c5104d5b958e00e40b54d5984fa038c1414d57823a0cc26aac5070af1354e68f89708e2324243884aef95de216a6a6c855109235344294d039a0622ca6a8c2f5109d353e54084489a9b0fec4254d4b8cae079a6a4c88f132621826a3c87513ae2042645c84f111e209464588909a8b058c19841e785420a7410d81e69a8724443af4d4186b2273a469c84b106e0bbc4694d3f906a268c41f4d3d838a0a0a69dc857114a2ea44214d398482210a69bcc4915332a643c04d3589f608b427f4d3380ee15ca698c5170ffd34be330883c9a5b0bec4194d2b85820a82694c1ed09fd31761778844947328e462e4d27850609f414287be9a4b0bd442c4d2385ea2152690c19b105d234642c884505de234268fc5450a7e228a68ec1ef09fd346e0ad88c69a33141c4204d179342345a61bc507186d2b5656a887c91b7236c4174d17942e20aa68ac84b01722012689c8ad10d621ec1fd88a69817302c2d04d11997e20b2687c28504c9343615a8d0a91a3216442288a711a222c2685c859108a1cbc45342a596360b6c16e82a500ba0eec27f4d09977e099a683c89d116622c433088a4986727b46194d058a7a141c5c64cbb90ae22ac4588cbb1059340e457886d11520c9c43e4b05960a216257bcaf7106134062a288529253161c49488d699ff215c45981451059234e469883699fb223c4488cf5107533ee42c88b5160b05144174ad595aa212a3adcb050eb533e6283885499ef141c45749e78476279a18ec07b063933d60dd88d6938f22844e388ae99e71ecc2cf4cf180b2016c1744cef8592209a674c7b319d2227a676c1f1031933ae18a8317001d33a628288ac99cf22845a188ae9453226444d883d186627b45144ce595b216d2671c233045613f2670c31b0632003a66fccdf113d239e11d88e699bf271c4564cdd9052208441583fb103d336e24584c099b3226c10c889899af28dc44d848b11313356330882688c712142314cd382b605541584cd1845e0c92667c15501993336531808c99970c0418188ba8aa306e42a884c09993003c3804cc788462062662c6b311852ad62ae85c48d171a2c18640fd81fa2ad2661c22f0399330618d846d0b8932fe2838c34997b28742828ba0951705641588a8b041e07ea65dc2c114ed32e6164832a996f14145d084a0996b0fc40af8233001d32be2b0855f118d318e15d850714bd0046007801098231ca4588c50715c92afe2b185c492b700e42c7895b01b529861f0836292ef0694132455583960c6413e454f86261712185c555061512ee17d84bb091a153a333c5010e6e2bc232ec32912ee09422f4c2890079153e16482390b6a1d143a187490cd219cc4a885ef04e609d44d088c11822094c60b8121076e2982287c20f03f90c1e18c8c6a84070bd410142198a9e17a42874203817621e40088abf10f60aec65782030b6a) (ReplayFast.packedGroup 6 0xbb41558aef95de2fd46964eeb9102222428688848f5f1ebc4374ee985f620e24e4c9610e8a19cc4e44ee79c6a2032629c2c90f492eae5d58c5305593a264a282fb1d121d125e3cb8b055904be21480f701e610440978bc680df14640374ee582a205d2771c18715593b861a684250822026c2598edf831e095a4fac88f13ea225a76cc4930d0538be5dd80ab0b5600341a484109bab15e45038a209aff161c4584b4b9baa21f259cc23f1695168e2d18d7f1671168e05685a304ce35fe0d287008b473b6440c8edb1dba211c02c82b3001a2efc45a885b15de090443e8d7f0e02222c46f84d5034a19c471784b112a2198c281829d086e168a76ec0ad050e259c1328263095604cc2084edb8842225a76cc02f191b02b41458429191a03da5e0c263178202b410a805c971326845c4873c925f215c4cf882c82c316fc2e08160827704f409d82748b77162c49785ba9daf05ac1984c3f987e105a6f8c5651be1312655a831918912c1e32d81e4827304e40898b069dab1c242bf46df801e1b7a769c53d14f93b4652b857e9d9f0ec42bf4ecd834a12c2765c1b7160e0cba4f3c66313cd385e70b888e811b15240464e2184823882764c18b0399312655a855d0636312266dccdb115926a64d4858a9d7f121475f4ec38bfa26c42f08ec3017e2e12763c20d03f502360e0808c8de714142a181e30af21bcc4784ea181923a823d3c02d005210643d34ec58a1615e2761c60511aa02fc06c4ec187ea15fa75fc23917e118361ab860c9d6b161c75a87229d7b213c177883a9d7709f46f682829d730adc2fd4eb78a92023251ac02914692b7e15a8ade9d6b25bc448888d143a2092759c07700f608dc55a4d3d863234f2758ca8d0576213a757cb610f993ab6490889e945f28bc4134c8980963222755c89f130e229a1fec3fd07ce120407483889d53135c72a4ea58ade3a92753cdc7001a32226c4c8ad090a227a517c83d1b1228ba4c2c86b10f6261444f4ea582ae1712570c1a715c13a8e4388d9311191fb642987ed107d3a86142827e91cb161c4728c569d3f003c0f88ceb05551fb63bf87ed0302229a6b9c5871ae61c8a74ec89f17b620ba74dc8ab113a14344584e99833620b274bc94b050535364f58d4c9adb33bc6b64e958a2e223213dcbe704f62072749c359137d3a461b18e6c9d1f215442c8cbf10393a362b085008eeb0a2c3ba4e8b862a31aa744c67313753a1e17d88449d0b0fb41f884ca9c0f381c1584e83904e28be439883d145e203a740c87d1062211c51788189c93392444f438b87fa0e2a73fc53f10cd39f657188a0952b016454a4e7b907629744124e79980216d273bc3eb07ce22da4bcc1eb055d08de7368979046e133273ac2330ae139ce4df880c87170d841c54935913e211449a882e95e72bcc44b4e718a5e16b2737c88d0a0a2242736c4cf183a132a735c3eb07ce132a734c70d1c89399e24584f09ccb22d444f804f115919be454884710620b240dd866e8e1f229c45a8845105e37ec11c81bb0e1d398e281853b0cf5398671d8e409cbf0bec11c8e5d837615143874d4190e6218c44c8d411079396e53585b68ef307d43bc4e5992960ac272bc1ef0f2213fa6eacdd510e929e653c832a9cab12cc10a84ae8c5f211c317883e9adb33a46b64e538a2e228266ac829106233544174e5180b2015c29c4e4f8f061ee43f888d89c9b1dec3d887e911b1385e70b884e9c33386442c422b84560aba1e0c38f071a0f042014e4b91f625e44b24e49915a32f44174e479146391628285789c87084c0d64e41842e0baa019c03100660a02630cc61111d38fe4568e3f108935b644c889f1ada226a71fc53d0dd538f612285e080db01b445a4e378a7a38da71dc05900ae14da71cc1a51bad38de5c68cf49c6b0a2c5df8bc104c6069c053805c94632e8c4638a3116f938ce05f84189c0f2eac0fd4ba185ee0cba313c35b0c4d27e605f87de93130bdc5d844bb847212ec70344a38a3e297a03ec54513f2146c28c84831456193c4f584a300fa26246e58b4106660d1434e86a30c0a235402482ff047e0b1c32e49f9974227e2628cc51050538c62db85b305da14ec3c24e0784720bec7034d698b9a214c6b488588e8310ac3a04dd59baa21ca317cd2f108905062448bd70bc226c431782b702822952717c9d713ca2762716c1af17291bae2bc86eb13e538ae4508527115d12ee25d8bde8dbb003c36e400b93f6094c0ca800a9bf30f0c2014b59801e338469e4a8b85e6279a152c5270549057e0af8a8a967b2de459e4a57810a2d6225dc02b097518b65bc8a56821b18b40864a8b80ee2a2a641c1bb190506f624781bc8aa3122c2a8499f8476267a6cbc4b71bf134ae11d8d2a990b0f1c6424bf5852a365a1d4c3a917e9012e10b804a9c53020c1984e278a4e12c20dec549037a1302712c54918321302711c547117538862418bf09c3f02440f34e1d8b9a20ea6a3cd47107d386e0d384b09c3328f44224e17947a20ea5dbc1a5176d385617d8e138b6a1d1433989eb143706ec50d89f29c230d9c2be4e0f86b620da58ac42f162938364ae81d68cab19543894d358916265a38bcd350e2e13fa705c28b1631276612089d89c13184c39c8de49187120c4cb88c29c0f184c6014c61911a225c4488c61107538164398821197a21da701c8270a0a)) (q (ReplayFast.packedGroup 6 0x2ae43d04c6f87d223ca5e4c0ab17912c2658484a48bd722bc45088b50bd62742630c2fb1061311e2fc8890988b08bc0e944a983ee063425489ac987b12dc4188af91c29304611c82fb0cb9303e28f82cb17a12fee2b18565001d2f7e1cb8c9897831efc13f403399c200ca2c1c2ef0b05086643a821910ed2e8e17a884c95f72bec4134b9d82560ab25bec85b047620c25b8c87508b6220a5afc5cd109d23c665e8823197a013c17e82ff0f361f3428285790e121bd44788bf7072e22ec32c8b5f0332064c0f24b5f890a32da5adcb5f0e15060e24786830306130a585c45b152d2b1629d8770956702e450f4aa78e2e39ac3a74a4f88d6293a217c28b085e2cc24b6c2bb05ea25b454f4a4f88da003a336c15d001d19ae42d823b049a293c45a82c1154e140c33584b3031e19b42cf88b48cd71e44088850305821c0411d87fd0f8a1e3c1a6886d11821ce439d873d186a19a438685ef0afe14ec564833106520fe4136813d05e217ec33588a8954f12bc25887170e6229b63a783eb09f9293e2938e27095e1c5c398874f07d62962516c4e511421c045168a311c5622d2518c70113ea28b60fb84af135a1d3c5f049f58592140c3c888c10e7a17bc19482ed14ca04a46ba40dd81ba037c04780a482a3054c0a8828293cf2dc42ce43cf8a8e0f3c2bb49c58af20f4c2bf430180f20c021a0c5dd068217ea2c1c2410b062aa24d6c4fd07d613fa4b1c4fd0a020efc1cf495f861e303a4a2c429051602ac0794325855e0aac0ab83249263240462348fd8a8a1d7218ac317062a003a466c287176e231c0658788918f0a1c3c4807702b6073c5ca456183ee0aba11ac94b0196054409a41c7801e071c64d8561046922fe25884af034e0d3c02e47e3903214fc409471d89ae1c723c0c21503551c767428e6c80eb085429c407396f21dea038c07100ea01cc00744338866104238dc2ed1d011b7e22d88888db3254445d85fb0a423b3c2ce46d790a620fc4ec88108da3212c12088368d9f27bc5e14143848609142f0839902851b2e0c381cc8d6b2f0c347c9011859007e0ca8007003e094408f8ab28cd722ec2a385788c17211c3ae88368be725744c081dd11fa0dda260c45b11d61e02239c4db0e9a0d345c3839108fa28b4208441b8636003a1e0c77d081a32aa181c10f02ea04d2180c07b064906461438262809b21c4555880d107629b44fa402583221a1416c80250f4214c40568bc117f2165401ac4ad0821009601281910d0a0b641808303078211cc01a805d0a6a02b40fb841a806b01341e283c3007a30f401a44738d0a171c2e68473006a164c4b38aad18c111ce3b4852d015a1e4a1e0c2d90452062c544841b015a1da2181c2d90b2a1fac130430183221a142e385cd05b22ff4157815706022a941314301855e055c1438b870b261654776832519a201ec6fc84cd188a2a94106c761082100960c8868500ae0844012419185b21b643be820d081a099a026c2d91775009616c8024806b0b6413082630fd602b4012cc9117f9004655383c0801f003c2398cc90d9e004436884731992003c01a8d370a762e8c2d286df009a30445854011801e231c5d180110e3a27140268b0b004a24cc6644011809a2c2c0128cc90b1e1c84467892d0e521bc40dd82fb04f22f7c2c089450986104c00840518b0208f411f85e1159e18242ac84c0804b19ac38d8051146209a4026802505660644164818f051e1b5a0c8c1bb009a2c2c2c58e0d0e5100960268b0b00a228c42c5872d0bde1c84357872312a21f8c00786b50d1e00944d5859f088a111c00888ff04e2147c1948549173a26c2028c04d1616162c39685ef0e461f8c0078ba30d960c0438e8303088a0aec0288c431d75014600786cb0576198c4b989510fc61ad434780250dae31bc028860b057a064456886830cae123407e81e68607003c0268b0b0b161c8c4a8895e8603003c365804d1616162c3f186b50d1e00940088721119e06ec55483010606090435788ff1b5e258a138c721119e06ec39486f10982160413b8273028e12342628b410d5e257413880b9017e2ec446a85f31b591c664668a128dbb2d6c34146cf935a1c62335c5c90e31182e35a868f1342014416488c1088e11141288207136111ce00788c7174619ac239433988b6050c20a8339073911ce00784730c1519ae17682fb1b41182e02689311615154e47f89a306b2284c22e88be809b003c38c85530c163324463866b0dae392c5be82fb001e00d402686cf18e61b442a28e128d9f0134463866b0dae392c5be860b19920bec00884d509b61b4452786dc809b182c66488c70cd61b5c7258b7d05f6003c3678473009919ae3058cc90e32173438d800f118e2e8c33582fb180211cc2da466b8e3a0a0c23982ed17f616d2305c5cb0e31180e080816705e6117405b89e70c15027611d8103016a02745c086030cd5262613b8279048a090c4c44a1f985a116c56249e588b6287a3efc1bb01723a4c4f287de93e3116c4f84adb815205bc0784a6787fe1eea45fc0bf117e1314261854915b5112e2258a66947728ec42c8241108931ce55e8c73099d1e062db85b311d23614176853b0f0a1e0277ac6731ddd3bce0f1829a9d730ae475c4c4f989e09f2778c8711ddf20ec40689d9109d2436735890c97ff2ffc4224eed855e0aac0ab8c069a5b) (ReplayFast.packedGroup 6 0x33c42ec8bbb031e201454f897b09492b365af884b109e1f6c42c8d5f14d620745cc88510b96216c566884d0eba14ec0a085f0959b29ac26a8acd100a110c3a287470cd23b8456ac5f310912b3642787db14d62c542e684d510b22e6442847db909e20cc2e685cb10b2216c57787db103a213442589ff98022f0a3edca6b0d1f213c21085cb10b6173442c87670faa212c347836908e621445cd84c110991a3e4258833109e29ac2e5885b19323454426868f098106a60c381a88dd327fc37445f3807225743ed85f294a32144427881d17322942535ca6b159a00d456a8b9789b60a5a56ac84f10a6172c56a885a966f2e3c4c94ad5909221344f2884a959b214c535884f0842172c42d85450b9a216442a8e8f1aaa11cc6a6870a953b37e414b4a6f8842213a535c84f1bfa35a2534c4290b2d29462e6885894632a74516c1a500e1067628d82c5033a2e5a4fac2ff14a127262a68dc0832b2bd4250849f032a0d024b4c791117d13ce27984f50a86150459b490f848217842ee860919963bca0a0c1c900e100a60148140920f120c71f48db84d22722466c58117790f3e24183ce8fbf16646b646eb89061baa3e0c1591d4919be2ae84fa8973204454f8864889f2a7c435443b98561cb21d3c12f13590c764b48586825f149c43d8035063a205c44488a70a0635fc39487210e1a233c357812f108a275c05c845d0832205c05c87f90f16262425e8578825f149c4538889006a22c443d8d7f0e4224b447e88b50e521c343fc87c10f16140c47f83a7082e106422b845d0af214ec2a4854f117604bc42c43a78a4e21ec01a8d7f0e5a17bc390892d074e0bb4647831310b210ec596882e88771e440568071034a304a1d3c527006a22c42c3852710f60c7440b80b71112229c28187230e521c8433e870d125a23f445a8579114e23fc3fc87c10a9229a42f284570d82268c2bf8367074e0ec421d431d863a00d429385d6863b149c01a88b1063a1e421efc0a9089e243a18ec87b114e02a4227842308220d344358359063a02c438c431d8152108c2278411067a2b6c01b8906825f0d6c25c8bf1048e09242ee410988ba030420b40cd945a34da01ac12f063a19bc29385290f220334097866b0a06042401a88a71bf629bc6cd40358a521e44066812f0cde042433580350a062b541ef845b0e03208c0a2884c87bf357c535812d8b662a5c68041098842113c03881250212120420083df07ca23ca084c1f7025a04a408482ab08ea32d4637412d9aea34a41f48da4824b04b409285608cdf149c06685d28cd7033401a866b094e1e442818527116a20c476d8701112e113c20882c901361e944fa8b7c8cd720c429388b5146234da1f7c527116a136c518866a870f3974441412f8a4e033401a8503070e2bbc0878235025e27d4380412f8a4e03342818035070e08d4097810e870f1c3c337838710362f4c41f4387870e30f4414438791820b243998e5b125a36842da42359d0e22d2097cbd31af5043e630881a819b03342e580350a4e140c0978429080e08d42c880710b9600d43c885290a4e140c259818f0312043c44a4235870e2252097c5cb0a4e033401a87910a0601c409784a70816103c2cb8289112a0e1c11a830386261e1211ac2e5046a0fbc18d830287df1714141866707d21d3a097c0cd063a00bc2e5879107de02a4144812e87df03342e5831d006a149c28183ef112a0e1c3ef80cb119a0c4c2c98a45035e218440687ab00721ce432781dc919b164c13f47df863617142c98bc0880704246ba43ef80e2172c01a87910a52149c28184b3031e062444a810f070f14ec0bacc351049043e280839f00f20fa40ba854f05ca043c1c38443026a026c412899f109d0e1e44a88250026213a18ecbaf04f7136c212834d007a2502066c5cb006a1e4429480cd09b61d34212834d051a2b3425980a903121044025812b0ac20c741c38c6d06ca0fbc28040cd8a4e1e4401a85cb0fbe02a40178503080603c466780cd05ca233409a873911b6110c13d8d0c819b333c03880cd02b635d2201c5270f2200d42e58503025a0494038856111b634346af84028fbf21c441d8861104a223c3ef880c81e302a421480f09753351c69f8417134602e4403404d906e21ec43a8ba9109500d601a8529177e01345dbca6500e1013601a804d188a27be71c8070806b01343c885270a0600d403881a50fee0acc6858403919a2f3a1f1c1a5031900d62e58034863b100c1f1831d157d23363398e16809b0a1c6db8bb700e100d629489ef1c6a00d41438db7119900d64f785290f2200d40264dad88b6328a01ac0ad089e108401a8d08809b27bc2948e35009927be3c8852713de3b7421085d293df174c57785a3015a140c2278421082227bc25687f70566167c72d87390e662dc4339892d1b5a2f0c4694daf916a21ec453888913ca21aa4b6c88b101621344b6885e9b5b21342a28dd49b4315145b849ef914e38644f78db89b0b357c5464c9b99363a3269bc66b106134a66ba8cb511e5343e1598ede9907003c2af8990939f1ca439082710de2233c3578c83139e03042c08bbd07b22a0c3044cd18a620d3c22883c8999311443be852f1a5207b44d6839e996f323402e4c99805e1db64a2828b08521db45024c738156343a599cb330e8930166028a5c936726cc0c645a78b4e))) (q (q (ReplayFast.packedGroup 6 0x2961fc857e803b02e42fe89b10c3218145cf8167048a029400e44d18f5a1ddc3f289bf18760d4c3028abd111a274445c82cd059611144d844658e721b1c41d880d0172105c5f784d0887b14ec06e8bab028213321cec28914d10dd60048896841717342e38af283d335dc44840fb8bfe2f7c3188105087d00262d7853f01f622b400484290416174c5cc81e915c5082e2d780dd15ae2bda0f4c00901ba14fc07d88ad1a3e16bc29d842f0be22c5457b81af1082360c602419793ea240423240098a96153429f87b90fe203ec45685af0fc6065c57b80091b2a1cf42f786a90bfe18c416487390cd22e04399865f17122cbc4ea85b1020a10f42f5419781ba347c29f88910842165c14388411b0600242d787e301f622b429d84cd035e065c674859d0e721cf432786730bde077413c80d5065d065e29f80dd1a3e22442108597050e360c00485af0fc603ec456847312aa39fc28186db0c9a1672004c0dd0a7e224421085970b5e1f8c07d88ad0a96153400482871082360c0f486930d222544496819706ea2abc105437582220b342cf8cf30a0622fa105c7f10f060e7422441e98eaa27540d58e4f032f111444240098a7e16bc3f180fb115a1fc43c187b90a96153457b82c906ea1ce439e86690bde2e042ba85eb088a1aa42238e4f00d222ec3aa865b05ea321c0cb800903d2082a354c2ff02ce32e22bac51d0a3e0cc44ea81671c9d0dd629f80fb115a0b2468f80dd0a76230467985030aea2af459d8cb306a612c473f833d031e2a7c01c83748bd714fc44240fb8b5e03ea06ec5eb0b8e03720a6c0b70299189644c853d113517ae06e80fb8b9a2bca07ac7f30d5103765d584d5187a03d42e580fb1afa2eac26a80f50b9639f461e80fb19d200bc2a0853f0a8617ac5e9888b108e2bdc31288b913a2111416580dc8c4b172c423886d0e721cec51586c70e1a1f1c2bf836b0eda21f44df881881bb172c43687fd0f1e1f1445c89d1088e0acc2f185fb1776186c45d881902ce00e406e81aa81f7172c73e8ce9115a22144578b990a96153441580fb0b3a167c5e58447088a0acc727887705fe2eec4fa87e30e92059c58b40fb8b9622bc43387390e761ccc51586c70e1a24b432f857f07f2189424f84a5033203ec223839d817a393a07dc4870fe21e0c3dc80bd1c9e179445d86b715ea0e7407d843e8c4b172c457886706d629fc43b40f591222eac26a80f5112a0d0e4468b99104903d65d58c3d005e15042a1889510c203d45e4880c81eb1354446887f0f5a1ddc3f2824d007203d422384450686274416585e30bf6186c45d81670c4a037606e86948c4b059c0d5832f10760bb40a08b9481bb189406e434380721ce4515862518c206ca07ac039090a03d445c83430e721cf451586250bde06cc4ea8c618332178c2fd861b1176059c06e4bc9851610a46468bc8981b365c4544bab9756347c6064bab9756365a61ec4d91a3e30f45d588ae987b136468f853d181b22a45d5c5cb0f6d2e96453853d115917ae6cb88a909aa2e945e98af714a231cc159818f0bd52e966cb88a917a62d7c57b4b579bf6229a185c0bd0c0a0c2c5ab49ed963a2eaa4efc0a3000e387a19bc355066e2e0c06983769313116422e860892ff23f44f6897e87c30d3426d842507220e341f08a9c919716bc5e1845b15de38c46c348018a96117c4b8479b981a20b40878829103620042c488230e421abc467882d03761f343af88210172277c61d8988821f303441688011036208c465810f105e162441087210d5e1ca438680b913be275c61d80d9185a0d4c22b88310f360bb455a85c5105614ec6aa479b93b202e439685ef0e461bd43e6875f0f36237c13c806b0eaa16040d781b70b4a01a445d882b0cb617ec5ef8ba50a2613d2087c8231002206c41080b9182620c408786b49827172441248cb981a232c4164c0d90423034400881b017220c408786b51045276e4ed84d2981b172c4124c018be61d1a5dec5af17792f4e45a8b9911412f3e45a88a11ac2211a5e0c1270d1d1c3e11a870e977b20a461e881a977334141fd4ad58a92388a566c2331a35160e0dd8582949705cc2d78cfb1ace145c5f381730e7a17bc6af8a4a950b01540388be103ee39dc6d2800f19a6294a53cc579140f281c3ae4a6f8986088425f4a6b85fe29e2528c2851771263e2238a848fb7090c76c450d8a2a1434726468f82aa042a2abc98f0aae303205ec4610179093e241896f12a21a0c303824f0b3d05ce53587db09aa05cc40e8acd109e173442c89a11abe1ce4334868f069a3b847548c708d1f29ac3ed84d5109e1734347880502e6207442c8acd13422b5439d47db82e62942347c17314d610a43ed8289166229420b9ca6b02e61a3a256c7751931069e210825d034e12b4516cc710821255651684b08db700e426a8a9f03ba063c0d784b11cc617c20d5c2f90db505ce5de840f14d603cc537828704ca098c1098b3112aa06aa079c2870f1a10a40558c73177600bc0798213191a2814064805d02e617346784bbd850e2f0421480ab177a10424aac287039225525e0cb5f14d52ef6038840d04c609942d581a118f12d7e1438bbc959b29ac221884f08421f6c566828716be10440558bbd8282255613e895511f52d7e535884f08421f6c56685cd10b2259c26a88510a2e1364424833d06a2) (ReplayFast.packedGroup 6 0x172c01989511d2a1ffa048c0330122254469888a0820f172c43f40338066101c6da4033820e25441608091003a168422185cb0b321ffc1db8503052a093417280210cc625cc11d8a77059e2244038817700660a244888253150236d404d8601069e196c24881e703c2062c0f680f90536017417681351dca0a0a019c071022e26b42488033069e09f40c384b4822f07840c5873f0535041e048866312e62544160823b003a1ffc2e5850314ee094c2d0889108860a5404d8411069e12440f08ebd053502464a889a10cc60bd4473811711820edc6d9823b161e00844b982c104a6005c04886011362196c3158a331342045c17a8d77165a07fc34880650a9a24b408384370b710086160808300421fd419685a38ffa172c3f2432d85ea0cb4348892d0fba2f0c3f0402181060b04010457592a237921a2c34d083e10442218bf3096900b6160823b04a6026c5c0879713722c0c3d8858d0f5a00b4394898106ee1e8c1a6841f068a2682244c587124a15fa1afc4af1caa14da1a2c4430821091e1af86a50689089624482471239078e39685ef12263064178854303c6089219ac4850c0217f432d85e1066a269c5fb4559842604c402e455185f62f0a23ac5b308ea16d2268cdc50ab20bf450a44759b5a3ba21a5c3ff06960e42191c4b1095e1cc41a5849084171d143a389eb0e1a154476288d883e7389c2938731095e29b427f401d912e082c00e88a10b9a22d423a8831059201c4066866b03e6063c398818706462df46b28d370cba164c39f432397c213f41f58573046629cc5d68d74819b20c445084d5019907ce038820b003a228425a834f03e607dc24841f3803a228410584b5069e12c42c984d500e217346b2849103e6062c13e828102b60c8a23ac071003a228423a81a5096212d42c9840f12ed11d6105801d1142168c3c8416580e207dc24889ad08e9007600e842109a205cc0b28599092e2f4c5e7883112ce137c0798b5e89a313441058599092e15d4038805900ae07dc29c849089a3059443685170a761344454887d171a364a268c20b0abe14ec105807103ee312c15984311dd90fbe0fb807086cf364c454416587de22842e688b50a2e0da43c781650dce25bc39d8709138a3b420b2c4d111520fbc2e68bd310620da445088b50a2e120c21586071582127c0c7833d02ca167c15982610b262e1c4a04165916a145c45487fd0f1e1f1439d873d0e1a17bc2bc857f138a15241d783670d7a1afc30285fb02ca0b34198457580e21e1455084eb80e207dc3b8856089a30fbc26885cd17a51346450842b09b2173445a820b1062259c5e7817300e207dc11782b305ae2b1462543ef88560fbc239883087df082c1f78b96892313f427f83eb073d11d654a8430887b281c2be422f85563bb4192822f099910c61558311061e003a1c5c07b00ee11d21bac20b01ba2ebc21884db0ba610f411a8473069a16d441787490e1e17bc59d846509660e2c5978374887b174c10580dd175e10c4239843d1082360c73c882a887b10c423980dd175e10f441c881b1aee1ccc496860a887b141c10580dd087a0bec49f8d76887b0d34239820b01ba136c5de8c6516761194259838b06eb05cc7308e751525082e44b80dd115e082c39d870d0b9a355445a420b9c0222d410588af14ee0b2c45085050b3a048c1ba84850ffa1e3c3e280dd0af21c2c3848a2b0dea021c0d98dc311de0a1c0c989b108920e6442388d5048a184a1bace01116a0dd4457420b912e173445788b504160dd66bb8830841722bc45a8507112e108406e85a308e621b4105857909aa2cc4217870b0e2622fc4b388190c9e17bc0d388470072255c25981dd02e60d3c0d785371b0201c2105c897084211cc43688a9116a22bc5dc887c81f702dc05a88bc81bb00245d580110a7603742e588af0a8615040d5820b06ea20c421e887d0842165c14588190ffa1e3c3e284cb06a603ec39c86c7137d03ee05c8507142e167c2238445059603ec2fd86c71176117420e443d8b96222a1bac5cb10fa1ff43c787c51aee08e439c8673144622ec3098491092613342ee81af13f1082e00885cb0012211c0d588af1756037429d820b106210844b3420b8b96211c2cc8d770e76082c2328bd28417172c436839d103217cc5e941ab801200442e5801d8b9a22d2008c871041600745d580dd0a7600443ba88251732119444640118416166429d80dd175600742328ce9084a00f421e83750fca1ddc3d68891107621fc406888d0a86150424280110fde1114223817301f613ac51586130356127c2508245048622ec0cc834088cb119463341ab826e264207dc6950e7206ac4de859e8023082c00e80dd09a20a5429d87e50eee1eb4448883b10fe20342a18541142e02e439c87330e7a19cc363865f0bde06ac4ea80fb05da171422b801106a6107207dc75511be091407d44eb80f601dc2388e8a89a3357477a87388417082c44a4465869a01c40c384b2803b21c457985c7112a2eac21e80dd003a1f943bb87ad112220ec2328825051629a2232c5070a7607a411c87390e76184c33986c70df2124c27584ed1446132c27983531c65007657985c7112a21fc21e8af30a7603745d5886108ca07a43f287770f5a224441d880d0a86150426886c90d9a1c3431486790aea17cc44689d1059a0b2c00e45758a0e)) (q (ReplayFast.packedGroup 6 0x35c3fa815b0ff2017c030804300c6010402280a70f6a020404180850b120b04394872d0e1a25742f7857f03ba38a41978517036a06ec15d819f061a1a1c31e415b8b32017c030804300c6010402280a70f6a02040ad832303ba0b94135432381ae24143fa42e58f9a2bb40c780d70fea0204041858906761cac159894d04ce098404d828506f5056e06b87f500be018402180630082011405387b5010602142c587290e5a0b04386895d0bde066c2be857f02b638a4197853d056a1494186868d0df9035e06b83ca83b300bc5e440d781ae1f3402f80610086018c0208045014e1ed404081d90c9e1f942e587fd0a8a2d8c383892d0b6a0bb417d87d11c5a0772135c1bb0fa1076602f80610086018c0208045014e1ed404281d881af017c030804300c6010402280a70f6a021406b81d98e1615f42a285a281af017c030804300c6010402280a70f6a035c3558dcf0fb1035e06b87e909b607640c7826b0e2617bc1648e2884d70214507857e83b3035c3f484db049a0214576864f0e1615fc2be85030646037206bc05f00c2010c0318041008a029c3da80850336145c06b860682b7017c030804300c6010402280a70f6a02044f040d792de3b52053c0a705ca1fd2053c04300c60114030804100be035c727815b1c9a1214053818f010a03742828b5b0af5056e053818f01ae0204042815b0fb20b943fa84d501ba09ac0ec81af099e0d4c3888b6285cb029c0c782c084d719545b1415b9676140c053818f010a2bb4327870b0afd029e05387cd04d61fd40218063008a0184020805f01ae393c040808502b60b9426b87d90b121ca4386895d130207740d7837916ee0d4c19e84b50a0615ec29d84d282b7010c031804500c2010402f80d71c9e056c172c06300c2017c0228041008639345b0897b143909ae13587f901ae1f840218063008a0184020805f1c9e0b94383892d0fba23ac2e387fc84d7035c05387cd0086018c02280610082017c727826b0592309c714426b80c6018402f80450082140c5a2850c814f035c05387f504d6099c1598e290d2e1c34172426b814e1fd406b826b05cb03745b1426b81561f2404d808101060b92053c0a70ff2010c031804500c2010402f80d71c9e037e04285070911029e1db809b0086018c02280610082017c06b8e4f0102020c0538e4d090a161c394872b0e5a25744a685ef03ba037c3e4840704c20a143e88dc904d62fc2203c2b31c51029e04d80810106162c394872b1302253406f87c9014e1e8425a84b1067a135c5bb437b81be1f220adc085058216240c7872909621c3452d40d782b61fe406b8e291b920acc15d82ed176e1f52196c08116dd0b062c4891f15d907ce0f98527095e389c0128aa682b70cb40ad40d781ae020434a86970c9e1c34160432d81ae02042c487290e1a2574160cb630daa07720adc37b0fe9035e19687f50086011402f806100c601041608e4d01ae3abc327815a81af0cb43fa8043008a017c030806300820b047268081010a035c0d781dd0c9e1c2c1bd8b750ff1035e19687f509b21f64040808501ae194c32789090e160de41a984d30a762d8a06bc32d0fea010c022805f00c2018c02082c11c9a035c576415b8e16056c1e5c7f906f717343f2415b810a2dd206bc4d9031e035c2c9826481af1f640c780d70102020c042809b02b62ddc1bc849d06a6134c64c853b0f9215ec172c92301bd056e04d808101061ac431482e481af020404180850bb22e5414388fb05660bb40ad80d706a60de432886b0865b0b042c4872912ba3abc576818f06f60cb413343b784ce0dee159833b8b121d4c714432d81360204041858d0e562534172c0df01561f22160c4d509ae1f643fa8081010a1634394870d12ba2604576837b031e0cf452d84b481af134c65782808123008449d402d805a111c2228600805b16842ce82cd0a421802010c973058228cc172866312a20b04048802d14ee0b3c2d087ff076e008422380190c02196c06b81030bc6186c0c7851712e608ec12682950d06051467f8a4d0f8a228458182530b120cec574809b13be1ca41a28981164221b2172c951058216843ff83b7059e00844b982e50032353a172c2c112e628ca016c951058216844b98a81004208ec48887ff076e23e410386010cb6198c53b802d01af0b0411d829d1a56086c0ff402d92a21ffc4b982e511f2081c16085a11502198c11d8911076e00842f1861b0c02196c1298a7713be145c22480490d461a0c0bf80d701fa0d1c013802c81af0b044b9895105ca1ffc47c82070b422a04331823b12220edc01085e30c36180432d825314ee277c2c5872d0bde1ca44ae85fb0c8a12340c08b2d06620bc406b8ac685cb25441608599012216843ff83b70f0e221c2238021059e17ec17282f30f7a0bc445d83cb0a2e227412682951976180432d8d770a06198c4b9823b11f236d40ff834d0e9e1c9c15088690cde14ec21c843710f20fdc4528b690c190b964a8859901221ffc28b889d049a0a5465d85030cc636cc0f084fd09fe158c3a78db483db1ef43c388bc822f0b044a8887f0eee16843ff83b7088e00844b988f9040e17f430c86010cb608ec12987ad022e223404888930cc629dc4ef8b811b6a0cf41a688610b121ca44c08bf1160600e419d8376822f25443ff8973058208ec36e40918122) (ReplayFast.packedGroup 6 0x743b980dd143215e4625870b0e120b2c1668a2b12a21bd404381b30b3a0a1c0c98dc31072305419a438d910a026444087071112007429f8a1d12de1c246aa40f381e632620d3c54b080d04e672a84af072204e44cd8536827312bc1c8838d0a522caa04cc099020e007204cc0990e0e16bc2e981a7111214ec2a2888309aa10bc2668b15104606bc41c8ee91809026638385af0ba6069c23e89eb0dbe220c1c38baf0512217c4378359098a06bc39f8707111216bc2e986df110611f44f581a7070e2ebc42f886f1326303c1ac84c5037206bc2c086271682033c3b985b50e8e1d2438685ef0afa15e45808329065e046c1d983f710460acc09c832311f6064421c80b10136026236fc1a70e0e222426a842f162a208c41c8ee91cf111f638385af0ba6069c44486950e161d146aa888508fa220c26a842f162a208c7748b0088fb069c38384b7070e28840b986b70e21069e38388890ee6202c0d388830a8a11f44e485b50b661b7c4ae864f0d2e1c2c4ea85790afa2cd428e832d0bc51b7e405803d034e18f442f803911061514383847d0b6a0bb41c38889153e07740c781af172a09f44118593141e30d231ec4db084a1b7a23ec707101621fc0d383871106151444487730e8a1d1c3a4864f13d61c342f78b410af22cd46aa89d50a06147444283790c8611f412681650e0111f624b8823033e0a1c54f874110bd0e1e441854510723ba40dd83870c7a16d20d3c4d510fe1c1c44485af08422cc40d384b1167625540c7828d12da11f40b285071109069e43f84211662135438388890a0611f441c8ee9051a11cc0d384b3069e1c4c4b480ad00e22ab4684826d0f5e06bc29d88da8e27221406e8dbf0bf111f643f84211662135401e870711120a1c41182c911821ce43348465069a3b8423e83908e2300d40b247078b9a21fa37ec72d0bde046a238c07b00ee11c2329c8f70d5e194a2b4c07b0ad2329a37dcee3096119b63368ac68def113c40b46ef850e25da373ce5912c91b7e1a689408dbb29e441046b785161ada36dc28b14d20d241c28cb68a4b0de437d852483b3076436cc4251c5d106e1a6874d09b6250420d84108daf356420846d58a8a29e21e0c3c100e11b261898e9712f91ade05586b68d7b02ac14286b792ee01c2358c9d915ca19d22afc55f0a011aae03d80771d211a362818d708c3f10443be8df500e1119603881c91559106e076803c87af276442e40cd9112119429d887b052e20bc24b87910aba033409881270eba0abc3a48d25185621621eac31908350eae30f807087371c5c25a421b98be20c2100c42708210016002848b0a8a0f5c2d987450e8627ac37a84bf07aa2902002c939139a1bdc10d893302960ef435b84070a8a290473386b30b3e16740918201075610d419680050735086e24585450d561d1c2fc821b0d1a3552355c54515c91a4606e869086230c4400746a9840a1a96091844886230c4470346a38f661672348c53f115514560d0828500621e22289c5150a260c8a346cd790e111a1e0e1866d8c8e0f6a335c5810e42233c13885e115060f6a32ac7210d5e1ca4378865384de1062328c6d710e912ee60186730975193621c83228c8b0f2c191463d8e8a1604377462b9af627fc441408590ea220c5598810808302e413c4027804e0212016c041005907b602081ec866b010401383348417009c020820a8c53009c020898881f7009c02080fa8617009c020830a8c47009c0208ad48c37009c020890e89e7010401384f2832b010401381948c33009c02089ce8287010401381428c1b010475c406f808201ba1a0c041004e0d0200fc041003d182e0208027136d182601380410db109c6013804104e1154e02080270aa50146020802700a1181602080270fa50ce60208027067104e601380410271180601380411d8511a6013804108d117fe02080271d9517f60208a348017009c0054029808200a203ec041004e01f225dc0410975119e020802708cd03f6013804101f917ee0138bd6830301040c045e5808231da169c04105a5014e013804100a5178e01386228bc3009c46645dd8082009c5cf45b980822ec22d1c041172115ee0208b9a8a43009c57a444980821122062c02700820312286c0270bb9127601385e08873009c46a4407804e010445d43db804e010430443cb8082009c30243bd804e01042f243b7804e01042ff4069804e0104034437b8082178a1bcc0410c0101260208048867701042fe432d808217ea191c04113610c160208ace85cb22740d988aa85832f841de849084d701040138359139e16320dac8fb172a0c6c065415b9a72215a06fcce104f9025628083e912c500ae02080270cc6090446287c3060a246c5f1814907b6031403480950cb61a0c52a82a304022bf2013c0270d5e1e9a013c64b0056009c0ee40d7966623f2053c0ab082212d46448c70810b090c71e40838b92171c449408180ee01e4218832480c731b43ce40618dbe21ea02fcc590b39011602d8af0802b010400a802711b1010e29e8ba68083020402f80610086018c0208045014e1ed406b87f50a8a29ec5b140818ffa017c030804300c6010402280a70f6a035c3fa808502b61fe404087cd065a024406f8589035e06ec3ea87f10e521f44189870d0afa15fc141853b0a0613f427d854f03ea0fa43364081849a))))) (q (q (q (ReplayFast.packedGroup 6 0x211411a80b90d6a2222036cdff00da0da46d7406d9bfe033444f88b5114e1344043848316ae018440b878b00da2d0443d8dcb0c4e03ec50f406d916a229c2688b570de227ac3a3870b16f602f42bc857d079614645b24061819a227c0308d21105e03cc036839d1bfe021c45380cd10f6137c066889f1bfe22d43c5836911fa01f43a2406181e6229c6ff806d051210a406688b5015631cc3ca81a1030e23ec5ca887b00c202c41768c8f0e8a1b1c20e8da70ba61b6c51640f380da0a241ce8429019a37fc26c802f0ba605d407980ab18e625146468a050f2a1fac347847f056210441768da50ec226b47324175819a37fc45a8a4b02ea0c365428e511c8201c40fb8a4880db0c340668dff00d90c366ff88b5108a033444f84ad105e34840388935115a2c1460881f705663bb4532830112c503366ff88b5019a21ec44a830d09aa106c2178b15105e2ab44228239035e27c4444441b861a13540668465061a21ec066886b102e13542f987471bfe08d4647430d819a37fc6d740cd88360c3426d8dff084a1e341a685d31d5212cc2398c710e620a3420880cd06e9106e18684db1bfe106c2f48287084a0d342e98ea909660d2c638873106be0334208441b8e822252186c30d112a1d042f4863c861b37fc1868e0b0e1d0c36422887b102e02e46ff88b5112a10ac239882f00c23a22174c42508350a7e2ae84cd09960d844b181e984523b2203ac0750bb209940f48131062627744b281cf0d1e35d203ac7eb04da2e542e0850109fa0efc03a426d830e073a0f4c5d904ca04c46788de905d22ecc2b1820f073e13fa0bac0dd1c91044e45888ab114a122c29e88ec80c7115c555810700c61c2c39c817510e21114223845d08b21ddc0f4888d1732145c2bc8ed1104a167c29d836905961c9c191883b193217141e581b7101a0bb4020896b022507a6136810702ea1ddc2cc887108b21174223844500c61ce434a8825059207a416788c106520c8c28183cb05ee0bc441d816502e509b608381750eee1664438845908ba111c22280630e722aac35b803d101a09b42cf82cb0e4e0c8c41d83cb036e0bdc020867512ba044c26d834d084a04e2136c17510e21adc083877708b21174223844500c61a54283851f0b362244191832907960bb417b82f1107605cc1f786e682eb21c40ba8861020e2aac031873904da26844128b4f08b211743bb869508ae16742d08a170a3e0b34393889106f60c8c41d81f90c760f2c4478ba1176a05aa0bac0630e7205d4136ca11111905d6031873909b616742818296822713dc43040639556041c22b867302ea018c438845d0eee07e444781130c4614ec2e282ed04da2e24412829f05760b2c166872702e60cb441d8c81074a0104773429f9556115c089853b0b8a0bb4605826d955605d4031845703f200d4089853b09fa07842e282ed020e21c422e888f0c461ddc21b8445088e0cb416583290d26198c14f83ef02e5044e4388457155605d403181f9111e00d4083877708b211744f58113088a111c5cb886106b213140dc83cb06460b2c25141f989aa157455a8eb3157a17c45478c6d09f61cdc280826d03f2153c0e64113822621c40ba8063155627ac3398457061a302c15982bb0e4e05cc41d8c751436223c26a855d156a17c418b8cc3194209b437d430d820e1ddc22c845d1556115c1768ab5157e171444780350aca13bc007883b172a231c0c386ef081e12d2089c10710e21ddc22c845d00c605d427289eb0ce62aac2d7859908ae20941648b8913420bb439d87330e7a2ad438689190bde223c2bc83310c4e147c28e8b4109de20ec08982f10e2205ca089c3db07960edc034849d06461a2432d823f0226079c18644ef93e60bdc21ac5e107b5018e4388aab08ae223428b84ef0b3a1cec38685790a761714176873d0bde018c08d843480c7223428b84ef0b3a1cec38685790a7615fc0ba8a2b0b320e941fc83af10c2315c44780630d7110d65558457111a145c277859d0e761c342bc853b0b8a0bb45cc882514562de4339843489df041c555888d1732209428b8a2b16f219cc22b8871088a111c277853b0b8a0bb421ac435070d0e161c28410886b041c22c845d15560acc1658727064620ec1e58bbb044210d2277c10710e2116422e8447088a2aac5cc882518960acc1658727064620ec1e58bbb036e0bdc21ac041101905d608380dd1122141c0ba888d0af2121438489510dea26bc2ce41759122037433981070a0e1d4c4388435088a111c0ba87770d6e2034083845908ba22442838aab01ba15e452f870905961c9c37a8323107613bc1e580b90b022e123a9c89101ba285c588873a8e7f04a4347472785660aec0c88173062625f45e089648e272e3467e47079b260d6429d898309fa06bc4d946df90c23a8c447454b83920bb46ac440d8c3e026c20684b50b5a063c15986ac821b11443be8b8b021a25e229fc19b126d11f608385d0871b041c2c38886820f041c043c087003a05cc43f809911022e8c2e6888905760e1a043c08710461c1c4448099173222021c3c5171851021e04c808711021c1c44483870a2e0fbc1c6438788fa021c143801d070e0fbc2c9822e88fb026404388810e0e222428b83ef071a098c157808115490e3615982d7158a297a043c38d104602644408885090a1c1c7758889052a) (q (ReplayFast.packedGroup 6 0x221c41c83c7111611b4527886f06be03bc22b8773087622241c687290bca1bc442681491102289c1a9871d110633d43bc888488770f1c1e8c5c911150f1e08388870b160d7c07784570e4224b454b89cd109a22141dac78500e10ea6218838b8e7e0ac21afc5c3020e221c445845705da177a1a5c82303522132077c53b020e221c2df80ef11150c8632a858c863f026c4ad4237820e240c44341e585f2101a0bdca4f0bad052608388870b161c8c4a885171182208c2cf82b312de09a418f88f5020e221c2c587290e1a145c2bc857f07a6041c443858b0e42233c49687290e1a1c8c37a895112de1dcc0c08517179a0b2416682cb104605ec19089c90292160411b84a082930524304417b8a2e285c0d987c7090a150c1da83230cae0b9c1d484f502f60792190ca0b0b162f3416582cd05661c8446787290e1a1c8c4b782690a2e0a7c2c084a1063f063c147429f8a2e2fa42ad86ff08fe0cb211bc107110e1624391896f040a1dcc2c08a0b0467370c3524231845a08c44af82ab0e7e0a0a0e3c73f055506a614a838d0e46008444481a91746222c2e4887e835310ec1c64197891e12720b0c7210d5e1ca438683d907a2290c5d341398576041c44387731356162439187290e5a254438685ef169a11fc087c4a3089103a613484b701c705d44f7408b869a3aa426b84b3052e11cc0d4873118ce14ec04580e30c3e10446388c85078e11542ae80e881c7109420f8893083e135c1a684b308e63aa40d484cf01c6109c1a980f1907603ae05d858b0e421abc73940e98a06110c638804b02562aac52682af10b6280c42c40e38982022c26b847301c600f40748425052503a61a68ea909ae187c2088c710271038e045834d1d52135c25984730352319c14b839d084e187c2088c71190a15742e7408b869a3aa426b84b308e606a46338321052e022c07180a91ab21e441ea8e7481c7135c14b834d1d5212cc23981a918ce102404584c101360c84398803d015e2c741c88131055e0fd454e80e30b9a0a4a071c53b0a0638ec2ae8293003a01840838173133e2084504875c811710241a684d7096611cc398818f052e022c2d38531032e00f458e8bc502c20ac42e48a39021e026c49b8cfe8117102404d84d7069a12cc2398731031e0a5c281808b027200f40768b1902c208ca045c4d708e60a5c04585cb0e9a03a414680ed01d6038c078879081170d3475484d7096611cc0d48c670116102404d832100e20a5c2818161046e03a43c881c70152100c51c8cfb18a6043a074c409069a3aa426b84b308e606a46338321052e15c471d835f071602bc1a580e9089508de04d84d7069a12cc3988ea90352063c14b8503053e15a471d835f015e266c1c880e90466293c22542338466224c2c58a8d0e460acc4a882ab0f5508ce42288b1105e08e449b41618812026c1a68ea909ae12cc23981a918ce0c840c782970a0608dc1198161072200f42d380a90f2215c418b831f116220bc42c82b50d590c7e6c2892e82c3054c0ab8acd0e62266c2ac82af02c20c7a260c4d70282313a239c34d00e20694259442f89fe13f469983eb1839044e6cc811286eb0fbc27e406980d21a2a145c3d90a86101a13dc33d1641014e0298375108d014e268827b00a634bc41f427b8516014c1ba827b106a20dc423842f107d065e146878c80a720ec2398835010e172c423805309aa20f428b828b100620dc01c84b71072130453c876b032e1d142a6864f0cd9014e1458803106e172c04388471072130422d87450e861d1c3a4864f0d8e25442f985ef153e30b458f883d13aa02d40298517036111ce04384210b96211c145876306d21e3441b828d08e620f42bd84c1020d0a2e26c828b1035136635b84ad19321b6431783758b9620ea145c28b0b2610a41ba8b3102ca20ea1bac83d1c3a2e64422428b8852165c70e884508520a2c40d8b99107a20ec2e584d9052e0dd41ef879089b30a2c40d8e1d108a2e6441e8839107605942e58847155a20dc35581cd11961bec3a1850313491346043883a8383070417b827282771cb42f78721119e0be409d832a8977188c09ec329027a0cc2251c2cd1aad11fe28e8ece88570cb46f541658066021a0a2c503028a2c742c4872312a201c42cf80af0566158471d4145883e0d344d48410820b08244e18dda813307dc5328a95092100ce01980990b9600740198599020a10ac3174105820a172c00e814502e600cc126859900e205940fb8e511c822922217c10711fa24c40834105820a172c00e8033049a19843ef4105806602665cc889880670b242e5801d049a16642178033028a05cc04c8711001230dc3c18c0f17a2147423f87430e8e1d244a8867d0e1a17bc68b857d06622c0422382ff05fa0dec72786310c76117c1e6816b0e8a19a42208b81020911fe3ae8876806710bc2e5801d049a166401981730e2211fa019c03316a911fe0048cbf114510be2e5801d085e20fc3158874885f172c00e814502e609342cc842b0a8a30dc61a88410a0601c40fb849109fa2a54776442b859208e417d842b00321972215c2fb0975106e047827483a320845cc887282eb07440e98c4504621e12079c89101ba141c38940cd81ba15e2043c5cd00c101f6197811b13ea01b60b583b70c750186036806100fa2d7c0ba407d9bfe22d443d8061102e) (ReplayFast.packedGroup 6 0x1442f85890e4625446bb88850e421abc39486f103522134014888b01de153c189886f0a761574441835914263104262410f80520f42074c029111603a4426813908a903a60748881071a1c8c4a8896f020e221c014888b01de1dcc2e488890a2e282c0a4859f10720b2c2a78ab1046503a61c687230dea254408388870052222c2e4888902722134087888303de20e405d80e9064d07be08788830052222c002885f0b92222409c884d071a1ca437887230dea2544077854f10de14ec1938359098a01c40d78e38821f00a444585c91112041c44389d3027221341c6872d0bde1dcc03881a5021e099c14780ab03921b22087c2b3177e26ac1d2810e827f2efc1a783aa80530e34394895d0052095425b800510be1c84396892d0bde272409f82ed174607bc29d83b50bd507be002885f0052095425b895d0e4224b439685ef139204fc17f870d03de220441c80ef0afa15e41fa83f70a060f6c3238ac70072202c21186bd104609e44448a0d0b5a12041598d44827f046c2db874b065e04fc1e583db0c6e191c6ad4255910615141c687290e4224b42d986f10b6a220c2a28107110e001442f8b4105fe0bf427081ef110200a441c87730e1a26042be857907ee0fe42f1850308ce1a7c4c983590c4e163c2c0850d068e1c8c2588719011e2c844b9818f1016095435e882284f3041c44385890e4625440d4884d122609342cc82c914ee300c460888505da140c04c807084eb39dc2af41ef800a041c24b8029107207bc441823789c611920f7c107110e001442f85890e521bc42418545132607ba044cadd033628942bf4029820e221c17d8089110216240a487210e5a2224506892d0bde17e4442802912b23762014c107110e022444085890e42233c496872913021c8c3318269000a217c3b9811110de08dc42688e90482246c20980bf0d062ca42438028846f02244408149111208dc41180ad10de041c44385890e42283402c8dc70a06233c00280a917f2202c0c786a70b0224f211bc107110e0bec04488810b121c8449685f9110a052444488cf0e4625cc4b78a0d04d200143b981a9033a26ec42682371bb21ebc054c059084602a43c940d18e42233c4dd82390e5a17bc391897312de0cac129813b01a2023c0b581950c7108de39088cf137608e439685ef0e4625cc1598b8b0656094c09d83a501a204642154089820e221c17d8089104606a411c8589109a1c8c390891312e624b460185f911122834442852716360acc5c58251069e2382044c107110e0bec3b982370302162442680890e420acc49685b50a7617ac1ba8791015a054211bca3111110546464807081130bec3b980890e461cb40a889510bde08242cf41518e4601ac4a88d8b0891022608389ab110d00160a88883000a041c44388390b121c844678089111608dc13a8a3d109909d608388870b1214ec29e888510de15242a3872d0bde03bc2e282ed04ea030405c83cb0c6e172444481490dfa22040b580e91972208a13ac86f0e42233c13a82790b0212f432a4237820e221c2c4877304e207be08380bb110d022608388871dd224ca002c15111060014440848306be02240f7844d0b92222c16d8881110a222c29e884d0d0a23c20f7c2371111022608388871102220c07780891112145c330888b027221345ae854e8113220c440835f03de31c42e4807111160b6c426868503ee10bc04442db820e221c17a893283df016c02b81ef111228346ec8dc705b60d2a0f7c107110e03bc330888b027221342a7831303de14ec2b183a9184633321afc88106be0e0429782170422222433083c687030d7c440841f01de0e0444485390cc2112c4458139109a153c1898bfb09f2053c15843818a06041c44385c91116151453e435f8a06041c4438ed3110900160a88883020e221c1af8503070214cc2958217042222244428005078f222c09c8b4910990e060a8835f0a060d344418107110e107c3b98c71082201c41c08823146202b4444805d074a274c54686a513390e0608388870352162c42687290e1a306c2bc88850a761514181888a86bf0d340838887083e0e04638841100e2026c25a818f034a208c2c5840d0e460d7c4444381869a12d40d1c1a300e10d7e16485e6846f041c44385890e4625444b784970ee6221435181b313a2370c354415186be022c440841f01de041c4438237078e11342c487230e521c84396896f0e1a24b42f7814102a20f3421d884d17462884197853b02c6134c1c08480887701c434285030af214ec2f583b509a60d846d243cd9102208c3808a1d110a01c46eb81f71c8606b402b8a4882a3041c44385890e4224b4394870d01de250c2bc857d1442140c28283f5109a2214240805502a2320a1e3c5af08f908de077888b0b92222409c8517046e21343868cb10a9d0d7e41c808b11020d7c0a4888886bf041c443841f0b121ca4396870d0bde0f4422680ef1dd20ca419782b302c616b424085031d8103be1e3888b149e041c443886f06be03bc21d88830b9222242c5872312a21bd409c884d0ef20c9e4448107110e1dcc442850700860c9c52083cd14ad10ee1af843b078e222c52781cb020e221c43784570b121c843578c3e88ab1724444443b88ae0f1c445843b020e221c42f886f0b1e1c843578415149e21bc077835306b22a64441443b820e))) (q (q (ReplayFast.packedGroup 6 0x7201acbdd17850096031810e802306247634009806a037404280cd001228dc24b801100a603cc04c8ce9004a380c11c894681e7172c043866100390266066803501ba00443894085819a223c0048035019a228c00880530b96007417d804e8013161400482790b96171c0798060801300240438085019a223a042c01100a600d40048061019a021c17d8ce50e86026411c8ad111210026008805305f604943a485ef00120214580803518d10216008805305f604943a28009006a1ecc06e8084801300d400880cd1452004402982fb024a1d0c01a8951118200243a289eb019a021466e867b08860ba2042c9eb0ce6004402982fb019a1adc50d8084801300d40044125819a00d46d440f3819a00d400880f2819b049428180cd09aa004404586fb155a1aac0e640cd824a033401a87b3068d04960a784d5019a022c5568acb069e00440f480710df6049401a81530b8e38ec730832482a708bc5c585d2801708e4005414f806a037409280cd064d0496002801100a6172c00e803501ba0334092808b09aa2ab423a81af0e8a19cc3fd86dc824b00d406685cb003a001406e8a791c09033601a802500c2033428187b309aa2552066c1250e8e1c3401a80cc824b004409285cb003a00d406e8474824b009401a80dd00c2004444884ad101a014c6aa870b0d8e018c4eb8870821f171c03040f98666009a04cc025104900d60088035024a14ec002807114ca35d409480f9021e02642e38769003a2aac5f0847507262c8c3a14099806a01c404c803500e229945df810f1aea086409482b3024a00440a785030f220f142e9855d02a6104412f81751bad054e0308425085210242ca82650b3e063c39c8a2b0c9e12e447a888c829f00d40388a6505aa043c0308063000a35d4094810b00f203e40088be1027e0e4c22086d30d8e053c2128429081216542c8836304ca01fc2678ba910e1053e01a80711aea2f845328129021601e43a7821900ee0494008841104b6097c2cb8dd7098e074a087c03500e235d453281290216053c10c810f084217342408099177e0f0c1dc8be0813335d45328129013104ce1f883e50901049601a83b4812b1f3c20b4035824a0aa455080590922055c008813312c6025418085c70069049617681ab00e207dc2b08219024a12445f087e719c626b41dd83b90a7632d40078ceb02a62a5400e81d1155615cc2de8cb30e8a19cc0088e7b03f306bc0d6412580e215843b28503056607dc0d582ed1c8204941188ceb0ac6025401ace5103f200d2118c06100c6396c00e412580e215843b281ab1c82049454a821903ee00442e58301073e258c694813303a234cc728808b080108660fb804b058106ae012806105da004403883ef0ac20acc5df82d709d614ec65a813302a60c5c00e85b50e8625440d582c117c204fc1dc81d113ee22320e8c421090106ae4c5806082672fec603403382660baa008c0330626171c0088071060629946ba81f717f604a466989650133390404c401180e200cc2e38313002206ac1418d3d14e2314409487c1021506ae0198313007e277414480cb0ade05742a7403f83160e2c53840118066172c008831314a607244ee8b9519260a241d486c90312164c73084b1064d00ce038803300c2021c086803f1556098417481ab03ee0e9c1188a588357021c0d5801d16ce1d144f58891111e21c42458d48807f00fc0198061021a009404381ad03560c9a0d6cdd71c8639c40d641659c622d9a01fc03300c2021c002801d035e07240c58aab007e0594718842f0e861d1c28187650cfa1c342b080f908820e4c658850082cb00740d58b6719b208643a3897f0e1a391a01fc033010e0184237818b030e0724086816505d2327c2b5803f0b5214c4218840507420fca0b2c03500e207dc217403396a2166400e80050b0a0594019826103a221cc53c853b0d222a141f78e510ee20c92130c4d501161192019c599003a0014019830d04c22be43888c690db90986002801d050e0c3c06e8071034a098409f850314f21adc1438071148a21d443b818b1866334c065430f806a0fbc038842f07c50c360b28599003a001444c830d0daa2d2a186c5030f6601c41f787e7135a08c6118857283a3140c54287b282cb145c00e8661092e10842cc80050b0a074443a816516e21dfc53c8cd50d22259c26f807106d215ec71841d18a2e125c21081d116be294463980ab05660b540c78b0918e22a8a0e8c599000a16140e88a79061a1a42118c30f04610a9615284ae868f06ac0438327911a209465e889084af005c00c8256864b324415542db82e6215a13cc01d116509561cc83950c9908fe53984ff09fa0c941f584308467150c2bc411f83362f6c29f8251023e01ba0f7ca5d035e1692063cc210b71031616380a11702031a015c0930835001e3a582410056001c06241a9847e12720a4c11904a5051e0588a52821b114c08641398ed216a43fb410f94ca35d40ac81078252042a002c00510fd03be1fb85470aed03a61ed8249093900a60a3814b082d0016087888901d2208c08388870b121c8c4a88d77110a1cb42f78029111603bc437800511062ad41768b00800b041c443800510be03a4411810f11120b242c48139107208e409d8721119e1ca43868029189a070423483f70a8e15f209cc10f111203a44118107110e) (ReplayFast.packedGroup 6 0x91e673827881f70ccc1234001800203ea00dc01b06810a3600c860a8513109c1ef4287883e112a140c41f14cd09862118ada84bf14ac70d4237999201c2004c009046d08c6004843282b700240ad41ed801207b2117c009164d08b60048d6e843300246cc42178012341a105c0091975082600488d083f7002469d41f380120a3a0f8c00919fd07660048d0283a7002465241d180120e0a0e7c009052107360048292839700243c341c7801217520e2c009115506d60048842835700244584191801221a20bdc00910f105ce004882c82bf002440a415d801213820acc0091149054e004889c8257002427141278012137208bc0091162216456f889e8227213c08b8824821f229c4228e21113d041e1ac832080ef35644f6403f807e01dc69e807080ef00fc03d8313075207c4038403f80120c4c09382ad0566041c087807703c200fc01981131162227474d81590b3e14ec39c854f14560b946938e9882270c4c083810f007e277409382ad056601dc0f0803302260a143df854f0a76054a089c0090626041c087803f13ba01dc0f0818901620a4c0648ced0176324c2c481130e42153c3578457082d049e1898107021e00fc4ee807703c20624058803302aa1a3c0958ced00b2049c6498d090226153c22b87bf01ce104419e815d0b121b0c05d415d801215b2089c009006614ec674815d022622c20aeccd70b121c8c37a84f111362f6c415415399d2054a0acc009116222ac64a889c82a716245468723115a36246bc410f9c0e043c0e3410786260a0c0a981cf0316041a0a9c31314a601c2019c31300660a0c0a98a7100e1054e18980330506054c0c58229054e381a0a9c313006609fc0ac82170a6e0f140ae8a5302be054c2594159806605640ae815f86260a0c26381cb00c105761898107820e0ac20acc31305620564083c7c1020d0566189803304fe294c258815384b2368a019c0330061053e0048d111155043e70381fb00ae1a3a019c31300ee07c4019407799a6041a019c31300ee0374527854f0a7600cc0878155055a0acc09f850314bd043e189803f13ba37b4019c0dd149e153c0f58313007e277408780c901ca039c019800e821f0024189803f0526277206ec0090bad01de004831301ba0a0c0d788b1115a01dc0e58929114d01de189807700c1037600480770162153c22b88b10cfe21ea03bc07706260374087814f1c0e08b4158414f8d1e015c0948a471691043e004853b11620c4c14181af183a159c4538a6319b5037603b8313020e062c06e8282820f0aac08382b081bb0024189803f13ba01dc0f5822d001e032c14280e701ca175c019c13300662e74085897c80ef0c4c03c807701ba05740aa80c90a9e0c44156853b007e277400488b10526163c394813f0e1a092a06ec313050603742a7815f02b227a206ec00906260a0c0d788b1115a14ec0388a53063a229a03ac0091afd018e189877900c300240bd85c480a700240bd8ab4806b002444940258012174200ec00913ae21e2004c035001205cc03180cf00ea21c4012828700a63bbc339869512ae01842e38075004a0a1c0298035001205cc03180cf10e23bbc33987450cee18cc05c8ebd003a231467285931382272a012c035001205cc526803500ea018c067828d007a037401284d507c21192012c03500c60374067803d07c2009206ec825111a2e640874075806a01d400e800902e60bd406e8aab0b6d037606e8035001205cc03a801d111a21c417a8063019e1d143a4864f0cd219cc2f787591dde0ca441282b30bb2063c0eb81af1489037603a801d006a21c4004817305ea018c3bb849701ba223c56c8ce50e8a1d1c3a489eb0e1a17bc2bc857d06520cbc08d820907660aec0b385250916372c10540dd9662135403a801d006a00240b982f500c6174c21281f310c23004623407580c600d4067800910e201d43c68861007203740d781dd0c96233c0a08eee81bb018c01a887100ea054c0a7835301ba135426740dd80ea00d4031887102a6053c1a985a501ba2244067800902e622341938505036a1ac40294153816202e41408052829f00d44388063019e002420c86cd0cf229147774075806a21c403180cf0eee223c03a874d10c200e45da835900a600940a781af0369053e0ee864b11ee1abc26184c507b21064247848d0a9203ea03ac035111e00240b98063019e22342418715104a171c030858300a606d403881c500ea00240b9889101ba318a066c1af1cf501b634a874502360cbc3a580bd00d9018e0318035101a0764066409981322cba066c03500c600240b985c71499018e01a880d001205cc0308429029e018c349888f019a20940a9805305122cc43d4888c82a700244ab8172819b1dd40a98c9880c700d44068061096e00240a786711c2e0a240a9819110c2018c0664191806a203458c834282a70e74214803500122f240558c73005e064463d8384829f00d4406800902e6254401088250d6e04966f2888c819b00d44388359096e2094004817300c2008433886930d8a107405880cc81e7120c70440cd806a00240b98e17165a0a245f54025806a21c44478861104a00941ac800902e610543628021021d02166f28898806b00d4042408781721ad400240358b9600740048173010e0aec17a8035000902662a28ac2810b00240b985cb0406)) (q (ReplayFast.packedGroup 6 0x2a22118c76104610c965188153006a11342e48279045a0c940558423082200140bd833d17861d143a48a2b0bde0ca415985ad0d1a176a1a0c0050d9e1a9a193cdd9015a0b52192c15f006a17241168087836a172413c808702f50c86337855d121908061a482008457228413c85890e4625bc50e4223883e113413c80d511421624391896f043e16b42818adc843f25cc15989e3013610441a48b8b0eb2216a06ac8af04f2149c06a886d083e0d3420640d5915e08dc58d82b304f2162439685ef0e421abc394898100e202ec10f837306ee105420c83f508ae0cc40b180d5198e120210fc497049a09e42c4872d0bde1ca44ae8723115e05dc1a9835906ae0d54194813d04460dbc0ee81df035e087c0c78dd707b62df424a8682844722a413c85890e521c342be853b044622dc3028bf504550c7613c886d0b0e1c84357872912ba1c344578295063a00a41158541072e11641ab83f707b90c764578233043e140c0eb818f193d08ae13c85870e421abc394870d0e4625cc3c78407079601a411c87db15a6143405f841708322b2411582c7013e238a115c22b014a168a18dc07106330734051c1c9148900ae01580a283cb0bdc0f2431191222d0c44641f583ea159427e41a78a9a069a187cc9b001d0c3606080bf03d9035e22d835901ad0bae422803f10b10606281803505d6060407081ab038a0c340ac844d0b5a172413c869102f628c400281730eba10f404c874507ea0b6c4f58b8b05620fec1a78cd108460644208814d07450c362e4844d04f21a4413c817b011616b40388a31000a11940b9845b087a2d4c1fa82db193e2e2c5bf8e7707450c0655b8c2c85d703840d58035038a172413c822d0bf21d242f78503006a113426442e98822026c51884b50b5a343c0b942e58426156451642d5839e098a151c3a505460eb2166c2b3059216b40d542b180e2327c0c381cd14890ab61898071193e04340c381890b5a0a0c15882dd0192042a151c1e117160aaa14fc23905b600fc0da422b8a1614241914011855e08ac00841bf85360a8c3068101080d03b667485c91cdd018e07685c900c506060e2850502a5018e0318e6f002a28c4076c063002a03b40c086bd19d106062e0831b063200fc2818ce9194205141a981810356205c435858d0e5225744c0844f15ce2c820c0c2ed01c2161c391872d12a217bc6ae859b065105160a084d281db00540318141007e140c693807118d633a41f181a5096a143c64e40e18a0e0712031c0150a0615741ba80458aba13f4337806307aa31241cf80451a4d018e337802d9cee01c2011c7b317cd005641285c902e6162439685ef002a140c0198023104e20944178c690aba19bc27e8731005a2a1c1cf402d8aba11ac55f83e705da169419481e900c6357a00ac1730b12254c011802d02e620943af80050b121ca4390870d12ba1abc2bc857f07a60fe42e4882f0b3a167c22382cb06f2190c05d807102ee067c0ef8aeb06de005422e8414805b05cc41285890e461ca44a8870d0af215fc1e985c90ebe295c4174023805a008c410402d81c200b441040e1904a145c174402d81c205cc2c387290e1a1c8c4a8896f104a15e40b0857f0fae0884016882b1b1e1d5c1d782e9000a20ac37a895102e6125c3af859914160ab46f28447007e0cd4122881a805b209401984b70ebe00142d784e50b92156c417802d0e0503860b9882513a60ba2011c00502e6161c39088cf0e5225743868825006612dc3af85af0046077407684e50aba172441780e11416145c6c28581088e15e40b0829f00e20c0c40d40ed892e209457d85c901c305cc2c387290e1a1c8c4a8896f0ebe20bc28b81610afe127c1b88ed08067304c0198827105e145c0b988291bde1d7c002858914161c8c3948445088e25bc4a8870d0de2127c2cf83cf05960c8c768833f01c210e45f880970e322082070c03302e6209c41785171bde24f40be8bf0806720a40b9875f028a304c41780e1103a03b4415803318d2122c16a85890086206c4ce82cd05961c8c39483b10dea1c34378837909e208cc0df8b0681db05140b9882901da206c2c4817301761d7c13840ed81c22074609831300c6158c5fd807114ca100c54a82eb0f220e7c68e40e182e602ec3af8c13105e00140b9882505760b5441580e10e4a111c22288290b121c8c4a88b4d06f2196c5f385030e521bc433184430302206c6f88295028a03b440f8d9f06b2264c21b81830b02079a076c41f069a0b9425a8411073609b403889ad06ca0e7c06f83ff0f7603b40e640e1904a304c417875f02e6060440d882908ae11ac23c84770b8611ec4108d9f06ca207c1a6838901c200f216ac82f122a05ca0a2c8250b9205cc2c4872312a220bc0a288290a92151c0b9875f000a1cb42f7882108ba101c16a899d0b3e111422382cb06590b5628f851d065a0b3425189aa828b0b5446e853b104a05cc18085030a4e04bc3c88289028a3612180c2e509f90ba62e4882e85cb0d343cc42d5903e05cc4148d9f10410b06060866a855b357c67941438482050a001c23d00050aa62c08652814f108c05342a786b218620a6c3e9054d016e0b3814c80af016c753401f80ae395a001c003003d09be47b826e821f043c0d5419596f20652153c42d07f9053622e814c85271fb40ac42919d3a06aa147cde702a5) (ReplayFast.packedGroup 6 0x1e42e48005001a28c41d282d90566013c02183690b1e1c8c39487210e561cb403f896f0de21abc4a685ef0eb603b42968045017600a4446888f11fe120c406833102d238941e5869d064601bc0cc862c81db013c02b80790b9228c42c7807f000a0b64076858f0e5625343ad87210d5e1ca438687230dea2034446884f112221c461d8233090a1b9448e817d02c2092414c83db093a0e64279407f80ae0acc5ec404380ae036c03c85c9000a16bc0068a31074a0acc027858f0e461ca4390872b0e5a25bc38686f10d5e25342f7875b02562234194804309ca14b419080bb111e00a447f8483101a0cc4712816e8087163c39486f101da1194021407980f2015c16c804f0706001203cc0db00ae0034228807f0692107c03c8071082214b412d8a450392062c217407f80ae003451883a505b20acc0278139000a01fc272858f0e5625343ad8721125a05c42c7872d0bde1ca438687230cfa25bc39080fb02d905c64048805161620620b6c6af02da228442d82f305e20cc40b7c3cb02d20c8c03785790e3e18120b6c2ff05fa0bd4203884b0d3630b405a83388273015c1598c25009d04d64048bc3103103ee2c787210d5e2004436887d01d70d5c22c841481b7015c16c804f06da172402b80db000a00341d282e105b2013c577858f0e461c843958663125a233c4a6875b01d603a640c80e9108d03ae2da874b178614ec2a6884b0da21dc40f081be81b7013c02b82d901b6162c390892d01d6001206dc05700f2036a074c85b13b221f203cc00d08a20b841a483ff0b520f241d183e900f205c414340db80ae28c416c804f0107001403fc58f0e5625343ad8721125a1cb41b9886d1032216c43e805b01d1015e1e0807f015628c406d80570b92099c0c78427009e16b42088503067a020444640578782036c03f80ab04ce063c02b8a31084e294402785ad1bb2104403880bb000a140c19e8187038e02040b788a1026a1b5453c8ccf113214ec130837f09a501fe1e08057009e16b46ec8b1b0a0614b4056807f0b92020c133818f0fd61e0407d888f1bb6223207dc55d0685020e193805680ff015c6ec80ad0b5a14b42818b1b01b6013c0e3841f082201c405d800502720b5419e8189031e01fc04088a10daa2262040c927094901fe13a839f061e05b409a894b02ae294a02bc0db146201fc1e080ab040216b402b853480ff0f040408a31042a020c133818f01da172406d8369009e16b402b87810a6a01fc2c783a5078a1ca420880bb0e1a03ec66b893d01e103ee2c787210d5e12dc0e885c114a602c420c80d901f60c4210ac2d501070f0404185ac81e318942bc40838a06013c04085c9010608a4078858f0e521c34108c8911836223a078c0710392291412e818d042207f42388306810700f402780811462172406d81f3042a1024078853506a60f0c3dd40818782020406d85db031e02ac1238a310fd6109c528804f0822001419e82811a5a24e40414281915e118c450408181b602040e38247889a107c5188071082232ac1a486e2810302040e341eb8e4224b41b5408181b60da40278081000a28c42c787230e521c844b7870d125a1abc1b988af1142271c40c887d10b6141461d81610de615fc1e583af16c9020606d844d083e01c4056804f0d0a28c40f5803d0b1e1c8435780810a6a0f141e1828101760e441a9812708320d840588da514a507ae027844d0d0a28c428180db00e202b41b480810a6a0e9400280bb0b121c8439581eb125a253425b83470eb6211c606827083d71c8449686af068e091c40c88470172058407d8418810307ac4bc808102150db62c78721119e3bc21b5c381112d036e1e080da81d72bbc041889681b703ac2e480db163616b4027858f0e461ca44b786f100e202ec09c8189030e04ac556823190c22234383888e81d7036c58d85ad0a063764056804f038e08342c7872912ba03ac133818f0256119400280bb0972376c43189e5114103ae06d8b1b0b5a071c106832681b7036c2e485ad01d6013c518858f0e521bc428180090087010c18840eb81b616b42818a310b92013c2c787290de203ac05580711956176c095807f031e2ab411840439122218444789fd06d6010a118ccd7127a3502075c231013602ec2c7872b129a218441d880d062203ac05c836c8707225c49c83819aa2020a074c8af0b1e1ca438687211142339c2828757044a058419f823301d1036e06d8a31070200240ec438181b600140278a310b1e1c84496812b0176119468f875c86e70dcc43b8c1f10950dce5e188eb1a450d8e2c78721125a0c961a3832481b7071c02785ad0a0628c4106835f0b1e211c450881910da091c457887d0e421cac05c86e5119e25342f6818f10b62fe404d80db06e21222106c0ab084608321afc58f0e4224b41928005068f116c6c3432590ee20dc17d85f881072f0c438404f864a013c1a38a3106be020c00685ab04020d2416c85a905be00d420f80710822096c5228af1039210ba100c0ab04010d7e0418279069705ec0c8800513ca00240ac4347809e0c9401a844d0b9216b458d827900e2140c296800502721fac0bd8a790daa14ec0ac83438a0239dc1cf404f806a28c40a985c904f207141a182db05ea013a1a1c1530b9209e434881c51c8a013c38482ed0dea325c5fe42298d922d241898a710452)))) (q (q (q (ReplayFast.packedGroup 6 0x2c6c5f0840d07762e2a02cc04f193e12ac206404f894e169a021c00508b6108c038816517861d740a082ed0a76134c529827d194e29841f680e5090100ae0388177017600140048007001a162c39487210e5a260435785ef0056010c418878f10da20645be885b01f6016c15a809d11c6013c5f8402b800a09a4006831b0562149c015404f866e143420382f11659010e2c58721125a002422683730106149c58d853b09f613f45b5820f15e2134c09685b100f100ae49c802b03b2347c5b380790eba117c23082ed0ede21dc40488750b162724185848b0e461ca439583b712e61bd4386894d0c420a8c76280c506450026003800d009e001403880bb0b0e1c8c394872112de1bc449686af001202cc41888a115be216a004c0bb00e20014226804303ee028405480590ee221b445080090a760d9a061c45b16ce152c5e1404f801a001c2c387230e4225cc49686af009e001403880bb016620c43c7886d114220645be885b17ca26e415a89b517022fc42fd849906460fe424440b3810629fc22d853b06a622dc09640838eba36342da404f809e161c390892d0e521bc4391896f000e09a414a800500e202ec0fb80a105660b743b880090a761d7404140a183ee299421882ed04ea2f0c43688a10e0e22a2041c5870e5a17bc39086af0e521bc443e88a1103222a407d8c3b09063894034832880f32f0c4998874809f020c00685870e421abc4968043000d00ae01588208087001403880bb0056015c5e1845b185a0bb40a38164805720c4475882a800f1724003800d005606d413c81730086022c72f81588087010c006802b02e606d411c817b04f21134002807113e206bc0d681f0808700340158173036a08e413c822d000e010c211844d038a17e43a28669009e0d3414487a105d1013e0e285f90e8a08bc309402b800e010c211800d089a00ac418804f114201e42c484e50e46021e10f82231bb20cf455c404f88460d3414487a1081900ae1af802b15de0282015c00500e202ec22d800b927238c2003c043000e08b413c802b00160b6c101800d000e05cc021822d04f200ac00582db000a116c5a9400b82f606d4211800d089a002c58d8527171600141a78bc3129e0ba2005c44d02e608e40e580cf02a602a46ec82b3000a2f0c22d80c30e8a1d2474484870cd217bc05f800b04a60464195402b838a17e43a3870d0d2206042bc40078086108c006844d009e13940158b1b0566021c51c80071062238c04d861f067a0352050c00518fe02ea043c527163600345c5800500e202ec1a787e70a761034418881b08b616ea015c04f0086033c00685890e421cb446785ef000e20c44238239010e2bbc42d89bb056a075447181191bba185c0154087884611340548dd90ed20acc471809b082201c459f8be0800f162439088cf125a1c8c0278043019e016457788e90b6a00145e18461106e001c425405980b20012027c00d009e0d7c418878f115e211c43e858704721c8c3908663119e288c0438aef000a216c5f88ad3137603ec15a8493017e186a043c87d0b0e1c844678a230e4608e4457878f000a01c418e8ad301f605dc52e89bb017e14340db840680f320c402bc22b115d010e0068043036a08b413c817b02e608e41a0815e8087015c20f800d008601e41a68527081a1e6a03cc04309ca015c20f800d089a162439088cf00f220c40748045808a104419e822280f300342c48721000a1cb42f788cf125a1c8c4b9896f0086113402c8a3915de28bc6a181351786208441b884b033a187415a89b901a1016603f80ba808b2c740228131015d01162b080708087015c20f800d089a0014022834d017610440578b1d00b21624390892d119e010c192871b178d015e02b822d010e057a02bc057000a0034226858b0e461c843958973119e1abc4a6875b00f22c6c15980a110622064436884710fa3a045c080b9047203ec13b8b8303ca305c28640a18566149c006858b0e4224b43918663014228e45778961178614ec10e884a8143162c39685ef0e4224b40594079801a162c395894d0eb61c8435788cf0e4625cc4b78057000a01e406d883111422064423887d01d23a040ce8c3b01f602e417b8b8b079602841d2832281b70acc2c5872d0bde1c8449680b315de0ca2059c2b30652328c03fc45b1c6201c203cc00d0b161c84467892d0e4625cc4b78057000a11346ec85ad0222140c059807900fe2bba059c58b0e522574386872312de20c4450808910d901fe088807905da2eda03cce83026a2f0c2ef85b5104220dc23081a7033a26ec059819480af0014027800d0b161c8449688cf064a20c443e80e9063a3a02027c005001a01161b18831114222bc75f884680872bbc49688cf01d217e44158813108222bc05c8d8313750036027805705660b6400684511462010c10080790b9201fc639818f0b1e1cb42f787290de21c8c4b787210eee22344278861185e1b9411288910a5a011444786df090612ec5f882490a1901fe02b80790b920b6475e813880f3013c02b80790b160b640f5800480f3015c0068451009e010c10080ab14620b7c16c82b3084600141068071082200bc19e8b3f00f231cc14281870e2e03dc13e8ce702c60bb434c837280f304ac577807909f613fc29d8af1155a35ac397813312c2058c34c407986c6339a021c05701b6) (ReplayFast.packedGroup 6 0x546908a1d115a157406d81d7035e1694266812b06c20c543bc805281131c8c39086831b9a08e41754003800e034400188b5198a2282001c00501a2162440087230e4225444968003131e0b3c02780890ef6035a044c00300bf3314068404f8a3a11144ce4003800e013c435889f0b121c84496872912ba1c34391897312de244c40080d1096e348437b80cf033a272405e808903ae01b41ed851905f6191c00181c2809f03442c488010e461c843968951125a17bc027898f059e331402f8cef027a11144e48e4c809f001c2c48721125a1ca44ae872312e620041b480d1096e1e2c44f8d21139202f41ed81df0796101c2fb864700762ce4290811f0472013a06dc007022d03460038831104e20bc28b8a0b0b121c8c4a8859f024600140038721125a1ca4386872312a21d7c41784451796272405e832d01a1035e19189c9017a0f2a06ac3711679034620381a712ea2dca066c0071129031e003823b053d03161688b0d1355030e003889f0f662302059c32d03ca101c0db8272815f058404c85788153060460d81c48143183c0cb868281332a0c302408d9c6e0562043c6e90941020e276857880b3121428881990941013e0cd87230e522a444ae8afe805716243918973005500b60378c5680570f2c08f4009804e0f6a003c007001200d2006c23b057e0522004c00d00120054003802b00b200b41a680831626063c0274083805600340038059005a022c64540798aba13f43378b6b0b4a05040f4402d8106002402c800d002a00140038dd3109e218415a858911c61c8c39487210e5a25cc33186f10d5e17bc1288043008a00b4447860f0eee21c43418553142623fc247808f000217f2016c02b031e2c4c1a78527000e00240068059002a19bc03c802d073d020e02c800d000e322c0418059000e213c006802b001200542c487230e5a25cc2f789b5031e01e425a840b028201c42d6818d0ad2143a041c00d0012005402c8007109e00ac29985890e461cb44b985ef136a063c03c846500e2074c0c6856903f901e64278ebd165901660068009000e00ac02c80830116149c1a68b13031e1624394895d0f3201e45fd85c103ea09b40438c8103ad021e6698282810700ac004805901160034003888f0f6e22442c5848b044e1ca441d870d0de2084446b8503035e277415681cc80f3149c1ba40598012003400a8007005621842c487230e5225cc3788059111e01e42938071017608dc64f87e70b5a063c29d82b3166d01e6003800d0056002402c888f10c2162439486f10f6e22444ca80ba80b300542c4872912ba1c8c4b9805910c201c464f810d031e16b454f82b3101a27ec156883a80b321842c4872d0bde1c84357872912ba1c343bb85030a4e1e844488111046602ec0b0857f0af20fe429d8059082a0d4c1b789da80b3001422b845d080e0cb42e282c51885015e11e81a8809f2a6c427404382022a2a015c0430055011617883288087001c4468009001a001c021801515be213a021c007006a010c02280710012001c2c58721119e013c02c8057111901660fb800d06260c0c5a48d7517f6158c5c5876502aa0d941a48be104fe31540e681271575015e004800700e2010c05d858b0e42233c357804f00ae106441d888f090609ba02bc00d00e2010c00380090176162c391896f0e42233c02781db002a162c39088cf0e521bc439181771076223c5118483011a031a027c00d0aba0c0c3c288f305da0c541f380cd09a50116003803500e2010c0038009001a005405d85890e461ca4390896f0de2233c0fb82310aba0c0c3c288f310760bb45b581ee8087001c01a800d000e3ad2015c0070069002e1b887c68013071c003c5c9000e11340068009083e01c4005834d082237d401582890b4e0b8c02e8c9f07fe061c6688d59029a3692015c009083e1134005834d0822022c0388007001a073458e80af148a04c40c58b1b055e00ac13c817302b2026416d402b800a02ec0158b7d115232b4457402b88b6354a005c071000a0034005827902f607c40a9800d02e61134003802b008a05640fc897e8057054c0e286911979002e00580bb001a01c40028009000e162c391872112e624b435780b3106222845be885b0eae26d424d82228017002420f844d001a00ac00588311142162439180570456021a005c0bb00e20014003844d08b6002c0214045801a07240d6404388b6107c6a989390392030c3ae84110a7622dc1be84cc805702ec0388005089a001c004841f001a00ac418805704560112015c58b0e4224b422d8e310632354a004c00d001209e40b9817b000a116c0158b5305b500ae038800502f600340b98191000e113402187450e9227ac2f7834b0056108c027815902ba15141ac80d707f61b5426280b1038a140c0d782a50505013e03884650392013c1668c9f065212ac17686d6805705ec0c88007001a0c6c01581588087116c3ae8e310d2100ae4f280048013001c004800500e202ec021802b12720162015c0430056108c0678071000a0024003800d10622df442d8587056a03ec391872d11c61a0c4b986630bde026c5c7861f031e0cf406a84e51872078c0ec83cb028218540c6890b1ba10166041845b06e614ec096852709f62dac45b40438056108c05d80710012001c226800d0b161c8449680431062016423281d90a4e)) (q (ReplayFast.packedGroup 6 0x35c002801f00560ad411d8045136a010c5f8817f00be03dc569808902c2101c286810301060a82044c17f0a12081c27480fd0541017e00b80030026022c2c48721125a030c02b80d70aba03440a24057828200143ae8bc311d614ec17683b501ed005e02b8013000a000c045805f059216244d5804f0e461c84396844712a225cc35785ef11820b3c6bb80170a060dec19681a900f218ec68c8329047204ec19881e502d602e406c405780ae000c009808b00be0b243c788470b0e08e44d580c50e4204ec4e98a8d119e147422480fb01650186189803f0aba018202fc0130592000c02b805f003e2a342818cf700e207dc5f08e77047e05341cf405f80ae24ec001801301160b244a880210e6a35dc42d850300f2215202bc005059216244d587230e421cb4223895112e624b42f782cf04ae29ac4e480fe806716bc0124013804a00cc0098057036a08e40ac81cb01d205ec461815301121ce439d86690ce6184c3868b6d0382288c0c7808f0322017c077843480bf054c281805e811f288c11c81c1039603a41a684b50a0630d42f0854707b5022602b80250066004c0748159036a08e4002817b1186054c10c81cb059e23044d0898f0a06147419d8323011206441ac808f091a123c24e80bf00be27ec33288cf0d5e177422c841c80bf063c02f408f8c26184434a811c8113015c01280e90066004c0ac81b50472230c0a988c101c2140c044834d052e1e640388175095213fc18a839f029a0aaa044c057002607ec0744057802600940198057021a036c076858b047200640614057804a00cc0098057107e08e416480030b161aec6d88723031e026c4a8888f11820d14281805f82ba12c202bc02500660b2400980050b16013c4d587230e521cb4223895112e61bc42f782cf002e0cb419d811d0c72015c307825100be0a3202bc5810472015c70784be8027004c04440618ef20182044c0250112056401981c5018e00fc69a81228027009404480e90066004c00f80679732054a009c025000a02240bd815901d2086401982db0476008434986c50dda0114009815f013a180c03387390c26123424788ff03d9019e044817b02b203a410c81cb004a00cc00282cf118226844c7851d023a0cb41918627080e10e41ae848f097d004e04480e902b2009400282db006608ec07981530432008434980450e1213940e580670e721ccc3348613123223e4246848f0086023c59a80910496004a048c445088e0c8c07e8d4a811f03a42a3862303da196408181ff1a55019e067808901d20564012800502f600cc11d80210dda1a4c10c81cb059e23044d0898f0a3a047419683230c4e01c431c865705ce05dc07e843903ce1a0431a80671dad02260128033000609a4002801f0122036c01580c30b160ad411d88e30e461ca4390872d01121a0c4b9866313021abc2f7812f171e010c022818f096a0cf41a680c9031a1c641bb88ff011e034c2fe4091804a00cc001801f0122009401982c9000600142c5804f13561c8c394872d088e25444b9802102261bc42f782cf04ae212c08e833b0c4e015c6d882510142026c0c7808f068a1c64424401f807e0c4c038830314ca35d42b1814d02520e7c00f411d866212ec08e832c802703a40b982db0026063c25884b5069a05720d5c17b1876057a0d4c07910ed03fe400804f0c8900660dd87230e4209c434188cf0a8e0b0413b4017802e00644c6876280cf019c22e80ff164902460488852803f007c02e408981ee036c2458088834f228c3c18877108209ac433419d85da1abc180419b8a2606c41914007800e3172087c007021d00fe003803e80c3001c0304053800e014a0cbc0071ca1065600386f6831b001c6d3418b800e35f20c4c00717490136003804c8303001c11a4171800e2ffa0b7c007169505b60038cda82d3001c6c44165800e3ab20b1c007130905560038eaa829b001c54a414b800e0a4a0a4c0071c31051e00389068283001c5824139800e31f203ac00700e904d600382168267001c6894131800e337a096c00719d1048e003820a823f001c1044117800e33c2088c00714750436003878a804b001c01240f7800e22b2076c007108903a600381aa81cf001c41740dd800e0372072c007102d036e00388a681af001c45a40c9800e21aa061c00710f502f6003853880ef001c44f402b800e2162001c007000600ac3bd889f104e22642c487230e521cb44a889730de217bc1678005009e263c19d837b065a18ec67784bb10e6189c02b80a100bf2e0409e8ed68057001c06e80030056005405e805f000600ac00a80bd0b121c8c4b7872912ba001c24180151a420a4406d81d71d5a33a40d781bb067a211418989dd00ee0a0c0e680e7019210445fd84770b8902f60038cc5114d017e2c487230a2e093a028c5230b3e0814250402b80be001c00188a7090622d4690882f0f16162439187290e4225bc378892d12421f2c2ab8b57130e24cc4b88333029601440154003800e02f444f8003002a030c6778007113e162404887230e5a21444a885ef0b3e0ca428182ed00aa014a061c0bd0006005449d8951018502f60018015198a1624391896f0e52257405e800281a3001c1a9855d0e421abc3918663002a21ec5b58501082a078422b8ab505da034442c88f300e1034611d89168113001c04440bd800e) (ReplayFast.packedGroup 6 0x254433188cf0bde2c3c14d85ed1552011c60c891d0646195c0c2407381560542033c0030b3e0acc0a840618b1a1cac4a6875b0e421abc4678723100a20244098803058609043ed8ad30212180202fc66f0aba13f40f48b6b0b49014602887b30b121c8c4a88be7000601443d980210b121c8c4a8859f147e0acc4b78073000a267422284471092214402f82cb0f8e063c0c9833b067e12743ab8093012e176c6d5405f90aa06cc4284051804a00042ae8021009b04ac266890d0ccd012e49580728043000404580208087000c26b855d04be2a3c63384cb15e20d84618402180421ecc2c4872312a22f9c01087b30b121c8c4a8896f00e61ca438683691096058476840218006008401280010aba0a3c2c4872312a201c428b859f056607cc3f581a109fa14041df80bc8043003400080250aba018c2c4872312a2167c01082b3005b3304001855d00e2294445b80cb06c22d6200bc00318e2080402e40018002036c021818d0192005c07280c3000a163c38c87230e521c8405a80b70172260437886af026623fc02581830059012e072827b009500b601680ec8087000400b80c3005603942c78721119e2764002872d00b6001406d858f0e421abc47f87290de21c8c0868043069a012c0c480f70c4e05b456882490609012e001812f0755010e07680db0b1e1c8403b8483044a2fc4124802d81b601dc241858f0e5a17bc39086af0e521bc4391896f021a00bc20c8155130629bc0588623035e0f2c14182ed020a046c00d802c805f0d6c2dc83051d6d005e00080db0056030c00b80c90e32163c05887290e421bc4467802f00061af40a4402f8006036c0878163050a252200bc00301ba10b400080db0066047c2c48c7314a21c8c0c7811712de059419e82e48003001402885890e461ca4390872b0e5a254437888cf0d5e25342f78043002e013c328875b005e2d3402587250576179408e8045100620dc4c98a130c4e23fc24780008097201c1eb8834805f201442488331d26212a00bc003008601442c487210d5e233c02580dd02ba00bc6c8805f009a052c00b8a131be602c4130896880bf01442c48721119e010c6c888530ece20cc153804c8087000c00680510b121cb42f7872b129a1c84357872913022574386872312a2012c24b80050d7a013c3ad805f169a010c22380610676204443284b90c82067c01c817903b9010e028804b133a140c0214061969a1d6c002844706460cb415d811d008a018400a83cb11fe02ea030c80710120ca42be85e31b3d017e0018849100a214c425835900e206940ae827b09650146025858900be000c1a6805080bf000c02585890e421abc394870d0e4625441a68369000a214c3b380bb0756140c47f8ed080a31c8c4a88be70a060eaa025c0dd0b121c8c39089510d5e378c221804b00a20a3c02f85170b3e05c46f28853100a212474980ba80bf000c21180ab08220cf428b88e50295014602580050b121c8c4a88de3088e1114221896f03b61cac4a687290de21c3406e805700a22d3419180850e46254402f872d0bde1c84357800500c221cc15d801511fe01141e540618aea1c8a028c00303b6214c42888051092316c24183cf0c0e377c2cf8051031e0acc19182670796026c0b3899880af000c21180ab14a2104408b835080971624391895112de1ca4378870d06d2012c1478de500ad012e2c4872312a2378c2218369004a0014223844512de076c39486f10e1a012c02b8b4d065a017c04285890e421abc394870d01761afc61d88ff0c46384202fcde5101d015e0ed885310a2316c1e78ed08097000c0388c7314a2080428a82850fd6061c15980bd01be26b46b94043800601c40ae8ecc8067000c1a680ab084e104403883ab00962322010c125109d005e06780050916005c2c687290e421bc446786af11a636441ac88ff13462fc40838a1314de117412485fc803f1af400140179066212c0838848802b0bcc184401380060d3c29483aa801b0934001c013002a000c0b9800d036a08e407482190396022c0c8817b002e23043d28c350e721cec39e86690ce61c342f78ac9144615fc19883d307f2046405940178026000c0198279002a022c074850300f20382006c003006609e400680610025003600180e904320b6c0b980210d2601143848015002600140e5808b0322005c07081c502461ce439986691232010c0a7857f057a150419883f9080e00341964017802a004c045800301d208640b980210d260114384803304f212dc27280790a0630d42bf813d07a6181200ac00302e6019c07440038006162439487210e5a1c3449685ef002e007c4108003002a20c403f8004803f000c00a883101ce086c6de8d5f0b620ca200bc003002a039c6348af70af1000e00b810d0006004c04580c90b121c8c39487210e1a233c357801f01da08e40618a2300ae03dc56987db00be0b1416386010a12029202fc0170186162439088cf003e001439180ed00ae03dc3ed823915a62fc4511872d0bde1abc394870d0cfa25cc08686bb11c6017c0b08be90796101c31b850d013e2e0476b405f8a12081c27386010242045421f4057802e030c00180130116162439088cf003e00cc06b80ed144608e4394870d096e139403c8503015d007e00b80030b121cb42f78721125a1ca438687230cc625cc08680c300ae))) (q (q (ReplayFast.packedGroup 6 0x14a40088790802700ec061803b002606240008025007e03b406d810d04e2163201dc001002616243918951001200ec020c2b30b3e140c04b403b80020024012803f005b019c0148070802700940048007000200ac005806300a2004c02e81a3005d00ae0098060802301440354009801201dc00380e5021a00042c487230e521c844b7870d0d5e00440158005006e03dc096803f026208cc07680c313ae02e43ab862901f21062015c0090b121ca4386802b01ee04b40c585788057002406b8011005606040618c7f0009004600480770002036c0128011025a00fc0a34011801201dc012800501b6120c00380e50b121c84357810d0002030c61d88ff17e200442a4802d07b603b4013835b055100460938007007a002400880db0b121ca4378870d02aa15f41a9818d07ea107c1c7402d862614ec1da4011819a00260008025001200dc01f80071ae60acc0e78067005a1fac008805119520aaa01bc0310aba01c40cb8785195213aa015c001000e01c40fb81c9014609d46eb802b08610026012800100121ecc66b803f1ae6162415987230e5225bc3868067031e128407840098002009400280070b0e1c8c394872112de25444ae88cf03b600244ce859f088a111c159802f031e1fac5a482ab006e20f4176880f113221cc0dd8040806f001c165833b0d4223d43168369097100be033800b86262eda004c0070b0e1c8c4b781db0e5a17bc39086af0e521bc44ae80050a2e203c44c887313a6013c61d88ff13aa393419d81bd0372190402381d6800f001c0008009009201c4048802900c203341a7808e8013001c00585890e5a17bc08680ed00ee1c84391867d0e521c3400485790afe0f4c067892d12de030c01b802f00660ca4159811b12ba026c0c7808103be0ebc06a4033800a16bc29d82ed05ee0be42e2860507b6115c2428143123900be003800b0b121c8c4b7872d0bde0024394870d0afe15e41e980c30de201dc076810d037623d4019879f1306064c17c8245005d00de06b8181139201f2019c71f18ae0ebc0194009800e002c2c4872d0bde1ca4378872300ee03b408680010a0604b428c851b00660bb40c082f705f200dc06d8483037627cc4c180c30a8e0d6c004879e806f01540294033800e043400082950652046c032400b8042001c00080050032035c061807508b61c840ce85de800f001c00580dd00021624391872912a225742cf82b3013601cc0c787eb055e0aac667815703be042c01b826080170004281800b009200ca005c001001600ec281812d0062394a01dc007000a033c00085890e42244c496832500fe20dc4e482fb00d900ce038800300520d3c03540318aba0dd2003c01f000d0066010803f062609fc0418bfb060600c2005c00b01ba0004024842300322674221807308220d3c030401981ba108c024800b000e2674221858908221c8c394833d12a225742cf82b30136063c040889917aa20f2005c00b0002007c0198507002e069a005c503000204b404e800b00422774189808317f61f9c604400b819e1624391872912de257402585170a3e21cc41e889904d627840dd80190076075c12185f50c7e011a003c0dd0002001c005409d800a05bc729845b0a2e280444c40038756000a031c2d50005003600680628137176c0014097827e000a049cae1000502464648002811f029c001408984ca000a042cc730005020e750800280f338e4001406f8272000a035cd090005019e0f9800280cb00341694061977e000a028c0ad000501260558002808f00340cf402d84c6000a015c259000500a60d2800280430a14001401781c6000a005c003000202ac2118c7314a21fac10982b3177e31c42088b3f078a13fc6b94007800631cc528821305ae005a000c0210056000401280050016030c01480c90b1e1c8439688cf0d5e17bc01680ed01d6044400389d90bda030408d85fe805b0034001858f0e421abc394895d0e1a001425b826900c615e435e80c907b203940ca8c3b007213dc0bc8b470d0d00a6005808b0001002e0128005004200ac086800100ee002c07682410b121ca4390872d0e1a233c35785ef01862fc41128169090e04442f681af0ea202fc2d282b90bf612741a9806f17d218a420a400b801a01dc2d7810d096e09a4031802d0192162439187290e5a25bc386895d0bde030c0b080290af20ca42bf82b9056e0cbc1fc837b00920de431d87050c92011c2ad800b158d011e032822109ee05aa014c00d00ee00b406480630b121c8c4b780c302c21c84357872912ba1c3413485af096e00a42bc82f10afe18141ed800b1b3900b6006806300ee16bc25b83690b121c8c394872d12de1c342f785790afe14ec1e980470652046c15980cd167a0ebc0168130808f0f4c17982f1077a18143608b93168500863598003008e001402880210b3a167c2238445056601ac0b8806700e6073c030826301362f9c4248d1512b501ce039800280cf000c0358047004a0004028802100be1e44056806680d7000c023859f05660094002859d088a111c758805100021af42c487290e421cac38686af129a1d6c0358a3f17ce0b2c402884b065a15e461d828a80d7000c35e855d198201c40d281c91192032c3fb840f1bc20a0a023c00d00020094010850300c6017c68c851d19f20bbc1208589057601ac39187210e5a) (ReplayFast.packedGroup 5 0x1504117825500360cd42038dc308ba279a00ac00d00020014008800f000e00240a980130e7228ac0d9818f0f8e1cf42f7873b0e1a05ec2a1854105b6008c042815f00b601642bf840713aa0ebc1964013800200340048007000a004401280030a86150429d81531bca22e467982db088e0acc165803f00e2066c1e581371d3e01ec1b084d30d96019a008c00d00020712007c00d000e0004070400d8006003c0068011000209e4009822d02f600140da85510e9217bc19482b3005a003a009c003001a003c045801300e2074c03c400d80060004003800b001e139416d80250b5e00140218191001a00540da815b12ae1a5434986970ce6198c38680310afe15e41fb8098802b00040018007004a003400780350aba330416d82bb003e01c40658a5305da30a2006c003001e00940218503001a017a007c003004a00dc00180250aba0134003800100160b6c01285af02a6145c27280dd1bca0aec6dd873b0e7a1c342f7857f12ae0f4c0da800f02be00540228604801f000c2ae8cc10042155400783610289004e2328002801712dc001c00b000e00040e280e1000602340da400b800e000400181fb002e001c000800302a6145c0da81590016071429e86ea8017001c000800b02b2054c28b8135000606d4375853b00e21e143f38317032e042c275400b8002001c0a9800302b20b6c0ad80f28007004c0128003007e00ac00540038002001c16d8159000606440098071005205ec00f815d06b2057c25884b30a060cf407a8b208007001c000802f002605641a6801901ba107c00180a90e12254401f80468007024c01d8002805f00040ac82790026001401786d502f500be1a680198a06000a009c007000209a40ac8153026a145c2418661000a00f40c880dd02f62ee40e2801902be00e4043818f00260b6c01782b31bee167c52f83870e72151c03486c70355004e003800102b2120c28b8039010e064c6f282bb002636ec079873d1bee0cfc2a3824900b607b200cc01900de015a023cbe705b500f600080070092057c01e80dd024e0da40ac81530906145c09a841f008e0b6c01f831300961ce439d873d145627ac38685ef093e0f3c2bf89d5075e2cf2025c001000e054c28b859f05662eda023c0070a2e379402380128093001c000813502b2054c28b801905b6379439c8a2b11ea063c04240478e760cf43868ec1072100ee3c88c7100a21042011c001000e08bc16d815b132e008a018c00705760bcc080829c8027001c6b18be6801300040e5400781d20006003803b01ca009400480010026022c05d807100220324014803f01da02e40e7831f0111004603880290062)) (q (ReplayFast.packedGroup 4 0x401280350012000c01f81b500e200a403382b300c201041a787390e7a1b1c2f7808f0652057c1768bed0039000e000800305b6003c6dd80068007000416d8011001e001c00080050016000c00485430a8205ec0c88be70e721cf432785ef12ae06d400f815f00b600e433640038006022c004c00d00020044009822f02a60024309870b1c890026000800d000e0044009815300121a8c734873a80130054012800d00020014003800f002200242228447007e06d41228243052a004c0a985790e161c246258a2b0dea0b2c19a87c6802b003c0038001002636ec16d4013800e003c008800d004a002400080050a8615041178153002606440bd80150e7228ac363861303661f1c0c7817d067e005c01f81b5004e0c343148416802f00440068001000a150c2a082db0046092404281ab03d900560088007001a009400080050012004c0bd81910a86150411781531bca22e467982db088e1114165803f06460cec0da83cb08ba030400a86e10d5e247420e8355004d00560068001001e0044004817b032208bc0a987c7067e009c04a40138022001c0068009001600940008541045e054c0bd80130e721cec399873d1456184c37c865f0bde06cc0be8015052a00fc0da8033048a046c0cc800d000200440048007001e00140a987c70a86) (ReplayFast.packedGroup 0 0x940068007001e00040048003007e01c40148a7500cd000629d800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477863 : (runProg 6 (evenMask 217) (s2477863,get4 s2477863 0) p2477863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h20 h28 h32 h44 h48 h52 h56 h58 h59 h61 h84 h105 h106 h122 h123 h125 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u24 := (R u56 (R u32 (R u20 Z1181 20) 32) 56)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2477863 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4016,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u6 Z1065 6),(R Z2060 u120 120),Z3378⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4133 u109 109),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1372 u89 89) u123 123),Z2483,Z3595⟩,⟨Z596,Z1545,(R (R Z2752 u113 113) u125 125),Z3823⟩,⟨(R u1 Z804 1),Z1831,(R u57 Z2927 57),Z3928⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4053 u107 107),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1129 7),(R u106 Z2261 106),Z3427⟩,⟨⟨Z433,Z4152,Z433,Z433⟩,(R Z1453 u61 61),(R (R Z2563 u52 52) u58 58),Z3635⟩,⟨(R u6 Z651 6),(R Z1583 u96 96),Z2770,Z3858⟩,⟨Z876,(R (R (R Z1903 u69 69) u97 97) u109 109),(R (R (R Z3181 u58 58) u61 61) u64 64),Z3952⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4072,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1229 57),(R (R Z2302 u41 41) u61 61),Z3491⟩,⟨Z493,Z1488,(R (R Z2616 u52 52) u59 59),Z3696⟩,⟨(R u7 Z697 7),Z1699,(R u56 Z2809 56),Z3881⟩,⟨Z916,(R u70 Z1944 70),(R u128 Z3246 128),Z3975⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4105 u48 48),(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1317 u89 89) u122 122),Z2398,Z3540⟩,⟨Z555,Z1526,(R (R Z2698 u84 84) u120 120),Z3775⟩,⟨Z735,Z1778,Z2845,Z3908⟩,⟨Z1004,(R u71 Z1991 71),Z3321,(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4022 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1077 6),(R u106 (R u105 Z2147 105) 106),Z3385⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4138 u109 109),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1411,(R u57 Z2497 57),Z3610⟩,⟨Z609,Z1552,(R u56 Z2756 56),Z3827⟩,⟨(R u65 Z824 65),Z1847,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4057,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1148 71),(R u106 Z2265 106),Z3439⟩,⟨⟨(R u106 Z460 106),Z4157,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1468,Z2580,Z3653⟩,⟨(R u70 Z667 70),(R (R u32 (R (R Z1609 u24 24) u28 28) 32) u64 64),Z2785,Z3862⟩,⟨(R Z892 u84 84),(R u6 Z1912 6),(R u128 Z3199 128),(R Z3960 u107 107)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4078,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1235 57),(R (R Z2351 u42 42) u48 48),Z3505⟩,⟨Z506,(R u32 Z1494 32),Z2630,Z3721⟩,⟨(R u7 Z704 7),(R u106 Z1730 106),(R u56 Z2813 56),Z3886⟩,⟨Z939,Z1952,(R u128 Z3293 128),Z3979⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4110,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1322,(R Z2406 u48 48),Z3566⟩,⟨Z564,(R Z1531 u96 96),Z2707,Z3783⟩,⟨(R u32 Z751 32),Z1799,Z2850,Z3912⟩,⟨(R Z1030 u5 5),(R u71 Z1999 71),Z3333,Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4026,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u70 Z1093 70),(R (R u106 Z2169 106) u122 122),Z3405⟩,⟨⟨(R u1 Z373 1),(R Z4142 u48 48),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1426 u84 84) u96 96),(R u57 Z2505 57),Z3614⟩,⟨Z633,Z1572,Z2760,Z3831⟩,⟨(R u20 Z847 20),Z1851,(R u128 Z3095 128),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4062,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1155 71),Z2269,Z3446⟩,⟨⟨Z474,Z4165,Z474,Z474⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2589 u113 113) u122 122),Z3660⟩,⟨(R u70 Z676 70),(R (R u32 (R (R Z1613 u24 24) u28 28) 32) u64 64),Z2796,Z3868⟩,⟨(R u20 Z899 20),(R u6 Z1920 6),Z3231,Z3965⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4083,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1291 u28 28) u58 58),(R u106 Z2372 106),Z3512⟩,⟨Z528,Z1500,(R Z2645 u123 123),Z3735⟩,⟨(R u71 Z717 71),(R Z1742 u97 97),Z2819,Z3898⟩,⟨(R Z948 u84 84),(R u7 Z1967 7),(R u128 (R (R Z3312 u96 96) u120 120) 128),Z3985⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z4124 u48 48) u107 107),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1339,(R (R Z2430 u107 107) u109 109),Z3574⟩,⟨Z575,(R u32 Z1536 32),(R Z2722 u61 61),Z3789⟩,⟨(R Z786 u96 96),Z1812,(R Z2856 u120 120),(R Z3920 u107 107)⟩,⟨Z1041,(R u71 Z2004 71),Z3341,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4031,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1122 7),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3415⟩,⟨⟨(R Z391 u41 41),Z4147,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1439,Z2548,Z3619⟩,⟨(R u6 Z644 6),Z1578,(R u56 Z2765 56),Z3837⟩,⟨(R u20 Z858 20),Z1869,Z3158,Z3944⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4068 u109 109),(R u20 Z161 20),(R u20 Z161 20)⟩,(R u57 Z1220 57),Z2285,Z3470⟩,⟨Z484,(R u32 Z1484 32),Z2606,Z3680⟩,⟨(R u7 Z688 7),(R u1 Z1653 1),(R Z2805 u120 120),Z3876⟩,⟨(R u20 Z905 20),(R u70 Z1935 70),(R (R Z3235 u61 61) u64 64),Z3969⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4088,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1306,Z2393,Z3519⟩,⟨(R (R Z550 u28 28) u44 44),Z1514,Z2681,Z3756⟩,⟨(R u71 Z727 71),Z1754,Z2824,Z3902⟩,⟨(R (R (R u20 Z974 20) u24 24) u52 52),(R u7 Z1977 7),Z3317,Z3991⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4129 u107 107),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1347 u28 28) u59 59),(R u128 Z2467 128),Z3579⟩,⟨Z580,(R u32 Z1540 32),Z2730,Z3806⟩,⟨(R u1 Z795 1),(R (R Z1824 u44 44) u52 52),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),(R Z3924 u48 48)⟩,⟨(R Z1051 u69 69),(R u56 Z2023 56),Z3372,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4017,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1067 6),(R Z2061 u120 120),Z3380⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4134 u109 109),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2490 57),Z3596⟩,⟨Z599,Z1546,Z2753,Z3824⟩,⟨(R u1 Z806 1),Z1833,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3929⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4054 u109 109),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1130 7),(R u106 Z2262 106),Z3433⟩,⟨⟨(R Z443 u42 42),Z4153,(R Z443 u42 42),(R Z443 u42 42)⟩,(R Z1454 u61 61),(R (R Z2565 u52 52) u58 58),Z3641⟩,⟨(R u6 Z653 6),(R Z1584 u96 96),Z2771,Z3859⟩,⟨Z878,(R (R (R Z1904 u69 69) u97 97) u109 109),(R (R Z3182 u61 61) u64 64),Z3955⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4074,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1231 57),Z2329,Z3495⟩,⟨Z495,Z1490,(R (R Z2618 u52 52) u59 59),Z3716⟩,⟨(R u7 Z700 7),Z1705,(R u56 Z2810 56),Z3882⟩,⟨Z924,(R u70 Z1947 70),(R u128 Z3247 128),Z3976⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4106,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1318 u89 89) u122 122),Z2399,Z3560⟩,⟨Z556,(R Z1528 u96 96),(R (R Z2699 u84 84) u120 120),Z3776⟩,⟨Z739,(R (R Z1794 u97 97) u107 107),Z2846,Z3909⟩,⟨Z1019,(R u71 Z1993 71),Z3323,(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4023 u109 109),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1079 u24 24),(R u106 (R u105 Z2148 105) 106),Z3386⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4139 u109 109),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1417,(R u57 Z2499 57),Z3611⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1553,(R u56 Z2757 56),Z3828⟩,⟨(R u65 Z830 65),Z1848,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4058,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1150 71),Z2266,Z3441⟩,⟨⟨(R u106 Z463 106),Z4159,(R u106 Z463 106),(R u106 Z463 106)⟩,(R (R Z1476 u89 89) u125 125),Z2583,Z3654⟩,⟨(R u70 Z668 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2786,Z3863⟩,⟨(R Z894 u84 84),(R u6 Z1914 6),(R u128 Z3200 128),(R Z3962 u109 109)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4080 u107 107),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1237,(R u106 Z2366 106),Z3508⟩,⟨(R (R Z522 u73 73) u107 107),(R u32 Z1496 32),(R (R Z2641 u113 113) u123 123),Z3722⟩,⟨(R u7 Z706 7),Z1731,(R u56 Z2814 56),Z3895⟩,⟨Z942,Z1958,(R u128 Z3296 128),Z3980⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4111,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1333,Z2416,Z3569⟩,⟨Z565,(R Z1533 u96 96),Z2712,Z3784⟩,⟨(R Z761 u48 48),Z1800,(R Z2853 u120 120),Z3915⟩,⟨Z1035,(R u71 Z2000 71),Z3335,Z4002⟩⟩⟩,⟨⟨⟨⟨Z35,Z4027,Z35,Z35⟩,(R u70 Z1100 70),Z2188,Z3408⟩,⟨⟨(R u1 Z376 1),(R Z4144 u48 48),(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1427 u84 84) u96 96),(R u57 Z2506 57),Z3615⟩,⟨(R u6 Z635 6),Z1573,Z2761,Z3832⟩,⟨(R u20 Z849 20),Z1852,(R u128 Z3096 128),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4063,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1156 71),(R Z2274 u107 107),Z3462⟩,⟨⟨Z477,Z4166,Z477,Z477⟩,Z1481,(R (R Z2591 u113 113) u122 122),Z3661⟩,⟨(R u70 Z679 70),(R u1 Z1644 1),Z2797,Z3873⟩,⟨(R u20 Z900 20),(R u6 Z1921 6),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3966⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4084,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1292 u28 28) u58 58),(R u106 Z2374 106),Z3514⟩,⟨Z529,Z1506,(R (R Z2646 u113 113) u123 123),Z3737⟩,⟨(R u71 Z720 71),Z1746,Z2820,Z3899⟩,⟨(R Z949 u84 84),(R u7 Z1968 7),(R u128 (R (R Z3314 u96 96) u120 120) 128),Z3986⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4125 u107 107),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1344 u28 28) u59 59),(R (R Z2431 u107 107) u109 109),Z3575⟩,⟨Z577,(R u32 Z1537 32),(R Z2724 u61 61),Z3801⟩,⟨(R Z789 u96 96),(R (R Z1820 u44 44) u52 52),(R Z2857 u120 120),(R Z3921 u109 109)⟩,⟨Z1043,Z2005,Z3351,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4048,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1124 7),(R (R Z2195 u44 44) u59 59),Z3417⟩,⟨⟨Z421,Z4148,Z421,Z421⟩,(R Z1450 u61 61),Z2551,Z3620⟩,⟨(R u6 Z647 6),Z1579,(R u56 Z2766 56),Z3839⟩,⟨(R u20 Z860 20),(R Z1874 u5 5),Z3178,Z3947⟩⟩,⟨⟨⟨Z163,(R Z4069 u48 48),Z163,Z163⟩,(R u57 Z1223 57),(R (R Z2297 u41 41) u61 61),Z3472⟩,⟨Z486,(R u32 Z1485 32),Z2607,Z3683⟩,⟨(R u7 Z691 7),(R u1 Z1656 1),Z2806,Z3877⟩,⟨(R u20 Z907 20),(R u70 Z1938 70),(R (R Z3236 u59 59) u64 64),Z3970⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4089,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1307,Z2394,Z3524⟩,⟨(R (R Z551 u28 28) u44 44),Z1516,Z2687,Z3757⟩,⟨(R u71 Z729 71),Z1760,Z2832,Z3903⟩,⟨(R (R (R u20 Z975 20) u28 28) u52 52),(R u7 Z1978 7),Z3318,Z3992⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4130 u107 107),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1353,(R u128 Z2469 128),Z3589⟩,⟨Z587,(R u32 Z1541 32),(R (R Z2747 u113 113) u125 125),Z3816⟩,⟨(R u1 Z798 1),(R (R Z1825 u44 44) u52 52),(R u56 (R (R Z2882 u24 24) u52 52) 56),Z3925⟩,⟨(R Z1053 u69 69),(R Z2033 u48 48),Z3373,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4018,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u6 Z1074 6),(R Z2063 u120 120),Z3382⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4135 u109 109),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1404,(R u57 Z2493 57),Z3602⟩,⟨(R Z601 u5 5),Z1547,(R u56 Z2754 56),Z3825⟩,⟨(R u1 Z811 1),Z1841,Z3052,Z3930⟩⟩,⟨⟨⟨Z88,(R Z4055 u48 48),Z88,Z88⟩,(R Z1132 u24 24),(R u106 Z2263 106),Z3434⟩,⟨⟨(R Z446 u42 42),Z4155,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1456,(R (R Z2567 u52 52) u58 58),Z3642⟩,⟨(R u70 Z661 70),(R Z1585 u96 96),Z2778,Z3860⟩,⟨Z880,Z1905,(R (R Z3184 u58 58) u64 64),Z3956⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4075,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1232 57),Z2337,Z3500⟩,⟨Z496,(R u32 Z1492 32),(R (R Z2619 u52 52) u59 59),Z3718⟩,⟨(R u7 Z701 7),(R Z1715 u42 42),(R u56 Z2811 56),Z3883⟩,⟨Z935,(R u70 Z1950 70),(R (R Z3263 u123 123) u125 125),Z3977⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4107,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1319 u89 89) u122 122),Z2401,Z3563⟩,⟨Z559,(R Z1529 u96 96),Z2700,Z3778⟩,⟨(R u32 Z742 32),(R (R Z1796 u97 97) u107 107),Z2847,Z3910⟩,⟨(R Z1025 u5 5),(R u71 Z1994 71),Z3328,(R Z3999 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4024 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1089 70),(R u106 (R u105 Z2150 105) 106),Z3388⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4140 u48 48),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1422 u84 84) u96 96),(R u57 Z2502 57),Z3612⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z1560,Z2758,Z3829⟩,⟨(R (R Z840 u89 89) u113 113),Z1849,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1152 71),Z2267,Z3443⟩,⟨⟨(R u106 Z466 106),Z4160,(R u106 Z466 106),(R u106 Z466 106)⟩,(R (R Z1477 u89 89) u125 125),Z2586,Z3656⟩,⟨(R u70 Z673 70),(R (R u32 (R Z1611 u24 24) 32) u64 64),Z2787,Z3864⟩,⟨(R Z897 u84 84),(R u6 Z1915 6),(R (R Z3209 u122 122) u125 125),(R Z3963 u48 48)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4081 u109 109),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1269,(R u106 Z2367 106),Z3509⟩,⟨(R (R Z526 u73 73) u107 107),(R u32 Z1497 32),(R (R Z2642 u113 113) u123 123),Z3724⟩,⟨Z709,(R u106 Z1733 106),(R u56 Z2815 56),Z3896⟩,⟨(R Z945 u84 84),(R u7 Z1962 7),(R u128 Z3302 128),Z3983⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4112,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1334,Z2418,Z3570⟩,⟨Z567,Z1534,Z2713,Z3786⟩,⟨Z769,Z1803,(R Z2854 u120 120),Z3916⟩,⟨Z1037,(R u71 Z2002 71),Z3337,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4029,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1102 70),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3412⟩,⟨⟨(R u1 Z379 1),(R Z4145 u48 48),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1428,Z2511,Z3616⟩,⟨(R u6 Z638 6),Z1575,Z2762,Z3833⟩,⟨Z854,Z1860,(R u128 Z3097 128),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4065,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1158,Z2278,Z3467⟩,⟨⟨Z478,Z4167,Z478,Z478⟩,(R u32 Z1482 32),(R (R Z2592 u113 113) u122 122),Z3663⟩,⟨Z682,(R u1 Z1647 1),(R Z2802 u120 120),Z3874⟩,⟨(R u20 Z902 20),(R u6 Z1923 6),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3967⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4085,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1293 u28 28) u58 58),(R Z2379 u109 109),Z3515⟩,⟨Z532,Z1512,Z2675,Z3739⟩,⟨(R u71 Z723 71),Z1748,Z2821,Z3900⟩,⟨(R (R (R u20 Z972 20) u24 24) u28 28),(R u7 Z1971 7),(R u128 (R (R Z3315 u96 96) u120 120) 128),Z3987⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4126 u107 107),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2434 u107 107) u109 109),Z3577⟩,⟨Z578,(R u32 Z1538 32),(R Z2725 u61 61),Z3803⟩,⟨(R Z790 u96 96),(R Z1822 u52 52),(R u56 Z2862 56),(R Z3922 u109 109)⟩,⟨Z1045,Z2011,Z3352,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4049,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1126 7),(R (R Z2196 u41 41) u59 59),Z3424⟩,⟨⟨Z424,Z4150,Z424,Z424⟩,(R Z1451 u61 61),Z2560,Z3632⟩,⟨(R u6 Z648 6),(R Z1581 u96 96),(R u56 Z2767 56),Z3841⟩,⟨Z863,(R Z1875 u5 5),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3948⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4070,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u57 Z1225 57),(R (R Z2299 u41 41) u61 61),Z3488⟩,⟨Z487,Z1486,Z2613,Z3689⟩,⟨(R u7 Z694 7),Z1693,(R u56 Z2807 56),Z3879⟩,⟨Z911,(R u70 Z1940 70),(R (R Z3237 u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4103 u107 107),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1309,Z2395,Z3534⟩,⟨(R (R Z552 u28 28) u44 44),Z1517,(R (R Z2695 u84 84) u120 120),Z3763⟩,⟨(R u71 Z730 71),Z1763,Z2843,Z3904⟩,⟨(R (R (R (R u20 Z976 20) u24 24) u28 28) u52 52),Z1979,Z3319,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4131 u107 107),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1370 u89 89) u123 123),(R u128 Z2475 128),Z3591⟩,⟨Z590,(R u32 Z1543 32),(R (R Z2748 u113 113) u125 125),Z3817⟩,⟨(R u1 Z800 1),Z1828,(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3926⟩,⟨(R Z1054 u69 69),Z2042,Z3375,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4020,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1076 6),(R u106 (R u105 Z2145 105) 106),Z3384⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4137 u109 109),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1405,(R u57 Z2496 57),Z3606⟩,⟨(R Z602 u5 5),Z1549,(R u56 Z2755 56),Z3826⟩,⟨(R u65 Z821 65),Z1846,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1146 71),(R u106 Z2264 106),Z3437⟩,⟨⟨Z459,Z4156,Z459,Z459⟩,Z1462,Z2579,Z3651⟩,⟨(R u70 Z664 70),(R u32 Z1590 32),Z2784,Z3861⟩,⟨Z889,(R u6 Z1909 6),(R u128 Z3198 128),(R Z3959 u107 107)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4076,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u57 Z1234 57),Z2339,Z3501⟩,⟨Z500,(R u32 Z1493 32),Z2627,Z3719⟩,⟨(R u7 Z703 7),(R Z1718 u42 42),(R u56 Z2812 56),Z3884⟩,⟨Z937,(R u70 Z1951 70),(R u128 Z3291 128),Z3978⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4108,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1320 u89 89) u122 122),(R Z2404 u48 48),Z3564⟩,⟨Z563,(R Z1530 u96 96),Z2706,Z3780⟩,⟨(R u32 Z745 32),(R (R Z1798 u97 97) u107 107),Z2849,Z3911⟩,⟨(R Z1027 u5 5),(R u71 Z1997 71),Z3331,(R Z4000 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),(R u106 (R u105 Z2152 105) 106),Z3390⟩,⟨⟨(R u1 Z370 1),(R Z4141 u48 48),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1423 u84 84) u96 96),(R u57 Z2503 57),Z3613⟩,⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z1571,Z2759,Z3830⟩,⟨Z845,Z1850,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4061,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1153 71),Z2268,Z3445⟩,⟨⟨(R Z468 u73 73),Z4161,(R Z468 u73 73),(R Z468 u73 73)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2588 u113 113) u122 122),Z3658⟩,⟨(R u70 Z674 70),(R (R u32 (R (R Z1612 u24 24) u28 28) 32) u64 64),Z2788,Z3866⟩,⟨Z898,(R u6 Z1918 6),Z3211,(R Z3964 u48 48)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4082 u48 48),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1274,(R u106 Z2368 106),Z3510⟩,⟨Z527,Z1499,(R (R Z2644 u113 113) u123 123),Z3733⟩,⟨(R u71 Z714 71),(R u106 Z1736 106),Z2817,Z3897⟩,⟨(R Z947 u84 84),(R u7 Z1965 7),(R u128 (R Z3311 u120 120) 128),Z3984⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z4123 u107 107) u109 109),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1336,(R (R Z2429 u107 107) u109 109),Z3572⟩,⟨Z569,(R u32 Z1535 32),(R Z2721 u61 61),Z3787⟩,⟨Z778,Z1806,(R Z2855 u120 120),(R Z3919 u107 107)⟩,⟨Z1039,(R u71 Z2003 71),Z3339,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4030,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1103 70),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3413⟩,⟨⟨(R u1 Z382 1),(R Z4146 u48 48),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1431,Z2541,Z3617⟩,⟨(R u6 Z642 6),Z1576,(R u56 Z2764 56),Z3835⟩,⟨(R u20 Z856 20),Z1866,(R (R Z3102 u122 122) u123 123),Z3942⟩⟩,⟨⟨⟨Z141,(R Z4067 u107 107),Z141,Z141⟩,(R (R Z1213 u96 96) u120 120),Z2280,Z3469⟩,⟨Z481,(R u32 Z1483 32),Z2594,Z3670⟩,⟨Z686,(R u1 Z1650 1),(R Z2803 u120 120),Z3875⟩,⟨(R u20 Z903 20),(R u6 Z1925 6),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3968⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4087,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1295 u28 28) u58 58),Z2382,Z3517⟩,⟨Z538,Z1513,Z2676,Z3746⟩,⟨(R u71 Z726 71),Z1751,Z2823,Z3901⟩,⟨(R (R (R (R u20 Z973 20) u24 24) u28 28) u52 52),(R u7 Z1976 7),(R u128 (R (R Z3316 u96 96) u120 120) 128),Z3988⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4127 u107 107),(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1346 u28 28) u59 59),(R u128 Z2464 128),Z3578⟩,⟨Z579,(R u32 Z1539 32),(R Z2726 u61 61),Z3805⟩,⟨Z792,(R (R Z1823 u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3923 u48 48)⟩,⟨Z1048,(R u56 Z2017 56),Z3353,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4051,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1127 7),(R u106 Z2260 106),Z3425⟩,⟨⟨Z427,Z4151,Z427,Z427⟩,(R Z1452 u61 61),(R (R Z2562 u52 52) u58 58),Z3633⟩,⟨(R u6 Z650 6),(R Z1582 u96 96),(R u56 Z2768 56),Z3854⟩,⟨Z870,(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3950⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4071,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u57 Z1226 57),(R (R Z2301 u41 41) u61 61),Z3489⟩,⟨Z490,Z1487,(R (R Z2615 u52 52) u59 59),Z3690⟩,⟨(R u7 Z695 7),Z1696,(R u56 Z2808 56),Z3880⟩,⟨Z913,(R u70 Z1941 70),(R u128 Z3245 128),Z3974⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4104 u109 109),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1312,Z2396,Z3539⟩,⟨(R (R Z553 u28 28) u44 44),Z1525,(R (R Z2696 u84 84) u120 120),Z3769⟩,⟨(R u71 Z732 71),Z1769,Z2844,Z3907⟩,⟨(R (R (R (R u20 Z977 20) u24 24) u28 28) u52 52),(R u71 Z1988 71),Z3320,(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z315,(R (R Z4132 u48 48) u109 109),Z315,Z315⟩,(R (R Z1371 u89 89) u123 123),(R u128 Z2477 128),Z3593⟩,⟨Z593,(R u32 Z1544 32),(R (R Z2751 u113 113) u125 125),Z3820⟩,⟨(R u1 Z802 1),Z1829,(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3927⟩,⟨(R u6 Z1063 6),Z2048,Z3376,Z4014⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477863 ok2477863)
