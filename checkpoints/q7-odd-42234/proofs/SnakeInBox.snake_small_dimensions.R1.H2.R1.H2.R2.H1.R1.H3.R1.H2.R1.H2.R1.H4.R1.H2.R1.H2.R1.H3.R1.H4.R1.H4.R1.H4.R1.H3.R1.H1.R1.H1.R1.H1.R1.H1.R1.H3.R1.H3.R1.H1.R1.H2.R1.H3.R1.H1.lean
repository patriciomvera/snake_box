import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153058409375531192) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 14362386518) (lf 3422855203) (lf 3422855203)) (lf 4228341807) (lf 136904298930389)) (node (node (lf 647215) (lf 3162383) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 15435874321) (lf 128105521225897) (lf 128105521225897)) (lf 98531217785703672605851654) (lf 9298167940976811344076)) (node (node (lf 7822122132367603810436) (lf 3522875) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 139651399532616) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 7181459491)) (node (node (lf 120409073868947) (lf 3506535) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399003) (lf 5839151171) (lf 8389484621))) (node (node (node (lf 73733) (lf 210015244501054) (lf 73733) (lf 73733)) (node (lf 10773096719422698307588) (lf 1105937) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 4228259873) (lf 52233044189211)) (node (node (lf 663569) (lf 3424537) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 119856968712216) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489704943750) (lf 12913288357382309134366)) (node (node (lf 118208171548823) (lf 3424585) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 15034171482) (lf 3959857203) (lf 3959857203)) (lf 761933) (lf 13208364209366475784230)) (node (node (lf 10805813403) (lf 3424627) (lf 10805813403) (lf 10805813403)) (lf 105015911276715) (lf 51132995510293) (lf 61030076833871))) (node (node (node (lf 1630343) (lf 141304224751841) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 14630469639) (lf 56627600613411) (lf 56627600613411)) (lf 6644392003) (lf 120410684874907)) (node (node (lf 10403094675) (lf 3195173) (lf 10403094675) (lf 10403094675)) (node (lf 368683) (lf 136350717116456) (lf 368683) (lf 368683)) (lf 110514274869385) (lf 140202699579551)) (node (node (lf 88520954929301) (lf 3391829) (lf 88520954929301) (lf 88520954929301)) (node (lf 1387137825643986964) (lf 138554169589866) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 7449731143) (lf 57731273269289)) (node (node (lf 2080595991) (lf 3416479) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 972894631594852500) (lf 1076488969238724782))) (node (node (node (lf 630813) (lf 3449251) (lf 630813) (lf 630813)) (node (lf 1035923583015338118) (lf 11274616849) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13758931139) (lf 123709890978005)) (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 117660227125306) (lf 4228259887) (lf 4228259887)) (lf 8560262138234951729288) (lf 123709890961569)) (node (node (lf 7969822190145161576584) (lf 3195229) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149972701069334) (lf 5436448841) (lf 1925227)) (node (node (lf 14966841503) (lf 1187845) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 999917878962176198) (lf 1728691)))) (node (node (node (node (lf 286739) (lf 208915598639164) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 1835141) (lf 6644097059) (lf 6644097059)) (lf 69823216705567) (lf 136903762026649)) (node (node (lf 1695889) (lf 3293455) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 16643981329) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520195) (lf 9298154428528259072156)) (node (node (lf 1237015) (lf 3408193) (lf 1237015) (lf 1237015)) (node (lf 3288719401) (lf 126458065109076) (lf 3288719401) (lf 3288719401)) (lf 129207314768067) (lf 1900708)) (node (node (lf 1286173) (lf 3309933) (lf 1286173) (lf 1286173)) (lf 94902964506261946789871642) (lf 14430150867) (lf 1639378441197944876))) (node (node (node (lf 1122437) (lf 141304358887647) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 11274616839) (lf 99517145063587) (lf 99517145063587)) (lf 175926021685280) (lf 12765570287955624935450)) (node (node (lf 1712273) (lf 3162395) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 136349643374616) (lf 102816082649251) (lf 102816082649251)) (lf 40136939708425) (lf 123710025195679)) (node (node (lf 963857191877664902) (lf 3162443) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 417827) (lf 138553095848026) (lf 417827) (lf 417827)) (lf 14027432133) (lf 131407143297191)) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (lf 855787295844221098) (lf 12544200348022960848916) (lf 69826438291535))) (node (node (node (lf 79791760605864921497911300) (lf 141304157634784) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154436131) (lf 15435874311) (lf 3154436131) (lf 3154436131)) (lf 13624729795) (lf 990912328639266970)) (node (node (lf 12013723795) (lf 3227943) (lf 12013723795) (lf 12013723795)) (node (lf 368677) (lf 109963242962996) (lf 368677) (lf 368677)) (lf 119310502125705) (lf 9371954918371161129118)) (node (node (lf 101715094462601) (lf 3539285) (lf 101715094462601) (lf 101715094462601)) (node (lf 103915996995749) (lf 139654889193596) (lf 103915996995749) (lf 103915996995749)) (lf 14027448519) (lf 66527500509225)) (node (node (lf 6375596055) (lf 3539325) (lf 6375596055) (lf 6375596055)) (lf 4094074909) (lf 47834326425623) (lf 909393))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 10920688686960707141640) (lf 12482723857) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14295834821) (lf 121510733455565)) (node (node (lf 83418980732527781374738436) (lf 3473717) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 128655343566906) (lf 7449468971) (lf 7449468971)) (lf 50033081294923) (lf 141302345441441)) (node (node (lf 50031738740763) (lf 3211615) (lf 50031738740763) (lf 50031738740763)) (lf 170428463366166) (lf 123709085556937) (lf 61030076801067)) (node (node (lf 2214830105) (lf 10201636888) (lf 2214830105) (lf 2214830105)) (lf 1135011022429847708) (lf 999917328870719638) (lf 25233924200)))) (node (node (node (node (lf 1204359) (lf 140754468700348) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 15704563818) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 136903761928345)) (node (node (lf 1433759) (lf 3178773) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 17046683665) (lf 1400875) (lf 1400875)) (lf 118211393151171) (lf 69825364451415)) (node (node (lf 47830836387863) (lf 3547567) (lf 47830836387863) (lf 47830836387863)) (node (lf 401453) (lf 139652204838996) (lf 401453) (lf 401453)) (lf 1679437) (lf 1892455)) (node (node (lf 6241361947) (lf 3375473) (lf 6241361947) (lf 6241361947)) (lf 11584825526706189451290) (lf 14698602707) (lf 7449960527))) (node (node (node (lf 1105927) (lf 140754603065566) (lf 1105927) (lf 1105927)) (node (lf 12148056227) (lf 12482723847) (lf 12148056227) (lf 12148056227)) (lf 1597507) (lf 122610379350219)) (node (node (lf 3422724115) (lf 3522845) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 102265856147496) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101424440460528091144) (lf 140202833862863)) (node (node (lf 13745439023113) (lf 3359055) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 16644833400) (lf 12148170915) (lf 12148170915)) (lf 1695823) (lf 1071984270166769830)) (node (node (lf 14832345237) (lf 3449251) (lf 14832345237) (lf 14832345237)) (lf 855786745484361882) (lf 121510330785941) (lf 131407411994831))) (node (node (node (lf 7379454313395251101828) (lf 3219847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 16643981319) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1613893) (lf 68725718605909)) (node (node (lf 7748434236364146507923) (lf 3424553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992683) (lf 15033860148) (lf 12684992683) (lf 12684992683)) (lf 128107668906181) (lf 141302345490653)) (node (node (lf 119307817394325) (lf 3473751) (lf 119307817394325) (lf 119307817394325)) (lf 103915996881045) (lf 14966972619) (lf 136904835915977)) (node (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (lf 68723570810909) (lf 1540278906820018198) (lf 860209))) (node (node (node (lf 1679533) (lf 3293449) (lf 1679533) (lf 1679533)) (node (lf 10920940892388331929608) (lf 14227767313) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 47833655337027) (lf 139103053766813)) (node (node (lf 99516339626131) (lf 3408183) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 116561655005256) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 9445746397716005191840)) (node (node (lf 102815008792731) (lf 3514795) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280857) (lf 1008921229322158224) (lf 15973834954)) (node (node (lf 123705863938201) (lf 12080685108) (lf 123705863938201) (lf 123705863938201)) (lf 4228341807) (lf 119311441764505) (lf 141303956185305)))) (node (node (node (node (lf 1597587) (lf 2089087) (lf 1597587) (lf 1597587)) (node (lf 801734203301724323) (lf 16912523388) (lf 801734203301724323) (lf 801734203301724323)) (lf 139650795946142) (lf 9150562459341049888920)) (node (node (lf 1187857) (lf 3227927) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 102264782405656) (lf 58827831861283) (lf 58827831861283)) (lf 7896134315035445444742) (lf 69825364418639)) (node (node (lf 5838725143) (lf 3227975) (lf 5838725143) (lf 5838725143)) (node (lf 97318457376912) (lf 128657222615126) (lf 97318457376912) (lf 97318457376912)) (lf 6241787981) (lf 13208364209916567371846)) (node (node (lf 4093878293) (lf 3506545) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 14698569875) (lf 7449927727))) (node (node (node (lf 581639) (lf 140203706269886) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 14227767303) (lf 12148121765) (lf 12148121765)) (lf 6644342851) (lf 121510733373595)) (node (node (lf 3422773267) (lf 3211553) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 119858042454056) (lf 1417261) (lf 1417261)) (lf 12101532530700077006856) (lf 122610245099679)) (node (node (lf 1261025489527685140) (lf 3211601) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 837768498751226002) (lf 136354877866086) (lf 837768498751226002) (lf 837768498751226002)) (lf 7449747535) (lf 7047274569)) (node (node (lf 2214846491) (lf 3187075) (lf 2214846491) (lf 2214846491)) (lf 4094124061) (lf 119311307415701) (lf 140203773452495))) (node (node (node (lf 237573) (lf 3293443) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 17046683655) (lf 127005338427555) (lf 127005338427555)) (lf 11953832472922519257092) (lf 68725718556749)) (node (node (lf 29139004465171) (lf 3162411) (lf 29139004465171) (lf 29139004465171)) (node (lf 846773498580123812) (lf 138550545711156) (lf 846773498580123812) (lf 846773498580123812)) (lf 128107668906121) (lf 141302345490641)) (node (node (lf 6789122479188201341064) (lf 3391835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846776247694688404) (lf 16040845519) (lf 16712016041)) (node (node (lf 12819095707) (lf 57349) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 119311441748167) (lf 811091))) (node (node (node (lf 647185) (lf 3244301) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 14630469649) (lf 128105521160359) (lf 128105521160359)) (lf 56630687899719) (lf 139103322218701)) (node (node (lf 117108525703317) (lf 3522871) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 126457259802696) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 7181492323)) (node (node (lf 120409073885339) (lf 3359079) (lf 120409073885339) (lf 120409073885339)) (lf 136351858458776) (lf 6107603027) (lf 130857655943338)) (node (node (lf 1008894837687255184) (lf 13422862408) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 516127) (lf 136903762043081) (lf 140754200363224))))) (node (node (node (node (node (lf 286725) (lf 1153058409375531192) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 14630469637) (lf 6644080675) (lf 6644080675)) (lf 4228341791) (lf 123709622493337)) (node (node (lf 9961593105864873607174) (lf 3211535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160329) (lf 15436226662) (lf 128105521160329) (lf 128105521160329)) (lf 98531217821735768159698950) (lf 8265136760400524181660)) (node (node (lf 7822230218758660702340) (lf 3277117) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 117661971955796) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 13060772241828601151522)) (node (node (lf 837756402579759250) (lf 3539303) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487963) (lf 5839151123) (lf 8389484589))) (node (node (node (lf 172037) (lf 1720444884026638398) (lf 172037) (lf 172037)) (node (lf 10773132750418740527108) (lf 1187975) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 4094042145) (lf 51133398278171)) (node (node (lf 1187977) (lf 3473689) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 15033630744) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 123710025195735)) (node (node (lf 118208171532435) (lf 3457353) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 126458467762266) (lf 3557187619) (lf 3557187619)) (lf 14027432139) (lf 131407277777095)) (node (node (lf 10537361557) (lf 3473779) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 1531274456545771588) (lf 61030076833839))) (node (node (node (lf 40134926082057) (lf 141304291885304) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 14630838362) (lf 3154452519) (lf 3154452519)) (lf 13356277955) (lf 999920078253867210)) (node (node (lf 12013707411) (lf 3227941) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 138549740404776) (lf 3288703013) (lf 3288703013)) (lf 128107132035271) (lf 9371954918371161194702)) (node (node (lf 101715094462613) (lf 3424597) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464594523139899412) (lf 139653681234026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 8121032777)) (node (node (lf 4228112411) (lf 3441021) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 990909030104334484) (lf 1144045712696787118))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 11275477032) (lf 1384489) (lf 1384489)) (lf 14295802051) (lf 123709890977997)) (node (node (lf 46732801155093) (lf 3375413) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 119859250413626) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769480) (lf 141302345474257)) (node (node (lf 7969822190145161560200) (lf 3277149) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 170428463464486) (lf 12396576851988690042896) (lf 7181459531)) (node (node (lf 8191210140627843104918) (lf 1089553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 851282596235411612) (lf 999917878962176150) (lf 1720498)))) (node (node (node (node (lf 548883) (lf 141304224522429) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 15435874309) (lf 6644129827) (lf 6644129827)) (lf 8523341871) (lf 136904298930377)) (node (node (lf 1302663) (lf 3326223) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 16644186232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 9298167940976408625308)) (node (node (lf 1677910035) (lf 3440961) (lf 1677910035) (lf 1677910035)) (node (lf 3288719401) (lf 128657088397396) (lf 3288719401) (lf 3288719401)) (lf 981897982156300482) (lf 15570862244)) (node (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051498) (lf 14698586323) (lf 1957999))) (node (node (node (lf 1220741) (lf 141304358887615) (lf 1220741) (lf 1220741)) (node (lf 11342749859) (lf 11275395112) (lf 11342749859) (lf 11342749859)) (lf 1441185969645944864) (lf 12765561280206010400794)) (node (node (lf 1204243) (lf 3195163) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 138548666662936) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453641) (lf 123710025162959)) (node (node (lf 963857191810515078) (lf 3195211) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417811) (lf 139652607492186) (lf 417811) (lf 417811)) (lf 14832771277) (lf 130857454854342)) (node (node (lf 12684894365) (lf 3375481) (lf 12684894365) (lf 12684894365)) (lf 855787295844221082) (lf 1531274456545656852) (lf 69826438291503))) (node (node (node (lf 110512261243017) (lf 3162371) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628003266595) (lf 15436144742) (lf 56628003266595) (lf 56628003266595)) (lf 14161600707) (lf 999919527894007962)) (node (node (lf 14161207443) (lf 3309863) (lf 14161207443) (lf 14161207443)) (node (lf 499757) (lf 116560312827956) (lf 499757) (lf 499757)) (lf 128106595147913) (lf 9371954918370892693662)) (node (node (lf 119307280507017) (lf 3359063) (lf 119307280507017) (lf 119307280507017)) (lf 103915996995733) (lf 14966989007) (lf 16712016103)) (node (node (lf 6375858207) (lf 3359103) (lf 6375858207) (lf 6375858207)) (lf 8389107765) (lf 52232641372183) (lf 909361))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 10920940892388331929636) (lf 12483436602) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 14295867589) (lf 139103053766869)) (node (node (lf 86321931657363) (lf 3506485) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 136351925076026) (lf 4228243495) (lf 4228243495)) (lf 50032947060803) (lf 141302345375905)) (node (node (lf 50031738707987) (lf 3277151) (lf 50031738707987) (lf 50031738707987)) (lf 1396149972701069334) (lf 8265082710607389065360) (lf 58830516477995)) (node (node (lf 10625473221738958618640) (lf 11274616837) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1135011022027194524) (lf 123709622509781) (lf 3080313)))) (node (node (node (node (lf 1335431) (lf 140754468700348) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 16643981317) (lf 11476983971) (lf 11476983971)) (lf 105015844126878) (lf 9150593986187843240136)) (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 17046839422) (lf 58827831877675) (lf 58827831877675)) (lf 127007486173379) (lf 52232909938719)) (node (node (lf 5838675991) (lf 3227973) (lf 5838675991) (lf 5838675991)) (node (lf 401449) (lf 119861129461846) (lf 401449) (lf 401449)) (lf 5167996997) (lf 61029808365607)) (node (node (lf 2214830101) (lf 3441009) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 14430134467) (lf 7449960495))) (node (node (node (lf 73735) (lf 140754603065534) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 12483354682) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 122610379350171)) (node (node (lf 5570207763) (lf 3408159) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 109962437656616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 99135754491495030974873608) (lf 140202833862815)) (node (node (lf 18143619768329) (lf 3457359) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 16913268860) (lf 12148170899) (lf 12148170899)) (lf 5436465227) (lf 130857387475110)) (node (node (lf 14832607389) (lf 3473785) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 117112149942421) (lf 131407411994799))) (node (node (node (lf 237585) (lf 3227907) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 16644104312) (lf 96218610196643) (lf 96218610196643)) (lf 46734143692867) (lf 51133398294557)) (node (node (lf 1220629) (lf 3457321) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 126455917625396) (lf 11879686309) (lf 11879686309)) (lf 119310502109321) (lf 123710025212065)) (node (node (lf 119307280490633) (lf 3490135) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163571364) (lf 16040714443) (lf 136904835915945)) (node (node (lf 12819112095) (lf 3473791) (lf 12819112095) (lf 12819112095)) (lf 95509714816837451367415836) (lf 1540282755446259734) (lf 663601))) (node (node (node (lf 918828892453732484) (lf 3326217) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920940892388331913224) (lf 14228267092) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 56629748359235) (lf 123709890928845)) (node (node (lf 117108525670547) (lf 3424567) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 117661166649416) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 9445746397716005126304)) (node (node (lf 120407194837147) (lf 3228003) (lf 120407194837147) (lf 120407194837147)) (lf 136901614182553) (lf 1008921229187940496) (lf 15973834922)) (node (node (lf 725166411895472272) (lf 12482723845) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341791) (lf 123709622509769) (lf 141303956185273)))) (node (node (node (node (lf 1597603) (lf 69826438225983) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 17046683653) (lf 1351717) (lf 1351717)) (lf 1144019321196232862) (lf 9150593986187843141784)) (node (node (lf 139273) (lf 3277079) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 109961363914776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486430125394151096454) (lf 69825364418591)) (node (node (lf 84023517438318590189256710) (lf 3342663) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318323159184) (lf 136353804124246) (lf 97318323159184) (lf 97318323159184)) (lf 663629) (lf 13208364209916567371814)) (node (node (lf 6241361941) (lf 3539313) (lf 6241361941) (lf 6241361941)) (lf 103916399648939) (lf 8043744303020015894674) (lf 8523735119))) (node (node (node (lf 1122439) (lf 141304359002361) (lf 1122439) (lf 1122439)) (node (lf 6641602578041397330052) (lf 14228185172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033746499) (lf 122610245066955)) (node (node (lf 5570256915) (lf 3244321) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 15033761832) (lf 3288703019) (lf 3288703019)) (lf 114912455614661) (lf 140202699612367)) (node (node (lf 1261021641035644936) (lf 3244369) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1482805) (lf 138553901154406) (lf 1482805) (lf 1482805)) (lf 6375989323) (lf 7047274537)) (node (node (lf 2214846487) (lf 3219847) (lf 2214846487) (lf 2214846487)) (lf 8389107771) (lf 121510330671253) (lf 140203773452463))) (node (node (node (lf 368645) (lf 3326211) (lf 368645) (lf 368645)) (node (lf 783718705347707014) (lf 17046757502) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111478853827) (lf 68725718556701)) (node (node (lf 46731190509587) (lf 3195179) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 139650057355316) (lf 1433647) (lf 1433647)) (lf 8560262142083443769540) (lf 141302345490593)) (node (node (lf 7969714099905612644488) (lf 3440987) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 15638012073)) (node (node (lf 14966579355) (lf 1105925) (lf 14966579355) (lf 14966579355)) (lf 139100906021037) (lf 122610110881991) (lf 811059))) (node (node (node (lf 647175) (lf 3260685) (lf 647175) (lf 647175)) (node (lf 128104447402121) (lf 14630920282) (lf 128104447402121) (lf 128104447402121)) (lf 56630687883331) (lf 139103322218653)) (node (node (lf 117110136316053) (lf 3359035) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 128656283091016) (lf 12819226795) (lf 12819226795)) (lf 129206509478091) (lf 6913024067)) (node (node (lf 102815008776339) (lf 3408231) (lf 102815008776339) (lf 102815008776339)) (lf 136351858360472) (lf 5704933443) (lf 1024107)) (node (node (lf 1335331) (lf 14227767301) (lf 1335331) (lf 1335331)) (lf 1040447) (lf 119311441666201) (lf 140754200363192))))) (node (node (node (node (node (lf 548869) (lf 2072701) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 14630821978) (lf 2886000675) (lf 2886000675)) (lf 8523341883) (lf 136903762026697)) (node (node (lf 1302673) (lf 3244303) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 15704342545) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 113812943986883) (lf 9298167940976811344028)) (node (node (lf 7822230220957683957892) (lf 3350935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 119860995244116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 15637979301)) (node (node (lf 981871590655615122) (lf 3391851) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064422427) (lf 6107586627) (lf 1024077))) (node (node (node (lf 303109) (lf 1720444884026638398) (lf 303109) (lf 303109)) (node (lf 10773132750418941878276) (lf 10200743943) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 1441185969645944864) (lf 12765570287955625001034)) (node (node (lf 1319057) (lf 3490073) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 126454038577176) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453701) (lf 123710025195727)) (node (node (lf 711652314142883974) (lf 3490121) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187603) (lf 128657491050586) (lf 3557187603) (lf 3557187603)) (lf 13758980293) (lf 131407277777063)) (node (node (lf 12684861595) (lf 3506547) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 1531274456545771540) (lf 69826438324303))) (node (node (node (lf 79790579942186610048679940) (lf 141304291885280) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 1835015) (lf 56628003282983) (lf 56628003282983)) (lf 13624713411) (lf 999920078253867162)) (node (node (lf 14161191059) (lf 3309861) (lf 14161191059) (lf 14161191059)) (node (lf 401453) (lf 139649252048936) (lf 401453) (lf 401453)) (lf 114912455614601) (lf 8265145767599913156766)) (node (node (lf 119307280507029) (lf 3473749) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387141674136010772) (lf 138555109113976) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 100949364644900102929465414) (lf 8121032745)) (node (node (lf 6375596059) (lf 3473789) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 990910679573102740) (lf 1144045712428351662))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 12080021521) (lf 26940786663461) (lf 26940786663461)) (lf 117111747322053) (lf 139103322218715)) (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 15033909306) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443753096) (lf 123709890896033)) (node (node (lf 1269787) (lf 3342685) (lf 1269787) (lf 1269787)) (lf 170428463464470) (lf 123709085573325) (lf 7181459499)) (node (node (lf 1318945) (lf 1187973) (lf 1318945) (lf 1318945)) (lf 1135011022429913260) (lf 972895731106496662) (lf 2039929)))) (node (node (node (node (lf 548899) (lf 17181941980) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 15436128358) (lf 11208532131) (lf 11208532131)) (lf 8523341855) (lf 123709622395033)) (node (node (lf 1433735) (lf 3391763) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 16912449553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 1826911)) (node (node (lf 47830433718291) (lf 3473729) (lf 47830433718291) (lf 47830433718291)) (node (lf 401455) (lf 136353669906516) (lf 401455) (lf 401455)) (lf 1053955576194228418) (lf 1605796)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051482) (lf 14295916739) (lf 7449960551))) (node (node (node (lf 1351813) (lf 141304358756543) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 12080021511) (lf 99517413499043) (lf 99517413499043)) (lf 175926021586976) (lf 12765570287405265141786)) (node (node (lf 1543675923) (lf 3244315) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 139648178307096) (lf 129205167055019) (lf 129205167055019)) (lf 44535120437257) (lf 140202833862871)) (node (node (lf 1253401) (lf 3244363) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 15436873830) (lf 3959840787) (lf 3959840787)) (lf 14832738501) (lf 130857454854310)) (node (node (lf 14832378013) (lf 3408249) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 121510599237843) (lf 110621361574202983892762670))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912532515) (lf 15704342535) (lf 6912532515) (lf 6912532515)) (lf 14161633475) (lf 1810525)) (node (node (lf 12013756563) (lf 3375401) (lf 12013756563) (lf 12013756563)) (node (lf 11879686315) (lf 117659824472116) (lf 11879686315) (lf 11879686315)) (lf 119311039013061) (lf 9371950412022486253726)) (node (node (lf 119309428007063) (lf 3408215) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447589) (lf 16040730831) (lf 15638257865)) (node (node (lf 86441664369572614550798358) (lf 3383707) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107757) (lf 1540282755446358086) (lf 7449944113))) (node (node (node (lf 1417373) (lf 3211529) (lf 1417373) (lf 1417373)) (node (lf 89464347790445215167578120) (lf 13422362641) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7822338331541218279556) (lf 121510733455517)) (node (node (lf 99516071190675) (lf 3522869) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 138550948364346) (lf 7449468967) (lf 7449468967)) (lf 58829979623499) (lf 9445746397716005191888)) (node (node (lf 10404224882845128286226) (lf 3318163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973658265) (lf 941365585509941392) (lf 13355938164155175485482)) (node (node (lf 123705863954589) (lf 11275378728) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 119311441764553) (lf 25233924200)))) (node (node (node (node (lf 1597575) (lf 16980345020) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 16644087928) (lf 12013854883) (lf 12013854883)) (lf 139650796044462) (lf 8265118743802991411352)) (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 32438747488291) (lf 92369177608216) (lf 32438747488291) (lf 32438747488291)) (lf 127008023044291) (lf 69825364451407)) (node (node (lf 2080563219) (lf 3342661) (lf 2080563219) (lf 2080563219)) (node (lf 97318524526761) (lf 15034138710) (lf 97318524526761) (lf 97318524526761)) (lf 630859) (lf 56631493189671)) (node (node (lf 4093911069) (lf 3457393) (lf 4093911069) (lf 4093911069)) (lf 105016045559987) (lf 14430134419) (lf 8523735143))) (node (node (node (lf 188423) (lf 140754602934462) (lf 188423) (lf 188423)) (node (lf 11611218085) (lf 13422362631) (lf 11611218085) (lf 11611218085)) (lf 5033730115) (lf 121510733439179)) (node (node (lf 1812127763) (lf 3522847) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 116559507521576) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101532526851584983048) (lf 122610245099727)) (node (node (lf 18143619751945) (lf 3539279) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824099) (lf 17047486590) (lf 12550824099) (lf 12550824099)) (lf 5436465223) (lf 1908841)) (node (node (lf 8117414157133615939732) (lf 3506553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124085) (lf 121510599237829) (lf 140203773485263))) (node (node (node (lf 368657) (lf 3252619) (lf 368657) (lf 368657)) (node (lf 127004935774371) (lf 16912449543) (lf 127004935774371) (lf 127004935774371)) (lf 46734412128323) (lf 68725718605901)) (node (node (lf 29138736029715) (lf 3506473) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 128654940913716) (lf 12685025453) (lf 12685025453)) (lf 128106595131529) (lf 141302345490649)) (node (node (lf 119309428007061) (lf 3539287) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571348) (lf 14966972615) (lf 128108608430249)) (node (node (lf 14966595743) (lf 3506559) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 12617996332616565440534) (lf 7047094321))) (node (node (node (lf 253969) (lf 3178765) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 14362001425) (lf 101716168335525) (lf 101716168335525)) (lf 47834058006599) (lf 139103322218709)) (node (node (lf 117110136283283) (lf 3473719) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 119860189937736) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 9445746397715736690848)) (node (node (lf 102814874558611) (lf 3309923) (lf 102814874558611) (lf 102814874558611)) (lf 101716906541208) (lf 1728595) (lf 130857655943338)) (node (node (lf 1008894837821505680) (lf 12483338298) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8523341883) (lf 136904298930391) (lf 141303956054201)))) (node (node (node (node (lf 873787397950718084) (lf 210015244632158) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 17046741118) (lf 29139809902627) (lf 29139809902627)) (lf 4228358193) (lf 9150593986187708924056)) (node (node (lf 270353) (lf 3375385) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 116558433779736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486466154191170060422) (lf 12913148743045081579550)) (node (node (lf 87421443301523) (lf 3375433) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (lf 6241755205) (lf 13208337187768711561254)) (node (node (lf 6241624093) (lf 3359091) (lf 6241624093) (lf 6241624093)) (lf 103916399648923) (lf 1744981) (lf 8523735087))) (node (node (node (lf 1237127) (lf 141304359002337) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 14362001415) (lf 1368103) (lf 1368103)) (lf 5570617411) (lf 122610245066907)) (node (node (lf 82814444134824463330082835) (lf 3277089) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 126455112319016) (lf 3020251173) (lf 3020251173)) (lf 119310502125765) (lf 140202699612319)) (node (node (lf 1261025489527685128) (lf 3342673) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1387141674136125476) (lf 139653412798566) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 7449731147) (lf 66527500755017)) (node (node (lf 4228128799) (lf 3375485) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 990910679573217476) (lf 1144045712696983758))) (node (node (node (lf 630789) (lf 3350935) (lf 630789) (lf 630789)) (node (lf 1035920284480454790) (lf 10200743953) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 13490495683) (lf 12839352759550854397980)) (node (node (lf 46732801122323) (lf 3244331) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 109963645616186) (lf 3288719403) (lf 3288719403)) (lf 7969930299079227113608) (lf 123709890961617)) (node (node (lf 7969822190145161576596) (lf 3490139) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3422871575) (lf 1712209) (lf 136904835670185)) (node (node (lf 12819095703) (lf 1089543) (lf 12819095703) (lf 12819095703)) (lf 139100906021021) (lf 122609976631495) (lf 679987))) (node (node (node (lf 385055) (lf 3293453) (lf 385055) (lf 385055)) (node (lf 101716168319113) (lf 1835025) (lf 101716168319113) (lf 101716168319113)) (lf 56630687948871) (lf 139103053717709)) (node (node (lf 117110136348821) (lf 3391803) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 136352864600136) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 6913024035)) (node (node (lf 120407194820755) (lf 3424615) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 5704933395) (lf 876621)) (node (node (lf 2617548835) (lf 14228168788) (lf 2617548835) (lf 2617548835)) (lf 8523341871) (lf 136903762043033) (lf 140754200232120))))) (node (node (node (node (node (lf 286727) (lf 8389369917) (lf 286727) (lf 286727)) (node (lf 3422871587) (lf 1835013) (lf 3422871587) (lf 3422871587)) (lf 69823216705583) (lf 119311307448473)) (node (node (lf 1433745) (lf 3260687) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 15704662122) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118210990497987) (lf 9298167940976811278492)) (node (node (lf 7822230220957885309060) (lf 3375425) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 15034122324) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 1900740)) (node (node (lf 981886983818403986) (lf 3178861) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638576115739) (lf 6107586579) (lf 1024045))) (node (node (node (lf 565253) (lf 1720444884026638398) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 10201653272) (lf 95119098552483) (lf 95119098552483)) (lf 175926021685296) (lf 12765570287955625000986)) (node (node (lf 1450129) (lf 3522841) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 128653061865496) (lf 129205167038635) (lf 129205167038635)) (lf 57729259987013) (lf 140202833862875)) (node (node (lf 963853893275631750) (lf 3539273) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 483379) (lf 136354072559706) (lf 483379) (lf 483379)) (lf 14832738507) (lf 128108608413863)) (node (node (lf 14832345243) (lf 3539315) (lf 14832345243) (lf 14832345243)) (lf 102816351084699) (lf 1531270608053633044) (lf 69826438324271))) (node (node (node (lf 79791760533807327459983364) (lf 141304291852512) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6912548903) (lf 1835143) (lf 6912548903) (lf 6912548903)) (lf 14161584323) (lf 999920078253801626)) (node (node (lf 10403111059) (lf 3162407) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 102266661453876) (lf 4094009381) (lf 4094009381)) (lf 128107668906183) (lf 9371954918371161194654)) (node (node (lf 101715631349911) (lf 3490133) (lf 101715631349911) (lf 101715631349911)) (node (lf 101716973740197) (lf 139654620758136) (lf 101716973740197) (lf 101716973740197)) (lf 14027448523) (lf 7047028777)) (node (node (lf 4228112407) (lf 3506557) (lf 4228112407) (lf 4228112407)) (lf 4094074925) (lf 1761367) (lf 909417))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 57727112241161) (lf 12080783412) (lf 57727112241161) (lf 57727112241161)) (lf 13758963909) (lf 123709890977949)) (node (node (lf 83417800140907063963435012) (lf 3424565) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 126456320278586) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 141302345474209)) (node (node (lf 50031738724379) (lf 3162463) (lf 50031738724379) (lf 50031738724379)) (lf 170427658059798) (lf 123709085573321) (lf 61030076801099)) (node (node (lf 2214846489) (lf 10200743941) (lf 2214846489) (lf 2214846489)) (lf 1135011022429913244) (lf 999917878962077846) (lf 25233924200)))) (node (node (node (node (lf 9518817198302440767492) (lf 17181941948) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 15704342533) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 136904298930329)) (node (node (lf 1695879) (lf 3490067) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 16912621692) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 52232909938767)) (node (node (lf 2080579607) (lf 3522881) (lf 2080579607) (lf 2080579607)) (node (lf 3288703017) (lf 138552693194836) (lf 3288703017) (lf 3288703017)) (lf 1053962173398221003) (lf 15570862244)) (node (node (lf 4093878299) (lf 3342703) (lf 4093878299) (lf 4093878299)) (lf 11584834534455803985946) (lf 14295916691) (lf 8523735147))) (node (node (node (lf 1613957) (lf 140203773386943) (lf 1613957) (lf 1613957)) (node (lf 11611185315) (lf 12080701492) (lf 11611185315) (lf 11611185315)) (lf 175925887369248) (lf 122610379350227)) (node (node (lf 1812111379) (lf 3277083) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 98967321215016) (lf 129205167022243) (lf 129205167022243)) (lf 12101532530700077023300) (lf 123710025162911)) (node (node (lf 18143619768341) (lf 3342667) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550840499) (lf 15705309290) (lf 12550840499) (lf 12550840499)) (lf 990906280989769924) (lf 127558852591782)) (node (node (lf 12684861589) (lf 3424633) (lf 12684861589) (lf 12684861589)) (lf 846779546229620890) (lf 121510330785989) (lf 140203773485287))) (node (node (node (lf 7379382255801213173892) (lf 3195139) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6912598055) (lf 15704580202) (lf 6912598055) (lf 6912598055)) (lf 945866985711370435) (lf 51133398294605)) (node (node (lf 14161240211) (lf 3408169) (lf 14161240211) (lf 14161240211)) (node (lf 11611234469) (lf 119858847760436) (lf 11611234469) (lf 11611234469)) (lf 128107132035269) (lf 123710025212121)) (node (node (lf 101715631349909) (lf 3424599) (lf 101715631349909) (lf 101715631349909)) (lf 101716973625493) (lf 13893198023) (lf 15638257833)) (node (node (lf 10805829787) (lf 3408255) (lf 10805829787) (lf 10805829787)) (lf 8389107741) (lf 1540282755446358038) (lf 7449747505))) (node (node (node (lf 1679517) (lf 3227913) (lf 1679517) (lf 1679517)) (node (lf 10920940888539839889416) (lf 13422960712) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1630279) (lf 139103053766861)) (node (node (lf 117108257235091) (lf 3359031) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 139650460008506) (lf 7449600047) (lf 7449600047)) (lf 58829979639883) (lf 8302034753247350751392)) (node (node (lf 10404368998033204142098) (lf 3342687) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 1008921229322190992) (lf 131407411765419)) (node (node (lf 123705863954585) (lf 12080021509) (lf 123705863954585) (lf 123705863954585)) (lf 516155) (lf 136903762043093) (lf 25233924200)))) (node (node (node (node (lf 1335443) (lf 140754468700348) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 16912449541) (lf 12013887651) (lf 12013887651)) (lf 139650796044446) (lf 9150593986187843240088)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 98966247473176) (lf 58827831894059) (lf 58827831894059)) (lf 127008023109831) (lf 69825364451359)) (node (node (lf 5838659603) (lf 3211591) (lf 5838659603) (lf 5838659603)) (node (lf 97318457409680) (lf 126458199326806) (lf 97318457409680) (lf 97318457409680)) (lf 5436448837) (lf 61029808136231)) (node (node (lf 6241394717) (lf 3482023) (lf 6241394717) (lf 6241394717)) (lf 105016045559979) (lf 14698569923) (lf 7449927759))) (node (node (node (lf 319495) (lf 1153061708313116862) (lf 319495) (lf 319495)) (node (lf 12148088997) (lf 13422878792) (lf 12148088997) (lf 12148088997)) (lf 5570601027) (lf 121510733439131)) (node (node (lf 5570224147) (lf 3178785) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064422562) (lf 117659019165736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101532530700077023240) (lf 140202699612375)) (node (node (lf 10330320810210796666888) (lf 3178833) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12550824083) (lf 128658296356966) (lf 12550824083) (lf 12550824083)) (lf 6376005711) (lf 8121032807)) (node (node (lf 1302559) (lf 3539321) (lf 1302559) (lf 1302559)) (lf 4094124077) (lf 121510599237781) (lf 140203773485231))) (node (node (node (lf 630801) (lf 3260675) (lf 630801) (lf 630801)) (node (lf 127005338443943) (lf 16912539772) (lf 127005338443943) (lf 127005338443943)) (lf 46734412161093) (lf 68725718605853)) (node (node (lf 46730922074131) (lf 3522857) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 136351522422836) (lf 12684992677) (lf 12684992677)) (lf 128107668971721) (lf 123710025179297)) (node (node (lf 119309428072601) (lf 3359067) (lf 119309428072601) (lf 119309428072601)) (lf 828761849185206420) (lf 16040714439) (lf 16712016073)) (node (node (lf 10671579287) (lf 3539327) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 122610110882003) (lf 1657385142991847472))) (node (node (node (lf 385041) (lf 3195149) (lf 385041) (lf 385041)) (node (lf 101716168335497) (lf 14362484822) (lf 101716168335497) (lf 101716168335497)) (lf 56630151028807) (lf 123709890928797)) (node (node (lf 99516339658901) (lf 3506487) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 15034024008) (lf 16040468655) (lf 16040468655)) (lf 113813212455107) (lf 9445746396616225063072)) (node (node (lf 120407060603027) (lf 3342691) (lf 120407060603027) (lf 120407060603027)) (lf 136351858458792) (lf 5839167571) (lf 15772237994)) (node (node (lf 1008894837821472912) (lf 13422362629) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 516143) (lf 123709622509721) (lf 136904835801273)))) (node (node (node (node (lf 1089541) (lf 210015244632126) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 1187847) (lf 29140078370853) (lf 29140078370853)) (lf 4228358177) (lf 1794139)) (node (node (lf 401425) (lf 3408153) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 117657945423896) (lf 102816082665643) (lf 102816082665643)) (lf 8486466157489772093574) (lf 12913288357382577569822)) (node (node (lf 118207768879251) (lf 3408201) (lf 118207768879251) (lf 118207768879251)) (node (lf 434227) (lf 139652339056726) (lf 434227) (lf 434227)) (lf 630853) (lf 13208364209916567142438)) (node (node (lf 85837127663781805736280084) (lf 3391859) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399583387) (lf 51132995624981) (lf 69826438324327))) (node (node (node (lf 1368199) (lf 141304358969569) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 14362402902) (lf 2751782947) (lf 2751782947)) (lf 6644359235) (lf 122610245001371)) (node (node (lf 10134659219) (lf 3178789) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 128654135607336) (lf 4094009387) (lf 4094009387)) (lf 128106595147973) (lf 140202699579599)) (node (node (lf 1261025489527668744) (lf 3375445) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1387141674136125460) (lf 136355146301546) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 6375989319) (lf 66527500754985)) (node (node (lf 6375612447) (lf 3391869) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 990910679573217428) (lf 1144045712696983726))) (node (node (node (lf 368669) (lf 3416479) (lf 368669) (lf 368669)) (node (lf 1035923583082487942) (lf 10201735192) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 117111747289283) (lf 12839492372788972978204)) (node (node (lf 29139004497941) (lf 3260715) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 116560715481146) (lf 3288719399) (lf 3288719399)) (lf 8560226109437932765320) (lf 141302345474265)) (node (node (lf 7969822186296669536392) (lf 3539291) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228177943) (lf 5436465225) (lf 1117020816129196200)) (node (node (lf 14966579351) (lf 139269) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 122609976533143) (lf 203416228479026))) (node (node (node (lf 647199) (lf 3326221) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 1835153) (lf 128105521160357) (lf 128105521160357)) (lf 98530627489893313900199942) (lf 139103053717661)) (node (node (lf 6641530511650192507012) (lf 3440955) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 138551887888456) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 7181459523)) (node (node (lf 120409073901723) (lf 3457383) (lf 120409073901723) (lf 120409073901723)) (lf 34638710399019) (lf 6107619411) (lf 876589)) (node (node (lf 2885984291) (lf 14362001413) (lf 2885984291) (lf 2885984291)) (lf 8523341855) (lf 123709622493385) (lf 136904768684216))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x15b2635cc6b13d631d450d8c7306c61f740138025004600841898269119a233c434885f139625042d389fb17be1a344104c73804a00844778869119a31ca63ac027004631d446688cf10d2217c477894106c61f742d389fb18c6281a63ac025004231ce189826898e317e43fc4c6d9706238a635ca070bea31b418f8c6a98df217c4bd4c6d804a008c1b188ef10d2238c1a08c6b93de31a63ac891898b727fc001810918b5319e2c48a07104217ac632c68d0bc5318e2c485eb18c31ab42f14c01980209ba617cc2f11a5317e35c85e898b7316c3ee8a07188e1faa62ec3d9101d311e0138023135626b4434885f139625042d389fb0b1217ac2f1868d0d5a311a62dc36318b330a44774c57846e1c2262ac6bf0d82025a628c78b0e592fce2c485eb0bc5000e08980028907162c24148ed989a0cf2241c6610c890e1643388ec8007000c4ff848313d60d7c6288a130e6a08f45f987350709312e625894098a31cdc6284c5390d2272c40f4c5194161cd411e872f091e1d0c4fb4c4f868231364728c4b90be31264d687ea988f208450d4bf58fda26b44e088e50681000e4ff848313d608f40e0810906ba0d7c0018a130eb22fd2622c865128d310e4a38bfd92e223aa5fcc9c112812fd61c28bf391f6282a48cc36f0ffd23ee50385f50ffe1fe4396836f108220fc3c589ef142e286c40f842387962f721c2ca070bea1ffc3fc836f108220fc4f78a1714360f2c02ec79517ba207a02dc4690e1d000e4f589ff140e310c11e89df13b22ff4505824f000627dc3f689b310c6248c02d8bf916e1016e02c8001115605b401380210fda26ac4d9886910c626744e58923096a11bc38b871516f61f7c50d85750d5a17a2001c9ff17fa282c503816500ba01644ef8025004600044ec84a30fda26ac4d689af10d2217c43088fb139623944c9834113de000c1c280831102220c4268851126e261c455856302da0e2c21183bb00ba016c3eb878d0f110e160f28531070a27cc197885514361ea440f485593c2276c3568bc70762078c41c82fd012d0e161c583b30776285c6208a1b000b20f4407400393fe281c5fe8a0b0fda26ac434899d12f217cc251805b13be001400189d9070a020c441888510a2215446d8919053a11fc37c87df0e3215d43cf8c450bc50e165f98385004a008c3f689ad10be23941a089ef13d608dc5fa4c458d5a286a5facbfd14161fb44d78861121626ac43489cb0f2e109c1838bf5051213043854c43804e00843a78a0b0eb627dc62087ef143626ac4d986ad10d2218c4ce8923096a11bc38a85e90aea1f7a620c7950fde30fe40f8c3d935630ee4e689ca97fb009c0108bfd13ee1fb44d98863124612d461cc46f0e5d30de3f78719186b2fac4d54c338d6e17a2618c4770e3130be4cb89b28907044c2414c2d903e30ae4e58c2990d230364d587ea919326a44644483890627fc11e8c0d1426091c5058bf70e8e27da606c73f181a282a241c1130905309e1c58c2590d223ea611c02500460d02610c273180330044694c1f88d2139260ec92511a9120e11e81c1048e090c189848298370d044f74c198e961fe260bc4b5124b21944924bfd891e2ff260ac6050ff1304e33a880c982311f42e685430e31303e4a789b113a1303639a874913ee2fee247872e890727fc50589df004e0094010800513b209cc46988d510c621944d9892517f627dc5fc84b50106120c605c885181326a448c4bfb97ee2fea603c6f90fbd30162bf868f08fa1732601c5790b4d300643189b30fd92ffe43489ab0fd92ff63a6872e978b2f144724bf9804e00845fc4bfb8fde284a5fcc4b50a6a12e25fbc48f0ea21cba5faca0716f617cc50d86ad0bcd2fce02d8059000600040b6829b17e322bc46fc98d11bd2fbe19083c106792fb637d85810fbd2fae4e6897897d314b40394be783661a1c293877697cb20fc30787fc97c71e143c3806497c3149c4064bdf8b1217bc2f14bdd863e272c4e8886910c2238c48388f3067e10a4097836497ab155c5ea4bdb8f76155c04b4bd9855e1de25ebc2550ea61cba5eac303012d2f4e15483b097a31e345964bcf8e3609ac4bc8bcd939a23325e5c7e1073a19125e4c29f07592f1e208840f012d2f164e089ac9787046408b8b7497832a8c0718ad0977f23d45dec99712fd2eee06985a4977303243f14bb788221b0441c4bb5830219125d9c11306c92ec61238362975f173c2d28bad974a252a5d5c85f11ca0cfa5d4c85f128216925d3c0dd0b492e96434893e97471c34383875904752e86434894b0b992e7e2cc859700392e76337807297370cd419b801c973320ec41a4b97937622e25cac88317270194428887697231e3438d4b8f9096003a5c6c5090eed2e2e0078065109626e443a4b899372212a5c3c363170b26ac5c1c9cd11dd2e0644089b9126d2dfe1ed881496fb141c35d864296f7101440f4b79891e1782242c48516ef140c2274b75849a093c5b9c00f0106213c4dd888296e321445b7c88301052db643089c296d726744e689aa96d311143b84b678b26165400e4b6584aa1cba5b1c33d16c3086c3864b5f88c61c325aec4630b812d6e234870c96b3012c1454b578fc216342c780fb003a08a41ab4b5588d21c1a5a9c0fb0b812d4639b87e6969f1cdc5694b4d8e6e2c225a5c02b0182068c0c1808500e5) (ReplayFast.packedGroup 6 0x1d644f5831304e62334468886910c2272c4858cbf085a01440f281608003044c0004961972e258264cc3df101d319e37c8737189f11e438c48138cca204a623c3d9182f19ac40a49df804a008c18f8c4e92cf0eec1c648638a6e3342000c1090002284c0878c1710c522964dc896690c727fc013802300421fac4d689b3136a217c43188651282248c452813f03ca281c4ef8a1b0d5a318c64c89fb0be6169c2d589f70aea19342f486f308de157425849df8fd6281c4d6885f128226ac43489cb11de27fc1fd8c4718ce1f744fd8c0313bd32ee5b387e2982f00040848a1313fe009c01180210fd626b44d9885f10c625044918a07182e17ac2f986d513f627dc2d385750bd211bc3a184b493bf277c4ec83fb103e20841b185430d3a0bb4445c96f10bb020c42e888a982f284c3f58a07135a217c4a089ab10d2272c4ff8c9914360fec60b4c9998c6332c4fd4c17940e332c63389fa8003044c000491f87820e3247dc591199100064ff8cbb0001130e3ee85a6800323ec4ff81090986042400089ff11f60fec48f84c39436281c4f089db0d5a179c3fc883510622f5439181d30985247e60b89fb193227dc50387f90e6a332c0138023004224fc4a0886910be255c44f891f027e12d425c81e508de15742f385e50dee1a3435185750c9a338a60bc58917be17943468a0718c6286c1fd846f182d3306221849a982f1fe439a80270042305c64cc7f90ea21d7450589eb048e330247dcc9907f623ea677c7a9103932be18f834091f727fc65d88fb193332bc50d48fb93fe000408488fb13f6281c4208a17199624fc43489cb12ae276c00f8c991042207c1dd868d0f161e3c4f985e3141e15d42c88b6714062f6432884e70c55332e0138023199523ee4ff810913c2276c2c48bdf0bca1a34237855519de27dc50386d10d5e16f404b84430936009c0108821139621a448e84b50e6a1d1c4f5825711f533be2c48a070da233b623485bc99d70f6440a4ce983020ec246bc86711ad339e4d888d099cb2db44044ce38c4e280a000c11300013386039846b0e192db65b688e699bf2db44a144d389a61c3a66ecc9b13f5336e35f8cd98f7220c266bc48f0e55335617f8096974b2e944e54cd3999e2422668c5391039333e4e088e4915322a440e4ccd8e7a1fb2665c5a7180615d45018cc98d46178a663cb83119933164da8cc392e2229260bc82113ee305c4ea4c3f96a21e5461f4001800227fa660c7fd0ff21cd43a88cc118ea282a660c0250042272c4e8886910c22334479826f06c627ac18f836f13dd32fe63a882114161a34659c48f0bcd32c63cf8720987b11942de4c1b91de27344834bc790c226ba454cc3d16a121464dc88a88f9b26bc4d8890a80071d7448c4001800604240138023004204fc44e889f114a21a442f886511de272c4a089b50f9a0fb400087eb1426214450d882106c61a343ee8cc090a30fb41b189e113b6009c01187dd064e169c4f989fb178e1afc5ef400187da2284430890b113a21a44e581c106ba306c50b83ed13c2276c02c89df00022764214842d07760b7c4f9816d1156214444180830a622f1c50d8cad9042150c40f4c1b914a21944da88a110c2242c44e8869139632c460d4c558766204260dc8a510ca26d43f58c1a8f9b229443289b511422184485889f10be250444e8869139623bc0b28109004e008c3e68cad142e32cc66188a110c2242c44f885f11ca27844ed8025004632fc1a289ef08520fbc4f9832f106620d41d882fd18a932ce0848027004632cc661ca1b07f620841b187eb0d1a1f745098cc18b4e2f7c4fd4cb38fd6284c657c83f140d32b60b28cad1966286c1fd8363063a0c7c19389ef194227ca656ccad14360fec657842c8f9b0d741af87cd142e2284430890b02ca10a465fc3b307960eec4f789f3197b0cbc1d547cd914a21944da88a110c2242c44e8869139632c46598a1b0f9a306e5098c1b197717d45034cb9937622aa60dc8a310c6234c44f885f11ca009401187fd0ff232dc4f5836f183532de39a8025004232d618982728f9b10b43e6881e996720d43568a06996310b46578cad143532be40f8a071082284c3e6c7cd0fdd32b641d87eb1425000e0898002995714243244ca98fd6329e61e8820994b17342a0881c99471e6c40e434d869a1c22650c3d90755327e1a8870c992f009401183cb068a238c64b88e4993b234c21388631219326e0138023191d326649f8941192f21a442f89cb1212207c3e58426992b08dc3ad8708992726cc5de871a992311ac0394c8f8aee169a646c3bb1011322e474826f1913218c4694c878cea321641e880c98e71f7c47189cd1339215635a85070c95000e0018c7310a9320e471886913962072639c9ff03ca04244f089db140e0fec50d8c7309852156001885513fd3206346881c98fb31f43f54855942604240e0885498ff1fb463ec80918f726b4635c9c1137d2dc642f89bf101121560f280250046107c50387eb135a217c472834513de059402c89df000227641fd83ef07ee286c4f9816d065e2154455853116e1316e61d88e2800727fc62d8a13000604246354c798bde1ffa63bc5ef0ff92f365e689ca898717d441f86ad0dea178c2f385930a921fe4261849a9807009c0118c0298eb1e5440f4c738bea20fc35686f50bce1bc42a4848f0a56)) (q (ReplayFast.packedGroup 6 0x16926f8c957133a272c31287df103a139c3b3878b1be137ce3c78df18ee22a1a6f7ca931bdb1a346f44deb994229aa6f4c7eb1bcf26ac6f2c869139633425d7cbaf14fd378e1da838c9bc301a44f282110475377e4a9897111ed373e4a689c1133d2eb62e68bad0b452ebe5398a770aee1a3432680a501461b3c5d78dcf15161fac4d589ad10d2217c4a589411b3a034c0ad8ddd9b4a297a6edc7eb1b6e26aa6e7c089010a01ac0338dcf0da21b2c41d868a9b9f373c3fe4dd9876620226e7cbaf14ee29cc346864d014a028c53f86d11b9e297c0ad80d30ff229cc6ec8a7690cb21944a38d9c9bb315dc3ab874b14de2a0c23c8cc9999236726e7cdd91b9e299a6ecc57706e20dbc52f8a630226173c4a58869119a1fe43ab8a6f0086375e39a874b150637561238dd1862609c26e7c5771b712ebe539868d0c9a02240428a2300d6019c5d786cb0d163754545883b1b9e37440944dd594ee04246e9c5771ba52ebe0848a7314ee15dc3468baf1516374e2e78c299852252a5d7ca730c9a1a343688dcf14ce042453b85771ba2297c0718bae9ba3299c0848a7314ee15dc05280a3010a288c095831f002e02fc06380c902c60dcc5318dd111ee21944a985ce9ba3021c034836706ca091c1f683fb07de2a0c5498a6b10660ec43d782b29b9f029405180851446373c6e88a8b02520dc40b14dd1821229dc2bb80a9014a028c0428a230b9e252c434893f1356168c228812902c60db43f68a630e6a1d242728a6e9b9f042453b80d30aee2eba6e6ccbf1355372e3a487ec9b93034c071835514cd371e39a87069b8b168c6e1c4510e1937062bb8da49b7f021403380cf030936f618f833e984330844a94dbb814a028c0428a2302b6032c0954db981c6367449f8db7822636d6434894b0b9d36ae6d5833e9b67021c04283d9082536c635386f29b5f15dc2d14dad98da0d926d5ccbf11c536a63c7881c9b4f16640c14da58226173a6d1c3451b430ecc40a4d9f86de1fea6cec5770b492dae3ef8b6b0fd9366e286864a921f31341a2486790ce243a6ccc50d0c91365e3cf87189b2b21a44ce8d729b27044c52f4d91864e0d926c7c4790e39363639a87e69b171e7c38d4d8986c609942134d878b0221326c2c1131b070fbc1b24d7582aa35d41ac4d818c9a20526bfc7ed1afb2e141b24d7b86620ccc00e4d7991de273444e4d77943e278404c80d701c22e2a6bac3d914d635ce19387de9ae320ec4064d6f8cd620326b6c78b0e5535ae1fd83689ad31744254813a909f26ec4274b95972a020a6b3c46f0ba1359608985d09ac70b1c161842e9ac3044c1b34d5f863e0d926aec76d0a2a13ca6adc79f19f135665ff89789aaf037c19f4c8f81c6323a6aac3b50851354e50f89e10132042c0878b749aa30c841da833c90eb21d40324d4f8d1a1bca6a6c3cb18f9352e63d87ea9a9315dc6a3c0e30b492e3e1f683a8909b21345c74d4588f217326a0c7e701c635044da4d43938e350662285a49a7f0f2c4044d3d81c60cfa42ac59110a924a63f1844d1a5a18d4406482387ea208a1f3c9b912510f961f3806d07c934ee2c586449a73202469bc9bd1a6b21a44e58b7a9a6703240924d318a521c1a697c2590e5d34b65f0850a9a5714b42364d299a522bdc2fa8af29a5317e43058b149a4f02940548a7714fe17d437a4d25808604fa691c5910c96190c2f480c70ce2060a5cec67117393486246872a9a3f27844ed87bb0f72025a68ec68d19a1346e0128023195d346611587089a2f274468acbc70fcd248e4cb892296af23445ab89df13dd344e4e5874317fd344611e87329a1f33ec64d4d0d8db60582685c46f0e65342623187069a0f08c43844d0388d217125abcb5711a200044f38d030fd626b442f8941193627ec3018a069a0b08f41b14d038002279c4ff85f7140d3406171842c99ff2fe44d64cfb928e30863f4886513692d5e67d88d10002279c08489e113b6007c3f589ab135a21a442f89cb128226fc67f8c9b13f603ec0af815d184201445ab85c10b7e193429681ad00e608cc1ad83b307be202450b4c2199f600044f3810911a21fac4d6885f128226ac43489cb19fe326c4fd80fb02be012c6104cff8212009c01189ff19fe27ec2d38c030aea280c2f186b70d1a334450d4cff8002279c08480fb0b1205742df85e30da6281a67ec2d700e533ee468800113ce0db4610cc2113d533e61fd881e99ef08f43964c21804a00843a28313184133d61b887fc99bb0dc43fd4cb7987626f264bc79518a523465098c9711a12e5e1d9880e91a300044f388d113de33d44ff8b97004a008c1b989eb063e0d0447288eb10be21944678947196e1fe43048cdc99eb00044f385fd0ffa00044f385fd11a227bc012802306e627ac18f834111ca217c4678cb70ff1325e50988d113de281c420883f142e286c1fd8c9699e7217c4728bee99e30c4c671c3fb084d33461fd88209997303c2e6494f9362253a664cbad0b9932fe4e6894a91a3234400089e706e22e5e5cb87fc91a3234465f87f10e6a00044f38371021227844ed80250042007c3ac89eb062609cc467885f1282326c4fd80fb02be1d5c0284cbf8002279c1b887ff172f183c50348d18002279c1b888d114362f9450348d193fe00044f383710bfa1ffc1fd87350002279c2fe810913c2276c0128021003e) (ReplayFast.packedGroup 6 0x1c2a4a3c94717fa0cfa65dca8b14de1d0c52f8579151619343f689ad138225042d184511a82299c4f28a23101e1c341a482311975354e67d85a2910b1e5423c8767999620722d6c5ad151601ac0338a7f0c021a243078a5f14e629ec2bf8087010a19343b38a930d2236e45338419022636941fd894d12a627044b8895911ee189c1b28165063a0c9c6f5476794fe1b7c03580670b5a2a2c300868910c220d41f6860f14be29cc326876714d6221462e8a6698f7005c00d859a910b044c071831f1b3a0d945c1893e8ecf218441a8087010a0df420945ad94fe1b7c430806700d619343b385ad14e61a2453d869115261a4c347857f0fd626b44d989ab1382265c4e68941133e25fc477894b1b3a168c63d8a83106220d43d783ed110a0d9418f832714ce3174535488594f62a1c22880d30afe287c05280a3013227840848113015a297c306815914de114c6a987df06c61c04007885313522214041824314c635d63a787069aa7021c034831d0fb60c7c19387e314ce29ac6df8d7507b20ebc11882b298f71cdc63d83ed106e1e2c6a985cb1c8f0d7c38f4d53943e02644f085d108f211ec537860d14be035c5ba8e4698f7287c04c89e118f617441b4836508f60cac5ba4c7b943e02644f085cb0226297c3068a6f08a62f0c38e8bed8fb60d8a5f1c36517860d8a455c885010516b653d87670d222a4c3478a7f0afe1b7c43085ad0bfe180c33a8a5f151e22ac418492b88f21742455ca6f0ef62a1c3a187e7135a27044d589cd129626cc4cb897f133e1e2c3d787e315060c7423c8bed0e3e354c2e8488388f2359243bcc7b0fcd1d9e53f8a7b0afe287c04c89e10c9a39ac54987eb135a26bc4d589c1136227344a089bf12b2267c4e8894b0c4a189c40e88210b9a173c1778541038e10ec05a8083110626ec455887712561d9c5398675151e20240c78be28ecf36742d1818d0a2605b427a83870ece1f7a735ca7f14f615fc36f88610c9a1fac4d689b3135627044cb89cd128226544a585cd1cd619d453985a308a239bc3068a6f0e8611e42528a8310621e2c3eb87070e9e39b2737c9ab139a252c6ee4e6d8626298a735ca7b0afe26ac4e6894b14fe019c03586890c063772734cd330fc5399e6ff83649ccb2ebc41a4bff92961cf45ff4e6386ca397e18e87e29ca3021451180fb01ea049242fcbaf10561934044806b00ce2a3c72f86870d1220fc54587eb135a217c4df877b1a7e2a1c5338771065e3942730c58916f1397e5d7882b151e288c4f28e5f0c6a2e7c5ec8e309cbf218451189e50fc62e6c1d1864b0a1238c272dc0190302366a72bc4dd14dd2ebe0358067175e20ec41f8a8f0d0e1a2c718858b10c2288c4f287e31bae2e6a6f2c23706f52ebe5d78de50756395c6df87e29caf18dc3f14de5951619341978a6714fe20f46a68a8e9baf1f84284864b074e2e325e6c7070e46113a5d7c06900ce202c5d7832f07d52ebe40583b3179a20fc5d74c7d87620abc7184baf975e2a3a5e6c80b00d6019c3458e2f0d0d2ebe545864d18f9218643086d114fd21a605280a306e2182471d4861979a2a2c5d788611cae1fe2430c64d0d1a2ebc4308a771bca2a3c5e68a8b10d2299c72d83bb1bad39762bf8da49cb721a4533875914c60c4c40489bf10be242421383ef1baf29ac1978dd71cb315d43f1486987961d644348a629c93339419e48698e6a1d5c537874b1506091c23c8e490b9a252c43489bd101139263ec88091c921c726ebce570ff233d43ab875914be29bc5318da50086255446b8dd69caf180453f4e558e961c22729c39b0eed39361e08808979b352c6f28a8f179a2ebc326808900d632345358d3f10121dec53383b3150e0cbc7178e4d0ee239462858e4f8b1a1f8a726c32f105e1f8c6df8cbc9c5f162c3f14e2d9a7e299a6f2c861175e0224042866b0cea1b125c4c00f171222da430ce2f1c5a2a4c5d7868d10c22a2c6f286cf14fd392e3ca881c9bcb379405480a313561fa439a8743183e29ba430c5890bde1fe439a88610bca11bc3a587591506298c3ca8247103a37ec38f48618bde1fe408488609c932fac4de48618e6a1d2c3ac8a8314c61e54123881d13a22184479897d1c8f0d9c721c7db0e3538be7168e2f0d1a193404480850da21b243198e429c8b272c4c8c9cd1321390e71e8a8e9c830224043877b150e1d2c71fc7c50ee138f65498087010a106466889cb10d226f440483b307960eec5338cbd14d538ee07d81629c7332dc4044e378fd62a2a71ac7430fd122a63ca88a89c67345c40e4e318ef62a1a717cbaf0112021433586750d9138b63568a7e9c572a1c714c78d1c4f1be438c4e2588d21372711c31f0679388607a83589c3f0ddc07d837a975f01ac0338baf179a1ab435b86829c3b17f467a4e1b985638661fd8824979b2f3453f4e17875629aa70ac74b0f89384e5f5893e9817123c541447f88fe302c0414e118152028c707c48f0ea217e42714e0d8eae382e2fc87fe9c0f038c1a04def848e1c6a5e6ca930d1a1b3c3688def15161ff43fc8c1915062f347038a669c1321a44ce831f0fbd31be12387df0e3631bc4cf4e078eb2298c18f8e05848e380e1fd8cd11c030d8c6ffc9d11bfb26c44794bcd99ea0dbc52f8a6307f61d5c53780430f2a375c5e688269bf727446fcc9b112f937de0718df59896))) (q (q (ReplayFast.packedGroup 6 0xd0263ac38714ee16444df88ef151623e42fc866b010e01a44f28a23011201ac224850d08da36cc2fc8a230112112424d87230e0d23e64778a8b137e0e1c53b859110c2021c04289e51446178447c883b106a104c3f183a318ea2e6a450c9b1114123e65498861070e29dc4778a8b137e16442f085e30cd602940518087010a01a403389e5144601ac20c83fb1d76202c47c8e110fc53a5675389d29c2303246998163020a0cbc1988b4b003a31d6224864a91f32a4c08487f31d2a0d9447c891113ae384463a8a829c2327940358e11092a11b43834e95863e0c9c5338a6b06e23a5275dc861070e29dc2c888ef1516178c2f083fb0ffa1fe43a5873508de04240428a2315063aec092837106e6299c531831f048e0d9447a899712fe1e5438f4ebb9446022400c8757093526fe4df88ef151629dc033806b0bde17d434549bf951e29dc1c3859110c219342f18109137e299c75d8ebf14d60fbc7594ebf8c9a0e1c4308a770b22178c08485e113ca288c5cd84490c960e8c7158a931d7b0fec7594ebb870e3a8453b49bf870e26fc4778a8b10c229dc2c885e3010a288c4348e689d6b0c4c21649bf90c229dc4778a8b070e16442f18109151e02a4052806700d6193434586f5107e2a4c1fd8eb314ce3ad440f89cf138226fc646892914d53ad62c8808700d22794511878b0f1e3ad2759c31f1d6634fa490c9b1124139862f68e609d731e2c67c4eb78df21e7c6f74eb59b662a1a759c9c31d6337f41b248ef91de29da757c91111f13ab63c58eab87f630b2754c9b113a2207a6d9c7e30ee21dcc28482171b653a9e5de87189ccb00640638d9a91df0e1c4778de18cc229fa6bdc2370e19302e5a887951d2523be1c385911af61f8c43083870b2217a40848c0b010a288c18e8d330bf629bc3a187e7135627344778de106ca0fb471583fb152538ae4308e649bc316442f48109063a360c5354d7b870e16444f2806b1c561254247846d0fc635ec383870d0e9e3782752c08500ce3a6606681829c5711bc1c38a7318161644430808500ce1934541873716a226cc4cb897f0fc63a6400c84490c96060c6eb8e2a9d332a0c39b846f0fca288c044849b0bf6131c52f8ea50fb2350474c4ea5814e028c38e823d048e298c1468289068e0de2751c019092a04942f44ea18b221f8a74fc31f01c63a761e5833e9d371e2c3b94e9994ce35ee4f28a231af61f8a74bc7e71d2726bc4d889d119f1302e1c3859110c2302c2f14e638f2a33e2605ce931526302c3f389ab139a23bc08483870b220fec7314e95810a288c0928d33018e0eaa749c861070e164460587e71356273447785e30212397c1b283ed07de20d45d78a6a9d230fb42164c0b8e86302c5374e8f8f2a38ca746c4791d17173438c8e89977a254273fcd17104137ce19c87e29b73274466848f38f1637ca42fc15b14bd16b612a872c870f16b443080a9014a019c035864d070e2a3c34386890dea217c2d6838700ce01ac3438689151e36e4430864d11e639fa743c7e9135a3a164e089bf1a7d39fe43080a9014a39fc37a4e8387f6357a73fc819108523ce2c488f317bd39f63c5881e91e739fc53588f31a7e24a453348f3821226f44e689cb138626c447983fb1cf93a063a5872c9cff04241fa8c8d138626f44d889cd11e6272c73ec81f0f161e54541874b0e5a39ee11e83689b73218405485ad014a019c03583870d0e1bd43448a8f0c9a36e442fca93107e217c5458a6b1bce39e643b8c8c9ce31d5c60f4e3d910a2a0a6f3c7350e86307c5374db994ee29ec34888190afe0e1c547864d19a2273c4e089590c4e059471e48d39bce1fba1c3ce79101636e454585ad14f619344698a6f1ce22a4c53f867514e60e1c2bc8a7718160fec73d874d18822a0a73dcc0b0152028c2728e6d88a2354a605c0a901461cd439b8c0b09c50e1e3f586910afe26b44d789ab138226c44e6895913a20e1a70bcc210b992d9e108870c91a716b443080a9014a39b46dc8a8b0e8639e440588d30b5a29ec430864d152629fc33a8a730af21f9c73b89ad135e26ac22889c1136227344ac89d1070e1a4453b8cf913ca288c044806b0f1e1e545438a830ee61c343b8820f0a162d9c6f8c4950bc10e1e6f8862710420c740b283ed070e385a73cc5ad10c202a405286f514fd307e05480a3183d39d627387709b7316b443080a9014a36e453f4e6f93a639ae3eb8995932e26526dcc8410de924a619787e291a716b4430808700d2019c4f28a23011201ac4698a8b1cd624a43e2874b0e0e1c243fc8db910821a0c23185af0a161f8c3bb8db397360ac2494c06900ce022441d880f106a36cc1f18397072a24a43bb4e6b810e02243e187c110763062469c78b0b5a29ec05480a30c9a39bc5418e71152639ac539857911a6114473a8e7714de138c237848f14ee1a445d64e778e86354a73ac7351aa5234e383870d0e6a1d343a7821b14de298c18987e7135a26cc4e089971282265446985a30fae12b41394e738e9a2d52738c5ad10c202940548e6d9cda29fa737c5ad10c202a4052808700ce022403587110f8a39ac3418e6d907a1bd2735c67514fd37ae19987e29b730224035801b041e142c3bb4d27936226bc3f54cbb8b1217822d6ca7b10c2019c0358a7f0dbe16b453b8d270bd617cc2fb8a7319761a225fec2370e9e) (ReplayFast.packedGroup 6 0x254e4b8895c926b25c44a9488d932e22323efc9a70fbd24ce4d287de926326843ef48b5933a1f7a459c9a30fbd1c0e4bb8702916325cc381488f92ea1c0a2a2c9350a8922364998544911324c42a241cd916a0732443c8b30399067e458819e817b223405e487f911e02f2041c889010521ee443808280cb21fc032487990f2019242dc87b00c9003e42d800e90b32164007485790ae003a429c853001d2f0e01a8bc296eb00dc5ba4f118fd62cc2732c5991cc93a8e00a8ea29cb7166472d484b804a212a633c78d18cd32c637c8cb090030dcc4004d3386e63c42650c32f19412f6e0208bda823700d408d41eb813a07aa074c02301d1088e0128222844b00941124221804a0882128c03704a1120601c848088b3009c22c45638142158a023c021008d011601080448093008402440e78046039a166c0a7059933060208cc09a5700bc6954573807a34ca2b8c0a90ae1128602084a08933010424c449d8082127224fc041093d126e020849a80a300ec028456f815215ca2b5c0a90ad515b6054856e81ff02a42b6402b805603fa081c02b020504060158100820b00ac0824319814e0c6218dc0a7063507ce05281f283ef02940fb404d807601320fcc0a503f1013e01d804e97ab01045ea4125807a0492094c03d0251049e01e812684bf00fc12f425b807e096a095c03d025511b6017846c820f00ac0834317814e0c5a0fac0a503e9097601f825c84c300fc130423b805a08ea78bc02b1e2d3b0e2928ec29ed71d643ff4f6986d20d9411e87dd1ace1cc2425c6fb0dfa003c110884b137222fa166c2cd062d3d9e0d9868b1ecb01c41f54f638a0e190a7b0c5070eed391624b8732980f391440f499f9382267c6034f5f8a0e1dc27aec5070f621dc27adc5070ab53d662c885e09eaf110c3974f558d1a1bba7a9c40b103d3d460258162987308f461c4f4f867a239e4d888e69e9b1a445824f4b846a1c224c2c9c113093d263b88f478a4a1c1a7a2c1db07553d0e2bf8b029e830a9c1d448819102020a79fc4791dd53cf635688349c4f11e47134f3b8a4a1c3279cc2c906793cde1e888089e6b0bbc176836281bf037c1e8833e9e67066c19f4f319b4a1f741b3487d80ca25b443e4f2f8afe1732796c7071e5711442574f29863e044c1b38ddf0ba53c9e11e810906cd3c96585877b161d213e427800e922726a44894f2385c20b7c1b14f21855a0ea278fc3b307513c76069833e9e371f746d24f198eba1fea400c75d0c22200278bc0c10346041278ac21504260ea2789c4bd0e0d3c46025861102c13c3e0898a9c9e1b303c6d24f0b8f2a2c22784c2cf07513c1e3c588389e0b093437e871a97032e040414f03854e0eb2780c2af07513bfe24385e49dfb0cbc1d44efb84360cf277cc45d0e0d3bde24385e09deb1adc41c4eeb9dd61c62779c7590ff526463bd8b0a92f326444bc4ef18eba382a777c505089d3bb62bf8b049dd71f642e849af935e26c44e8881c9dd3119c3834ee785f21dca4bec9b112fa1c6a772c327080a0e3220bc1dd03c22f7a20ac41701221052771c73d08f21f9c6e685d29dc3103434d88209d2b1f6c74a881e9d531c7c754897c9dbf2aec59a8ae51dbb0c4c1fa84269db72f1419e4ed98cfe19f40394ed78cf219ec039427d84fe09f42724ed580de01c41f14ed386ae0d4c0d781009da30eec5744ecf864e3b361f783629d97267c3ef49bf848e26fc38c4cd5807e3352764c5890bde16fa763ca53012d3b1600c8dcf803637ca226c6450c8e11342864d739ae6373c6d2488193722202761c4450a193b063ef8dcf0b993afe42488309d7711bc6b24e7186420cf2734ce890b9926fe5df836291df26fc4774e57907620c2477c8ef1c8337841c34e2d8152028c23784791cad271e1a7870a9297091c38f49418fe21c1a477ca8f11ca23bc541886101520294033806b0c9a29cc345857712961bd4307860b14be29bc23c87391c5a390438c86fb0dfa25044e0894d1ac921960718865138d25064a085a30b4a115c3c38d769c831e2c3ca8831152538b62bb897f92fe265c6d9c9511ac9252e47288ef0b8e02a40518a2301121b7c41f894b14de1d5c27284e308ba12824a5c8ef15062a4c3ca88e50aee0e1c32684790e72252c4e6893f137a168c69f8c8d08a2299c53587071c820cbc4e5c6350fc5252e4a589791396174438f835f103d2e7e157877691df23bc53f48f98c0a39c2477c74b070e239405480a30c9a19943308a8f14e615dc47c8a6f0c16139422887ff1d7623ba47cc8e510c22e7c1c38db315261994547866114e615dc3a585c71446022432684a31cd21e2c47c86df0ffe23bc4a1c9bd139a272c67c48ef93ca288c47748f9815202944f28a230dea183c52f87fb11f2250c4d889c311df1c244778e2c91f3279451185a50b46038c22888f914cd3aee66f85a29d4f26c44a14e698e561264708c5090ee136ce41f8c758f5e20c25cfc9bf150e2e6e3bd8a8e937f0e1c3328a7e91f31c2c477c34704622e7c3f148e5870e21840428a2314ee16444778a8b11f217f44728e690bd12396237838714ee164443089e514461f8c63a864b1d4a0e8c1d38b9b065e38ac24a844314ce2a0c5c68a7711de2a2c47c85fd14be0e1c4df866b14e6038c2c887e3063a17e45378a8715261e7c37c87390e3225ec4e088e516c2)) (q (ReplayFast.packedGroup 6 0x4ea837c8eb198604ea836ce71077a41ae10e8b8aa0d3160c05a85cea0cf118c2de506586420ef419f885b015e22bc0b7505f86420f048318cad13a2273c4738c6b11fa40541de8e4d071a196482f885110e9418e19083c110f6220445790631c9a196432d8875184f0ef41608c2711c5418e19089c3137a239c612905f071941863b4829ca0bf0c8480a833f01ba05ba5d3c57d174d41765de88b2a0b71ff43ab8614994b1a6465250598a82173282bc78710e9415634c8ccb19dd414e14e8390a09322048248b6ea0a31e54569504f8f1e2b52826c0e1027d36460848d90a0971fac4db8867101e0ecc7cc504990ea115442750479b3a14742d350458f1e2cba821c57b0afa213a820c9d11d4e169c228870aa07f084c1584c6591e2273c1b28821021231927b6c8eb188a3db46a3503d9ce2086c384874b13522cf281dc611204d40e62bb8b1ea06f17ec24785e4a06b026c04f8272a0670e34818c1650c8940be21c8958a05b0ecc0b2838ca05715f406e8df488ab15ec22a85a2a0532f1c47f4d89935626dc5c188671b1122661b28f351132046a5f8c16f17e20a72813c7570ff140963088f7ea04715ec37f8930a043334c19f501f854a1dca80ec5770b9d406e0b788ad2033230c11050178aee24c280ac321077e404e072833ea0230054008803ea01f010c138500d9972236c14e8391015e05ba805c8db16dd40264d88772a00f010c25c50058f2a2cea801c5511d8540067fd838c9fff1bf45b94ffd8e961c1a7fdc90113ad3fe63a58ff78f2a2cb27fac45116c13fce22185e8877b0c841de4ff190ce3fbe1fa8fed876a3e627f5c79516f53fa6107870c9fcf15ec2be884c9fcb046c1b24fe38d1a04245ef4fe18b0e214a7efc5ef0ff13f765408a4917293f6e0848d829fb324247ebc31313b53f563c78b7a9a6b34d44d54fd38f3e2dea7e8c6ff1f9f16144ac4fcd848a09045b94fcb8be216f27e4c21b1aa13f1e3cf8e329e5b248c7964fc588a21c1a7e1cf991581315662a85be877b0ef47e0c21f06793ef67de8fbf9db220327cfcabb1f3e2cb27dec80f05ae0b4438687730eee118c2a98d2c98ab034c62a833e97432e844d54fbb901a203c5f08fac9f7310146c54fb78b4e3ed61a08fb388a23ec610d870a9f5f203440787070a5a3eb60d986829f573e4439783011f53096c7d3c20d0e113e96607881c9f47219c4eb4f9f944610141238f9e9f43086c3844f9f9bfe362a7cec2471b153e6e37c8e8c9f330c4c2134f97880a0d927cac55709313e4e23487570e0d3e463a5872a9f1f1d343834f8d8b1a118c2274f8b96de1dfc5c94f898642288c4e889d711ce37f443383f5076a36247384f8786161f5a7c2c409080e2e527c1c9d1064e24c27c0c16b17153dfe3a887f894f729ec00a801100260bc2606c8b5181926a618989a89efb116400789149ef70c9c4ac4f798fd62c327bbc32112b13dd63f58b269ee73b2c0b64f7190a622b244cc89911553dbe4ac89ce9edb19344064ecb99722dba751cb3516421a4458a4d8b864e0d8a5e8c2a10ee9296e35f86c10029295e1f783bb084d294e57483ef0719293e08985d29497010c1394a4785fa0c0410c4a4384b21cca51fc2af0ee528ee2a88770946f010401e85e49467152c2b84a2f8aaa1282515c6f91b15289e0ed8182944710144104a2195ce0c9c202838a943b1b0c2ac86c90122077c3e287230bc928662ac87c5142b024436546c786621f8a361c6c701261b0a508c08f01161b2a506cbd1165d014605180509413044c5504a058036085c2858778940317040d885bc93fb0ccc2c787e293f3010401f873293eb256438e85c98b920d9a4f8c70d1363083c4d849ed8e8a1fa24f4c7730e12085c4d849e58c621dc24f1c60513bb1d443ff49db87de109a4e6c58b08c62706284844e937718144dcc7570ffd26c6167823a93530c9c1f7824706c6269e60d8426934b164c751401d940200724d1c9fd1361268650c89a8933b28244d34997942a26924c6ca1d134525de50889a092eb27e44ce497393e2265a4b8c9e9131925b6506897692bb27b44ba490593ea25ca178ca0512e10b364f2896c8077278c4ae4029805200ea018c9dd0061007e00f8904812f0bc4166405180520142026c0290099013e014804e808f026c023404581360112024c09b0091011e0198046808b00cc02240498066012200ac015012d004e00980968023004404b401d947e00724d8ca3b003926a652b801c934f291c00e49a594a600724d1ca5b00392686527801c933b28dc00e4997945e00724c6ca27003925de525801c92eb28ac00e4973946600724b8ca43003925b6511801c92bb288400e408d811a0072045c08b00390106020801c807f00fc00e403b80760072018c031003924164ed801c811f023c00e403d807a0072032c90500c9003e482800e90e72414439408392da020a42cc96d10b121c64b6887090f7263443d485b931a216a42bc98d10ad22c64d488b090a726a442948c39352230a44cc9a91131224e4d4889290df26a443748db9376236a460c9bb118123664dc88d8918f26e446348979372225a498c9b1126125664e08eca817b270405e49579382256247ec9c111f922d64e688b4911327344444911939a255a0e6c9110399067e488819e9203244448048a79222229a43fc97110fd) (q (ReplayFast.packedGroup 6 0x1c2414e873500fa02041858e6f05ca41942b182710ca2010c44b4d579aae2aa262ac6550cae3e125d0c5771741307648089c8912f05ac0b380e88ed33074259411b9b123f0c3b48ac31082225c08d85f5156e1a440178ab891373114499411b8d1a21045148a61064200bc1fa83b515721a5434b8691156e315455a85790236238c6678c25187622d4484838b080e207c105842716de1e3c18890a682370ed41fa8a2914c20c8419f901501c603747f28dfd11320d9440f811b13ae226c433887b201b0c342134fe587ea242c4e88429080e42da44bc32107ea0ed441089d111ce225c3078601152a34f455a4897876a0fd41908821139e23f41c689d710ce27446fe88e7067e10a480680d3031a02bc0dc8ab7226e2ad407181eb116e225c7f2500d876a0fd41908821139e23f41c6838b13ae219c4e888e714520cfc7388429084e034c0c680af03fe0af40f281b9061a403455a857701c624c40f5884b116e231c1288e02a01b210433a85c50dee1bc42a585290ff2133c07f47699f860c846c48f890ed2295454683f5076a43da3b4c32110821da430786010bea00bc8068b03153e0ed47f78cd31a791da6420802f0ed2333c805c9091fdd31564208675226e2f7c62a81410de131564208675226e2f7c37880bf035200aa3b4d00d1082453434b8695077a21043468321183231548a8857907ea0ed47f68e7112162424483821d126223f461d838b080e207c3b48795053a2924540900aa2a32c248a7c3f51fda1e54629cc53120d31564208c19064219d4376855d18aa2c5c1fa83131fda1cec3ca8e6b121931564208c54a29b0fd47f68c19120e325c591500d86421a6c34c8691148229e41fa83b51fda242c484890711ce23f461d8e71067e0ef41c68407103e08740c68b6f0f1e40328a5c58b0cc216fa445c88b0d394526224854f0931315633a858918a9448e6fc894f2245431640e8da90f2a2cda7e1c3211f862b041fa83b51856207c3c5878f0f2a2afc55e90c50ee62acc1488743228f0e2c81487e8a28b1abc35590109f870c847e150f7a1ee3fb28a1c55d0de94506050809f0fad44fe05280a911ca1bca203c407227b1e7440f513b83521bda89cc46f0ac244ce22b84ae90c344cc05280a910c21bda89bc675226b16242df402f8cca2032016c02d005e1c32899c0a501521bd2898c039006a17427f8c86b008d1c0e00787029f873e247f88a5115120fd47e1512f90f62dbc4b5869d0af22e4c22b864f0b453fc64f68ff1136d3f0e7e183b521ef242c484890711ce23f461d83bd1ce20e3487b838aa25b219c7f6512b8b1233b2894c0e30b4d449e2ff91258cc2162c6764b798be62de27e1c3b51f85448e23c91218e321f642e64e6f8f3a0c2c737511f88a236ba460c8c10e92088c5254d899b122b42737ce6f103d44763ca881f13a237e44a5511b8ee626c472a42418dfa090438d50c58e9a43143b951198c9a368288ac29d071540f63ab805a9b133b7c6c48ac506260ed488a8ac5076a40f288bc479095d4456667890913b5247648e84aea2272da423651118af2168a6c4cedf158a2d1c19083b50fd626b46678d5107de3622887c47121d9443608b8852a217034c2e151098b1217b42de51078be216fa882c2e104e1440e2c5866b0b7d44062018b6ea16f42dc0f550ff915e23845c687770a02439410d834301ba167c0b7893100fa41c6105907092c70c8432686211d920e340698962a1fb239c19f50fb8e12086c5f750f98c2226e2841c87d11c20f0419090829dbf2aec53e8a4506420df41fa83b51dbe242c484890711ce23f461d83bd1ce20e341c5882121ef32b440f821d038a0ba487acb6f0f1e429a879cc6b11e14396384870d0eae11b25b6cb6d1c99420e5f7908321c943c62c4858b1d4543be23485c0a1db16042e64d578f0a355a875cc6b18c943a601180250685439e148878b0f3a0a74470887d0ee62a1248eccbf123943961c8821d053927a63a589e8a1c717bc870c74b0ffd437e0af8161035207d286ec5fd0ffd436e2bb85cca1b31d4466b49dd8c22277286bc23d1b15435621f8480a1a7086c72a50d18bf22de26abcd57077a2e4a867ca270c9143363028ceca17342e432150cb85a21dca864c70d218f26c43bb50c593621c22861c1bb06c9430646c829ca17f26243c450bd96a22af2685c23d1a1542ee02184b4a173076c32450b790f622f285ac1a3018200aa859c1a30b8542c647e8908a15f333c63250ad8e7e091c3f48b851b150efe19083bea1431d3466b4f338f1642821dfc3bf1e6542ae69388fea15314845c950a791b60a72852c035006e0daa6abc321077e355a851c38b21430a443b943c387860b041c54f878f3a3e1a84fc8630a8212da84ec1091f2f0c9c7cb4b878e7e091c5c387e8a137299c0088015002625ca84ccb6f212f1e145c949e993d21f8a84ac7eb135a424e6358c8ca12331ac726508f8b121702846c7350e11422e65b8820a113216c4578365210f070405a816ea10b071c0de813ca107070c8324c2786420f047268521184e19740c8819b071a258e19f88e711fd197632e885b12c54206626833ea0ff004c4ae507d8026265a6d6c8d11b5a308a83dc8fd071941e63f58a50984f0c846135077815a160c2e7507581a63b22839c5ef0c122a7a838c7650539000601180210002) (ReplayFast.packedGroup 6 0x368421351a787360ac28d2c40d16dd1d9e34c8766a3471a9c41a51a181ba0cfa8cfc5f70bc546762058f35103d466e1568772a3330fec1b1519784862dba8cac1e103b60eb28c9c4292323349c485518f82c6057c09081f4a31b251c2d5518b86e61ff28c4c31304d5461e123826aa30b1bcc3f886eea30711e47144dab8aee038c6d58da4a3031a44668517f929a36928bec83b22f71d2c3fd51798f5e20ca8bbc095082545d6396873322e71d4424c517185de2e528b7c31312b945b645a89bca2d71f840fa81cf22ca19128b4c5510c91459e0ec8412a2cb07540fa51358bd644d2886c2470df644341b3516381f60d528b0c5d11d121c72210c247022611e43a080431aca25444aa8c89114e3abc138813d08420da28afc47b08fa2dca8aec3df07c201ca5f4c80f101a0f7c1f08be899fb203c4068709036633f27dfc3db1f7d455616b9154a2b715dc07189470b4d456622184a0a2af25644785155834a0faa8a9c36517572eac478515187de2bba74ec31f1d3945361d582d1076144961dd89a885370b94102829aa2370c4c3a287d6a2130f3c0f4842ea1ff0d9483790f787f2220287ac7db067943a60ea81f2a1cf29fc00980111339310e1e08651067e310c2d250a78f7220e2852c1d70249420e0e58b6ea0df0d941758366a0cb160423885d0a0c70354192833e992316fc2e081b319212e4637c8b90a0bf1c14297505388ca4422800c013002a00f27f2c5e50aaa33027e1c55719813ac625a8a349aaf028404d84b914d90ef634a881c852b15e4313420b817e00aa08dc6750cc22ca2040c3211b12046c1e0830b14c227ac5148405041602041de87eb1582355c30785f50c162084203881f195a2a5455b8ab30d361a443c780e301060a5447089c3137a239c6128343180f36b41c543bd87820c844d689ab178e31ac61d8e4d0f0e208432c865b17263ac2040ca2913d6298455a860115821fac60389ad01022082105c20b077a2b046ab881f0f161e3c3ca8abf22362af26abc59d13d629841e0832113a2273c4738c6b11fa39343c3838b071a194432c865b0ef60a4455c885b10fa43fc55f43bd841628a453083c106420ef47e189c3137a239c6128c3b07160e342038cad1aad3f0e51489eb14c20f041908e4d0f0e196432d8b931a4e3ac647f89d1071a101c65681c516dd309e071908093d32f1419f43bd841627ac53083c1064220844e889cf11ce31ac47e8e4d0f0e0e2c32c865b10fa2314613420b945227ac53083c106422ad41de8ac1041602044e78407103e32b43c5878f0f2a2afc55e89e9138626f44738c2507160e340e2808311c22fbc6d6c1ff057a0a724f4ca2913d629848298ab90b1627a2105c9eb14c20f04190820b10410ef655a8a2913d629841e08321180e20842038cad010226b41de89c3137a239c612838b071a355e0e288ab1186309e19e81ff057a08821deca2913d629848298ab9224a0ef2603c3c10642082e4e889cf11ce31ac47e8e4d0f0e0e2c1c68785032221f432e88c50c4624c4105822106791d9e3cd84750ecd258e1018220877b38d4559430b82360c2c003cf89080a001a040c3c1064231ac47e8e4d0f0e414c1c6878500f7064432e4007980e258c61383c1064201ec1de8963184e001c4718080800f393432d87870cb221f447083c10ef619441908c2518763f0c1c58407000e0a72040c9631c9a196c3c38c270cb2216c4b583c10ca201ec190833f0b3e3ac48328fe50d3a0e3401c803511fe253c2e8407b80fe01ec040869520bd258e6138c0712c5309e3f283211b59301e6038a810e963fbc48588e721f5301e39d8795180e45024b1c3c10642355c4b183bd938626f44738dfd184a30ec5f783bd07160e34203881f043a07143c7829d11c24294041496387823934613869120a628e44b18a3c9aaf1a546568cb7184d0ba61748b6e912f008c01088d1184641bc4f3430b8236362418590011aae225a14ac57707820c8472687870cb619643bd885b10f22e4c4578b6f080e27444e7894f126223f41c5838d052a05bc843800b0ba211e44584d579aae0fd45448a5114260f04190869120a62c6c4e185f70bd6239c5548d3d1619225e6ab83f51512294450983c10642418c4e189bd11ce309461d8fc3071a101c6568b0d038a225c5b750639aae0fd45448a5114260f041908e4d184e196c32c8fc311c634f47f28aa90d3617dc58d5001880a355c5448a5114260f0419090010d2a1a5c82989c3137a239c6128c3b17de0ef41c58407103e087487a50538d2e1a541e083211c9a1e1c31086550cae0e345c9890116de275c20350019aae2a245288a1307820c845939001138626f44738fc3067e2c34069914aa003355c5448a5114260f041908e4d184e1e1432d8fc311c63f94758c1c503920e3475888fe9fcb0f04190905f20ca40042034fc387820c846128c3b071a101c65681c520c53e163bd8b3e9cdf1bfc4274d5787820c843a289ed135a26cc4d58c6b199e23f44ca8c3b1c9a1e1c874833d080e0efc3c2877b043a355c1c590e7103d355e1df8321078243a440d914110ea420c46c862120a5225e5448a130c06355a185c11b07820c84202882113a2273c67388e7178e31ac47e8e4d0f0e0e2c1c687850ef6064419083c121d22fbc19f89ed043608745448b9310ea216c49c88d9112a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c5438773257e452c53f52bf94c6034c95f8a5f008604ea95fc819010e021404480fb01de426c04082cd055e29aa95ec0a9014a1a343778a7ea57705840b180bf02554ae67258a830152028c3a68c1f09c61394539846f08a230a495bc577015202942e6868d14fe1bbc3268c4b0b45392e95b92b9135630ec72552b98b8e4ae43f352b78b8e4ae43f392b713554ae638880a90146022439a873d256629ba95bcbeb187629fc042808701121a4453d80a50d1a02a4377866114e615dc3328a8f0c9a1a6434d8a1f013227843f38d53135a11445fc8c6b1c5a169440481990a3e0b2c5c98b6f0f561c7c175881e969701a403588151a762d2c1ec90b4a56b03ec2df52b389c6456427252b188c21dc42ab844e9dfb0f6477e45c98fba1722957caef1d6e2ba2956c9d72557219c21352a9836234ac00c8100a1630fbc19389db21620e2a953c32f06a64a961ea83d700e5263e42e898ea547103c3db8838a27b0ebc31f877685c30b8489e52a18ea6246294fc8090f0a0f1443a512197d632fc89049d586de0dc402645a188a616841a2833f059208041928b8a92a7254c4ea4fe18b1217bc2de45858b0a3f8294ec32f22c54a6e0d08184a533203476b929787b6203a7b9c62d0c4a070c0c88f72a52b15e45b5529384ae1cb2948c1df02494a3e330913485c7207c656922b05c62dba946cecd15d94a2e911832910a534462028b7b06c61e2c68851698b1645a469d528994be004c00a801112e14a1e18f8362820703140815285835e00aa941cac9159a1ce423c8e8b25031e3456a527fa4f60d8c1b2824702262a9293ecaaf15a626a4563527b962e3e74570527989a234aa876c31117292fa621990ec805b00b45f44fbf805a3efa8aec02d22b945160169144a00300b48004cfd805a33f2648c02d19214046016901099c300b46704fbd805a3ef2046c02d011928460168a10811700b4045403d805a00f2047c02d011d00fe016803e946f00b451b4041805a01024fcc02d13f13b660168ed89daf00b476b4ed3805a3b4a5cec02d17392e8e0168ba280e700b40395277815202946d852758366069c1d652718f1a3e6a937c6911039498e303802a86970d2c33a899ca19f00b43f0926e869720341a5884113390d2e016808d102a469c86787e1007e010404789970696170c93187e713662ef4938801d24e61ddc4bb846912ea319c4b68733133a32143e152738a4a142a938d1351339469e16891a6a4db0b5418b5263805a00fc02087350e6e498a1a5cc4d0695433e016880d102a022c936868d219e321436a898d229649741fd834b18b62092867c02d01162054936880d0fc20b34938883b1052265c4fc896d0e6e1f9c4d68ccf0696170c939833922ba0f8429290cea4e700b43f083db073a0f74324852500e50d2e1d9831d01a60d2c19f8972a4e300b43f0808b011e211c365926f8bde28da936c7e10c8a2f2c935c1a5030549a637c8930a4cf0adc16c5265859e0ac292ec02d24b9498e397896ca4c3069c0c24edb863e3b6c3f450838a6e420a92fc7af0e6549763c5879513f225b292dc20504a1496634d83ff1049495e2e8853f0b9d495608885cf037e04e26a7c5cf1a9e04e2929cee11101494608981389eff182c7bf4cff99fe169a5b6cb6d17dd493e3d9919aa49b075c0c2524b8d2236a2924c60b0ff1491e24d85e8a48b04d421652438222490a0e6c16907e60732921c6932039490636f8644833f07a4070819ea47f1a5c410523b8afe48ea91ec79f103d48ee34885cea4730b14139523787fe2e5291ac691104148ce2bb85d0a463190c917c5590ee148b63da86bb107148ae0de81bf104125e64bc87d6a45331ac48442df85d60b7a913c20703fa0cf216fc2df084d48966ef85d0a4470cac2be8958a44302b45c5521f88a62e2a90ec1091cf5486e2bb84209a9f07946a74f699bfa253c7b4521993a2044c6fe8368a42f0f641ac521582260da2909c651101148464208c18a41f15e432885a4a41b1e2c398511d88f244728f5c10923d53f061e38fc0a417103c1d45209878e0cf4903c2c3084d481612b8730a40720ec407508f8be2423a900ce85121147fe10491fd919209428fdc2ad0ef147e61818418a3ef0ab420783b0a3eb0f2c1fd831f13a2275c8f9c8e71bfa219c19e836304ca47ba845c6510d22422c69f402f908200ba8f8c6911c0547be1e58426a3db0c7c1fc811906c941ae10f906aa0270f2480951eb83ca056a6aac3ef1aa947a617e8832a3cf20f401751e58f1e207a8f1c7530ffd47864108cad1115477e1e58c26a3bb1be44994d6981c615dc8ad833f11c623ac65f8cc31ad1251e07189471a91476e1fd8c64a3b3210440651d787960c7c07191d5867e239c4e18d3ea3a71ff43fc875906e9474612d87328f4b1e94440486390c6158a206c40d06ca072441051cf815e05b28e6c40d021e0d928e5c7eb1b9b37342e851c98eb61c3a8e3c66b238b162c2e1490390b6240a8e1c69111ee24d46d251c19d5e0d9a8ddc579237546fe35e8642a37b1c6438f86fb178546ee0718c42a37322d44d54c93848e324c4f651b7977e362a637c78d0df231ba8dac5790b4946ce3cd8699104946c62168195084d46be41e88308a33145c28c8daea35b06742148197032636720cec19d033236728cfc7e1233d46ae2fd85e2a353) (ReplayFast.packedGroup 6 0x168c9098c8d2486147c165806510b64b0448a88af08b205b421a862a9c570e3c29e80a50c3e0e1c05485c70112021440c86cd0dde1a44421853d0aee1fc4752453d94be0e3c54780a9014a021c042808914ee239429e8a8b0bea38ac377883f0d1a1a8c5498a7b0af2194475287350eae1d2c3ac8a6f1506298c3ca881d13a23a9c6fc920f0b4609043c3845708a635da752ccd119bf274475389ae8b43337c907453d94be239453b838f151e287c05480a50132021c04289e1011216842f986ef0d1a1ab43518a9314f619442bc87eb1bea26b44d580e117f231ac4ab8c3b0b46484c14a8625103a2084289853c8b4329bc52f8085010e022453b9171258629ec2c888e5071e2a3c32285a114ce1f8c1978ea48b431fac4d68ccf18d62fe450f809913c20f2c2618d3f08ae196c2d052c3871e2a3c960c5790ca21fac6fa89ad136626ac0718bf918d6322453385a32426114422b845305961c1c3868d770e6a086c11b8a63008609bc1048207116945c61c78a8f143e0264043808513c2022434686ad0d462a4c53d86510af21fac6fa89ad135603845fc8c6b12ae30ec2d19213052a189440e882108ae14f616581c30a7a45c2897c33505992d2e1e68426871f02a40528087010a02249618b4b108220f454592c115261a3437792d114ee17dc2f585f314be29cc53787eb135a26ac4db8bf9199e30ec433838f14f61a5434b8815143e02644f083b3258a299c1ec8a6b07ea101c214842703d20c4489752d196962104545883d25822a4c043808501121a441c78a7aa59f0fec5d952cd8a12190a965c313085d4b2622387e29f371ce47cd4b4ba58620321c7c0a5258602a4960868d0dde2a4c9648a730c0634ec0b287eb135a26ac47e8c3b169620541d992cb0f16206c3b98291073e0e3c53552cb99f22a4a5a5c58b0c8602247618b4b0b854b26960861f25862a4c50f8099010e0214044881507660fec3f589ad135626dc5fc8ccf1876219c2138429061a0c4c0df8a6319f2150c3ca885d150625bc3a7869d18ae4b24962909aa5931a6434d8a1f0132206c3ce8429235a42da963c8b703d54b0654983fb25814afe05480a5257e1bba962c0e309863fd41a252c38cca0e1a960cca915254afe35185c914ed4ae61938d828987309c07184c2a56f0b142134d598f9646a2633cd5918cd48360c083aea27f1a344695113810e0214044865114fe1a9c53d4fb58af2354a746c5771d193e1e3fa828c9e4f06043244e4b9bf237ba720ccbf1a8938ae2fa88609bcf29dc356913e9b7725644788bb29a0b15fc7b7923497733c5412d4baf8f5e38c2065c0cb1771029e0538a630b922a4c5d7874506261f942e38d9306ee34143f789b710ce109c4ed83ed14d60f647158814975f2a3c3f285c71b26029c1bb8a63062627b44db886714ae2ebc5354d05814e298c3a280a71b7634145354dbb8b8e364c3f280a70fde26ac5c183b3014a028c19383bb07de0d94547810902b6034c70f8a73102a15dc3268df49a0b171c6c987e506ee2ebe19787e31b76217e1a78708814f17245498089010e02142e38d9306da426c42f80a707962a3c1da8a6b0766203c1d98709102a09d45d7882b0e59307e1f68d04814f1fa44d58b83135a333c18f80a7014a028c76d833f0436034c1448f2702b5217e0448087010a171c6c9836d21360c7c05280a3183e04240ad80d310be379c539485f8fd626b45fc8ccf1f6a217a6c9c0a50146021495d4c1f8152028c3a18a6f183e138c539846f104b15dc8e545c99c962a0c6c9874f14c61cd42e492b914de287c04c89e10232045c3f789ab18762e0c65f8de11c82443c6da882516e539066c987350fde26b45fc85c90212028c052811314be056c06992bd0c9a39046ce8a72904b102c3ce88249bc30ca411f91989b6b30ec6514da3873e20526c9d2b91c962a0c3f589ab1876364c95e881d0f164af42e380891b522a1c6d1870708c612643954da380d6444c3834d939b262a3c2e487eb135630ec4d68c6b17f2287c04c89e10c9a20241658da3104220740e382ef0f3639043c28b6f14e606745c94da38b921fac4d58387197e172c53f866114e63f1495b4d93a572392c54185c902121fac4d58c3b135a333c5fc85c7010e021404487070e12114410d8d932136217c5398463093236d406985bb1b4536d604380850112440c53d86911ada207242fc0a5014615dc2d380d301c6217a6c9c7090e0e114408480a5014608c46da8a730aee169c069815b1b2536d623182cd0b1e03d42df9103070d17262e48a731b6a1fac2bb89ad13562fe465f85cf257a19344d7cfc50b4517267208db51c962a0c95e8de10b9e174c23787eb135626bc5c1920d047a17226f0d2b914de24d44da8e349b6b02240358db51bc229cc72085bd257a15d42c5858d0b9e142c4a789d111e620726f0ce4b15061d3c5318735257229bc50f8099010e02144f080890aee1f9c4d689b313562fe46358995197e173c91d85d124ae1a6c95e8a7b14fe19343328d53151e115c2528809059606745c98f8716dd36d639a84511bc24afc5398d530fce19344d592bd1b694afe6f087351c824af461085ce9bc3021c04280890aee15fc5398a7b257e378495e52bf9c962a0c39a87e7136a330c4d58c3b0aee29cc2318085010e02242bf8a7b0e9e4ae453789af1b52)) (q (ReplayFast.packedGroup 6 0x218e0538a930a7a021c04280890d361a5c53b88e514f617dc95f40a78a7a04b41c78a8f01520294431883f151645c42bb80a70c9a196c328865922261bbc3068a6f0e861f9c4d589b7170632fc4338d771506377480e85d124ae11bc5d781cb037e10b41898a631cf643b63a7872e975f20641c78a8f21da1a7c5d788a510720fb48d24ddd90c60e3c547853d22e220fc54580a5014e193405491130dde183453787430fce26dc43389ab197e196432d8577025a02644f08ddd0f16416441c83ed023243b43c3885b117a49de0f5842ca34b0e3c547809913c222dc43a81eb079a10aa876ca1f0132278473ac30d21d937766bb8a8310c60e3c547853d22e220fc54580a5014e193405491130dde183453787430fce26dc43389ab197e26cc49189950ca2196432d8577103204b404c89e10f0e21d443c885b114a21bc45e8ddd0b9a11d408c838f151e287c04c81eb11020c345d78839100e0fb42154ddd8e8607242e5869f0abe12dc88d80449aef218c1c78a8f0a7a45c441f8a8b014a029c32680a922261bbc3068a6f0e861f9c4d58cbf13662ef449189ad17f219442bb8819143e278423c8d450ba207246bb87191bba1bf437d85a7095e02b429b800f2349377623c87430fce26cc5de89ab197e15dc2e886590cb6287c04c89e108a6045c7828d93909a415a6bbca1f013241643cc92bc814f218c29e91710aee20fc545838f151e39d42288d77014e2a0c39b8ddc814f15dc2e380a50146021c04287eb014e364c4d58df5197e034c3bd815b150e042409587af0ba2005c237873304f2096a6bbc53d22e239d422888630aee20fc545812d071e2a3c04c89e10daa183453787430ef6115c3f38a87135a26ac4db8bf918d62e0c65f88671b3a35dc54187af10720fb48d6927714c60c4c213842d07960f3443c885b112622f407381eb037e41da93bc087010a02243a78bfd0e5a426c8bfc23d250d45c653b85f71c5939d6431883f151638f66258dae9aef218c41f8a8b0e6e14f42288d771c5a37766ee87e69c5b02a40528a7711ca379e35686ee9bbb26ac65f89ad17f202940518e2d1b3a1744069810902b535de431883f15161cdc29e838f151e02644f085f70c1a1f9c53b8a6f135a26cc4d5847908ae114c5fc8bbd197e17342e885a5039202b46bb8c111b932dd438e4d778e6e1f9c4d68bf9143e02644f086fd10121e1c426819d10e9218e29e838f151e029405188611bce183c3068577151629bc43187430ef639dc3f38a8708a226b44d58bf912ae32fc2d280d31aee2a0c23c85d1021205646dbc7070e1a09fc3af4d77810e021404487af10621a343538a7b11e739d43124863871e2a3c05480a50c9a444c379453d9b6e38dc4318a9311e6218429e857714be0e3c54780a9014a021c042808911de182c379927714de1a348898a7b22fe15dc5fc8c6b0b4a168c909845108ae114c1d982cb1aee1c1c3a587f71506372423c86fd063a3b026dbc8f3015202946db868d0de623bc1c78a8f11e626b46358db70d1a02a405286f30c9a14f42bb8bf914be168c4d58cbf0226174421985a501c221842e3859d0132278430c84a31012147c1658065122a11626dbc9ab197e14f42bb8ddc90c7297c29e8577071e2a3c71e8a8b0fd626ac65f9171194a26b46358bf90b3a23cc43085c70c32128c05480a51b6e1a34379864d25aa20245418785059606743ca873710c54b5632685a30e9a3f1271ec38f151e14f4479886101520294477860b0de6297c2bb8a6f0d1a22145418089010a16740438e3d25a74b4484d4e3d8d1a20642e38a5f1c7a29ac786c3f51e1a208271ec089010a1b340438067065e1f8c2cc85970c7a040416684991c7a0d5c3fb872f2587106410983b09c7b0cbc0438085041e10641d848f38a7a15dc52f838f151e1674043808500ce0224479865b0ca2196453d92c3151620fc549841925a2299c71e83b3077629ac19783ab075206040808359041e0b348cbc5970fc538f61fd8113143e02644f08787172638f462b8a630626109c48589071bfa253c652836922e2465a71ece3d0eae29ba968c0e307960c7c5d592cea58b26c487252c3871e2a3c47986590ca2196c29e857714be201c9614f538f3a3d4a961c7eb135632fc08992571b4a1fac4db8867135630ec04c89e125860b140328b9312de4b1434f81e707f2464a962ca1f01320fec1718428a587287c04c842707ee0fec1fc92bd90ba46964b7869ea2e3044434d85ce90c726ac61d89b3132a287c04c89e100ca2e4c49e8b6f10c60b843eb50598a864162652ccbf187632925dac599176938ae50f809907fa46925d6c23106b123ce8b888f3152620fc71b48f3a2e223cc5378bad0e6a1f9c3ab8a8a975b14f42bb80a901461fac54588ef0c164af427284e308a211bc5d648f3a2e2021404380891c5629ec29e8577071e2a3c2ce84a31c6a2a2c4778e3d19be23ca960c747196b010c65a48f380d61dec543870708da165c284864311e6320271ec8ef0fe21d2c95e8e3ca2e314f42bb8a5f071e2a3c04c89e1135a26cc4d58bf918d6322465f85a50b46352440480e108a2147c53382cb00ca24543868707043608dc39a8a630626292c1398459026210cc2e84e2b8a7a15dc52f838f151e02644f08e2b152620fc54587eb135a26ac6fa8bf918d6255c65f80d701c2) (q (ReplayFast.packedGroup 6 0x1ef603381a300e51a163de80950f7d1a06340806f0d09457e3ed928a861720641854c938e7e324a89ec03922bd310e1908c4281030cec0404edf90323b7a7e6c0371f993e6e3c68f9a89ef13dc9584c678e7a319a89bc32123753f765058fdca25f156451d4d978df2365a895c7392305420e0509082a0e317ac89b42c1858241c281fc2f9207d021e2a78086a227085c8d3510b841e4992852c0c7214940463bd8b369eaf019c0098011002a25b2690cd211cf53d4603387b917b633543974e7b80ce004400a801313f133560338cd49ca3004c8084e3184761c32716c8a7129133966728e229c571d1437c8c929c4b0fb440f4e17864e267a6eec2472331376e00b82311da536fe1e58e229aef3d5c2364d1d888e16242364d01866a1f8a654c5890fc5322e2c8864298fb2fe46d74c519d86190a619c7db23312e6e00b802a9527010c6458e06951f0ecc76d4a8b98f61f8a543c3bb1fad29fe1158215051129ae3ac8a6a94ef03ec539c36d06ad29be24c8b6494d71824533c3730ffd297e1fd92869447085412d49e1847a3142481d1c113050f4e48183d2931f042447cc591186521b61b6860701f63d42033c06714fd21a618f836690c321d4085884c8f5b263c3d647d587660d521c7c31f17650e1e00c802a859b38e440f40a9999e0d12053c2c910e902965c980a390da011a04ccda11db5022668e8644810f112424d40858b2a1f8a033c0a714e6019c537808511f22a2a042c0a714e6019c53785ff070e029405486ef010e02240428a93257e44ac3664087814a0e1c05480a714e6019c53785ff0dde1a340518087010a02246bb86a714f615fc04c846f059a139439a8e16859b029c539806708d229ba04cc0a9014e29cc0338a6f0bfe028c7124069832e10a2033c06915160e3c547806714d602648c88a568133019c535832707de01a4545838f151e0eec04c89e1059a29dc3f582c5135a26ac63588fd170632341c68bb30a42064442d88bd232606e40f542cd80d20e3c43080a714e6171c2f58dda80d30e3c547806714d60eec4308387014e29cc05480a50c0220fc3778a930d1a0fd40348a771fc216242288a23064e27444eb88e71bfa24844338a571c5a0d9421481090266179423784b50faa12c2034c06714d6218441f8a9307ea02941c380a9014e29cc30086ef0d1a0e3c547882113a237f44738089010a171c366914b01a60eec043832700d20cfc84d406990d24b3c52f406780d2019a035c1131e7d01a60538a7310c201a4549838f151e0b34415806b1c610b361c78a8f014e29cc2c5858f0b1a0b346df87e118f9019e0538a7314ce180c1c380670fc60cbc19a8337059a00ac23185c294cf01a45498861070e029c53980a9014a1bbc5cd88290d4e2a1c0358a6680d302941c380a9014e29cc6ee8a8b0c021bbc34688191952021404480691c5629dc366858b103a27446fe8d010fc538ae05283870152029c5398ddd15161804377868d071e2a3c65484a3010e02140448ec901a620744e888e71c560e1c0538a731d9216247f08601011203d472885e51982110c1668e3784623952034c0a5070e02a40538a730c021bbc346881d071e2a3c0448087010a029c5398a5f10d2426c1e5806700d20fac052838701521804377881913a2239c3bd8a871c5a171c366858b229616f406980ef08c60cfc166831d055e44f2716c089010e02140538a7314be21a484d838714ee3b2418f8f1c9c371a3470d4e2b9d3a426a6eec86110320e3c3f288429bb738b44214b9b871e2e6a654c38f151e32a47184d01863a4b3a654c0a714e61e2c035886119522a4c41f8a8b0e861f9c3f189ad199e34026bbc0a714e629dc2f58e2c80d70224035858b0b1e16342858bd9059934061c78a8f070e029c5398087010a02243f0831d065e0cd419b909b059a0f2c5b4910b067d32a63c58861070e029c539838f0152029404280891032210c30086ef19521b342c5914b0b7a1f8c0618b69225d32a6052838701521bbc0538a730b121a8c533ca670fc52a0e32b86551725299e1c380a714e602240358a05066e16f45b482cc94c71f143b94861815202941c386f314c61a9c54980a714e621843008ded1515298e0538a7310c217ac53b86011516180c52f80a9014a0e1c379868d010e02140448a7b0afe376a1c3c0a714e619841c348ef904217260e385ce8a7b15dc6a940a7871e2a3c29e85c90bee183453b8a6f0aee23bc4d68c6b143e2fe447280a6943f0f3c431c65b1011029e47789b710ce14f42e485f714ee15dc0538a93071e2a3c4d58ca51876218c0968a1f01322784531878710b62e4c44088bd1c5607ac680881e91df23bc71b4a638a7a23bc5458863071e2a3c096809913c222dc43a81eb079a1fac4db82c510ce10ba472c65908ae168a2e4c0a7152623bc54580a9014a172447286ef0d1a33444778c2b151523be0538a9307f623ba431c0a715260ffc4778a8b10c632a2477c0a50a7a183c051838f151e16740538a9311de02a4377868d14c60dc40b08109104227444e7894f14ce407453b4a6792ae31ac5334a63810e0214044909b15060dcc5318bafa3ea3342541c0a50146019c0b18161017e0412533c0a511de02a429e860f0dde1a34053838f151e021c04280890d46106453d8651242634fc64682950766299c53581651979) (ReplayFast.packedGroup 6 0x428c58c53a98aea16242c593a5163a273c84983bb00b62c6c2c7858d003a07ec1938b130cae19544e788fd13a229d451e89ff07160e3449883c3052205ac3b288791632214c3bb87730df6154c58b92731ff94e9e1188356a74b162402d8b1b162a4e8e4208c12a6fb210458a4f958e5a3e543974c5584621c32541c3bb07ea323421484270caa195c95b8b9305c50ef64d689ab18d630ec2038a8318aa1e6c1de4c5588121e1c62a8881253d2a0e4d58c3b080e26b46358787104232b434b888116de2a0c94f4ce191fa24044e789c9080e20843c388090d2e195432b8b9480b716246708b1d26fa2b8453a89ff00b643029d0c04d09b943061f790c080b716242c7858d003a1d1455b822b00b50aae1558012a73f0a4410c4ce18b124df4570858f0b1a00746708231159a08ac55b821b045e3b6440a83b31ce2333c4d689eca3731be48dc4ce199c24e7a9cec213273a0ad29cfc8150b5e1c329cec095148e4e6e399872d0e9a12629cbc7bb1065451e37c936299c316249be8ae107c22b3467081b300b60ecc190858f0b1a00743f08709272e08641489147163e321458a514787ea451a670c58907c22b349be8ae10b1e163400e87e119c21c241688219272f08f439a87ef13562e0c1f79286a7271fa44d58b83250d0f869c983df07c233829c9c7e106b216c440a5391875e07640c2537d8b16163c2c4858d003a1fac4d68c6b199e26cc64489b710ce4df49c88b1d27261c34235939727331dec58c5397855e1dcc5cf87b50a154e5618f899ea7272c4c53a89ff043608ac1188ab7159a1d143c38313079634fc3c28273084e10bc1a2865710b606f409a88bd03d54e462c487eb135a333c2c7858d003a4e2c10d822f04623b64566938f902a0ecc711538d8e9a34829c5c70d08d616bc9c4c815270f0f749c2c3db00e5016e2c4805aa6fb16243f589ab18762c7c9be938396324e063c78cf880b71cd43a1805aa6ff13b45ca537d8b122c7c2c587eb135630ec2c7858d003a1f84157937d07da3a6c40f537d803a0abc1d483b1076606940c28093173e49cc3868707043608c439a8edb15994dee40783db1db14de61a98e1f06b1016e02d8af2a6ef1ee441c85550e65429e35890a6a6eb11e43488af4a56f0b2c95b5207858e481a9b9c8fd1dc94dc60c2807303b20f6c4eac2a30751019e03389d4a54f019c953529980ce4a62016c06700593efe0338fbea2bb019c8ae514580ce451267ec06719f932460338c9099c3019c6704fbd80ce3ef2009c067002500460338010802b019c00a4a5b80ce296a76cc0671db13b5e0338ed6973b019c5ce4bdb80ce2f6a026c0670099013e033804e97ab019c5ea407380ce01ca930c3af075207649304c0d8aee30329b7c57b0afa2dd29b6c48d0e614dae594923516914da60338dab0022005400980410e614d9e033866d0cd201ca9b2c0fb035606b48b187e10b7d4d8e19091b9a3722d429b0c1a5030941f6033801520f93b1e03386bb0d7a3b1a9afcbeb17064cbc9aec7db06cd4d6e1238b2ca6b30fec1b2452b8de21bd429580fea18343043f4535780ce1ab479e883108222f542f085e70b2a0492952cc2b246924ee03392a4849706cc1f440db926e24e449d88811726092c06d8852a6ab3d7473d53538fd64d461f790c0a69f17842f485fb02494d3603383dd07b60e640398b9d0a02191a83fc067002a41fa6d8c651157236c455d534b8aa64d262c8864b11f2190c9a3c1a725b94d169a185e30b1216540805343817e04929a0c40f07520bf441c4f4583c23d1299fc72f0e564cf6180825a923b24742e84c618bea318299dc0670ce619dc03953398cd21922158c7770ee20bf4158533780ce004c008801512094cd61f78be2a6670bec158533180ce19bc8ae880ea65f091c3a0871ca65b11e48958e890ba54cae2a784490a154ca600d850505654c9e033850100e6199c0b98644a64b1d4c3964bfb8eaa2fea991c22b148d4c8619b833512e54c7e3dd8838a5bb075c96e531d835207ca988c1e126214c6e3a6872ca63305e41d75317854e1dca98ac48b0bc14c4e02592baa6230764322530f8776484a463c8c7117d4c361e692b6a617230c11153098ef62b52860c9b710ce26ac5c189ad11fa31ac1dd8327191a1e1c6c5838d071614840c8877b10ea0b7c10290c0a39f18ac31281c5239d4c1e091808aa60b270c7538daea6070774068530192b2319297fc9cf16f54bf63b7864a86d71014193836aa5f7047404552f981fe1bb297bcd89158d02e605c816ca5eb17e404352f384aa0a2a978c5f50bc14bbe055884ca5db32dc66852eb8a121262974c327158d4b9e293850ca5cb2b1c1dd927ca5c7077420952e18c96190c0d38182a5bf01b434552dd818e060a8b8c067106a45c4418500180ce00448005281a5022b4a96dcb070ca22c8296cc307050d4b5e96a864b0c86069c295868aa5ab151c291856ca57f417471441f783ea07dc0d4804b02bd4ac62bb8ec10fbe11f423d8eaf17c54a2e17d8772a4cb10441da8aeca3831afc8ddc7b51061469e18187c09a9f0c7c2bb811301c62ecc47888f717f2330c49a85a50c9a353a5d5cbab176546960338013002a00444d0517183ba2f52728c3011b57019c7284d11864e3442637c73b18dd0c2e131830a988715e46214081903202023dfc31f1b55)))) (q (q (ReplayFast.packedGroup 6 0x37ec75b543da726529426784bf09aa134422887350e0a1d343ad84670eae529c76194a9002650f40f094a9002607640ee85e70c8a52bc20a54b19fee207aa57c7e10aea52a400981d303ba0fb412f8219054a1dbc0398831109220548ae83b3035e49f40ad944317f2333ca568b0d22522aa2a56c31f067e2cb4a5680e3170e2ad2a56cb87152952ae5758adf184e2a62a54c3032515529e1f694a1294e1a340f093db002633543b882fb04321f8418e83310c9205940d281a1102a52a4a55882113a22f1c3f78ac115d60c2c56b54ab958a2cf45c38b46a95307841f686a70d6e0ddc95d947b25ca51fca21947111fa247aa53c64702e6004c66a82fb04321f8432154a5803611b4382806f0a4a5286a5094a383c2076432354a1802e004c66a818305f619243f08218a93f068c0c14d8f963e2cf46c78b00a93b13442df549b8642247aa4cd4990fce3e12a4cc9ad136623f45de9495123e525e56e8ae115ce44ac574549595a62b3456a912b1591524e3999491842a1f8a9c9d393291f02540498412a91b2af45738fed15a5522e59f94898ef62d12a43ccff0fcd52160af816103520412a41c6f90e3552062bb8b14a8ff3e143f389ad17f22564a3e8bc10b4d51f658586f9161151ee5a28b4115862ceca3cc78d1c5551de3bd8b2ea8eb4d6c55d54738ef615dc58c547195c215dc56f546f89a212fc2f0546d8d76191aa35c4791b2d51a61b78352a7274e4ca324f9b9f362c7aa33c77b154d3e6e5808b431f362cf2a32c09501261062a31c25f043151865998f850fce26ac61d8b3528bf283440f545d973e1a142ad545b84321d6c12f5459908e2032a25c35306b20db40805393866a025400d86bb28964e4c3ab87050e961d643f1825f0b16086423683a50a4a191aa25d44709f24e22a23c647288b0e6440a5393866a38bc38286bb066a0254049944719b24e4c3ad825f04320e94a228646a7271c1419a801b002e0fb439a846d0ebe01bc2928529173e190c32385750b220e941cc812b043208f413c827b06a604149c986f303ca4e54a259457968a515658e8aff1676319c5a0544ba8962ce457e8b3f1636514e18f944f88f24afa9cacad3159a2b5c56a8c6715914e4e309815f2892510c9c98b39272a2cfaa24d30915b1511e38286bb066a02541f68735105621243f185750b22511c26884bf099e1d343ad84670dde156c12f81e50a0e08641cb82a300e606a41ac9449289e2d1459d8ac328a30c7c5c3544fa8962ce459f8ac1289b0c7c637544b8fd226dc43393e6a8932b5c5578313232210b2a23c705066a006c23685250a52191c2ad83a5093a1c9c10c54458aa620c2a21c8f1135a1f9c554838f163551063ab9389108550fe1ee8072a87b1aa40e986ee899b1334294846ca8770234045808f20fa201440c87c309461e2c2c586611c6a26ac61d881d0d1a190c28080ff10861bb2a1cc08f011a0acc4bb82d1102a50de3bd91a4a86b2dd41b154338a021dc298cc93b263150c60ee81d7076150be0eb80c7025550b659d8651164550ae0b18f6b00a14b362cb92cca20310048805429848a1e8c38d54278d5e1aac9eec01327b94afe37c92bea42f0cbc90b54258b1645a47618648a8471e9c1ac54219ade19ac5a3858b0766349c485908108d22c0442387431aaa1fa44d689ab199e2e0c19f8d8301a604bc8a5941f8c062ab2840c5c301a64202a0ecdaf0b4615e4589541b854a1dda196c32d116950663d78838a82f1f8c19883330081505612a90eca8271cac399874f04b550462ca81230bd1503e3d78cd6a81b1d3c68c540b88a22ff2a04c33306624fa2a03c2370e9e1c22a02c05b280717c495a54018bc2178c24b81212001423e07d908ea7ff1d3c3964f8182ce3e029fec2ff04b54fe636093f8a7f72fe42d153f98d7e36aa9fbc74515754fd63bd8ae8a7e71dec59d53158bda4c529f8c5c1140200aa9f7c21b16d94fb636a86d10b794fae3bd8ad8a6db1ee49b653e9892a01029f3c3cb08514f96728872ea7c71dec5a453e1892a1cca9efc6cf10194f76008801513194f6e2ac81e10606004a91cd207247141360f4904ca7b31ecc3d89000a7af230c43c53d58a120ac2955d2ab13914f4e3bd8976a7a3125424b801100814f3e00a8011002600729e6c74515794f2e4248834a79332341c690318c9a40c29e3c28d05160b4c18b53c58f6a20e29e1c07308d616f29e0c06f035203fc3774cc580861fbc662813aa77f010c60053bd8ef62bea9ddd39916394ee6301933b0b7d4ede3dc87bb20014ed611c870c8dd301440af81590dd2184a993c15f02b206840fa86e91061231e354932685cb07f417282bd118d1e9e199833113191e963d387a4a26714648994dcd8aee37343f353b38ca218aa9d8c31905b147be8f78644a443162c69d91ef8c8605e42808072a1530f2c16f8427067a482413288c784a2231c110471387f61c4c37d922085c70f2c48589c313a247bc2148d3f058a0b8c0cb90a8a75f37f449886fb17c54eb62cb859912d9334e2138cd306794eae2f78cba9e830f6c7a053a9907a3cf2874c6f721d21bb29d2c80f101a19f48ae522187960c7c40f89d1139e275c4738dfd18d6219c1b183651a7e482419f9227033614849104ce1880a16242c58b1327524e9458e83bb064e207c656878b14ea28f44ff878f19c2) (ReplayFast.packedGroup 6 0xc74198815b28fe52044c855558ab200527b0c2a51ec2004aaa9caed15b255461da954caa9f0f047268c1d983a0e2aaa3cb3315ca0eec404954718d6510c56b50ad95da2cec5a290ad15853e766fe8bc70fd22bac5608f9d167155365768b3b13522b0aaa5c7e32a9a27f4064954aaa9b023409583312a97056c1ba5549888a3d8aaa3c7e7135a31ac4048b32a96f024c0ec8ec30c9537ce8ae8df2a7271f9c5868daf16353d8e2b5864a98832c3c58e853d168915ae0d381d90305106e1f68735272615ac20d94a91882118c2c594b72a7e3d8ca99808f2a721d2ca9bc7c52a6d54fe2c58f63105e54deaa287729ec7162ca678d3a872f20541ed83dd072e01cc2928776988315aca54841b27260fb439a953f18820784a998f630eae1174a9b4f63988207842b594a92a7e4e4c1f687352a1e1dc42ac80151c2a54e2620d53f0ad652a4382841b27260fb439a92cd176a3d8ca95808f131a1404a8790e50e9a41f46208f56aa7f106c2b5953f105e1dc43b9863b2a8b0e843f1553f883610442b594a90e0a4e4c1f684510e6a4b345da8f631346023c01f803d00821404a87925f11f243943ad8f57003a41f44ae8577170e521c18e831f01a6426ca80c93b06b13d8e32383a50eed106ea8094b70ad652a47b1841aaa730044a9b4f63aa0252dc2b594a92726118c234846b1ec644bca9f4f638b1652a469d8f63030601b40d093330ee6106c3218507105603fc37990e6aa0315aca5493930e6a54040f0912f002a511c3ab81e10022005434683ed2a5e54e2a9fc6a721cd54062b594a927260fb439a92cd288e1344267875b0eae54ac7b1895d132e540440a83b30fde1f347cc4f638b323d8c008552b83b2022c2cc8644aa030fb44d0808f120a265c3f389b710ce439c37781e5077610a2a23d50f288e11b2a76d0fd13a1511e03882b08ad74e4c38294ed0ad65404a95880d102a0f6c1ee80730a4a511c4168418aa5715aca95858b299e5092a9bc98d0d1a54daa95d3930e0a15aca8094ed2a561d5ca87953f0831550e4c6897712ba52944b655419bf648f2a9fcf27299254f600a953ba7a64692a95d3930e0a15aca80952aaa73265c73f898caa6f208468b8996aa6b2ed4a6f8642aa571cd4382952b29da1062a80c09505f60bd4a4c8ec31e4e1924046839902f21184a80553380221544793c5991e4d54aea76840f2a5654c635d952f8d4e54b600a90e6aa57103ca7683ed08a22ed4a6f94c90c86191c00a91a520fa15d43f08399134625dc3f389ad135626dca438ccf1706219c069835921360c7c1e59287133e54a691390a8aa4f2d0c5808b3d18ce2c7a710c3331c41538e57d8abf166e2c64a718aa6aa4b544ca91c8212a432744a8fcdf92a0954765a08b3b1d6e2b0aa8dd51b29722b32a8dc31f01022ba4a388ae718de2ac2a5ccac715aa2b2c55794b915a554662f485e10bfa4292a8bc9d1178e54563f3948aaa27539c5a452af95ce4abc55855118f8639ea827d04f15b5543e292844508d954365a08b3b168a1f9c61a8b90aa17400466085e8aa131f9ca83caeb168e020456b527ba4f62adaa82cb2d165e533455d456b8ad61052a81caeb15ae0c841c6550185b201caa7fcaed1692020456c54fd95c2020456654f596862c0458f8b3d08f215dc37c878d1d15538e23c90ba9b632d1c59f8afd16362ce491e84791bf6365a000c00113cd15aea7693930ad6118c2c594250fc60334513c08d082515aea76870527260fb4a71868d105a1aec41786a70d6e20347618cd50ad6535c39994f50eb21d5ca7c87e30c920c740668165293e289c0d281a106720d6c1b894bf29f636c4a388ae115ba2b9c5588421153153ee5858b0315e22c24a5d8a9c9b630eec1c688ff120237f44e48c8d24fe36c2a7cc5970b3253de9e989a0a9eb538c41794ed0d76335435b94d70e661a9c761882d101a1a349c994f10fc619240668165293e289c0d283390fc60c7438283ed0e6a104c046845d06b6522c3af836d0fde52fc4d689ab11fa32fc4b394f3a8e22b846d28a98a9e3165ca77c599133953b60498ec3294541ee83d89ac9bc70c846f14f6f8df23dbc91e54eba61202049fa54e99b122bbaa73c77b168553961da8c26a9c74e4ca7185970b3252640458412a9c7191432181d922ef45dc76154e18fc6191432180cd29bf3b0c222808ea9bb162c323949f0b7d536ea4f9424a9b303d404654d7897e53562218498a9a70db41aa456b899e14a42b554d18ea64742a67c3a30fc553361238b90a99737f46af54c98d76190ca63c5970b32023aa62d26b1029530e0d292dca9834b74a5ec1a51029527e060949ea9730c9ca5ac57718dd52662cb8599011950f6037807107d14e4e9c9943d296e004ca4c94a18e0a52caa4cd393287a52dc00982fb0606162c00d870508d21dcca5a8ec3284a190ca508165034a1a3440a94b9148652643ac86090bde1804a5e94bf95fe2d0459d8b1d29762aaaa5ecb2d0ef62ba455f8ed11351526666a801305f608641818331063a1dcc39a9499082952ee089932ca973176c24c54998606006c1f686b70932290ca2bd49928ad52de0f081d91a7552d62c580170b7e527ca12543da726006ca1e8705294e52cc009817f03c2191c7618501055e11b43b9874d0f8952ce19a82ff295f0aa410c54a7881e104400954a5a47a)) (q (ReplayFast.packedGroup 6 0x1cd4ac48ad7168a3a14a21558987da1cd43f789ab17065624ac6cb1d15b20e3c55555898e6a0d6c3f789ad18d6106c32687e31a7e4c82ac0c58b0d6e32a42b985e29eb71aec3da8f5aaa8b0c64a9bd5890fc53d6635b8f58aa030cbca8049cb88363d841ad852d0e6a34ac38284cf0e9a1d6c4e595370cce01ccaa2957fa9520a9c3b987770a0e1f12aa2c6650c9a5634332832f12764a9cabf8359108656041bd5537aa8a54dc2cc86352b1e52a45cf8771011e1f12ac7c3ed2b265182a9bd58f295249e4a9b85070eee0e943255537a95254daacac1dd2001563eac79593973a0f6cac8c847101d563e326958dab1a51eaa52cb47167e2b04a528b38ab1b3e14ac5c7ef135a559e63595579a7e4c22aa2c52d065e55d43459297908e00b27ced2971739272e20d8d2b0eb61d34382835b0a5a114439a840f0632561caa28f9d0cce01cc153958913961dda7cec40f06323e74ab395570c6a2e7ca785567973a4d3415382d8aaaf1044207864d0d1605e43258507294e004483e93cf134615dcaab5545881e0c64296864d08a25514333866500e656243f1947b2ace3e12ac4c3a1072a0b62ac0c14f0de9551620783190c9a0fb422895450aea1664ac08b9d2aae0f6c16c82a3132d5516207831907da1144ac08b9d07b6551416c55818c9a5602ac3c6b729595606a3d948b2aae1f743bd8b2d170e2afaaa6cd8915c953f6a7e8b1ea4f318c43b885590f893d862da927886b710541ad94a90e0a106c296864d1f3a3d8c7b0874b0eb243942c586610cd64d9c3f1831d2b020fb420983e506320b64148958315ca553c932954cab074b9456c5547a45220227cec631105e1dc27b0c35b083614b432684510e6a3d847b195470cce198433280731a5649e426a874d0eb63e742ba85990c6a1ddc15289a31aa6265a7ced4a907da5604aa581dd03a60ddc0b08f9d215946365758e4d15ad3e767ce89c3231a3234ab2554ba952104aaa3c41b06b63d8c7b094a90c9a552c23485bb0b6a19acac1958707da1cd420992e32a8e074c141c15b05060572ac3c35b2952106c32683ed0e6a0144aa3837725c6057aac2cf5d0e9e1f8c3d794d714461ccaac1c41b06b63d8caa5858b29525606a7184129ec7165c7b1554b9ec20d6c382841b0a5a1cd4695874d0eb65604aa5555f8a7a268aaa5c64d07da11447ce890b2a962b7c55a8fed1595552e7ce890b2a961fbc575955f158156061f695810fc218d4aba87710eee1a2c039882b05a2203aac0c7e30d8e0c74199896d132e2e1c4ae54e38fc61b1c199808a9ec30d6ca54841b0b221f8c7b194ad0b6a4d9c2f181dd01923d8401e4f63803214247b154ad9a5649e425f8f5886b70d6c20a51778cce01ca849c1e10d6a335400a83030e650d6ea56846308ba110c00d801922ee078420d862f0d1a1c14296864d08a21cd435b86a7105a20bc35d87e319aa0ce4399802d0d1606c40d9835b21261d641b894fb297e4e646d7894512461deca71554b935a26ac5fc8b831b5e49ea849c73529161d7c3f7956506da26b484994bea95b105420d94ad0cd616d42dd866d08d219848bb81e10c5e193435b882d105e1aec3f194d719aa1cccac087590ffa01440f091652a96104aac0c1e10e6a5604a4587e7135a26cc6358bbd2ada55eeabd93f4ab0327f41988a26a95b45dc20d87050a5a1cd4695927921ca13543a6875b295a1052abfc62f07da1f8c19883332a8555f65878577163955e631786a30d1655d4aa4c331066628daa56c1e10c5e19341f684510d6e1a9c41687e32a9219c4407802d22ca0eccabc80c901860ddc93e8159295955e61f6812b06ee49f4a4294ada886333ca569578aa931adca4595650fce26b45fc8c6b2a9255ec5878daf1639552635d8331066654be046952ea2ef106c8bb80190b2e5522abdce4d261146365758ad7078246329c9cea7178e4e4aabccb0d15d62cfc58d8b3915ae15dc6d786f90642226a8c6cb0d15d62aa456b80e306424632abbcb0f0a7a2c72abac1b103660d62ab9cae92ae31dec576556f95c2044c54c556d96822bfc58e912b167555ae1818830a2ef106c8bb87052ad5445e57b9117165955ae9b3866b0cda162ca5b8413012a0bec17a8ec305b2192c1f289fd030545de382841b0e6a34ac93c84d5097e1d343ad9176aad3541c6c4956595be51c46a9555f9fda2b5aa5ccadf1622020456551778a5a439432684511eb252e45ce86650ce2557c06991772ace2c3459f8ac1167216ac70994ccaabf1144ab285752abe559e2ba87eb1aa626cc5858b09156a2ef4a665565a96e0fb40fa8413012a0bec17a8ec305b2192c1d9915d02ca4b7493e815b063e52acab1c38d2ab723f4a2155579aa62c1aa5cc52d21ca19341f684512972034c8bb857528f6555caacc77b1da145dea5b949f22ee192aaabd557161e354c5a255579012270c4e48ea710ce16a47cc8ab4a97314b47ac95570cce01cc32683ed08a251ecaad85750fc2557c3f49559135a26ac1d98bf917060d64a5c5561961e2c7456c8d4f1555557e5758b3f15822ce4aaec32718dd556ea5b947b08260fb417d82f505b20eccaacc8091f3a270aaabc52d0c9a0fb4228868b291606c40d381b328f61f9c4d689ab17f231ac5c1880929720d643f083310666537c32554b9a4f636bca5c83c115bd51fe00b82190256) (q (ReplayFast.packedGroup 6 0x2d1458e8aab0fd20fbcace406b80d62bac58d8aa907760fbc4d38bb280d71f9c4d689b3135623f45de8cbf12ce2b745738ae100d62a629cec52500e60ae4322816508a21cd4a8795e9020a134426a84cf02b61bbcafc8b310fde26b44d98c6b199e23f44ca95fd273a2b441e08ae4a73b579c1c8838d10120b9c14e852111c2450443e865b160d347e35e809101261c1476186430fc2162c2c885991072022c3e0874d0e4a11b410c807127390a0e1ad87350506162c2358d1f0d4e34ecade8b7d2b9e580600881772b8a01caadec6a72b79259e1f78966ab9f573caffd07d00264cdc8d2801f0076430268fc2830b16347c5be846906b61cd44249456abfb308c4f75457a2f220d4419868d0d6e1e2c3db80111d8e004c9e78f5712ea1f9c23c91211355347e14184690b160d6ca1281650fc656f406686bb0d6e0c7439a88491066347c3e0808d0662515ca4587e713662ef4ab683ef27e9347e35d87bb1a3e3b1c0099337234a00ec9a955ef86ee056283bcae107de49ea141c70506b60a0c35390770b3220e4af695ef0c8e543c2a9874d0eb641fc99b8f57224a4692af7c18300de068423684d1099e1bba83bc2830d4e190c322950f09a2133c37781a12bd50ad653889fb26a22b7a141c35b05060ad491690e70f6e56bca4c42b58b2216643f085750e0a114439a82b50d1a1aeca6b948b123e1f9c00989b3148e290c5de95ef0e6a522c3f38a7d135632fc4d98bbd135a2fe416d81fb2ada57ec9cc94871936173c2e69077023244f459655fb96122c0c6a28af0856b16643f08705107256d4323818300de01b4236874d0eb657b43e082b528c65322afacb2f17222cb2af6c7e1148e5262141d5ed05062df4a3f875b2be957e65a28b0f163a2b6455585772bef038ca4355f5883654bcaf8caeb1582449459c552f95ca29f45039352a8ff543ca2395d70025247e35d952e85070d6c22895e90e6a57b438288492be6190c32495ad0d760a0c74c80cd106601bc0d08e510f8211b404682fd09a213543ad947f28f50a0eaf4948b0e6a1f9c4d98bbd0e0a57c414184d109aa1d6c48f947aabe73b0cada86bb106d247e32186492b5a1a340b2942f06b20ddc0af891e8507522c39a87e713662ef4a87846d0c2655b43af86430c9256b4037868d22ca059496e83590506247aaf8c735287a11b4af7c75b2a0957b63a6950f08da192403795eb9d321f8a48fd2e90fce26b44d588fd197e53cc56883ef123d57a635b864328de543aaf3d4ab158d5796a43819b1aa5578e73d8a4313f1578612795df822e44f24f4c9e90fd1577619383ef0711576ead086d5101957660c182ab0ab2191aaebc77105fa1ddaaeac9cf19a1574e15095d101192f463db8bd0aba3094c10c55cf8f6e5736ad7808cab972c745878ad9191e2aaa113c2270431572604887c52b55571e04887c4ab8b1edc1508772ab8705f404555c1a8323d748bc86bd1052497c3b982f91cf556fe3dd82570e6556f641c95b50c8556ee3518cbaab73210c37981cf03e556de1aa827f06b156d62a98ec287332bbc5a387e7064e0e62ad9c3c1072156c62f280bf146d56be1558772ab5705cc0be95ab00e556b6321959f0c9156ae80f808aab53527c1ac55a792da257448289972b4b0fbc5c355a387de0e4a974c31f25d15686a1291032b3f076ca4f507b87de41eaacecb851765564e26884cf0dd955565768b3b1fa62d02a9bc5eb11f542b61fa8aeca0530fd457449cb8022060a20dcaed07de42b21ccd02907210d6e39a841b0a5a0d6c1cc89cb0b2e1114aaa94b70e0a1d2c3ac959f2b2654dc20c55978f2a1e3c59b558fab1e2b6aac9c5970c9a0fb45ce807302f206c432595012a261a3441089d1139e37e463595572a393a16352855a93970e641ad841b0a5a3a14382874b0eb243942c59367139655fa742c41b0a5a0e641ad87050eb243942c59367296e272c7428418ab1f2cf45808b1f16862b1437c84790f1a0c7c4df55458b164eacac785e49d0b0e6420d852d0e0a43942c5959326cd272e207954487330d6c20d852d1396165c22284432aaa52dc382845d07322e7433283db101e329c00a856f108e565c415855a8733272c231870506b6165caaa94b7088a106c29684510e6a567433380732b3e5684a45866700e6165c39a83990832329e17d82f505b10e6632683ed0732192c3f7868d194e3a12ad0c6a30c960e941cc82d905ea1062acfc5972b2e5182acec59707da1a2c0bc864b0d1a565ca898e7f1661566e32581a70d15555622285970eee52a45b483a50c960784aaa5599973a0f6cac8c6652b21565e20786bb0029533e55f8afb200e2a9aa50c2a70eed5186a67864a9d0b2c4429e8b1e93970d6c20d83ed0e6a272c330866b26ce3a14a50874f2afe5182ac9c70506b654de17a9536ab1f1ad480054a19d0a106c4e593670cc2162c7b0835b0a5a1c14234875f2b1252849279544a943528420c94b783c252daa50c095012252843658e5b011956263f18337066a28da742c41b139619ac2dd86611ec20d6c296864d081e104438284692a023a143a7856f1092510c24e95891eb6439aac4c73529161f9c4d689b318d62ef4ac0d56d1a7e5252a21c6b71eb22f544184e8586b6106c7b089cb082211a402886610cda07d42dd852d0e0a54041bb81632b0219ac2c5864d07da) (ReplayFast.packedGroup 6 0x1cd4a67963129d616442e3940506f61fbc4d58c3b19a21a34a70937906ae06bc2dc9344991744fcb168c8aab731644351864299171cd4a898c8b2a2f1a34a8b4c8baa1e322aa84c8430d46191c37685f72b71538619894e0a9bb0ecc0698358a27f58b43828735227e1d3cb0e513fac5e11aca67913f2a11533e5758b3f15822d145a3878f16f63e8c543513fac6244fcb1884512c12157407f854729ba180ca6787e6ac632a4450d8aef21822d22b17d50f08da01bc294948b2a12544c421913f2c5e53aea7594feac5f1bb437986470c3205440ab8e9906ad58b639a874d0eb658a4b1694a595d61014a52562d8e9a1d6cb1495970e6a1f9c4d989ab177a58ae61d8b7b255d58a65a3962796862cf4a3c8ac4a63b4c74378562580020efab11cae901022b52b10c0c7007926664928998a99f26cc4d589231876533c3c7881f0ef642b26c7cbbd1b1d317e2c88c5eac3f0fd457349678542024c761806b12ce162c85c561dac2e36c4a4bd5970fce26cc4d58bbd18762deca4b561183be5842b0dd5132a2f545c668561983ae17a26d8caeb080a36c2b0bd527168d58460eb864692cf024c761896708da14a4b085039a0722c42b08c7351086564ca84d51329161f9c4d58c3b165e1e3ca8449678e9a259ab03d48b0fce26ccad3cbbd2a09259e26780931d861cd4421959312ce522aa84cb7b15c90a8603587050e6a569c150874d0e9e3d74b08846b01fe162cb01950929fe541c4d58c3b2a9a58243469606ac07580c9bc5611aa1e11b4a3f87710a521e2c4219593166a3a5c59855938d52191c0e786f2854301acad3870508a21cd4ac9875f288e11ac15055c983423a6268fd4cb13a10a86ae482a11a3d1b5e2f890a50bd10a862c5955b01fe58243f196032c22030c00885bf0dae0a82b08c58b067257fc10b82152b5e0bdc16c94ab00e603e49dc56099086584430186ecab93162c04995c12b9234ec3469609166148c62839230ab2701ac39a875b2b26106c4b395f0ac2b1644a37559380d61d6c20d88430e6a564c34686a90d4a58543f196032a12541c4d58c3b2c0f33445489606ac2b166431d95d72bfd48be283922eac275724a4f42a1abae18fc0da807305420c5416c5611908634ec37981a12b7157667fd8b7a877f0efc32e54c38d4617aca615447aa1e11b4a2387710eee575c03780172bb2024c3e2560f834a3a62b06c6a32985569e39a943d07ca569c3a68f5d08da162cb0187e2ac170c4c85856098fde26cc4d589231876355c599960799a2286c8608aeeac070cc419994e32c0558169dc837aab4f0f94a1e87352b4e11b42c58e2f06620ccca71808f2c070234aff55a780d6210c39a95a71a3d530e2c886452986179aaf5c5910126572435c8644ab4f1d6c26784d107ca564c37b81ab07d20b443bb863b0fc61b1c18e83332b4d5706aad86a92b921912aadc5070d4a190a68fcb3112cf2cd404bc7ef135630eca5883f515c901ae1ad806b102a259c04b8d1f24e20694af552718c8a192435d8ec2812f259c035881507662034642870506b61cd430f8b7d24e21af435b882929ae1f8cad787710ee6570418e85250522025c168911322ba01cc81f808d031206bc0d580ab0192556c236875f0b3a52ac0968b310fde580c07489e915a1580e4d688fd1122214457283912bf30e2c0e1816eab4730846a2555b8e6a134426a84690eb6056c93e95e707de556c1c5527192ce2df43b0806b102a0ecc642835b0e6a1914a0c864302ca069429292dd00e6457415c95c51396073c0be808b0fc607ec18e92710ebe098cad18b30abbb0fbc6f155a38fde2b944d68ccf11fa2b4419e8221117e23649ce5563965a313c57b54ab809e0de4142527182ca1cd426884d508d21d6ca378f1724fa056ca5583ef2ac5451e4338fd692cf01ac4068c85102a1c141ad84510e6a15d43f0858b0b2216644b395a324d656f434686bb1052535caf1914708da1d7c76a95dd167e2bf459c9271163557763f589ad135632fcafd948701a629cca7983272bba256437c95e9962e369455255dd96323694553514787661d6c233915d228e2bac56089a91671451e2ba9146ab9f2a9c5528c6f1529451e5728b2d15a2451c59755bd907256d432355a38b160ecc382835b245a51fc3a6875b2b461dc431d8838ab471664af693371eae56764d4907e92cf01ac642858b0b3220541d9835b0d7a347c04588392832259ca8787770c8e0a440b28b310fd626b447e95dd15c9259e04887e10e0a259a8dfd2cb15750b1616287d685072c1c58a8ad1191e2a8a035c70506b60a0c04886bd1a3e506403585750fc2162c2c885991072022c3c58967237d4e761c8838d05ce0a728dfc70508a21cd4236875f2a1e01bca1e82630eee191ca25829102ca4ba48df8a1314a22a245758afd168a2ce458d939d08f20fbc47f8921275e157c25751bfa5d21fac4d688fd237e568c57651bf935632fc4d98bbd135a23f466792e9056a521c8df9131273a2b745638ae728c7313c06e83cb0f0e212c87a539d87de0eec1c451bf95c256cc56649678eb6119ca31876f054a191c0b9807280d70a0c35e864502fa022c0fd8173237e1494039835b1a3e56ac3b7878b03ae073c0b294190ec2024c38287350fc620d4a71831d273a11a424d80ff11f2212437783e50c060b64183806b15da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ca4f4e058b1648c424d8e050bde3b24af595bb0bca1f8c42285732b0f050c3fe4e059c0a1804aa64e058b164ba491887350b7e584c69d868d1c5e030c19c82170ee61e2cac38b3b158638145a45587a9fa555466889d11bfa561c56e912315cd561e040957995a649645575565966e26a455f4e3fabae48c471f555980d61d2c6c78759295955565778b3d224a2b12a56c58b13fa1b1ca564d8f80d61d5c3a5870528fe439469594471b1d549e59d8ac316822c74a5a8b0e9b1f1d5ca878d2b0e0a01bc3e7943d2a4e1f8c3a587570eb21cd42c8951b1b1d549e3e791a306b21664ad6547f80d6549c3a5947eaa4f01ac41d8d6f101a203c2968b9d2a2b0b5c87254cf95f65334559548d87de52329d8c631107256d43db876f276152ee56e8ae715c22a64a5d8ae8a98726a455b54ad92ba24144b691251341525e8928ab4a8ff01ac1ad809715ca0d6c03580970eb22cb45999457a24a2aea8d1c35906a60dc408047cf8fc2192485c8e98812f20fc8d1406b8e6a01ac04b866b1a561d343ad87cf28fe515ca83547f8cca19ac326845128ae53a4a5c8d8915622b9c3ca8d530fb2324aa2bc665252d1f3e03580970cd634ac3ad874d0c9a1c1422887352b0e1f3c5758b3915822c3458d925918fa23c23e7cb9d0cd61934ab287e713562e0c3e792e920ee14f458495a515691f3e1ef87cf01a626b44d58bf9170616ac584925915691f3e3e78358812f01ac04b874d1a561984598947f012e01ac3a68d2b0e0a1d3c326873528ae19843a7864d0e6a162c59987e7135a31ac15e8dd91eba580aa3fc35b00d6025c3a68d2b0e6a1984424883510661af435d87bb25db0044aff42b5a5da323204bc2b500d6025c59c8b470f2a2d14575864d1a6d51be69b8aeaa6e71f84aa44d379a6e323204bc2b500d61934382873526e634ac2dd8661012d508624d85e6812f1f9c4d68c6b166637648a3809728454dce326870508a21cd4234875b26e6193439a942128af1fa44d68c6b228e53faa10c5911ec214b4abc946ea6e755dc4b0ce792ac90ad615a8961166149661238ece92c30d6c0358f61056a258423493050a5a1cd492c53059eb23bd42ab849aa4b315bc424849d0c9a1f9c4d689b318d62ef476e8f5b106a1af4a2b514790123d561dd83cb158d3b7615e956c9b632c745558d85864e36124b0c52d0c9a1c1422887350d16561c4b08b45161a2c6c6d78ea713864634aba83310666265a4b0c64d2aca1f9cabb89ad18d6393456895750f9f0cc4199955f00390ad603584510e6a19843538d2b295a1d6c15a8661161a2c6c5a28aeb0c9a1a769828c8c856b198432684512aee1fa415a89ab0a7a2e0c83b439990ee0af6aac88088543022caff406b87321d3c03582bd0542203440a896107661cd434e846b284a45740b292e924b2349c5758b3f080a0e343c795d88d3b1d3c1d987352a1e1a745758b3f168e2b043c78b7b228e275a34ec69d0f9e2ba456e8e350f1e3d523e7c69d0fce26ac61d8cd10d1a191c0b287e726e626b234ecaef158a1f9c8a389b6873301ac15e82a1101a20544b0873507322cc45a38db12b723b0ca878093299d0e6603582a1101a211c03582bd0542203440a896107661c1422887350c3e0e642c5846b284a576c8ae864309ce3b0c2a780932986583c3e795970fce26b44d989ab130a248c5de8c3b1aae207c40e90290d3a587a1ccc7352a1e56e4a4b9526857b01ac15082bd0e9e0e645608b4715d620541d983131db90e6615e874f00d60a84406881512c21cd4423881507660e64235915d1a4e496276ecfd72162241c1488c3b0ee61e2c5bd4d278fd226dc4338d2701023b74557525995de2b6c190942087333d74a87947f0ee21ddc354878b0522191c0b283990fce3d564d589b71876219c5bd8d2799e22ac215ec06b0542203440a89610766114439a8f5504c6511c2c5846b2462457424d88472986349c5288aeb15fa2ce45a38ad716361e5419083f508f22dec4e889cf11ce253c6fc88fd189e540c1c587d902ca191434686d50baa440c05a80d306860af44254d278b16203440a88472462126ca61915d07661f3c2c5880d102a211cae080898fd21f8c4d5960f187602223e7caef167a2c0458f8adb08f20c843f48d2713d226cc4d5890b01a6248c5de8cbf220612d42578603155a04d4098842f0f9e3baa7aac80d102a1d7c4b0c3b3100a114439a861f09a212fc26784690e9a1d6c233915d108e5834a8394b90fd226dc4338f5512c21e54b0f948c92c31fa44db8867135630ec4d98995135a2fe45bd8ab115c251c4563853d191e57941899259223610bc28c81eb12c2197a7aac7e9136e219c4d58cbf135a333ca5c8a9114362bbc59e8ac5163e40e456d8fed290e39c418983f307e2037410e842f227a07947aa85cca9d754746fd9554a9c3044c7cb4d8f95de2d0c59e8ac520720c9c12386f91b1e22ca7e9cb2d1fa62b929a2cdb1168d28ae1fa8adc8d3b14c46cb8a2b0f3e1be491e8039047a1db40e582eb0522081443d821912d6023c34e80ab08f227dc89e513f8c064ad2720c197085d322e41090290f3e587a4b3cb3d16222c0458f90390b4e390449f42a192ce0a84035913f268a322a749ce930fcd536e2aa849aa99f536c94753458e0a1cd49a2874f280a5454749d5971d255016b188b46a68b) (ReplayFast.packedGroup 6 0x162c2ba815108a21cd4142846d2a1e01bc082827b09aa259c4cb8029134625cc4ba803d13424eb400e84790fda0c7c4d689b313562fe44cf8bbd197e323c4bb892b12e21dc40ad878b03ca1c7c1e5835f2325259e2c5950f00d62e7caa1815108da14a43fbc591093a15d422887350ebe098c1418e850f164e54a4587e7135a26cc6678bbd2ada1dec5858a4d15f62cdcb099463163113562cc899d0b22162c13d82852a1e01ac5cf948b165e2ccc9cc8b2d18ce2bda13dc58b050a11b42948591093a543c382859900d609ec6429543062f1d7cb1a86851d0a0a0c4cb89752c864eb2141c7e12c5509ee2c581510b320a14236806f020a15d4228873504f6265c01489a312e600f4045948701c607d40ad897084f70a14382858b2a1e01ac5cf8591102a05442cc846d00de04143f0835b08a21cd43af94592b7a51b40fa821904f209ec0b18b310fce26b45fc8282850b162c0358467271201ac1ad87350eb60c5c2cc899d09aa2cb41428b9f2c0d0a1659a87e109ce190414283b1147e0a44a4595970fce26b459789850df21db226ac7e1279618ec31e8b9f075651b41d843178eb613542cc857502a2114439a83170c33265c4d18973007a521c071897106ee521218bc4670eb6133c3f0870500d60d6c39a83170c321a94354863d17a6004a30cc4cf00d6510437643178fc21a9c377883903ca0a145cf864702f201cc15183a904320ecc11e950d1f0a1fa44db88670ef64b2c55f42858fc256d43208155855e0ec20a8c06b06b60cbc0a881550a5a16ec9b3893b1e1254020aac06b02a205542dc870508d654020abca37142105561ad806b02a2162c2df80f501fa0cbc235893b00e60ea465e82a7054605fca1c415180d60d6c0a8852d1a5624ec3a68757197a0604a3c41538a7a00720a8c35b00d65834197873519d63c9c4b384d1099a1c1475081530e96184c30c954302aa0a14853884329ee0cbc0a886f30d4a58da0a8c15102ae4e9a142cf271eba1dc43bb87af073e191c346963c82a701ac197835b2c1a259c2688ea11e4e11b4037870519d6054c3098759234658ec3f194f92c7257aa0a9c9670e0a01ac1ad960d1e4e0cbc0a987f70c1e3b4a0a9c35b00d658344b384d108da1c1403884cd08a2054a0aac35902aa0d4a0a9d5b90c3233ac24e8f27065e1cd43af836d14e6034c0a98285062e265c4ba896d2c870074b20cc6712ed0c5eaa183170d0a3a14b15c01304a652ba18bc6a70c8615d4b154285973e575c01f8317050956f60bf86bd2b7958de1979636aa8705fc354864692cf01ac1ad960d1e4e33ac197870512ce1d2c3ac875721ca01bc03885292346550cb2096350fc657ae2c894752bd55906675832f0fc658eca7c9639a8da590410c546d873e0aa4ade946d2c71590612f8213148e0ec431e8838ac773c9c5cf899caa873c9c675832f012e56e4b1a963b0c920e7c39a95432a2558eeadc849d012e1a14742832f2c761aa431e83b12bd608f4a57963fa9320acab1dc735012e544cadc8f27065e191c1cf9543abd608f410c83fb2a8557ae39a95132b2e564c67c89d11bf21decab6559395f62cdc58c8eb988f257aa4b3c06b06b65834675832f12ce1d34236806f0a5258eca849593065e5834b1d87352a26545c3a695131e4e1c142368529065e114439a86430c8e15d4a7c817f29161f9c4d58c3b29ae3ae42ad872704320e7c1ac80d3290e2c1aa6bc5910e0a535cb1f5593973e53c6a7887e2aa131c14421806b1e4e1cd4a8486ed2b261a3435294d72c7a58fc3f154afa95e004ab1fd5e32bda5442b1ec7712bae1e2c83e8e3327b958ee3f190a7109245e44198835272e53e43dc96398d7a004a853cf270d4e429c3239419263e05fc009953aac6f004c15483b10c7a1f8ab16cb3f07f6464a4b3c06b19d61c141ad960d1e4e0cbc228873528f21d7c236806f0a5258b44b396332c6b2e7c047962e92cf210ca8486ed21d21a343528a7301a6259cb179597103a27446fc956d2c6a51cc4c856358ef6584ab17c7712bae1f12b16c06b06b658347938ceb28f211b40378529260a1274b16962f2c672cbcb18c77b166558be7ad95d7173e022c873562d86b65834793875f0e0a0cbca258ceb08a21cd435386430c8e1bbc2ba817f073e07cc3bb8a7301a658aeb09877b168a521c5875613967e521c58554798e0a0cbc3ad8467127654041d48cbd0f7a0a9c151899712ba25dca3c896cac1b0cbc292893b0e0a0ea465e950103021ef415382a329bd511e4d48aba942b025450a516baaaa2d226dcc9311b71363e4e189bd1bf258aa035d47f00d61d2c3ac875700a2363ca23858b0cd635bc40a846b0fc61fc43f988410766457418e85bf2bb206bc061923100e645ac1a5802b2c26058480f8645021249f4a56878b0d1a58345588ae7048e38641fd8dff250d58365bd89d129eb37f46c154479b1e01ac3ab87590e9651fc39a8d2b288e203440a8841076652b457295972a422deaa56caef167a26a45624e05a9ea2c426c7c06b0eb21d2ca3f8d8f1c0a52b4b06561d9c022deab06c6610eb21d2cac194e901022ac45768ae70f2a58268fa8cf8abd70fec754555993a237f47cb4e05aab2363c235806b0eae1d643a5947f0e6a3814af59603a9d62d22af5d55527ea576e04083bb15a626a455755d98b1656b4a128ec32b83)) (q (ReplayFast.packedGroup 6 0x54862ac87c2aa3f1a943548014a883510406f844504f658caa8bc929261154363ac844300365344a8990c513a21cd4a8f544181be111413d835b2882118c3ac80970d461a34a85c73508ba1d2c7028cd12b2e27446fc956d0ef62cdc55f82472b25510606f84450b2e51043215509a98a1782a6bd26b2b5153162fb8124a883037c22285970032535ca20864921725312645cc8b103953be5868e8d1635535ea2080df088a165c3249479a37a20529c2c81508be4e12918d23115f5510606f844504f651043539632a883037c222827b28771cd4a8b9512a4632c2c59b8b190e4f15dc6a2427b8b2e42e491895d70029037e13d806b0e4e5104035827b0e4e037c8018649237b0e743f149d58ef62c643df8aa68e4f037c13d806b06b62054393953528760cd44ea47279a021c9a5d7d5972a422072393d0031e4e53da06fc27b00d61c9ca20835b00d6518c39380df237a0d6c035946301be09ec3a5923124a61f8a393c0df04f601ac1ad8f01102a2ebc5da91ef011a023c15387730e4e38525d7c35b00d63c0406f8baf237b025c8de546d874e1dda5d7c35b00d63c0406f827b02a21d2c3ac92311c7e18fc1d583ad066e0ab40458baea8c72e7c31f81549e030cd4780497192e218fc0aa92310d1a494c1d882a7055a01cc0d78e8f28c654ca747c99712da3a3c4c65253866e0e6c531c08d14c546f6a2e899c9f8f1a34b17863f237a0eaa4b8c64906bf0e7c3bb40df8e0a0d7c7e380df04f601ac1ad8735246225c4b17863f24a6055619a8154a8c7077c06849718d7a517448f833512e1517635e8337030247dca994971947e291c009435f82a23f1c4b8806b04f647bc153864502fe190c2838bb501be0d6c39a87050ee61e2ca2e875b2a1e518c1d482d9066a4c8418383152a16265c4b689a112ea00745a883cb08f226cc4d589b7177a32fc433871f1e7e0d7c213546384c6190c283864502fe47bc15387731ca21e2c15c8bb507662f2cae9822720fa3d5c84d803112ea32a45a8801d136626ac23c8edb177a32fc79f8719022e212aa2ec06b1f8e09ec8f782a70ee61c14a2e82d905ee0c62a2ec06b04f651065e587e29f8f01ac13d8d011f8d50ee32186450a4a05e403954398e6a522c3f489ab26ef30eca8992cbab2e33e27e3c06b04f654d48018f27132e25dc06f896d0d1a1cd49658fc713194b2e13d806b2a6a49c435e8181123d429e0bf83b092e309ec0358b7f23dd135619b87e281bf09ec0358d0104f61354035924f214e1d343a780511eba054406f8815101a51641d983db07ba0ddc8f780730d1a1b5436d86a30d5211aca99909b279e4aec4d187bf12e1037e13d84d500d6493c853873501be494e3469252975f1a34a99909b27ba46945d7907ea4a71f8c8dec337132e263492e8e3281bf09ec26a806b249e429c0a8874d0e6a2ed432191ef0082265c4b9803d0062007c01d898d12ea2684a8782b9054e1fbc18f8773135a26ac3c58ccf18762e0c71985e91ea6103400e8699133a2dbca1d87851726180c06f8970a14f0d6c3d78ef52b093c262aa85590e65384e19a94af04b2004a26ac27b00d6135470994249da70a8c10c4e1383021f8c1ce8335102a53da26ac74d00d609eca878f272172190c26a8d0f8fc6259e19a828489ab1f8c19a891e84f7162c13d874b0b3201ac1ad87572a1e13545cf96350e4f025c4ce44d584f6162c38290e50a5201bc2c8874b0eae1274a8787590b321f842ba806b02a21cd426a880d10761fc43f9884129de2cbc568810500a21c9c0bf96110c8e521434686e92a4236a2393c1f528561ba4acb8b2d0df2547c4e8881d0d1a5174a57823d17222ef418f88b28dd32cf45628b01163e108455644d584f6162c38290e50a5201c403785910e961d5c24e950f00d605441ad873509aa1ba439347f7aada384cae547278d0a58cc3f095431d0a52bc1f58f148dd3025cb1944d58b3216442ba897312ea4eb400e945312ed133618f92be862f16642ba899712e64eb418f91b912ed0a16046808f0116544213dc5990b22162c2ba806b06b6114439a827b09a211b4a8786130a220c5c26a8285132e268c4ba8031003e00ec4d0801d1c6a57944d58c3b0f0e21d4853898d194a3d4c9294285862e1354035858b04f61344a8785910c26550c26687050b3205441ad8735173e0a14a6b85910b16184c35288430de60794a45872716821ba45a147278fce26ac61d87270ef61e3c5a447278ef633e45a446199a1e27ea18bc58b04f61344a8785910b3215d40a884510e6a0c5c4cb897312ea007c01d93ad003a11e43f689ad136626ac18f8923177a32fc4cf84af1a8a24ac4bb85370ee21e2c8de431780d61c1413d84d10b161334a8785910c260c5caa186188dd32b541e5962c8c33162ca87806b173e05443fb43178b221274aa18599190a0c5a13dc5990b1615d40a884510e6a09ec3a7874d00a2186413d84d50b161d34236852900de543c38287e100d60d6c5cf82852a1258ca142c7e12b7a0a1478a9377295d13562c581510b321d34236806f020a1d3c2c8857508a21cd440684d5132e268c4b9803d290e0ddc07186e912e1135603588150b161d3423685292a1e1c142cc87e106b62e7c14294592a86535c3528647073e086439387251d090a163f0946d0762086431e8725107109ee38285990b22) (ReplayFast.packedGroup 6 0x310496e818318be2582620c0730b2e192ca50817f173231043bd8f60973317842fb89a4862b539454f42b787962b5a0a8c15306b60c546c78b9901be363c0a8806b02a6165c18a8671088a192c29687590032060c04883190036024c5ce87052c5e0adc6f982d89b1f0c540a8806b088a165ca86815301be14b41ad8d8f012e566a6c7c0df0a5a054c382815100d6165c22283150eb2006c00c864d0e6a192c0d3818300e6024c048962f056e0c6416c83b3295a53ac15e95971b1d0c5606f83150cca543432684510e6a510406f815100d6111418a86710b2e054c32592dd1fe54a8e20291509ab72ba45778d5b15cd3a1e02895ee862b05440358443088a54340a980df0c9a0c549a484510e6a258662089610d3b2c34575869d16350e66a45839918811b7655b8b171632091ca41431582a201ac222859702a6192c06f950d08ba110c32684510e6a1b745b4878b062a31044b08989a8de2d1a36ec64b0c9a114418a8c4112c24d1218ac1a725ba17a20a8c7052a1a054c06f852d06b61b740a8875721ca025c41a950f0b2e20ecacd41518dba1c1406f835b02a22e741ed83150eb626249d894a093130d6c06f8151173a18dc0a98baf0c72262231bc7e10c6e45324c4c6dd062a11740a9835b0c9606043f183351072023c25fc08d0f810c560a880df173a0f6c15c86dd0cca2014382950d02a614b4326835b08a21cd430f950f08da1d7c21885970c9605fc3f1831d074e20e416c878b060e0c5400a8531065e0df45968b310fce26b44d989b717f2333c4c28995177a219cafe87d72282146c5838d530b561f6438d84bf033213ce0c9842e897f21f403288e1131224bc14d878909e61db20a8c6dd2a1a054c06f852d06b6114439a8e8709a212fc267845d1eb20544a258f5b25461a2c0bc81b324ea0eac41c87e125f94a8e951864d0cce01cca50863928c6453419b955ea8971934ac54e878dba1c14a86815301be14b4326835b08a21cd4a87846d0ebe00642cb84430c96069c039868b29421fdc743893b065e512a743d39529163a1c6204f61aa4a2c623fbcf3d0dbe3d6236ec7052a1a054c06f852d06b611447b087590eae4394a8780190b2e110c32581a702fe01cca5086e50dba19943f19519063a2cb43fb8b1499c740e437447f7960e2aeca5a8b2e8dbb069c039868b25e250bc36e46e592760cbc8d146dd8d0a006c12e80190c9a041436e855b002a0a7c182830705aa0ea418e95272612555c4e488670796338ca8946dd80a2193436e86e502b61fdc9bbd55726ee26f27b0c0df2b3254340a980df0a5a19341ad84510e6a564c0398179036649d41d587e1066a0cdc32594df0a12141c1568f61146e557e045955eab270d6c06f959308ba494c0a8950d02a6193422887352c2a562aaafd07d0026557c9e7558ba916562c6205593aa1a543ca509438aad3091c55a55459a7e2b52a92cb3f0a7a2c2aa8ed4830e3e11e457d551791ce36faa86c0df0cc2162c23187e300d64a5e19a9296aa170fbc5765253a9420a9c31c850728c6453492983aca877010401e85e69d1f0eec5774baf8c96518c8a6833729bd18be33093670eee18e4a3192972299055e168877682a7054c3ab81571d1e1ae435a86b70d46054c06f86330c6218bc346852d06b61cd4236874b0eb20054b17943b173a2f245d7947f967a2b145a18aef299a2efc92c543b8eb21d2c39a95252a26193439a90c513a2273c6fc8c6b2a3a34fca8b41579d1e1adc35180df0c6618bc1ad85b526ce50ec22d806b229a518c19b8156a8773a3c06f93670d6a054c319862f06b61d2c3f18463198201acaa29463066e0232747c15301be18bc2968e8f28762e7441d880f07b651fc00c801b1be550ee06f852d06b6054c747809728761af435d86310e0a439400a95d72c6550ee74780df26ce0d6c0a980970c6618bc3f1846300d6518c94bc33713393a3e06f8e8f0cd6054c3a5868d0eae1cd43328a1524f238143ac8bae9d1f054c06f86310d1a14b43a587571d1e286450a8771252e5434236529781be18cc1ad846326ce01aca31914d066e2842747c1530eae1d2c06f86310d1a14b433086a508da58bc3ac950a923f2b74559925915f1054e48f8e8f0d6e0d6c06f863328762e740a995851792199434695690e9e4a5caa6557785fa0be439955698e6a2cc43f389ab1876431459a4e8f81be50ec3328e8f0c9a114439a944196622c1c29e8b1497930f6c5e4543b9d1e247c06f868d0c9a114439a943b28821adc39a961aa883522ca3b9576a877247c353943a9d1f118c0a9491f82a6037c31884510e6a2da491795d70f16547cac28015123e3a3a9c9d2972ad13a3e35e868d0c9a2cd440e939313a1247e0a980df0c62575c91780150d7a547c5b4878b171a1a3439a93670cd60a9ca028e331661054e06f86330c5e19341ad84510e6a01ac7b09441123e2e7433587e328c60cdc4d18997146e054a48fc52d0c5e1a3439a959308da1f8c3a68337066a3a3c045891eab2718cc9b39463229a0cdca7b5463866a0a8c1d8544181be0d6c0358f610c6218bc32684510e6a518ca2083370eee265c51b82a7003a4d9caaf54418c5e1f8a06fc0df0032165c222926b2882190a935c8150c9242e43f1839d24d55496a898cd113a237e495784052a49561635a86b90029551635c85ef2a89))) (q (q (ReplayFast.packedGroup 6 0x44b456b408982a211fc06f870d043657ac18287351a4e08dc115823505622e7440a880d108e0ecc5ce955f0b32231c0444d2782a211fc06f870d060a1cd4a3783b31a4e58a616b823122ba140415854a5847250165ce88149ab72dec56f40dfab2e0c140a887351ab62ce457594a5167e10143ad86f916f62bf44e889cf1bfa37e447e80df0e3611cc23b8d7b15d62a245098ad7231b0c9c6f18d83038202d45ba4d5b860a565c39a8d1716f6356a84ec0930d52113223fc30508fe1cd4a024e938cb6196443a447f88fe2ce43ca830515d6054439a840516f627444e78df918d623f47828e931af62bac5a28a891426522c56b918d0f0e1d84a4d95ef0a42064414887730eee21f428388e10f8a0b6c14e4e9388fe0c1469ad5f1168911fe749830502a21cd4b1484a30eb611fc3f3962b135630ec69a8cd110361e2c19389ab170626b447e95eb0e1a1dcc3b8823904620a44885850107265264046807302ca0ccc078909d01a158b637d871888ff2b9c558879519261fa43ed89b313562ef461d8b8308fd58aeacb8e2b2c561fa25a9c58b16a558aeacb8d349c572b9c5588e2b15d158a674981511af61d7ab12c5e9098e178ab0dd05116f511fe5188a6915ce2ac43ca8c93048e3d4c206881d0df60d9c38f85cb0a7e11fab09c22b0e19401666796129d273a4c18287352c364ba43f38405135630ec40f9051200a2f1c1e0960c9c8f11e47238f3eac370c1457387950e6a3a5a749c7351d2558569d68deb12d9566e2c580fd2b35584e5b08beeac1b23fc4e88f3387163ccc40f560782123732af7c3c106420e2aad2c8ab2b231bf4886558b8a425892882c245220954ce0f48b94a9df0c9cad254e58b16198489f54c9ab2e207aa2fc3fb168d51669b38d3aa87354cc5da52dfa9ca0ec2929d2df2991417e6fe928692e32bfc23c8b1c860b01ac4b883050e1a57ac7ce8b9d102a0f7403985011e4e58d27cec2d72afe494c40a431b9f3a2032182c305168e25c403587350e1a086c7e38adb063608d4a2f431bac520c16acb897100d61cd4386830516722cfc37c905f0eb608ac11a8afd173a2034a2c881507ba01cc18d89970b322ed49f6868d0d4653ba82fc305167e2ce44b8806b0e1a1cd45608fc728710c164b8806b0e1a3f1c10d8735060a08ac11a8b9d101a516440a83b307ba01cc18d955f1c4b0cdc2cc87e28637165cac584fd0db2417a182c97100d61c347e395970d0a1cd43af89b12b2208bc1068b9d28b220541ee831b00e61fa42b489ab0a5e30ec27c8e250609574e7cc8abeab231c347e3823b05ae51beac88814a8bf2e7404c543995ae3ade1238eb7063e2efc8cc522f9876517a182c33507620c140bf8012a41b0cdc9064fc799d608e45ce4a8f881a22624b8c06b0e6a50e4ae98fc7151e57ac4c6859928de48bc4b894a903c24f72af5c5972b793f1e7e3922f12e252a40f0907caba70cd45cf82af2b5214042838773045e01cc3e28179295205527e3cfc70b2e54e62cc89969f8f56f4a378996951f50e40358735151e0cbc38682310fc6165c2cc93ad2c6a1f9c28086410f2a26ac49d8c3b1c4a32f2547d4390e6a2a3c917962f0a1225c41f694a903c2004ca9c4971a45e58bc284863f0c7618c4280815512e23f1a547cd8d287201ac4d58c3b0e1a2a3cade946f2ba62684b1a8b3b055e08bc280879523de01cc40f83ed24e92a3e2cb85992c6a141c3208a8f055e05543b994a90f892a3e2cb85992c6a19043f0821b0e6a25cc4b68795103e0fb454783aaaba701aca1c870d135a31acade946f2c6a574c2808507055e08bc3b991ef00e61f14a549274a8df0cdc0c0950d176a192cabf94a90a02141c039946f0021574e03595bd12e6023c04687c50ee60a9c8f7864d1a7d56f6284844f0ee2155cb1755a9973e0abc10c85070ee60c043e2559ba6ce170aaccc487089d564e2cb958b8c8a190c0bc84fd00e5557e76d8972aa4f38a45a05525846a1c32a86c181176a45341d5864b26ce45dc0d985270d1553960bc835aa96b45541d844d7a2ee135a242c485011d135e37984d70de152b638681539362054c11d546f83ba51ba83ec01120f951be0d880d0a8a315dc495494b977a252a790d4a91e4145de3319176a89717a4090861ca883021c2f45247802a400492353b193a620729c9c5bd0b8603ec30d4d8f865e162c00b8181176a03d46c78669268b08e4a8052fda29a4d9a96fc503011d499e28180149fe701c496f4d8f8c96149c49d8d0f997a0ebc17d82b298830c7c317c24715250e6643392b686b70b5c1f5431992e625b44cb945112b9054e16b83ac81bf2ce46cb8b3e80d705443a5862f02a60d6c0a8883500d6037c405866b173a506441c95b50f724c7c382874d0e9e34ac18c801b12c2499a035c35b02a2054c3179419107256d43dc8723263e037c32684510e6a3104035934908c60e62620c74d0a5a396c4b08d2b0b16192c3f1817f066a54ea4b0c597002a05fc325462f81be18bc335866502a2258403584430ce2165c0a984450c964b7400c818318be193422887350e9e4e4a4b0c0df2b3218be0a980df06b625842c5936708c601ac6208639175e0a9c3174c4181be25840a8846300d6162c9b381530c9652840c08d0e92c305443a6815301be14b432684510e6a543c23680190b2e110c32581a70d16) (ReplayFast.packedGroup 6 0x4c140a880892a4a45dc96696eb2bfe5ba43db91a52de61664b0989a0ade745dc4638642abff022498281512a4a45dc96696eb0e6a57fc2cc96f10f6e5bccb7ad61301155bce99b87e7135a40146bd909aade30224b77c1512dd157fe044930502a254948bb92cd2dd61cd432186450a02231c03981772dd21edcaff56eb82a202543da96bcadcf054489396530ebd4d2e2ab934aa93b121c9a753a1818e399432585270c894c169d0930528ee51ea9d0d3052dce02249d091a727954e863ad93052dce022439a85570aa64d243f389b3177a5baa76ec9ad136631ac5de8edca21b18643f389ab170626cc5de89ad17f228c45588adf048230340ce910c8c2f185c9d05305adce1e2ca4e8b3b260a1d6c56187350fce26cc5de824113562e0c04487b50f6e46940db8aed151a285c0a89599163a0c9c1238b8706ce1c7c20095dea93b5274982875b2dce02243db87b502a21cd43f389ad2a5a1c348858b8d2dde1664045823115ca401456856ef8fc6538c108808b047605f47f98644addb4b347f993d4a21b443443c55998b225664b1287e32002048c5b3803ca93b2ccc04481512dce1edc98287350fce26b4635870d22161ddc28096ed04725272b76c58b228e193423fcced08fe34ea8c3d1871561593e57090051599512e1678b8ca60b5b9c599815101121ed43db875f2ca65494982849f13821cd43f389ad18d6439c38682370456022c2cc817d2c9e1912982c0890b22491cb5593d50936512c98256538b165494b294e2b9c562b9c3c68ae8add72bdc58a8b2d22562cbab00d5af2c020232b74d6bf10715b9e75f8088adcb08c404556e3a6ce1c3416787729b2b36544d556dbadb620d2b70c47d08f64cd2b6fc3b513d15b763da8f5ead0b11f4b4256db86061644b55962517aa4d2c8005335864e4cd2b6cc77305a20fa2b6bc1d303ba05826cdd6251eb24b742438d9a9b2b2bb45878d9516395b565878b1d1a922b62b69d25916715b4623c96cfa4b22efc99756cd8822022c91bc599246d272e0e781a113955b2e11c936727255b261238ab0ad8f074c20956c58a4e192ab61d09b07824cdab60cd3b238a0764a4f56bfa9525af63b9910b0e195aee19b92fcad730eec47e90a293eb26ac5c189b3177a26b4123832713e95976540965d14d95ade5ce8ceaad6b0f2c18f9080a5fb18cc97e56b38e3a0d7445a56b18aee59aab57c9cb002a366ab56d2670a195aae35b81dd03b25a943254d958aee3652b54c3b52d4f0c8484056a5ac4a5102b51ca3f01195a862c58645293e170a13dc50904f55a7e5f78ad0ab3701b4acd549da93a01cab4ec6b7106127062cb89c0ad371af4a9556998822529c00a801113455a5e08f803cad2b32345725693876620248d25691854e5a245c6898cad1f06ec0f5568d93a237f4967568b87f22f8ab44c2a724195a1e17c821304c15a1623d8bc2ad074e1cb40c66f101959fe284808cacfb0fd41da83212c1959ee27c84fd094113762b684dc9e3f4cc4406496587da3c7a32fc06512ca197ab3cc1c91abd59de1578218aceb0fec17155499fd62bb277bcef72a9159ce54c8c8d15550cb643a8fe7065a2132769c3351da559c63268808acdf0cd41d7566d85f60eaab35c3211169369e3218da70c8d59a614f83a8815302a44d6429b91b20a6a6aec29b1ab9599e5ce8631294159961cd8814acc70ed4213566195c20c84566565f95ca0c84568565d8142026c53a8479096d596e2c585bcacb307bca4f565787aa08cc1978352acab2b541e08ae8aca74d9ca2c86430a021ef48e253d580364f52b28c5750c89593e3269146ac9b3234573564b991a2b7ab24cc8d120954362808b9ea6070cdca86930300214c6698c85010eed4c66197931900e5591e31a94a0ac8b0a9c5ce5643863e24c291bc3372a190ff61fe9236ac7b1ea423e8718a4434d9c91055998a125662a4ed3670b16566c07e949cac77027404f842ca0ff004483f543fac563d04a1f5639a2ba2052b1bc93b065e58ae1d583a902f25292b14c1bf0859557e1238270a94b0a9c0394069936e219c4d68c6b079e01a4404546f807200dc38e4b4b973a47ba187c30f1695218e1e88862a46f287c91b512d8212179a6c6c65b033a2022693c1cf178b06840f9447fa38a181c85a443d85361db2182c7811725036e8088b3a811302245a38b3d08fe054406d83050e1a2bbc10d80df15b62d445e28d5081b7054406d8d7b08792e0607a91c4887b022406d875b16022cf45a186f9168e296450d8a910e6a2b6c5a889ad136626ac4db8ccf11fa2ef45c188671c522e442398477060a2bbc6a8936306420ed40fe89e905be02cc4278b6f0806463206dc0891686036c0448b3d0f1a2b141828aef0ebe128c37c8b4714b22a4423f873528de0ecc8ae85111b1a26cc4db8995177a219c88d94291c523e6429a856307e62e0206dc089158a2d1c3af84a3167a2d0c37c878d14b2286c548847f0e6a2b6c5a889b3136e26545de8867223638a45c8851b0a6a1dfc182946f15de53a41d9936306423fb4893843d13d20fcc2b180db1621037eb1494a4811311fc0a8830501be57ac386808916722bac3ca8d270eb608ac11a8afd132e0ac45ce85990a0220544068073108e06bc0d28b7b238a19144e88b0d0d1a1a8c4a787271635349e5608aeb28de2dec1fa962913ae)) (q (ReplayFast.packedGroup 6 0x369aad5c5ef260955e63078cf4aa5725ec99754bd841a00fa982c591260a178aa46c58b0cc2180403585bca72b006409253478bea164447d93058bc2021c3fb479f96161e7c5884d939bfa37e46c9515395da2bfcb688ac29da322cc3ef8bbd1d5e364e627891e99f733ec6ce44d99062136441a4d3585ae1c3234ed05d265d13669a591a68207040c26c8b3f0d3a52223fbc643268e192a34ec1030112479c59844d982a2040c5758b3909b21c3406f8ad7076a1a744d48ac08d3b1c34a92822b173a4f544cb82b10b321404a6b44d982062d14af8810309b2165c2cc899702a2584a26cc1510206022426c87b50f6e41f434e92cd0c8a190c0be81730a02265c6cd80728d3b02240818151168a13643da87b720fa34d459c87f70d3a57c23fbc103168a0224b55883510921fdc36f88fb03ae57c4325875b010d34d6b2995f089b3040c0448d35259a2df432286430a02136269ac1511a6a594c0818b4516723b4434e4d35820634d234ecb0d163615dc3268aeb077620244e1894f1d4e2a245288a130eb62bf434e847908a6115c2e88d9d1b2635ec56b4d93815a15dc1dd8809137a0c8407288b50dfa364a768c08910625ba442491771ebe571483e4e65973a18d4a0d4e2ba59a570c322456b822e03748a944d9ab56580483e44bfa02e2c6a081c103260a054426c856b2bfe12fc6cd8b9d1c563b4411895ed0f8138ae081930502a213642b584bf1b362e742cb932700de5beca5e86469b3708bc386456b89b2040c0448151107215ac30b85970e1a08c4a9594990825185e9da8b9c8ad7022426c883907da162c08193050b22054439a87e7135a26ac4db8ccf10ce15ac30b88150766366c7cc96b08c2f16642cb8b9d0e1a086c11794c72932022c9ca456b89b2022408193050b221cd441c83ed02a21d6cb52856b264e0594037948f08991366081930509b257fc30b96eb0c89185e30b875f0112040c982815109b257fcb7b878b0e6a2e7433786712af24ed471587ef25d226b44d989ab136e333c5de8b8310ce57f436e96f91cca589437c948cac4b2e0cb358c0d0b020fbcb124e6595a61be473256b1957a2afc37c8ab5156e5ac45575579abfe5bc2865c3132af1185e081930502a21cd43ad96ff0c8a05948658616adff5a9408156fb8aa6143226cc10301121364b7d56fda38a327e64f8814adf7191441c93112dd75bac3f156f9966e496455f5327902a1c3416b83e29b373e6455846179af6185a68acb1917662a9a30bc4d707de15ae3f38d151366135c47f8bbd1bc6525226cc10302a22e749da808902064c148f38d9b2d4a19ac338866f06ee1d7c0a880891072523c2b684d90ad6192c6e7850c89b3022441c801927421434250864b0c2e3c5c0ec932703ea13640ae56a5973a0544a924d9b9b36432e322864329825a926cdc0892dd23bd4337867121961d7ca478d9aa19720c44058b9d046a432ab7bc66b2d4112fe2cc8597298e12fab7ad1a710695bc69a58d9aadd7583c40a4d7d87de35f2b12cb0916065bacb1250cb973a3bd4b7490caac4b2c2451c8a7117c62c0a732cacb181a2b326cdd6251b3617ec7328124add711f471456e9ad563bd2b73c0930032140c0c1864aaaf3598c56854d7902a1914a62c2d7034a01ca982c103260a0544386821b01be1cd43f789b31912461c4d58b83135a333c6a89578a30f2b9c5588313230d4e5684d8d51266d4c16081873502a254943868b9d27aa086c11b822b102a1f9c1f189ad034a333c3228599120a35444b94bf1884e10a416e81b917e14bb6a199638a197329c2095031a196203a18bc11916dd040e0818317206251ea886d11b157d40c618b810318cd3b462cc87e10aa6531c323823129ad319e9fa832d8ef63b44ab24317811205449828103206257fc976878b0eb61cd418b8a1714aa2a3459d8aed15fe2d045878c670df238d458e89ad136626ac2c8934b130a2ef48d3877d1c5211bc23985e926921fdc27386450eda4b743bf829903120cb218bc103206257fc9828151221a1f842cc8317046e4e54a6b95ed0c8e154c3e043178b2e584c18b510d82a2040c3ad8735221a5312b27c5570aa6113c047510d8112040c81895ff0fc64c143ad934b234e443479e55ff812602443e050318eb6040c98280890e6a40c459d8b410f1a1be457f883118ce38d458e89b30b222ef438c846f0bd23d6436f85f72b33429432254c589ae35ec3f389ad13662ef48029494a72b4ed48bb52ed8cc25a82818c151011220c441c903125da165c2cc96f4a5db07640a893050c8a54948bb5031a91e335481887e108260beca4c822b043140c63ad9305011205441f681030e6a1f8c88684d71af640c2886d10d0cce1b7c74c8f59010e192a886c6430c8a021cb5280cd298a3d62818cd15272a0eec47f89c3101240c4a4d44d795ce2b745708c6715d1051645c81ea820757fc20d80892de21edc3c593052bfe1d7cb6e96e702a21cd4acc92ed221a165c2cc808b0e1a08c42cb859901161edc3c587350e1a086c885822f0eee45dc280864100e607b426b882b0fde0f940f189ad136606d4667899501a6040c0a286ef25d215741a0911b155d44363f196f3063a0ae438682cf042208e45c6808b02fa1fbc32289ad0c9a593c3f789b3132a26b463591410f0a2024b2683bb22194bb600a92ecabff) (q (ReplayFast.packedGroup 6 0x282c5248a812e695ce6b9b899a978b1bcc5e28646ae6f040c41f87f90c16025c41883032dd61c1c384950f2b395cd65698b3d2e162a92b99c7070e12543c86357319d2a4172b97d2e916062b844ff8a75147a2b3458f83bb07de5b941718a9f1bfa183c93d972d86e6200ab85c3f52e155ca697497292e572b7c5778ac725a22a62b94c3bb29ea0fbc2bb97291b0a23c4667899f1a7a2b52b94ca97155a279c5128a5d154e49a693482e2a9eb27ec5388a3916222b2c1f78a9d022653d2796c78b0fad266e599899b1659376e7e2915a9337376c57248d791ae266a6edcddb0206315ca2b4ddb95ca376c08183bb25d22c545688af707de11e439c87091e5a086c3e98cd2ae4324c437c8b2eae0f37f449886f92df15aae38487072a1e5836aeb959da2161dda796c70904362fbc79688e89bb72b94081959d2e0e376c5838aa3162a2cd42bb83bb07de5aac6c283270df237f4b068b2eae0f1844b87559d95ca376c0818d892b3a1844533559d960e53f6551965f0776281c5228a7d15a25c1c59a50e786e243e26edcae5020653f45838ddb13725c84ace806721ce5c9e1b99456ae4b5c7419c57238ef65be2b90cd310ada153496b559d89c613948ac855725af523c41c4ddb960e53f408186110fea439c96b87e10b32165c6ed8c57011e0234045959ca5af040c36392d7298a5bb4b4f87e3282e0ccc7ad8029007e02349e3959d87765672a62c6c702065c5cb9094c506663a640d3971b0c855c86322864b1fe6149c345824b03620d54199971ba9be1c1ab8bd5ff107252dc38350e787de0eecb8b94770b2e1664b8d92e907160a44b908839245a1edc873810301161c241159456ae4320ac3b9571787de5c5ab8fc7e32e3b08443845717ae364ba41dd838d02ca5c5ab8dc8ff1bfa2c54b8ccd8515455c5e97483bb0c3e1914325864d0a4e1a2c8a38189138626f44e48ea7184a219c1c5838d15a22c545d3857712621be437e930d17e15c561b990f8a9fb040c3fd8835106240ecb75830308260764a7e97152d3f5bb4a7154fd86ea53f4322864d228e1c244e1821b11ce5a7ab8ac5990b2e341c04554fd8b32165c68c808a9b9f191432585270a1a53f46e757138b225c462fa85e325e220fc8b8570f86e21ffaa7ac32729e95c363078a66ae170eec19096e4ae131bd437681ad03a207cab83c3f52dc901ee1e1807b07195bbe193915724b151062c885f9248e07640ee94410c95405e80b89d0add324c417154f5a9ea0b8ab72c0e321fb43f417156ab864e256447892ceac2b15dcb09ccd11eee273aa62d3ef06aa0d5ca1e94c4aaa70b5c0394f839f0633429f7c0c10346040297bc5fd14cd2a4e18e87dd17760d52081ca9302064fbc6b8810327de2a4c41d880f02a24bdaa7ec0190b325bec325533190764cc46b853ef82062a4c0178a9302061d5c0a88fd3260a1fc4407880d25ef34d45ce4fd38eb255343ab875902a21cd4af5947f165a364eacb8b2f0df2364c4e88fd2a5cb0ed45ee4fd99b122b9a44dc89b0b453ae64208f1e9527040c5498b3b02a21d6475c8abd15a62b9c1e090051fb146de1898cd29d732a4c59d901102062a4c75c87572c260544b7787b5093e270438682312c293ae654996ab15a62a4c59e8ae702063a263ac80809527040cb7287592aa6040c54996e502a23a24b78858b0eb21f8c97291b70fe220d475c8ae4a36f162c2de85c126ce030c386822f06713ae6b60864d27de1c32744c1030eae2a4cb0987590e6a3ae404b883f07da20c43c58e8915da2bfc5618b1d08f2091c8db871e9d13040c54996e51d7220fcb7581030eae584c04b883f10620c0c3c5875902a21cd43da92f715ba4cdc74481d30c1e14aa97bc759012e20fc41887b525ee0c0c3ab841303a61c3410d89b10eee140407f86f30c9a2db297bcac7224a2aba75cd6e502061d64b749552934f269c9434a9382061d5c75c95ab1d72040c3ab93472dca4ba40818eb90eb21d5c0a887351b124bdca5c8ab115ba4c1412385fd15322d845494eb982061d640a896e51d725bc4aa64eb982061d64b7294ff2dca040c3ac87570e6a525c8b594fd0f2a5c1c0408ab115ba091c75c57078aee2b1c56d9051155e2b244f78a2d14ca0eec7f583f51a6e11e44e889cf1d2a1e1c3c2865b129e37e449888fd10f2174412086fb071a02d44294999933212da82ed05d189d46361f7918caaa3554457656138b22584c08157058b22191432180872a315c0e3ca8b48ab8f024cae356d5adaa2aaab80c25f06021dca6c9cdf91b261b72b75d6eb10691376020808f09b95bfeacb878d16855bc62c586610c0216f2b72c1032dca2bb43ac8ac302a21cd4189824724b223d46448b6104d55b96b5581032dca51dc04b883f2dd720c4a4791a6adcb5aac081875702a25ba49a38097107e20c43db87b5093e270420994e30e1a1664b7256e982061d64a2b8ae4a92f525c56f56ab82061d6439a96ab2c065aac081875918cd5b4637696b18a8e148c07f56ab82a257aaadec591260a56f4a7187e30bfa505c2b985e89d132b84a388ab1153211e41238d651d121c7ab52c3311bb558961b8860f01ee07c4a1555eb8e1a57ac11c82310562141cb1294991bd60232b12c7c52d79584e98287f1106a136441896ab23820c0c92342d385a60b541ac4da780de01c428086632de6) (ReplayFast.packedGroup 6 0x240445a89bd12620ed459c8a511512284c30f8c8d143e14843bd87872916216c43a88af11b259f4aee973b08fa150c92b8721210e56cc102939cae77323429083212e760714b9ec3f31bc55776190857712b225343ef8901203a421caee573b8d3e25a44b78b9310ba0fc41e1573981ca1692b72c3cb2dc94a7e3c3929e9c8f1cf47234187802e061a5d5c31f17555bf630b96fc9733164c5cc4967866e259aad0c66b2b414efe3a493bea127125484954cd8e7653329d9c57927653ef66b78fbcad971ebc8bc8cdb10621b04b654c9999323b5c40657378f5e20fc41886b110660784b65d4a91cf550d61b28119022e50d26f9d3871be527d639f89f4aa9f162cb65530383024c0a389c0370e25137601484dca6e30c84aa74187a6e2061a6dac6991b695c8611b908ca0ab11f482a4b99892a2e6270ac5531c29343e1978d0eab435684b074cc58e9233129e0c1b1278150ae87c942aa6bf091c9af430b86760c2a242d4c7090957662dd95d8a95f0cd4a5754298df250a2b89c01b267d4d2635b9348adff0c7c6c14faf9f7a3eba77bc7e11ded5a8e3db96a2ad031c44b7f545da8ba2ed2ad9c3212b6556ee2f595ba9ec73d8c96653158b124c5299cc58b26714a8e1be92a2acb71a8cb89560f8cd6596aa13c6ad284d4e9e19893a6a653025499452a98b764aa21cec39d2c1d57260e795c8a6430cbc990529b839e4a6a939c44524e5594604e809f085d572e4cd8b30a9fb1e5c5b747a38f46093ca414d4b9a96451a6c9c0af273935c697489309337266c01781031336364c97a8d71020653065728ff70e12086c5bd89d111ce51066a88ad0a02f0c8480b52f581be1c226b8cd711669364e08192f51b2616442fe85e30bc253f49824ffb87ea2dec7fd8de29b27266ca208841165a4bd4a6090e70206266c6b894411082530459a8709046e5cd46c9547f967a51fc39d8ac4a983266ca20884115ca35c4a20899b10822cd4acb92a316f627444e788e71bfa23f4a608ad3076a0c2c9438e2314430b9451054c1a88235c44cd8841166a565c5bd89cf11fa4a8c97495cb29822c6456686f91bc625640b29650a98351044cd88411ae22cd4acb8b7b13a24ba458385772e414bd6ae5899b2d02164432286432982178c97a85e8ad03266ca20884115ca266ca208841162a35c44cd944110824a8cb4094b113a237f4b8c5681963e2cf45568b4320721be4b4056ed9606361454e5681864e455c6c255cbab96266c5ce81032c0708e4384501796f6405c58a55cb93362e74a2088411ae2040c7a594e92c4636247ec8ac7156256f639d8eb6a9fb122cade5441933620344cd8103288135c64cd8103107635c4a20c66f19f94d1e19f966b11c545beb408cfc9e1f3c3c581499b933616448b785f52882572c9a35441933616448b785f50bc6040c3f180c92e4945be8b7899b0b2253f4a2087f5260a572e77b87e2ab7b34e43fb5441a2de53f41b7899b02061fe42fc94412b7a572c59d97352c05572ea7e899b02061fe42fc94412b7a45bc1b78c66ab7b56f44cd54419062136441a91c10f6e5102a7ed16f13365bb459994fd0fea4c12a7ed5cb1336040c3fc85fd29f9572e4cd96ed2b961362a7ed4fd160d5bb64cd8591020617e42f185e1090e1f8c38480c9042250eaaded6ed2e0a34acade57358e721cec559516fa2de040c42287faad3f496456154c5a4b22aea8b7d16f1336040c3ff85fd0b225314b4f96ed0fc615cca0b88f8a2df266c08187ff0bfa2c1c8b78b3329fb53f4572516f9666266c0818b070ffe17f470697050c9a572c57292e90776451c4e188e722de2b42b96cd3d1545572e2c881032dda1f8c3848211067203340648855093623e28b7c33f01c6519a6c3c73b1bdd21962c18d868cbf2194726451dab96147432f4bab81c62eaa69ccec30e0d266e081899b1a722bb459d8b1d22de5cdc5a4970316f627446fe97299b0a49645558ac30c1e2462b86c421158545be69c8b1d13362bb456c83b506422c3c2bb8b3b14aa5cdc1f7856b1692552418589d113ae239c49888671ce248244254e7d8c1e5cb269cc99b1a725cdc0818e7d15ce2bbc3ca83fb103e27446fe8df918ae2ac4819c73b17db091c5f68dee9cfb040c4cd8d392e6e5c3462b916b080a40cc55e8327150e242448396b9187639f2819c327206616642cb8795080a0eec5bd89d710ce1c24213823122dd40ce2028795077640cab86c99128e6555680895132b2e2dec4e8832718ae5c1aa8dc60f06e2200a934c0e31d4e239c6478fb3068934e6b9c899b25d249a469c89f314d22b9c518947115de2b1c1fd951a9a730eec081970d1a7227fc53a8a3d159a2c7c1f79554ae1b0eec5058a4915022b4c59e961f2aab0b8ca7ac8e725df3e847114d3987764ba4081861f1a7215dca7a89ef145a299456d879513522dec69b8aaf13a21e143c3864d0cb624c438492cd10ea1bec37e822b25de25caa7ac61f1a7215dc1dd92e90206376e6ed94f4a0672dec69b89cf0c9a23f481954f5a9ea0fd4040970d13cf279c5128a5d2a370b8c6fe89310e264a1aa7ad5552e1a2ab269cc3bb13f629c451c8b1115960fbc3ca8d3905c614844738787077d49a6974973929ea27cc5348ae7146251c45778ac715d20fec93454f5ae72546c4cd939902065c34a7a551baa3645aaa7ad72929ea))))) (q (q (q (ReplayFast.packedGroup 6 0x37f43ed86a50d524a8c989836b14ea27fc58e93cf191a0eec50f83c305b619643df838a86d71a343538cd113a2253c6fe86f90fb21a9439394972aaa5ca4951868d19a2273c4e8894f1bfa0daaaaac7570eb2247a1b5c8fd18d61f6c3ec868d191a0eecb5c864d071a1f1413d962f0e12059431d8501047208c4039808d01e20ccc06881090baa1c541b5549795f62d043ab9554a66357aca87962e9f07266c346911519a227446fe93131f06496487c8ab6a6272c3cb7694970c1e31a288ac99b0d4e4452934c60b137144568b590f98eb2315a411c99b0d4e1a94354868d13de29945698acb21362b6c16d83f521f21f6c37c86fd005e2b6482883bb056a208c3c386590cb6273c43a88fd11b2445287cc99b0d4e2b6c566868d15963e0e2bb8f82a04f08dc7e9cd0719153e7e06f92f51e3305443864ec1973a1912645c28f05160bcc1304bd18c622f445ce465f9662197c5964a19a10e3b9232fcae50cbe1be43ed87d913361a342be8f1915a228647e992f51686322c4e88ec12e0d28664cd8a190d1a1be43ed92a3166a2cbc5998cd12d72273a78ccad12662266c35e86bb0d1a2c5458386f90fb62cbca968b3307de1edcb5c90f911e25c626dcd6b911e1197e5968ae50afa2c1c32f899b0d1a36e45668b1f19a227446fe92591d822ada6dcc57d160e197c4cd868d1b723e7c59a4db98afa266c583865f1b723b067e98c569b7315dc3468adb25d236e26edc6110eae200a32fc65f10763c7c5684dd986de3c626b9cbc317212e9e6d28a939bbe361232fc99b0d1a197a390cbf918d625646ec8a928cbf2ccc32f8b150aee0c9c760847915ed197e39095830cbe28be8928ab68cbf439c32f4721962a2b4400186110cbf15dc6b98aa28afb01ec390857d0d4e2d1c0448aeb06422c3458d857716721a341da865f0df21bec37e8b3f174e1994b55827b101a28bc36a86d9010259f42718ea711ce012c8348aa8974f2d1c1fa83b5064229445448a13168a0ad466885210cb627444e788e711fa0f0c8d0465fac262d1a2becb3100f71c84346865f0d4e15f43ed807b15ce1bec37e802f15da2bbc56f8a6913e628c43ca881d13a2273c4738c6b0796287c69f878713cf14848d04801aa1e1d6438343438c16409a03dc02f0fb61a9c35286a90d1a187c03d834314162a047ab8b3d16760b6cb0f82b51042196432d89cf11fa0f0caf787bf90fa238416043438c3e1a3435387d90d4a1be41a187bf01021d64383950f2c5e2c644428afa8f7f01ec58f8a5914362a445a48b010e4e2e9c4a68c6b143d0f9660787268687187c34686a700f60cec1f287db0fb21a94354860b1bb6334404089d10eba239c3df86db0da21b641a183b51a7a2aac1b9931286870f04383870908ce456422e821b046a08ac271834300e600a4069817703691efe3ae833b10024a8c3df972f16391efe3df83c124d2279a6edcb1f16920ed43ab8ddaa9831b6c95d4d718e2646622bec7210cbe1a9c346857d16122c5c5739615167915f6390865f0d4e1a342be94711ae14bbeb2189d09ae32bbc19d8795103a35c44e8457d8cbe00bc2be501786ea200a2bec7210cbe1a9c346857c912f044c54d457d8642187c03d889714ea2c7c4ff8a3d163a0ad41fa83b50cb2196c66889d1139e239c49888fd0afa15ec2cf83c307160d0c43c81ff10a524ce69e8aac912f15dc1909727078224cc45a8959126a238c4e78727112e1d5c977489799a22c0203dc32114e227ec5888b0f076a0ad41fa8cd10a42273c47e807a8cbf1c8444b8b2d0cbe1f6434694c1202e2b82ab2c70922161dcaa60c65f0676362459a87592981197e35e86bb0cbe1be441d952d165e1edca5488328cbf2c1c35e86bb0d1a2b9458a861f0cbe54b459986f90fb62cbc3db90f9a8ae0dcc1f790f92d722bdc4a687268cbf2ccc58a8a45140e29f45518ba70cb6197a3dfc7bf1555225e44b8b2caa97352455654c39b4a2ab2a40c011002a5cb244bc89715c9405e577879514d227cc18f83fb1c3227446fe894f23da0d8c1b285cd049e0934aef4e8b90a61dfc43c4897960e225c59a8795202d225e3908b0729021a3435e88971d162c7441d83b52e76530a745c3b50aee2ccc41d903b2e765cd4b9f84791d161e2c3c688332a965592b9fc9a915654ac60088015002625d244bc721160e1a3458a8321112e1efc52e8a2507de4ac23dfc3b50f7d5cee1b98ef2ae5b004c4d15727963a58545a4548195ca1a345839481162a0c842bb8959129a1c9c57b972721f1577600c801b06715206a4083bb064222d4471972cab9721a438a85d0aa733f14647506981c6323c7d983428e43572c4cd8b3902060cec390866520d21be459f8709102a4b346428ed52a0e535c1159538a0d3572c390866513362bac58d8b0d0aee2ce46428b471eee1e5497f4c978c1a07bc378472193361c8464b8b449a87119c0394c9793362ce45758b1b161a15dc5288a891426187c5d380e50cb6350c50f4ba78dfa1bec37c8787076a0c845d38659234241a447183f5192d2e9e1da83210aee34fc4e189bd1d4e253c6128ba710a622b446e939d210e05bc0e285cea0d30ed419085772342216c43a88e311ce22bc46c884d184a32fc4e1939d210e41a492b973aa34321d48d0884c8e43266c5868aeb168a0c8458d857712b225344598bbd0fbe) (ReplayFast.packedGroup 6 0x1644a8c864aa5cb038c09f52af953a2c3c2118aca9fb316442f085e3010e5d0a658d747008118be972862f2ec24b947ec804d1bb618bc4cd86b50d1a33444e88dfd1bf2553459692af0bf21d5c3fc884525ea2b94b7c84e108de51d465844e189c61384294856ca55f18bc4cd868d19a22744972954d1bf24abcaf594e8a55f18bc972899b0d1a3344a7589d11bfa5d346ed954d1bf21ad43fa8f1f26624abaa74d74d29d21fe2a75c62f25ca266c3468cd113a255346fc95eb2ea54abea759723255d57ae0a8974d2bd55d4eba687fb29d3211497a95049fb34b94317975f1fb2439ca744fd98c5e266c3468cd113a237e4baf92e51bb61d5c873903b108a5d4c6c496231fb2533455857538d6a1c24750962f042208ec3189752aebf4b94317975f2ec345aca748f9f28fd43761b890dcaebf18bc972899b0d1a33444e88df92e9a376c2fe975f06e21ffc0a895ebabd65412bafc62f25ca5532badc1af10294b963178ddb25ca17e4001975b166a266c34692e919a22744473975d95ca2c1c5518ad1076a34f2badc75d25ed4b96317899b0d1a5d6c02792e5204f1d641b79026a5cb2b9459a8aa315a233441fa92e4aeb7376cbacc5fd2eaf0dcc7b557559b564f1aba9c2d710295d36b9a8abd0e8e2be2ba2c3fb063e380293ccb4115b22cec75b8ac28c5f49e43179632ab7b0acc1d652e78c964b9c322554187f6365eaa08d96ab0b20542979386aa4708d43874107835e041a94bcdfd26b137ce2a7864a8c5f49e46ed85910fc60c7419a83370c5e2c2458889a30f3e0fec70095690eb25d32317cddb0b221f8c19b8335063a3f1c93c92972e8a17f42fc8df329be5614346831b24d61fc45ce86330e122f2410d83ed2a462b6c59e8ac516022ab4b9a862eaa47548cb9a8b2ca9bf0cdc19a8977264225744c695bd12d937ce2fc85912e0a19bc6f9880f0fe21c1ca6f846d0c96110ca8c57459bb65d142c887e3066e0cd49358a36ae8b4a5c6ed85910fc60cdc19a8a371f8e5d14ac2831d24f219bc5ce8df30c660a7c1d683ed166a2834a3a8e00a4d749acba8c8152e9f13f49c357458b2228dc2f085e32e8a110c22481210e0e190c325866f0ce237cc78b81f5101e1fcca1552979bb616443f18759252e5d36ba4974b8e0e20542309386ae933d2c5ce574788861c1aba2c5910bc2178c2249743a14a192a93ccddb0b2224a493c57418b22178404386429c7338e4668428d85ee0a32b33c75d0ff154362c88335066e28dc13d96671bad49e66ed85910fc60c7493c88452a1a2c245658b0f16221e541e583fb1c02207cab48bdd2e762a72a86d279108a376c2c887e3063a54345968ad1140e291453e8b350f2a0fecb728e0115465ceca3a572795a62abc3ca82472e330fec700550da4f2376c2c887e3066e0cd472189a10a1238fc345817910aa58ba93cce43270e5c6440a4f9da80a5282700ce01103d390ea86850124f2531cb174ddb9bb61f9432f8e431f3a3f1cb935469846e51a2721cddb163e3e7487c8ab707f62c5c12394b10f2a1cec4e88dfd1bf2390c1b1573f976a564c4bb56b78656214ab44c119203933262bb8cc8823b03b408e80d0a9e33ae400994a722293d0619783d92d6e5a247a0808d29e15cc6a4c94f18116106290cc6bd2d99376e3f2865f1f3a376c90c8fc7065e1f8ca7c8f1984623c643845219865e3ae43f1919721f2166412f899d20b70cbc11896769a1f24ec03981791a1d376ea7887e50cbe3e747e39513108a376c82d83fb2431416e1b7905b0ff5376e42283711bb62ccca8989912b2e15dc5968b2f15ee1be41fd84790e725cc2a78cf9d0fca197c19795a929e1486659a947515464864a58572f86e25cb293cc5012bae58bc71f927909ee192c0c09634ae5b0cbc49d92a706aa08e407b8072ab530cbc11895a89f8f3f1cb94c70d00d61c22b93cb1d27323ae4b9384112dba4f3ab93ceb9245a44549e74f9d9f3a2c52b8ccb9d054e5284abf94058c720eb27cecf9d16594c4e5f483231ef946a632691a89f3b1f9432f93131f3a1e54b838b349f3b4a8c3c596811f3a1dc43b9950f054e0abc5d14f9da5461d5c384870708ba119c7ce938728094c4e98989d10fca197c67c8b3525465c1eb3e8b32add34534159569987ee0c34216531395a25a64583857726261becb215313966a29f45038dfd0aee4154989562d88f658b2b4cc7e50cbe4a8c59987e50cbe4a8cb3ec77b165e3ae4b0fd6dd2c2b47dca96561395f61d0455f55e187ee44f26b8c31f1ae2208aaefc6bd082220d2aaac31f1a79546eab48a5ea92f0feca585313863e0feca1a52a390760c6a8fbc41122293ae675c8337030247da88ac17f02aa3e0e04886bd12c25b32533c75d14cd258628489609d731edc15696a30a121de26eec40f2d31361e6fe894f23da4a1c1b295e10b99208e18f83fb2dd11efe048817f0c8a192c2938f671fe61a2c1d781b126060dac286801b05650dae28482af01150ad64cd86a70d520ad45738ac728e22b7c577868d15c21e5440e89d1129e1c9c56e87570c1637f46d28a9906e2546c36d92bb06d6012c3ed8ddd15610dae6fc8c571b0e2ac215ac99b0d4e1a9434688231d720dac59e8b3b07ea0ad4410864d13ae219c808827b2c5e14048728237150e2af21b5cf8313361a3488a86a719a2273c47e8c6b13a2)) (q (ReplayFast.packedGroup 6 0xad43ab8f6f073e18bc6ed83ea92eb0e7c15a875712ea02440948e850b320cdc0c080d1020e53aa742c091012a3be40468253045652ba5d7c335264628fa4bac2b50c5e0e7c6ed875707d625d42b286a5246e34644eac48508ba023a4bacddb0eae182c354817f246e049c0f187f90dce1bac84e954308ce59ec26d43eb87d61594352897487d71aa4b8b439f8c5e376c15a87570c1627545d78e85012a3c5c78c8019066e0604a75914d07620fac03791770a1a0e7a78ccf83066a0aa478c83a89e2f0254156919b06023c5c7c18ce9866e33a278bcf171e013e0e383845d01193c5e19a8f17295d3a1681d87570c1621045d78e850d4a3dbc4bac5070d0a25d27b7cf6f0e0e1c2422e89b129be0ea27b7c70708ba537c78cc7091e2f26c496f4e85a1364f747ab907f1c7f0fec18f8e05848e1e547004baf8d5205fcb8b81ef1eb245dc31b8baf0e0d27563ab862f0c16012c73e83731082098404892bb0db648dc095948484c34f1c130822b1e2a49b4147439f85520e7cb1f864890472c24a8d8aca900305fc5da9543213a0dac3b94713963a2c3c56c8bab15551b865da82a9053e564c046463ba79e4ac4a408f572512486c83f4565a34a4f3ca4093dd25a64a2215ac62f0fca159403dc07b05691596317863b0cca45dc2b286630c6218cc35486a50d1a528470286e110460cbc49d94eb00211b863898cd1100227444eb85212612201c4738dfd10ce0c7c1fd91f5250e388c0fe84292c76308c95b8221032e4f5a31dc62f1c7e1594354868d0dc2013c31d94fb1c0a565c86289d1129e37e44ea90272e9a1b742bb95e9110a533a4eace05297e53ec4009309100e2752702d0391f3518ee721863b065e56a4b1b87e329321062370c62f1c7e1594354868d0c1e1b84bab80512e9a381438990c51d0a33d41b894c09d0b27446fc94950ef647d455f4e3f90825a0c40846e18c5e1594354802f1c865cbc31dc63b0fc6340471f83370a121b8231dc5970b3218f431d86e117b247e40aa4a6380e22e8a4bad2cd176a58d2411c7130c5e1934331866722ee1b944009309167a2c7c81c8b0116861ce4a2946e584721b92400cf1725951c4e58e8b3b16922bfc88a8b408dc325cc4d189a112ea007c018896d003a00ec4c687390f2a11e42bb83fb10461c4c7544685a94245da2b2c6e10c5e15948bb8e8508321a14a4c822f29651a16317856514c63a143268ddb0fc60cbc1d186851002192a78bc9d1139e37e463595809d0b18bc2b291770c9a298c6ed86370fc60cbc34287591e951a16a8992790c833e0caab45658c5e376c53186e1176a3c5c2ba856507da190420c94b3046208acba6958f2b2e49e440f89d10ef637f459b8a0f149a2a146b88ad48c83165c2ba93ad12ee25d400e898d2d023dbc23c87391d29159678b8597093a1f845da8a630d0a1b843178ddb2546528c0bc86411e320ea415182a900e6004c2b28e849e33165c78c83eb06b601c487254a38c8e0ec4a878fe8a30b1ce46cb4f1794c63404a9a864502f2190c5da86e10c5e04ac951850309fa1f8c07f8707065e1d648c28f1700a207cc307815f0fe61bb2951c97712ea25b400e898d222b11e439c954094c718bc6ed8a6322ee591ca5082a72afe340428385090ee648dc04687c494c718bc5da92cd14c644543209634a22b18bc53187e11c864b3423686e1222a52a420c5171a45610a288ac1552c6e45345d14a63a59a2ed4aad86451a021f8c1d38a629f0726f461d92ca9eb305fc88a954299c70c7c8ea46e18c5e376c0bf80931f063d64b9186e107da074c9518ce32b2e207c4e889cf1bf231acab69705294642748b8852323091b860bf9237024e078c37095430c8a4274a8784fd0fc2022cba9cfe907615c8e04980910f8a584451f8e2501155c3658e8b3b15fe5c345555717ac2205fc91b815501155846048809312c13d663178ddb1f0605fc0498f592546338cacb961107da074c40f89d1139e37e4635956d2e0a4454a5157058c9a198c33391771a7e202472d8101292a0ecc197823906b158466ed817f246e049c0f181ed2c221f842cb83b1229a022c8bb8073041e3cecaa156118c8a1f8c373832f23a54a8e3ac91711e9645da8b8d5432a1e1c1a7acc09301221f147218f5903da4c5c0394f83812618bc30781ef1eb25d5c0288f832dae07741b8815b278204145da86631cb53e0e317860f012607bc295817f1bb648dc0f18f830fc245348bb9611222b1bbc291909c9f07183cbab80510c8a192c3f186672a1e0cbc08287070fe6058a7acc09301221f1472180ff0dde4c5c8bb4ddb90820c6a317cddb0b2218bc35b899b1f0617e47ac85e30916121c8b8883b222a400420792371a025a7a88ac093176e104488a95fe9f0f024c3df4f839f06376c31786b713364a8cb828ff32e4521562c887e3245a0e8c42a4f839bb618bc35b899b0b223404951875925ee3f640278f831f0e025413093c70fea5a742a9855726613e1e35b8591248e103c77a88351ca20bdc7c34f839a02024c7c197168f3f1e7c5845743941e29345428b94ae47164468087e3065e08ec384815117455a7e020803d0bd159b656c831f15b2381c55555eb88da1c1aa62d4c515c95466b4f8aeca9d759b41d754e98bc6178408f84871a0228da93ccb3b15862bfc3a092789dff28dc0928efea663) (q (ReplayFast.packedGroup 6 0x531c04a8f191ede190c8bb8f4b04b512ee588954b163d0d6e083874b202e0cd431a810706b612ec709809102fe1f0c1d782130e5912ee19a820d041e1cb496f83a886b7429c0838591202e006c31a909d09321594305801b002e376c0838baf0e121c1c117835b097645dc0d586eea14f340480bc1070e9618d40838f87213a259c6584f678f1e2bea31ac1070e9615947b390a7020e376c80b92d503a6164400d80171eb2182c5cf87090e0e18d410686ef09761cba80bd717202d429e6808f67820e1d2c2b28ddb020e3d9c0838f872c2213540454f67a5aa429a4b3c18112ce2ed2226cf67089a3d960378f64a4db4a1c5684f83a3ea207a72dcff30d160acc0d9920c8f7f0a8c1d745658aca51943df4967ad8a396a3dfc1070e9615944b3833500363e0c08392d5108a1efc2c887f924da4b7c84e872d093212f4106870aa4db041c96a817f01220cd415783af24da1ddc42281070b22140449d87fb0ff2006c00b8f5920760dd45eb82550456132414447bf92521efa4b3c1070e963e0c2b2810725aa4b4c84e89671f0f165c2cc803e92cf05fc08389291f0e192c2248966a5a705fcb08808b0b324b4a96ac63b19aa2f5439652d3820e24a4322864b1ece149c284868b007e06c419b94eb26053e0e083874b0aca041c7c183350fc64b4c96f872d19aa05fc96a52df86061f0a96ac1070aca3e0c19a87e325a6084c1d793870cde1b92969d34d1cca20527c1ce251f06165cb984f839c4a4b4c3f183a30c964b5414284491f060c0c17f8732a5ab0e846eb8773011647e2969c03f0b2e1f8c1d1864b1bae112484e52a3824e49e60fc81e2807f00fc020872ea4373ba403951ef802a004cb4f51158626269a853d2372e2e493c00a801300823e7284ec72f0e560c043e150458ea6095c3975017947e1ecc0094f9da7ca578a7cdc4892e253e0e3e194d09e8f1e3c5854dd9a08a2cd25e5c72d04b2084c853936897731cccaf18213214d137e5da86432a6a010401492d509bd27563379387173a0a9c7ce435f93aa1f84a1f8501102a0d7c32349d58fc62f2c40a463b8e5e3944395439f8ea612645eb839e8acb041c3a585650b2234043f183372d3e4fa4397872b26625c4c12b85530a121f0a2b2c1070e9618ec42292370aca025478c8f6f17723e9c4ea4bb9820e1d2c3fd8c190c2a3d1c1b8973b1ece2ee22b2c1070e9618ec42287fb246e2f1481d856506ea0cbc3f18597175e3ba4b1b4baf8e961c2411882848acb18ec4228107246e2f1481d874b1bb22ebc7b385650e121c1c115845d0509159691b97171e021594046848908ba27025d7d237020e1d2c5d786e502fe159414182571a02190c397844901192ebe91b9717259a15945d7808c978b041c3a58c190c2a5cec7ac870708c22f127acc4990dd61c2231dc1070e9618ec78c8f6f012a390c7ac8f469edf154c2a7872a9eb319bc9c38bb89e8f2ed43218597297a1c2278cc72d0aae1cba721d40d2e92531c5da86430a0e5c6a31dc1070e9618ec6fd8f191f8e390a78cc74b1bba2e74383863708ba259c3f14e8593362052721c31b0e12377440589b1280a1dda6fdd7491bbb2054383899b88ce4e1a31dc1070e9618ec4cd81070e9619bc687c707178b11b4a6a971293372ed438487072e965354375d4bd0e5d1b963238f47089918ee083874b281a5d245da974b073f126401f872e820f041c317883f06860e7c083862f0d4e266c04b8411081e20fc418965b0a3a013c813863b0aa615345e294610cc6199c8bb85990dc914761b88be4873f18bc08386a71336376c04b8411107e20c4b2d839f0c1e14742a9854d178a45dca308597298e34ac6cd451d8822103c1f6909b1bba46949e78f6f25110e7e3538ddb012e103c41f88310ff21d640a8825f06d615343769177073e531c1178ed2873f154c680864b0302593a1b5c411081e0fb484d8f57234a1bac83f42b58a921bd2083c62f00f61a8c4cd8591125218bc03d86a31336164435192f11a02041c24384d50081041e2c88d010d46376c97885f52e82021c32691772942192c0c0943b08861c1c3ac9377104501ee31787e500f6041c28e836b056a1d5c687436b8c5e52a4abf839f263210648bb859906d6550a28ec107056a14746fd4d0f8e121c1c118823908ce343a6fdc7570c5e376c19787e31a0e53e2411cb3b16922b0c5a092cb1bf6533228ece432c6d05060a086ee873f52a4abf841922ee1aa48f74107873e0fb43178ddb020e0fac400851d299227446fe882320224c243bd9473141e29345428d7090032cf456d8ac50dd70f2c1898247134d1476a548e430a390fae59d8b4915b22b0cb81831f048e3802083c62f1bb60ad43ab839f07da182c30f86eb07d620047c18f190c9a3d6420c812905f60a0c74283370302483408380d09eb31aa40e98f589f072c4458f8adb155a3dbe1e58baa9e33532478bd567139d20061cf94a910010a0e0488095293208ac14148019c8618bc1cf851d8832024c3e286a92afe45dc40043eb963a285c5a48a8d15b22aac1f5838f07920f1c4788bf90a3a5b52375c60b00960dccb6b8419012a1baa4bac01500261c4e00893d28dd7182c3ae804b1cfa0dcc95986eb25750fae1fd8712873f18bc15a860b0eae376c1cf8975009a405c1f5809525661b8c36c8bb51e310fae4ba862f1bb6) (ReplayFast.packedGroup 6 0x1fdc28692e700de4b724b0c01d0d6e4eac24a84970bde162c680896112ce28da1cfc01d0b160e7c3d7896128761aec35e94051cf65354abb8772a8771ebca0c92b31ec6126492f872b29260bfca685405873e258400e858b0fc61ebc35d86bd13ca2ebc73d85c32b5a030cb3f4961803a162c3f187af1a023ae419b96dd13f20cb44b0439f803a162c3a587e3280a1c1c231943725664b9ca6a9175019a1cbc048839f144550de35d86bd22e950162c5801d1a131f8c3a58d01066e34229d6c32f2a020f5416783aea6ef112439552b38f724b5a094c58b00320cdc0c096cd02522ed42db80d083eb07d495d4d099a1200fa8acd15909c10cb635d86bd0029007600e883b107e0cb45994ce38796338a916d6dd2a5947ae5ba8868865b007441f832d107659f2866c0d323d536e6069864d0b7d31461fc913d22c107d60fa81a9035a16fa2b6c7b72b5d0cb66dc832d020618243ff8373003a20ec2b6883f2b063144aa84db9865a040c6dc8b552b5536e600e883b107e2ccc6dc832d02062d52728c3ef266d36e600e883f165a2c545728aa315ee11e46c281130e7223d447b8dfd177a24d44858eeb0f96295a633c17d2e49289e4fe858b0d8e523c24f89cd144d20be00c801b0672393a146d7551ca20a32196c01d10761aec35e8829065a20bc2b6860915b25d5caa84c518c122cb4572975728ad20be2b686090b1620bc3f189e50b7e03bcad7833896a703bc2e0482f8c125d5c633456d8c120dc45a9806b0ffd0cb600e883f10762ccc2c5801d107e1adc414832d0fc60c7458a8ae5154636141f78db8865b1aec35b868d003a20ec41f832d0eb22d54a5f801d107e51da196c04d065a162c3028757219a4acc334856c86d71814001401d905e3144aef8eb9245a31442c58d011d72577c1b593d326320fb4a98883124421e2c3da93ad1eae004494492b1002a491c84d801d02261ce41c788f511ee2ef449a8f3e905f31442c5882f106a20c408187b70ff2104c0ec86450b6a1c1a417cc510d761af4353882f10661edca96482f8d7a3144417928b08254c161b78ef286d7314498295df1d720dac916c097245a54b21b5d37718a24c1418d940510621ed41b554058d760daa9bbc58b12524c166b78c51280a4c14a1b810318a220bc9bb54378ff21fec3048374a6ef162c9bb86090ff20544b7185bca6ef0dd43fd81512d7d4c166b7930518a24ddca0253059fbe1adc41885ef2db64c12a02c835106648b435e87b7234a3d5c83f9125266d4dde2c58c510d8e501430287f902061af4417841305f64ddc2de85bf16d25362a02d48f0b163144363849f139a27f4513d4e3144d4dde318877498370c7c60d4c518b16314435d88351062154ca309376a7a718248c553ad86de595a9bbcc510d765baa9b4cd6f286d306e1b28c1b27cd4cc648187dd08413146998858b0cc25bc43538c50a66335bcb195323a50a0eb298cc6052ccd4c0e2c5927123890cb6a5d832d297d4b4e35d8cd8a5470044009953c982b1d5c60a526b920611e43ec8d64920711e4123811312064cba90cc7b3252545d624c863aa2e71c24383823b00e211b2849c8410ff13c2656e87471561396e7b784490c7538963d987788e27192c32181a72dcd113608382850e26024c35e841102fe577ca0c8097107648dc5e5801b066a1f8c1d583b10b22113410983d72546277424c8cab8e961cba5e5c17f08221af40488093243232c42cb832f0c8a11347f995bc978b0044a9d4713820e1d2c3894baf8036004c24c87bb14851c4e14287130d76041c5dc8baf0022103c80b8ce893bb0dc44ee4bb9866a004ca5387bb17952ebe14287130d76041c01f97470c752846207939693831eec04684890e551c4e1ce8285020e204c4e0874b0e25270608382851026005c2cc8181176a004432587b90a0e13e472b8e5a9027103c98f4713820e1c4c5d780128e270a14083803f0e264b5498f80148e271ee4249872a873b0a140839737107e1a9c04b8cd91bb6103ca5391a5002a1c4a1adc09101160cdc65842f78aaa1564395428586b6041c7848e25050a006c19a87e31d4218f45e2809103c205543e18bcb22e62ee2142c2f71c4a0d6c14285970b22376c5084285820e0bdc7128f0906b60a140bf81e10116204c3a5839c90272754655439d85ee3c2414281071c4a022c04887c3213a1cb4224825b2e9242e2142c1070fc638941ad89c1050a376c18d86cb0fe25432142c10706b638943f182852a220e7436593e9212655dc4098bc9075a2e748ba938690273894319926a873b21043328813270e0e748bac4fd0c91270601f92c30c762104332844910260e7432442f79e120d6c08382f70fc2165c2c8863d13822f1404881e10762055410987c322e92f1600982a907624b5418187510932290a4e0c2f7020e1d2c7c342f79a02041c3a58f0906b6041c17b88450fc60cdc01f92c30d722f14244845d13824272961c6cb27d218ea658d6e907610bde0838f0906b61aa431d92d505ee405c6748cb0a14f183cbab42f78d52547c008803e85e70bdc179872ca02f0be417e872c9e130d6c08380951e1215542ac872b0ea6405c51187e2a02f025404987e1298e18f49614e13963e2b6c1c78aac8acb18dc8bb435b820e1d2c2b2810706b62ebe7d38f188acb159431ac74b020d15962b2810706b6)))) (q (q (ReplayFast.packedGroup 6 0x2bdc335858b2b5a471c2288b2d1dc71cf43f389b3124659744d68ccf25d257f458a8dc98e7a1f9c4d58cbf13662ef449184791dc6443c6a284af224202dc08c87d90a7237222b8c66b0d7a162c75c94391a020cb41a587e2818f031c015858b0ae2198432180872b7615c49b4801d291615c49b4802b28aa4ef4015857120f653948558b37141e2a1458c8aa70e7a2d444d989ab177a2e0c65f8f3f88f2044c6b290651e7e1f643ee85830f2e1c745d991eb87f22dd283dc57120f600ac8558b37141e2a1458c8afb15aa1cf45a883cb063e26b44d989ab13d2333c5de8b83197e034c8f6914b0c0634545538e470226418c3cb906523d542ae3bd907b8ae24da401594548ae315c400e8b309ebf212426c4d4b8c9a352c59945718ae219acb194edd95a6378c5734da3a9b22b6236bd0ab29b115c6015858b018e190c04386450dae15c42c580c70c8600746d188491dba3d7caf994b708253d7e01580c71dba3b9e08187069dbb368c00e85710b16031c3218645176a05fc93394f70026154c75f4da38ae2162c06386430056368c08187072b6a3b0c04984131071373e39b8dce9d3301cc40a82d70e11368e06385710b161914321802b176a05fc93394a31b46511493383a9270e13e47ab93cf2562004cb2046d78dae5d025b3c40f107115c604a80c7005600742b889e590925bd44184571812a15c42c580c70c863b0c0488645005600748e396a10182515c046870d0e0e08ac3af4973920a5aa44b9463f866a004c15494a70751031e00e86b70056031c326866b0c7e522c76e87ea8c7f031c31993670d7618fca5394628c7f00ac35b86bb093e031c3188f8d0cd61af4a7b943b0021135e5058a8126a62cea0a8cad307822cea063c58b0056031c26b815108c6509431f971f29ed18fe06687e289af007401586b70d4e031c31f948a818f00743538b31003a1adc35380c72b42186c4f2846b2c72007435b86a7018e568430d89e5284a059401588150766135c5b38bbd13661f9c5a88dcf8e862be25b3d495064241ec3f549e58b164e4c8e280f9264d031e015801d018e522c4f281512006118c23594251e4e05e403994f7146708bc38449e5803a031c01586b70d4e18fe2c593930fd626cc5de956d2d6a5252063c6a714661adc00e858b1ade20b468080c72006118c793899c818f162c8e285bd0c3603bca2b95852946023431f8cb0805700ac06389e50d6e2d9c3308bc496cf50642c58b7d0c8a5b040ec806b25a927963d786b710263d7c5db8e7a818f00ac35b858b018e1ee43dd89e516ce373c8e887070fee16d42f14dcf8056031c3dc87bb13ca1adc5b393670b1601ac39193490c724ed46e74b678b161f8c32186452b6a2d9c06696a127d258624f2c58b0fc61adc68083372d3e118c383874f297d031e01580c7003a5a744f294531dea162c35b86430c8a537cb6081d91cf601ac7b749e5818e1adc00e8ebf0cd627926f9c6b72565031e35b858b2a6e120cadd80c703ae125c24a8bdb00824b74a538ef493cb162c35b86450c8600744098bb502fe499cb4f94bb00261ee475f402b8b1600ac4f286610d4e120c5be92cd2832076424c8cd524bd279601589e5178a00ac92989e528323d8c3d7858b16fa5b0424c806b0e552796015858b0fc61ebc35d86bd13ca4c0c70884992bc601ac06191c4978b1ebc418801d28a529be773925e8057162c5e2802b14de19848e8864294df37cc2c587e300562f14929801d286e4744321864b0cda033474c87070126118ca6a8a6f14461cba8e8cf6f1a7137ce0158bc524a600742c5866b0c8653e47b78ec294df29bc045402b978a494c00e858b0e9e1f8c035802b0cda19a433586611be61ee433093670b161f8c386954f045e373c06683389be70074a1b858b1072474451196af1d3237cc399402b80d6162c3f18bc524a600743218645019a5a848e285bd02e62d9c04584fd00e6533c30193b5005553e62c5864527265a840b99326a9bf162c321809501223b0cb5051d181260764973864b003611248e854378f763afa9b4c83d1add2f165e29302a5271eec94953038e0e118ca1b4bc5803a1a9c35d86bd175e494c39a93030c9a19ac9b48bc5003a1a9c39a93030c9a19ac92986bb0d7a2ebc2c587e326d2023419994c196621fbc4d68c6b2af62cca9b4c46329162ccc3f389ad18d655ecaa7870ca6071aec35e8baf26060cb4008897729821aec35e882926d14c0e3dd86bb0d7a2ebc3539253003a162c3f194df09324c0caf154df8b16533aa6ccde315d94c0e06180cd2605533e00c846327260ce2929d2530f5e3ae4a608f5f2832104473d54c18d761af473d549381ea4eb2a1dc40f2d760232929d43b003a162ca4988131a021d3c3f1833724a619ac3308ebf0f7253dca5fc58b0fc60cbc6808463002a10440bf94aca4a7162c3f1832f066e204c00e95350c8a47142de925302fe05e41d1802b002a20d4301884929771f8ca51c3350695524e2c586bb0d7a2ebc3f1833729260cb41a5953aa927162c3f18337003a1a9c35e86bb175e28cc2079397011a514c231884928af2054ba79584a8a719ac424543b8b161c1ca02c4631a021f8c19b803e92c30f2c4f4439f84ae4ffa00ec39f1ce600721cfc01d0b160e7c35b8bdf2756125c24a896125ba1ebc3f194190192433c20b95aea5bb) (ReplayFast.packedGroup 6 0x10440bf914c83eb0cb40fa801d06fe2cfa0fac01d065a07d418c866b29150c6600e802b08d21aec2c591c52b5a0c6400c850d0906522a18cc02b0d760c620fac01d065a2cfc0fa837f932e52220fac01d065a3b1c207802b08d2162c4b492fd066e131c0fa93f0865b00ac234837f0c9a4d9c33584cb04720cb438787350fce26b463582bd16650cb6319866926ce00ac19793ad29260f54a7585b70659132e265801d06fe19ac326802b08d21fac4d68c6b0e0e55ec3ad874d08350cb635e86bb065a004c26e44cb86fe19ac9b3802b08d21af435d858b09964a8c207829f19d24fc4263c631005611a4207896f0e0e131c7c644cb86fe19ac35e86bb254607d601584690b16181c2e086310d7a1adc00e840f12de2d547c6875b0996387c0fa437f86fe58cc4cbc02b08d25bf21bfc02b08d24714069858b19da181c35b90b50c92139c4cb8a2712d20dfc56a8b4115d20c841e0908086ff369c0a886f925d22d443c689ad135626145c1876d0ef62c745558aed06fe2eca0a8c15115cd0c662c58469238a33b430390b50c92031c18c806d0a1a2d54386801b0eb608ea4b4c58b005611a48e28ced0c0e42d43248b7f132e25a26d3cc49199e36f4a244969803a21244b44b7f8d7a1aec015832d00220c642864969805611a420791e912d1289e3a691d0932f162c0158469238a33b430390b50c921aec4cb8483139b3b1428649978b1613542c5802b19da181c23491c512e74a1440a496999d225a24b7c63326ce518ca1d49698b1616f48e28607216a4c8a241ced510290c660378465018f162c2de9263238900ae4b78661005625cc4b481030632031c00e858b132e25bc06389730b1625a46d3866116fa007418c8483259a372483e496f803a0c644b48aeb005625cc08180c70b1625bc4cb864d26ce19ac5a28709043608e45b68ad6932f4b3432186450a0205cc0be80731466265a4b7c0c72dba031c00e8319005641f4933849f139a494c015897312d2040c063801d063241f43db8f490b1658043224969863225cc063801d24423ae4b6e8b7f093b47dc83e4319818e25cc24e8661259a120c015858b063225a4081896f0cc225a42c580c712e6190c28092cd16fa120c5138dc98f6e5802513c58b018e19845be8973259a4da4015801d0022004c7ab8737054125a6063858b12e6190c280953f2c6d0c660638973093a198496684830056162c18c810312d225beb79817d296d25a601589730632040c063858b093a19845be936912d21edc8d2933721361c243f5821b19e626b24b4c49d0b1625cc33086430632120ca4f914b0c064a3c015810326d2031c5be8501259a167430f8969288a1cdc3f389ad136626d46358ccf1246330cb2e9601266e426c3c3958b1c9925a6b0091a4863300744b9849d26d2031c33092cd0b162df4241802b24423ae4a2e817f29e20a9c8008f57256200ec00f877318c61cdc5a8878b279e26cc4d5847912462ef465f91211dd61c7cb168e4717860c6429b8f2b2ca51c4e0ec8838893b25cc0158ee327263d6c081849d12d2024c3894969818e25cc01581030b161b1c4b4801d248e21248e049698b1619ac7158a26893b00ac9c9849d2e425d3224ed393003a25cc7ad802b02063b8c24e922d2a5a06dc40c87e71366248cb2e945312d227dc98149698c3e25a4228954f0e1525a657283270fce26b463587871366248cb2e88fd140e291458a91171b9214dc2b0869f12d225bc4528b9310ba4a7c1e2819108020e32a29c02b018e25cc9c98f5b02064bd426b522d818e25cc9c98f5b0056040c97a8b329eb74e4c77180c712e648841ea8071065e58ac208922c8e271c1c3848ca91982118c1089411011512764b980c70056162c5be85070e2619a424e856f1eb5511657c8ad315ce05443a18fa11db54e4e01589732726511406384d70e6e1f9c4d68c6b28a6040c2c59495228e193496686430c8a14040b9817d00e652de519808aa92b4e4ca228b32a8a700ac4b98ee32726511406394530f6a135c0819337234a426c5a889ad28af333c87d5453a726511400e884912e620c2a22c02b12e6040c063858b0cd619143218a270a0205cc7159439946601ca9c9c0c712e648845bf8ee327261ed4b0a5393818e25cc9108b7f003a3afa5bfc66b16fd499e0158973018e3ae408187b701220074b4e8a271091494eae293669dc700740158973018e3ae408187b701223afc513c58b0cd65bdc23594d70e1125ce00e86a716623b8c4b9925300561aec35e801d0d6e1a9c42484d727261cf42c586c7144e0cb400882a0944f031c01587b7144e20ca929c6a70d7a1aec83d80c69dc71a9c4b9802b018e494c26b93930e7a1f9c4d68c6b1dc6499c326969516653b8e4b986b70d4e00ac063925309ae4e4c34684511dc54e4e4fb8aff14da4c0e9a98adca4cf031c35d86bd003a1a9c4b9884924a6162c93396bf1065499e3db93372d52426a26bc4d715cd494e35386bd0d7641ee75c952c92e719ac406866b0d4e007435b80c70b1615c44b9939300d64bd24b9c0c70ae219ac35386b70d1a00ac00e907b0a0225cc30d960f2206205403590ab835e3a624b9c0c700561a3435b86a7105215c483d85010a1219ac596897308a2205403587090766086c7718ac9203f1cdc76d49738cd6162c8e380ef01f201cc80f8972a0f7)) (q (ReplayFast.packedGroup 6 0x4baa27cc01d0d6e185c345868d03ea3ae432f82db09ae18fc39b87e7135a26ac27c8bf9170600e458a847d08f6326c53e933515c918fe31f8b028d1707d475c86b7003a185c32f87b70d7a1aec345873525ea1c24ad795c5169e086ca4c8b9d0fc6205418e83b311d91a2e345861712de1adc58a801d0d1a1adc16d81f51d72197c3f389ab197e29f43de8b83135a2fe464d899780725b84596496f803a1a3435b81f51d72197c27c87e68f7b51c44f98ae715c217342e78117023244f437e832918191a2e0fa8eb90d6e007430b865f05b61a345818b090c7f2d3456f8a3914e227ec1f783270fde26ac5c18cbf1b160d941268117023244f489085cd0f2e160499a461783ea185c42494a922f1185e30b81f5003a2c3435b8b1b0aee3ae457587b70d1a18fc483868b073e2b02345ceb915d61edc5e883ef1fda4bb456b463f997e2e0c58d85cd07de11bc86b925e8c2f1fac31f81f50d6e1edc75c8bd10d162b8435b89ab1706185a345c1f5135632fc3db868d21b611bc537463f803a07d4345863f0fcd1a2e39a874524322ad231fc1f517a21edc75c89ab1706007456f86b70c2f1aec1f78d8b047a497c98d827b093113e64d58cbf21b62c520fac1f5003a041c3dd86bd0d761adc3a58f9109f24b54396939704ae096441d87072932535426084bd0fc6270423390e101920334061837524e2056c0d6868a89f3007408387bb0d7a1aec35b874b0c7e18c47c841f58c2e1adc00e87bd0cbe103c27c892903e91ef635b87bd162925a66c085a28f7b1adc30b81f5003a1a343de8b4d0aee1cd439b87430e8a2be455e82370fd626ac65f95e906da012c7e947bd965e185c3de86f916591ef630b89690d1a29f43f389ab197e436c2bb85cf135a2fe464d89b3177a1ef459649698c2e00743468b090f1a25a423e847b16a229c44fd89b313562ef45c18cbf1722135453889fb12db160c3ee91eb286925a689089ab16a11ef6608847b1ae5185e30b8b308e271d3c949461783ea185c39a87bb0d7a1aec3a187450c7e4a4c55946178d6e2c540fa863d0fce26ac65f868d0f76436c2378a4329321af435d863b0e661f8c0358cd506664e5caf18849089e185c27e96388dc33b3c572463fa6361d3412c863b29321224a0b41f5966207d431f86d78e6e2cb231fc6b7162a07d4346863d0fce29f44d58cbf13662ef44d68bf91936436c80e8b2d2d0a57d231ec01d160d13565e185ce83eb07d43dd84d50c7a2b5c57583b5263608f412b8ac107de445231ec4d50f7607d400e86b70d7a1aec346874d263608f412b82590c764ba41bb87eb293227044d58b83197e3e3c3f184c1097a030c064836302be0fbca7944d583ea103c27c86bd0d761d345dc84d5138118ce5d087ea89bb1d5490241f5803a1adc34684dd03ea197c6e787e7135632fc24241f589ba1af435d87bb03ea1934319884910664b5439a94c08c671aec35b801d0ce219bc8b2863d0c662cc231ed2931a1d18ce00e86b70d7a184c34687350e9e1f9c02889ab136e32fc4338377257653cc1f78571a1962aea0fac6bb0d6e1af45d794990f7613742b8884910660fb417f873309321124324816503ea54bca4545718ae21eec35d86b70e5618c6a6a87068ae31aec35b86bd175e526426e806b264e1f8c0378339003203346cc44dd8d6e1a3400e840f09ba20a43dd86310ae22032318d4491e4a522c18f94550fd64e644d689ab0aee32fc808899f2461137620784f909aa103c41988490ae213e426e4571973a18cc5e444f98fc218f45e9949889bb212426e86490fc60cd4ba8808c89bb51e442444cb96062bc48c18b08890b2cb45838af70e4e2c52196cb071b3a2c52117c091012a4b54a0c41f583ea2d12116c32d0c95060e208883880570ddc0ae401d890a00ac234801c818f1edc3b9401d818e132c0c18bc51dce031c2658183003a19acb0f401d818e19ac00e87b71d7d060e26580c70b162df496686430c8a1404117959b170201cc0c184dd2d42022c116870c89bb05fca96418381223ae40c1422f899608bc01544cb818e137426586312dc61c343db959c89971374063858b0996566c8e295ad0a02137e9da80728997137426586bd0d7600742c584df1d8e469499b909b2d865a9a26fc0c70f6e13742c591c52b5a142435e86bb0fc6030cae644dd8d7a1aec83d80c68997031c2c5866b238e15c4ad685012c725d6c99344c781860d2a063c0c7090b449c015447f8cd658e2063c02b08d2031a0fac6d715b1031e0fa802b018e3e3c773432d8a9e11249734319abfe1c4a117c58b08fd031e0fa801d018e363c1968c47045e1214a45422f805611a419793670cd208e41ea831906fe08bca80863f002a16dc26e448583ea031c0158469065a363c197858b0c8619148e2817f090a01c41ea837f045e5ab2242c17f0f7a13e462a95932e7e02344b684df0df21e343ad8c9320fd0dfe207966882531b8490540c783ea00ac00e8469018e19aca45802b08d2162c09485c101a607d4063837f26120c7c383870d0e6a086c5fa412983ea0cb40158469018e19ac9b3801d025208bc4f24129805617b43038017025108be04a802b08d21214383822f05460cd4a2d437f865a19ac9b3802b08d22d0459d86f90f1a0dfc6498ac286ff08d48e4432d9ce600aa063c58b0c8a2ed40bc80c68633) (q (ReplayFast.packedGroup 6 0xd6c094956500d65af21afd6bf00d6559215dc32706ca045c42b8571115e05bc15d431b86360d6c0fa835f0f6a3afa1afc35f082204a4a96435f863607d49e5431b83ea0d6c691831b105627541af4d2383ea0d6c41c934d0ee6591440a4d0fa8321ebc2089354988f2d0439b948297eb265c59d4bd38efe15c643c887510a615c408b906e8d77191437287e100d65d4c658435b86b61aeca45463d8c7a24a25bfc2311f0d1aee00e835b0d762fd43f38bd3135a55cc58a84d717f23c945bf899719362a148604bf58e6e036a5e9c35b2e0d1aee1ad8849003a07d430f8831106a1e2c1f68bd3162a1aec5fa87350e861d146238a0f150a2d04674d35315d1311e09483ed0e2255c43f589ad135626dc66788fd1706219c57b877b158636141938aab1d9a012c11e8bb9278e0db456c49c1940e29f44e08b3297eb2c543f389ad17f2326c4d9899522822ccc8608ae497a70d6c42481f519b204a4aef952c97a30b3c159435b86b62cc235ec23706da0d4a1adcb2f06b6007435e8b7f960e1b5c3f389ad165a1be45bf46bd962a0d6c36b86bd06b6007430c87ef135a26cc5de89ab197e26d46618b070aee0f641978b2d14fa2834a8295f50df258b46089223046e2dd490b835301a60db492a8aa28d7b0d6c3f589b3177a1af45968ad10df2185a35ec01d16122d34a6684cb0d7a2ad25e4c039006a48cc51e435b86b62cc231ecd071f0d15c6440884d022e495a1adcbc9064e0d6c0fa8129256654b431e8bc907de1fac4d58b831d9a0d9401b8b570ae2501c3f589b710ce58ec4d68bf9162a2cbc5bf8abb235a045c37f87011fae214c1db877d10f115c63f589b710ce2f142b84bc986b62b925e2c74f2e921b940b984831d312ee61da8d51175f3fb45d0c2e507152dfe58a8ae50aee3dea5b3c3ef15d1184e01c80351b9a28f21adc1f5025200741ad83ed08220c6c4158e7b271a14c45b38b7f0c262cc25bfc929298e263e11897288c27184c1bb8b07131e2cba5bec7430e8a2aca4c7c7eb136e219c4d68bf906fa2014b1d8b7d159a27bc4c78aae96fb1fac4db88672c7626d466189ad17f201445be807d061a109c21691b10efa1dfc1d981e5102a4aec3268001172622e458a8d4903d52df63f589b710ce58ec4d58b83135a281c5228b15157649b42bb91ed063e357c11f8b6f12b2045c7374b678e9e390a4c7d1ad1f321df43bf83d28c6f034c90b4617863e30321adc61706b61d346ee863717390d6e30b85990b2e1f840fa88390f7204a47ac806b2a5a05fcba9835a8c2f07d441c87b9106a04a4680952d02fe0d6c322864b0f7a11141c4c80b0e1a0b3c1d6412983ea00740948107263e52a409481f50712164400e810701221eec226931f05fe185c418809525ba178c3f892d48713025400e8129020e1eec0fa931f05fe0244226838891db0064a4e412982522cc227ccc6b11fa23b2094c1f502521edc27c8ebe91db0eec9e446bb93f629c45878adf16160eec3f58327135a26ac03488fd17061e043c19089071904a609484f903ea50dc35d8f5f162913e60fa812909f2263c08188ec93cb52a441c498f83ea13e43db896fa5164c7a27ccb2f0fd604a44b781f513ca263c39b8ae707de13e24c7c9b3177a07d404a810301222d9c4c784f91c5211bc69c8d2289f326ac5c189ad11fa16440488095064e0d9408488f909f24b9c0b294171db913e600c84f8931f2b9c4c7831d1d412d9e4d98bbd07da20e41f7878b02061644048809515ce1be47148c9308de2ac447c85e1274204940a5814d051929be1f78ae4944f1fbc4c7c9b313562ef45c18e2906ca11bc4c749e592de16440948091012a07d400e931f0f760bfc30b92dd25ce23e42f1949f091e18749ff87e3282e5724743496f8d762c524b6d31f0f760bfc1c4412992da25bc31e81f502521aec0fa88131d72024404a8a0714fa2c5436b8b2f141a2b442c88b51063e1be44b389ad136626ac4ac9223177a2e0c2bd95f50e3211bc47c934f02122bdc1b2847723d525be0fa881316591ef65ce95928d7700742e387bd0d7625bc32f8eb9291525be00e87bd0d7625bc5838b2d16662d444d68bf9193629f44e0d35315c9265e5a086f91b2a2d424b7c7bd12db07d420793ca86bb472c1ae871c91db024404a87b71e9256bcae293d52c02526476047bd8d761ef42e3801d0cbe07d40818b2d15ca2d444d689b31356333c5de8b8311da4bd43848fc915a123b659685c7003a197c39b8ae514fa281c59789971c511ef63de8b3082530cbc1ec81288f7b1aec3de87370e861d1457c86bd15791ef60fa8b6705fa1e2c31e86bb165a103c77e8eb9165e1f9c4d98995177a15dc4d58cbf226226b45fc8c9b0df2304471386f92c5a2b44ab189590d7a0c8c1928abb001e446c49e877d0ac50dfe3f789b313562ef45c1962d266904a6094837f17391af63ad8dfa89ab11ec23e896d09a91aee04a85c70f7607d498f82ff0122204c1c4c61727350aee1db842705760e2235bd63b1cea2e4c1db84268c7f0edc5c9461780321ccc27cc59708924b8217dc74b0c7507d635e86bb2a5a0bec0fa8eb909f22b9400e81070c2e1edc55d832707de18fc54342fb83ea13e400e810705f645e441d8b328d173f5c31fd6b91211185e3a9921885f7007408387b70d7a1aec35b82ff05f64b5492f87790ea2) (ReplayFast.packedGroup 6 0x11bc141437f96822cec3c687370df2295450b8a8d163a30dc23e892d06fe2bb2496cb4116761e3437c8737003a1f9c4d98bbd0efe26b458e8b0f186e295450b861f06fa18f637c871b08f611f42bb898512b2457c46e892d1ab905f608f883d02521a9c31e8aed178a16441168b791be6059457f91a51c6a075c0be89ad11f223f49f486c707de368a5e2c11f107a007458786a70c3e2d2c58e4b99876a40548d04b4b8aee2bb43888b4114aa285c54692b3064e0fbc8d287eb181a06dc4d689ab136e1bfc3808bf9199e23f45c18cbf10ce36146c1928d235a045c5dc82bb109a224407390468c7b047c41e81290c7a08b40bf8181234a265e24b82828c7b047c41e81290c7a20ac3dc91a502fe265c2b2c11f0d4e1aec8e885650c95265e08f86a7107a46940bf874f00d61aec8bb856528c624a4a5646718626090c85b842c8c7b047c41e86a710720fb43f589ab170619c44cb831f0c7a2b624cbccf706c519c6094811f107a1a9c41c8411234a00745878b1d07da1cd43388ad9125201ac62a94c68ce31fac4d68bf9136e219c8d689ab197e2e0c4d98923199e15dc5a08a55142e2a3418f928723da48244ac823d04121bfc98d85710e662bfc237913289b3279ca444129823e1a9c094885509b219c47c24855aad63cf2338c01d023e1a9c09484d910aa289c402867089b3047c3538129144e21544f38b451676047c353801d09b2265a513c7bb1061279e8f3811e90ab04a408f86a7081e20d2094c11f107a04a4a45422d8b22047c3538645045a1b7c2f041298252047c41e89e7144e2d2c3bd8a0f150a2ba442a8b3696ef27ec5388adf169a43025a5ca270b22024404a811f0d4e2e6496e88fb0bee1fac4da8cc300021dec542935115d1289e5a08aed064e0fbc5a58b3b0e6e289a5a5caed07de16440488095023e1a9c5bc8b9915fe4b9c96e8e3502ca23e44d688fd282e368a4f3c1290b22007408f883d01221a9c2078813246e3bd43c5828308de25b45a58b0b141e29345428b3716a21cdc4d68c3718d6333c3ed86fb0dfa287c3c3892915aa0f2c4f38d3e9697047c41e86a710260244094840f246e0a0c237877b12db2d0459d87370fd230d471442838b22047c353950911f104a608f883d291604a400e811f107a0a0c338c67113fe29d45708b1d162e215639b90c08ce33c945fa87eb135a2fe464d877b06b72a146744283823e20f49dd801d023e20f40948f2506b61e2c33887eb135632fc5e489ad17f2326c5c189b3177a333c2bb8283202221545428ad50e6e0c7c8f690132c5a3c143c387850ae121563f589ad202215dc4cf831f261119c64949499046257b2141c11f107a187c094835b0f160b6c40c8a8d142e29545a08b3b28f61cdc3f586f9186e0a0c4d989ab08fa24a45de8b83197e2b6462391ed257a13521adc40f023e1a9c41c41f58aee303437d86fd0ae201fcb454129823e024404a86a7102625b208fc11f03ea007408388550f5e20c4a0c835b089a04a48b392e30ce2164432285e316ee1fc43964671803a047c226812903ea041c42a94190f5e0d6c2098f630ce21d443968b7716965a6a5bbcff3207e1dca338c01d023e07d408388550f5e1134a0c8f63025219c424c925f0e5653445a5c2130ee521561ad96328f7b42a49434671803a113495981068ae71d4c6cf4503aaea468a1c4c44909310d6e00e811f020e20ec3a5916e86372c0c56f8f0f244a5bb208fc11f1661098647e8de2823f0d6c18d81f50296215408f414ba696523c77a411f86b60c6c0fa80930b221ef447c85e1023e17ec2b98ea0823f0c6c0fa859106b61ef42f088f90252340433883890296053408f808f0a062ddca30806b0fd609844d9974d2b4d1ef62c885570a9e518477a4671892e1ee4a094389803a18747ec435b86b607d4094831b0b22197c1c491f727963d8c0ee81d911f21914a0b8d4a87130d6c0fa81290636164432f83890f7a040c3388f6303ba23e42f18f13093519c60fa812906360d6c1c487bd0206164432f801d0e123e7cb5587071d42272c22e84670422535cb4f8c670ce2048c93c49cb824246aa4e0d4c51659259e1b682868f7b07d4094831b06b60e242c8865f003a50643d78f6303ba4c4447c866f091e11b4b5f435b863616440fa81290cbe0d7c1ad93ca86bf16440ee81d9045a23e21adc12906363bd40fa87c106be164432f801d06b64b7497388f90bc6272c0be8173091e4fa430e87bd020a2f1474347bd86623a821adc12906363bd40fa87c106be164432f801d092a4d2462f85e12b6a04841ad465f802247ba1c4c59116960a9c1ed920d171a0e24780969e86bf0c6c2c8812903ea00744b3838906be47bc0bf8bcb00364b9a1c4c411294e0054b4f435f83ea04a418d8ef50f820d7c0bf88350b22191432595b525ce0e243de435fa0022f6c47c435b9f1e187218dc35b063607d400e89c10cbe04a4a0c87af06bd27563c38e93253d27064ea831b138134e6109825a93ab07d41ad831b13aa348e3da92d693ab275418d8ae106b607d419387eb135a26ac6678b831d9a08f469181031f3e1c247e48acc9a4750643d78f63273527561ad81f50636007409489d50f5e040c7cf87092d561c1c974821b08a2117423387eb2a5a26b45fc8ccf160e36bc326881529ae0ecc2cc833d011608ac93e49d58636))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x259e2e285bf08c6251e2c7898c91f323e449680fd00da06cc6488ec90aea16342c790f90dd238dc4c6492d8c022cd23d3c0fd00da1f843d384630b864cec59a48f994d60144463c0fd06e218249b281628fef1f6499846bb848e2f3a353c5791655197e4208c988c7b19e48ae457d8bc6048432f456589f2478c08344f989f20a148a8836f15b62c441b98aad15de0ed45d58565163d13e627c8b2a8acb2b6c18f8aad16220a1457783b51a7a238c5c196ff021223ec59a44f992320dcc3fc8adb063e2c4455680e3166a21045a483cb0ca2475226cc7391e7d12763a58f19273511f6b55847d0aae1c8c3e280872bad11f63b887730892021ca87874f0e1a083c4d893e90b2a505a1bfccd1196e451a1aec7e120cd0d6e356971086330f2c1899201084d0bd61e583fb1a7e0b8c8f989c885770f2c328894685070fec96782279bfa0b8a01ec5e10bca1afc36080c9007a40043db8a0483071ed43d7849a82fb1c3411c82310562149c03941298cea2b92091d44b27a9047e0de90c2823b0c4c8d89276820746c43eb85350ce1025e1729286803b047c08180970d4e20fc00e8107144e11348b392d32e6e1d2c60c91d10dca182c32586630b2e57aa081c1292dba048c08e811f0d4e04a463a8227003a20c441a87b720fa10444f381030afa2d1456b8c572be10476091811f107a2d140c18aeb02520fbc193811d0506164418c817d021223c46c14283823e048c41e8183168a0474af886a7020600742be8c5715ad0476141811f107a060c09486a72832459c971811d0b22490447d411d8246047c41e818315d62d14094832707de1ebcb5c8909150e2b0447882830d4e50648b38f6320fa2c6c6c28aa90e9e1cb411e8255250e3e1c4fc8ad706660472141c123023e20f40c18aeb064e0fbc5a2801d02521a9c04887b710725ae466a82f511e224245438ac10506040c15d8fdb06310aee5758b1b0afa361456b8aa9046e259a141c11f02521edc353896e8307048c0948eb90939048e094811f0d4e048c8dd81290246047c3538c750306089e08f86a70b223cf442a865f03ba0764113418393ce060c08f86a718ea007430f82ba844f23ec47c864b0be6021a0c1c9e70505048e09496dd0252060c30f801d023e20f414182bb063204242c8835b02460c9c1f78d8302fa23c2091c01d023e20f4141861f05760c64084835b16ee16445738b5113562e0c72f8591023e1a9c3fb850902120d941b383ed047a091c77a8ab10f6e1dbc99b88c70242075c0918a990c8a5a7c8ef86df044e4dcc563435b96762bb45a883271af90c6608f86a711f623e42f986df259a126a15dc76110320aec5bb835b064e0c621adc7eb136e219c4d58b83135a23f41ad83bb07de1e1c7668d8300d20e2c1c68205016a2fc21adcb77063327cc5188a6915c207d457342bb96762c745878a8d142e295457687370aee2d441f78327135a26cc4d589b717f223f45de8b83197e219c8d6928d06ca093c1268119022e44f486d92bd20b258b415d851f0a4214f20c1c1290306047c41e82830b22397c08f86a70b2250641f687eb13562e0c1b2810911f61b7c32294a922cd060e00e811f025220f414186a728320fb47b18319023e1a9ca0c83ed0f5e00741ad87dd064e0c7c19592e915be27cc5348ae10fd61e1c4d689ab136e01a45fc8b8310ce1e140c18b9310f2046408988b9112607ac073842d0b4e0c4c2288bfd15610d6e08f86a728323d8c1f687af0fd626ac5c18363047a4e6a18cc7af163a2c3c5468a5515da15dc19387eb135a26cc4d589b717f226545c18cbf10ce36149468d83235a08f408c925f0e5a11bc24c85cd0eaa2b0c33890590a6e446a141c11f0d4e007475c8d0f29e247dc8d29481002a40040088f570076007c018804111f24f3c0fac78703e904a609484d9167d052e0dc818b216d04a60a5812908f908b654c9555158d05f608f86a709f104a60be8129023e1a9caef822d0b223cf418c8830845b0dfc0be81292bbe0d7c969835d029507d639b87eb135632fc5c189b3177a07d44d6417d829604a40be837f06b6047c11685910d4e06040bf865f132e2cdc14185570922153c0208b511dea56e44d583ed0dbe2e0c2f181091abe1b1c56a417d829605f423ec37f06b7283c1ad435f802a0044009897682fb052c0be837f06bb2cdc00e8b0b16322d444d58cbf170626cc5de89ad0e6e2a145268a0f0f0e07d63c28c6b143e15dc43c81f522be1f6c23d835c82fb05f43dc811f0d4e20e41f68531012600740a5812906fe2c2c5078a4d150a2c642bb87eb135a26dc5fc8867235a4e341af88e515f50d7e3f589b710ce4c344d58b83172622e41af437f8ef6052a1afd63b030604640898e7524ed060e8e58d0b06d105f608f801d029604a4353861f02fa1f040c1837d29024f3c008801500263d5c00f803112ee1fac37c87370f1a26b44d98c370f0e2ef431e417d82964e6400e814b023e04a44ba841102fe264435388390f161dec3f589b3132a159435d87350e9a1d3c32686e715f644347b081e3094a581a0a5c129023e1a9c0a5817d0b223cf4418835f0633197c5ea8553288623e432585f7214905f6094814b13ce0dfc00e8b1d161e047c353861f25a620d48d284111695052e094811f0d4e20f40be837f045a0c648d2814b023e1a9c18c818112da) (ReplayFast.packedGroup 6 0x333267fccbf17062ecc08987dd06560ca489e85d0999b040c616907c97ff33340718cfe946f040c83e8013002a004402090011b5617cc2f3868d284e2fec4548f5692bb004c00a8011008236ac8764887820641f40098015002201046d587350e6e1cbc7ab487f9dae205a2cdcc050e6e15fc6a2847912561a4c7b0439d9b56497c4ba428397fe24aa081c59b27ba0fec0098011002a0104081907f05063cf47ab87950e760bc6123881f1c0227443ed8e4a8507040c83f859b27ba0fec51b93cf0e6a1d2c3ab8f57223a4ac2081c10321360054009801100520dbc3ac9754820728dc9e7859b27ba54b400a8013002200ec014801f006240040818841234a0bc418f89e70506034c94483730c1e057a178c59b27ba54b40818841234a004c008801520fe0fec8fa925d103d040e43f907f0026004400a8313146e4f3c2cd93dd2a5a00ec01883fb063e497417892890c1e1fe439a839d14f615fc348923523e23e944e889d313ae04644a7899510ce040c2e6439d8022004c00a952d10fe166c9ee925d05e24a2430787f9291a0e74040890490ff0cec2cd93dd2a5a004c00880150052400492e82f125120dcc9e9860f29090bc618f859b27ba0fec51b93cf2a5a005400980110076007c0188113071e0a0c47b8dfd134224d44e8923b16f60bc46ed89048b3754b451b93cf002a004c008801d107e29ec43f86010c1e182c4d1859b2512221c18f82bb134234b44ae9039256228dc9e7857f0e7211e495f835f18a31d6450296aa92bb4ac451b93cf0afe004c0088015008241fc3a382fb1eae11e495f835f101e1f8c8898776910f54b443f860b2562183c9448013002a004451b93cf107e010484d888720fe408417d8f56910f004c0088015005215cc813487faa5a20fc00a8013002231444ae87590ff109860b481e707e61a4c0888261110d0356190857f02d6043406a906310fe23aa628c013002200547f98f570e7628dc9e78313003a29ec2bf952d107e00ec00f824718a2044c08b8119251233d484d907b250e0fb41fb8833106a1e2c3468e69227a1bf410e86ba9cd339a438f507b946e4f3c08c80130022005439d801d14f620fc01d801f006223d447b8bbd126a30141a192b108f24cbc37d8f6098a33fcc7ab82470026004400a873b146e4f3c189801d14f615fca96883f0076007c62889350ba2173c3468693208e23d46fe8995121620d441883ed0f1610b43eb81e52285411e1b3836906560ca4af04c51848e235447b826b06ce0da410087db06560fdc6284fa5a4761a447d248858afe1a4444250399eae3fce0088013002a010417d4a37946e17d4a964a378026005400880412002179c51b86ad2a5928de0098011002a4f7492e80412002179c3468e19207200540088013146e164453d80412002179c36485751fe6268c84991a50ca2337a81cd3dd0022004c00a925d008240042f3868d1c3227446fc87350e961d647ab907f048e37bc3ed8e02a0434cc43ec84209fff0c7c1414ddf848e0c7c089926b1bbe21a27f9c5ef1fe5279e1fd831f13cd3fce2c48a369fcb0fec1e591149fb70fb49434fd981f207c40ad4fd38cea16fa7cfc5ff0cea33b22c0c5810dfe25627bdc5c10a5a3b227b1c1090d1a35f2659c5f319653d8608b8bc30e3e1c743cc8ffe9ebf180c8334f5ba51a0c9c57645df8bbe077c31d4f4b8bde0dc446380fb231d3cfe2478e0f21b2153484e4f3d9f224cf43974f2b8a5a0d64aba85bb0d053c6e58f8aad174e2bba789c1ad03e53bd606980fb0b4a2c42776c05b0b7d055e0d981569dcf06cc38681578a5a11140ab80729dc729e400e8a909dbb002c05793b3052a14ec27a4ecd8b1227f436387e3125228dc231817d06b93b1e7c8849521421d2c72a820d04ea45ca760c60122953afe03686869d7337f47214e93852e0e2a31fc3b90c7d39ee577844d165539be995877098fb31f44a64e4395463614572403f8b2e166401f82551f2938de78d92ce86130c242164e2b9b4a253c4e892349bf72c542bb8b069be740e400e8d949bbb0ebc1d481d923f137265818b111e1e2c1491d8c0f103d36566ca8967160536f64e78cf89b4f0fec8a84da39b1655bc1b44d9f94122c4a6cccf0f06d136564b38eec9b1f33e44e88dfd1ad5360e35785f50bc5343e18f8d0e9b03091c23b87970e3d35f666883fb1a3d35ce56d8e9d169135764838c3b121637f46688fe326b1352e3ac85ef0b12352c23584631aba3b243848235045601cc0798a3698cf319c9a14d5d9e963b626a5c7591fc2548c76c4d0f876a40846aa4cf7a9d61062674ccd1252e274265bce8315a11efe19a87be993317bc2c48fe517bd319e04981df19824eaa05fc5890b824fc405f801917be536c2f24b538c12163c5a94c359bf2253c6fe84d8931b19342df85bd01de03e42358463287226325facb3d048e21a25f8c60121252f6e1068f94979f0cdca514bcb84360d125e2c47308ee2dca5a5d2db16652816420929893f31c044ac49e7879643f24cbc7530ff514367b7850c92ef109c21483092a6525be58890390b4d25b63f0844e8d8b1b1400e86ca8113007404449678af215dc589492d803204aa47cc54d0ab21bd23d3c7a70c0a11a481e8a010462251a3d3c0fd00da1e9c49688f906b208c44b38ed92676251c5008705108a1fe24a3c58d128d)) (q (ReplayFast.packedGroup 6 0x7c7ab8ccd27ba3e743a68029134254b4018cc85107a19d476b8679101e11b469a4029803e3d5c00a8ccd27ba004400980410739007e081907d005241fc39f80a727ba1fbc4d58b83187626cc5de8013002a0044020803b003e00c4800824707f637841b491990fb60cac6688401103e1c7434685cb03921eac9e78b6f0bce213c23992b10be654b2200ccef0f5214fc38f428b907a321431e880e814f54b41458013002a004405389a1070320f494c428b802a00440098905020641f401494ef20fd029e081907d005241fc39f8013002a004405389a30fce26ac5c189ad12ae31ac5fc801d14f615e401d801f0062194490792131aa60664165851f17260a2c48282471b160e0488093b30a76189a145c013002a004405389a3003a29ec081907d005241fc39f87e7135a31ac9098bf9241e066432882cb003e00ec2bc8d530a3e21d41f3885110f2244c4d98bbd12ae00c41be91cf086a457c22c899f1b0213d2053c28b234a029c0148103002a10041d984030796086c84d932126f1100e014907f048e040c83e87eb1366322439f9188880300a483f810320fa1fac4db8867135632fc00e8a7b0e7e005400980110076007c018900118fe19544ce865718c64f3c602835f0f0e3e643cc90f710e9029e00a801100262414081907d0fd6007453d802920fe00ec00f80312002029c4d58b83048e362c2008403064e32fc60295a513e90d7e4d58b83048e26cc5de873f0e361f6c1b38363038e1bec38f8241197e32247238113022e44f44268ff122090a2e014907f020641f439f87ef13662ef41458fbd299a0d7a150c05b0fc509265fc8dc48053004c00a8011008236ac8768f57020641f43f58029002600540088249134633347f993dc814f39449e7402993562e0c0148515250e093c6af8cbf135a333c6358ccd27ba00540098011063e09244d1801d14f600ec00f803123da30144408bc3014e3f44a9689a106be20f47de402980260054008909b0492268c66693dd005226849d2828b907a54b2014cdab00260054008804121da3d5c84d82370492268c081907d0076007c40287eb136626ac5de8b83197e00a439a875b05424ac49908a772512136465493ce805326dc43389ab1706426c11b8013002a004412489a30a2a33349ee803b0052007c8008dab05160a241b68307251210b40f3952d18c64f3c0898cff049e0da2124cccd27ba004c00a8011003a29ec1248651134254b415cc64d1909092600a8011002611544828327199a4f7400e8a7b020641f412485790a2a00ec00f80310fd626b44d58bf912ae25645c185a30c4e18944ae84391b16139c2898f5704121be47c0835f05720ac222ac10320fa33349ee801d14f615e422a831f10fd115622a810320fa33349ee801d14f615e443fcdf50fd6034c4d68c6b002a4c8484d8237242e5a4c1ac4455820641f422a8d4d234911566968805199a4f741be810320fa092400e8a7b0af2145400a8013002200ec00f803112ea404c5a88887135a26dc6a9895712b2219c31284390dfa482428990392341092600980150022392c4d08ccd27ba007453d8579020641f428a803b003e37d43f589ad13562fe45c185a30492241420992b9064e362c0e480ad12b2257421c8f5716ea1a3c6ed93ce8493040c83e87eb136e219c4d58b83135a33349ee801d14f615e46fa851506fa11542148427032606fc1888ccd27ba007453d857917f2168c4ab8515002a004c008803b003e00c443f824910ea21e44288881239e3c8c21a915e90ff33349ee801d14f615e400a8013002200ec00f868f0a764f3c8e7952d115e28dc42d8457256111561be8013002a004472589a108aa33349ee801d14f615e4081907d1bea06643f589ad17f2168c4d58b831c96145400a8013002200ec00f80312072115c12492b10d1e4f3c51b952c88ab0ecc66693dd057254b441e887e849315e45fc85a312ae1154289862b239e02bc0e288ad1972214c5b7915f04920d8a81ccdf503321fac4d68bf90b4626ac5c1803b003e00c41e98875063e4a1c8158959041210e44264e4b999a4f7400e8a7b0af2040c83e80150026004401d801f00621fac4d68bf918d6255c90785a3143e323440482cb0a3e21d443c885107ce473c21a853b22be13d43b189588a2b33349ee801d14f6040c83e80150026004401d801f00620fb472591a50fd626b45fc8c6b12ae14544d185790ca2484c50f8d4d2c92168c1d983cd2136147c65e887507ee0fe40b28881052a14ec9d94515999a4f7428a8ff3a79e4004728cc632a59392e66693dd0a2a4f3c1f68ddba75254b2626c31f16c514561f68ccd27ba007400a8013002214544d08c4d1ca2426c0088ca1030a069c6754c4d87ee0fe46268d2d92ba3d5a626cccd27ba00540098011063e040c83e801d14f615fc01d801f00621fac4d689ab12b22e0c65f86fb0dfa30145b7884f022e572a4bac103189a41f228ace5107da0fdc1fc8975020641f466693dd0fd626ac65f89ad12ae333c635801d14f615fc00980150022010401d801f006236ac92f8f57180a2204053909b1a5a0ecc1e683cf197a21d40b286550a2a18aa696c01100260054081907d199a4f7400e8a7b0fd626b4635803b003e202432b865520ad029e01d801f1a7e0c7c1e586570caa029c19e4ccd87f6004c00a801124ba) (ReplayFast.packedGroup 6 0x404406525595b62a5c5678ac7159a1a445d350d18bf21d4424790d10ab2177a391c83f0d5a20c439185e6a4a70ecc9559212a49b14ac03781ad25f1081e37e8959040e1c72923cab11faa2afa515cafb14564792795c70d2e523caa8d5c33123554906a5093170aa649ca281c83b008217d43ab8502a34b09d4384516fa2de469291bc83b207548ce0898fa4a46317d4201522d8ffe1fec2fa88449c1f28fc87b44e18bf21d5c707848f21421534270402d805a1c32912c34908c21c3290fc9530c494836b068f6f24e5482e63d86c69f5b20347d6880ea40b09d48764bbf977e2ec2900c33123ef0ccc04551f39dae32128f7c3130d753cae7958814a3d7007441e8682a1573174406880f005a06cc0be40f181e2022a358c6b1215547a638387fb06ea409479e9173092653528f3cd0721ed47761b8860f21c1472641d8835106657fc2ac86c4a0ff41fc40651c5ad1a207a64ec74706260eec1fa8c9d196946ee87b8928a3570cbc19982b1088a022a8d2c80f101a06cc03982d71dce43928d1c7772c1a26c49c386811029463e3a596ab0e12007c9c38707102a543c34090c6a3071d4c97b516f901a459e5f0852d219142ae3598010931b0cdc045494780363e52079c0f306761c1c2358947169245943359103215620524a3c7090436251c5779167155a26345b6516795de0f04384821b01e62b145aa8b0106420cf44748c89258103ce4a38aef0e0e1c242358463043608d41158073011603cc2df864d0cfe2db45a44947928e34642c5833b22cb1c1c384960d1362457e93985530ee545668a8858b128e455e1578707221a49cc5cf51519a021f8c383833708c6022a8a1cf190c621cba89dc01b002e52f43928708a23b43dc3f150979216270c9868a1f212d445e19783aea22b0c9c8ab8d8aa21b1dcc2a987769c8b1ec472250fda5de334287bc5950b26022a86bc60906e203ec0af4d33892e0bdc9d544a1892a505a0fbc61100961d74a428d33003207dc04984a109c1432e4209248a1871fd427c4085866e02127fcc36f108a3bca340c44d0d02007c7fc8ad0a1533bc40274ff9960e1934226868120fe20ec7b88b210af25d6455180e3166a3fe449f85a49ee31134340801f1ee22b4284dc3af0752076420c4f71960e0df4226864d20fe1a0441d8d951ee142263ac87089ee33a8c5228a0716422c5459a8d7d063e47c47fc83fb1a0a334408c81170412238c4e7901312ae0a54312816d08823dc283fc44d0d021d641ce4a8b866a2a2a83dccdb20f641f6208840f002141ee66d8835272e415e3608010a0872a94553831f23b940e62d280e32e762a8a7fcc3fb18762e0c40f92870f161e5411e932516593fce3008e2b0b7e419c7f8c0f301153f3e18f8e069f3b01bc7b2924d07553d5e59e8ac524b22bba7a0d4751ba130ce7a08b351ff21d2c596874704c637e46fe9475186637ba7a0c74b0e8e0c4c59682631bf237f4673824713825414135832f0fc6086c2c985952d46022c12f96769e4f15e490785a311ca038406b921e9e470abcb374f138df63f3a146d3c701220a324c4c9891689394612c8a470e59392e24a8e478bc21aac2efc5e50bbe1782715d33b278538860e886ee9bb735dc6d5c7090e0e08e423580729aef03f433b85be9a6b2ab43c78aa69a5b1d3431dc2f70c7533fe3d88cef8f66004242ac651162518763968f190f85165e2cc85970115023e2f485e3091e1872046c57f10a9022e045808f011a0042666c5c50b86162430d4ccb962232863288d4c97032c443288b2a94f71a445944a378c9e21d24facae71b0a2a924e3c5ff19d9268e3c5872f134308f4700499da27643a24bacf130dd92576106825a928303ec482c6031fa5221e91a887f981e48ea42ac691199648d23d5c84f208610cc2d347a9803a1dcc3b8933300e24caa371c64321721b54961463d806a00dc434453f91b6213c0b5939c8a771d6c5aa45158afe4172289c0110d6246ea281d29927521ab442a948f2d8e14aa22ac7471912248c6e88c390969019e3ab89bb08d2305403384e50dc6271c2e24403907e1fe2200c7090e0e09d42da852d1aed0e764068707020314b467e40a78f9610ba020c5f5212500a6a4788330ab220d200fc0410e2200a462e883b1082007c19783d928d2029c0268101073a53ac65e88150fc6006406283550fe61fd420c870701264564695439d865e00a406787e282030cbc0428028808300a4197808500824df462e40418082029e0148c5d065e0f642c780f51c420d5411c87f51db216fa020c3d9065e007c62e8841107600ec7518b35014e0d549f78cbd07da0102053c3d9065e007c62e8841107600a401d8ea3166a51a400c80170fe62cb40208f3d07da505c0678ca0807700a400c801718ba20ec142803b176a3c9c5c08f41200501066ca8b211c562a8a014cceb18ba20ec420801f065e0f6401d926100523b6416783531e561fcc38740298a06083c1678029008206c41aa87f325921c1a020c10100e60d5429687f30e0d00ee3358284803f0f64407832f07b20dc41aa80f7253a1134076801f06a6083c167883b00760244159802900e633ac296809309fe1dc43e2894121c100ee197818529d6106465e4029811e02340458102803f0cbc1ec93911df900567ca844b0e5d004e35688548023004400980150082))) (q (q (ReplayFast.packedGroup 6 0x2cac5a48651079634fc4e1874b29e93bee2c4859116122ceca168b3d06321ab441f83ed10692f962fe872388061ab441f8be50e46336c0a3852a85eb0c7c17a48f38b1216445688b2d063e23cc5a58b33079634fc4e1874b11ce3bec38448f3805a2aec56885fd0b2a164c87b87e106261d2c60c84c70e1220ec10d94bd041e2cd47408f1904fe4b7c6c483b307522b9213fc31f07f6334a0bec95711e500b60168ad1005a16242c8857515462c1c5908af701c62f645998f1515761d1c0be8709043632d44678bf9207105f605f802d15ee2aec3a3827f02f93c5601685910b122c1c5908aa301c62f644a48b3282fb1d2c0be4bd9a5b6168469f45dd967a0ebe0408ae6805b17d48c7875917b21aac357827f0bba00b41d745dd97b21aac35785dd05f50ebe13f873500221a342c485910b2643dc3f085750bb20ebc23ec5910b2a43dc75b93db02aa4d8478043af8bb20aa41d78219240e52cc78a43af8bb2086ca89882319a211f44e889cf1bfa31ac4ab8f9d07660ebc0b286270ca20f2c5654f9d9046544c90994492a362c225ecc5f504fe16242c885950b2643dc3f085751f86468c1ba87fd108217647ce85e7010e126c2a48093012a155ca32825f17b2493410c94b5213549364d882a3240e0eac94d818524c61bba903cf6521c93e7609281dd28623e7496251a38eb217d48c7d0f70ffe34641ba50cfaa922cea7e1c5f521ee1d2c3ff940d06e925d67e188f90a9a25d2863cfc3209b074c2954ba9a09a194c5d4889e9a8f16442ca859321ee1f841578b9f0ee64434043850b0f8a0c0c7ce85e68bb353fca5c90c70bb2451c4e189bd1d4e30ec6a38adb2c362b1a863ca97155a41160408a989f8714ac92681f28bb319445018a4114f22b3c595970b15c509fe2c485910b2615d42ec827f218e3f0c2fa80130d5a4d5c971948f28413f0e2ec8fc30b121644596857521ee09fc8639045294e47044a48eff15a141162c485d90b223f0c2ba827f218e3eb27e1c5d904fe16242c88b2d07da15d48228fc2a18f20ec41f8fc3107e2cb441d83ed208b2b446fe88e71d4e2d2c18f8d5f0c7a2ec482283cb1c460cfc69f80ad126227244258867240d41165558d47161d339639a8d192e6909fe2ec85890b2216542ba827f01261afc092883510724f1441d883f0aae179c3f88ce51f872d2c4e18ad11a7e2cca672cb2d1d4e2cbc37c8ce515562b648228b0e99cb590c984427f8bb216242c885950b2643dc24d827f106a20e441d883f169633942f38109024a4294aff81551666451c4e18dfd15a25bfc5724ce5907e20ec3f88b4b16662b447d085d78796339213fd0f70fc2175c36080111f8620cc3fc87fd148e09fc1ba4fc38d5a16242c886c1107620a45a58eb716664c244c891d715453bfe55d944d165d3adead790f68dd71ed43db80108bb338542ca859306ea1d2c87087090bb21baa70ad40d21ed31061ba90e0979f0dd48bd447d95422c8c5828af5159e310455c402da1ee1624016859308fa21048ec880f0cf2545476b402dad4a08c43f9802c94772ad45858c6f161128765578c6f15a911f63a58735017e25240becb2d165e2b4459a8eb7157502fe4a484c70e9602fc083817d22de20ec3f88841143a11f487b85930b2a28eca87870d136244343b9850b0f8a01bc2938091060606140aa93269477164c87b90c9173e34746958482943b021c8648fc30ee111f62f085e503be287451d86c882fb02fc263801f215620ec3f987f108fa5a9487b87e30bc217941999290817f131c3a585ef0b123ef43f1883b179e3f8405f8a01003e05f25e7c74b08c6326406490cf042e04943bb877301223852263c94900821c2477f90a90bde16243ff87e3068e08442638bcf22064592854c7070e125aaca87801f218d3bfe383870908c6118422296ab003e468a243c593003600642fc84870bc217940ef8efe9293352c3ac8041160e352c3ac8041010a041c4a48579164125264a4875900824bdc87c8aa315a2411607190399f8a169a4a4c75900824bdc87c8949070a2a8c7d08fcf15a131b6568831f2eba31b43704bd78eb23462475c75925ee409c1b790a8810b23ac0428bd7281a022a612c25517f52f5e4758c45003e352c3ac804125ee006c2c984950e5643443979045184a2f5a622c83b20f530968c7846114c52f5e94787c301262692475c75925ee01046a588eb0e5e3e448228bd7047a43dc86896ab280e4a3c97485e91d8a022ca0893b7252d23ae94e87591d024bdc247878b1a961c2411b80412d564ba45838aa315ca5d745378ad1165e038c47188eb076a30ec6128c4507160e34149829920722dec59a503995ee291453e8a07003a20ec59085792072169c32784531f014a766a58759092a1c2411b940d21ee022c97b8041047a09d44cb883b0fc6021418e9297a52e333cbae529791e2466459a528fa7f25482946c33327d24cfa897c4ef26fd31d68bc8c7503c244bc3624fad901e3b547d6528b964615e45845289957215e455a49038fba1f642bf8af515722a844818b22a50b2c7c2bf8b2aa4fb2b3c2bc8aca9e1b2ba47868aa6a4f30fd45715271a46a2b32935cabf156651ac55b40d181a2022a4e6c6490c8a15444e65267906607844185263834e49d41d5821705654986577832115b51a9e3538b10a4bb2c5c3488b228203) (ReplayFast.packedGroup 6 0x34c9074e05957238145914efb9b2a2ca4ac68aab23862c7272dc3fb1691394655e8fd715cd296e52d85e09c77272406988672856049e0f2842e8197032c0934897abd2173c6a288969bff19dc7f94ba795ca2a8c5d38b14945f2c7458b8a2f15c1144e41f8cf70822103c28942198462086267bc83f106a20cc3db86b093fb27f4727808a83db1bbc3fa86f2834306840f68cf69bd70cbc15782311e0252cc84d4d6fa5822ab26a3d42d1611348659d95191bfe433a672cea10d8e47da636c84520492d4e90c8b5282ef05dc0454c178a6a1c7a5e5c22b2ba12e768228a9681e703cc56d4b8b8aee32924c6c33513192dfe1d98bca96a700443d88d20939b5054a0949a38682169c5f4906a92e726cc4d5835f177a2e0c65f935f265e04643ec87db2b22416479a88aa87cb1a441f29234918f0424434459988f215fc37c899f2a550cce2c6867d1db2506c152910d0a1504ae07d83710c1201444638e3b21ae07444b9859902560ccc23591632aa60d5a2ccc5890b3238724b9d0d706e2182471d81d116a6423c09547cf81a6338a113c227250d1c3e3138625031a10d45c546e59bfe2ec2371c3fb21151b2e60c973b0e9640ec3048cdd23d23e9c8a1463590761fe22ccc3710bfa4ad47a586e71c75143617183cb1e9d1276263803a890734fc4f3864d20e90ce600d84951e790a3e3a88285891e268c66b421583c24b520eac3fb15b50336304837323c502168688cd6807f0cc4946403b807e2e74042803b020e1d2cb014085807e199401d8107003a0a14aa687532e9100fe8ec808503aa00ec083801d050a00fc2c891830e961f8c86e95dd0e1208448b9403f810a00ec083821503aa1d4c01f801d050a501c28687e30672033424189cc842b0074042803b020e0a143a58ae51b120dc478f8d0721c23e1c99f8deb282e112424986e283ab00ec083801d050a2774b8a954c834747945974085810a166401d81070fc60334324864520063ff2042c03b020e0a3c00e82850e9602143e78e99102a1c243f18b7f1da9021601d81070e960a3c00e82850c6a006c04282f71e3200bc323823d042a52f40d181a506b231b2042c03b020e0a3c31a874b010a5c747504085803a00ec14781070c6a006c365874b010a0a140ea86430dca1f840b980111ca208c4aa641d5851e00ec083863500361b2c3a5870f003a427423782850d1a1b1450a90b903aa05cca908575036a12746d38f1b0636034ca5e904110411c3e00d803b020e1d2c00e81a50c8e1c2450a820d2a421272365c1070e9656e44208f7f1eb118d63a5808b1f0e192485c8643034a18ec17b880f092a18d2042c03b020e1d2c042850d1f0e192485c8643034a0bdc407863590821b12286c74b1a310a3e01d8107003a143414785251ff9143601d8634851f0a3c9bb850c86971254395428f8aa61f0cb7d80911cb500ee3358815051e583c01d91c71ade1fc438782d5835e0b5c1a883e2851f00ec6b788410cd60074aec942522063b240b286090fe21fd4302804f08d60d2c60b915d034a2b441f182d705aa0a3ca3f8ae52b2e3fea1a5c66b0b16118c2358f951d321f8c10a817706950cde0898d7c80773394420803b0cd6351c2f786090d96471c4b9866b002e0cda365c66b0d95351e335858b176b16f4365c46b27110cde2c5801d03020cdc5da9169142a1b2c9888cb099cb35bc226499786e6265a513c83519b2289c50ec4110021240641d88b3a6f620322eec94925323dc44064145820e351c50e85dd149a2afc5928a0f0626091c77f88410ffa0dd494c812d19ca2ba45b388ff12160ed46f18425222a05ac0b381690dfa1bec42781448bbb351c50e974d0f1a1be463792bf0fbe22cc4f58a61156611cc23b8eaf12022ef438d918d0bba2ac26a3d2e90bbb28142ee4ce59bfa24c437c96f915d12a3e3bd8b2491f30abc8864595802204842f34183a1ee2f5c0c190f70b12165467287110aea1774420850322de4a64974947f0e4623ce23e80812d9117763888ad128ea0c7c77f916f10762cd423ec7952e31060e2ca802d025a162487b81fb0b2215d40c18a07148a2c1c5688b4b16660c7c69f83cb138627248ea8dfd1262219c07280dd0df6213c45c8bd7237e047c0f541838e2200b42fe859321ee2f5c2ee87fd08fa1ab441a88310306469c47c855711e5060e35691c1030614ac479c1470bcd11f687b858919ca1c442c8847d0e471c4439145dda1ee2f5c6728711107e1774391caaf15b641441fd82f08bbb164441f90f70b1200b42fe8bd70e2211f623e8795063e1c441fd83eb1c020f2cab48247059a194455c447da1ee544c8b582af1a8e4434357847c8b2b43dc5eb88f30b2a140c391804110824a643a585dc8e4701043a58ad28b2b00b447985fd025a16242c885950b2643dc3f08a8f159e2b4c5578ad906261c8c5658651145a299456d8be510123e748a34be587f626f44e48c3b10ce3344656881f085a46c434b879d216d2a3e016812d0b1216442e38efb14522ad45308ab9157a2b0c18f865117ca0f2c562921323aa0fec4e189bd01ba0b346fe8c3b0f362a3a77dc02d0b12164477d8f1516122cec5058a81149250b417a4f15903216542c990f70fc20c4c78a94ff21a609fc7cec3b30e961c24a5e820f1bba3a0278ac3130796434c13f4efb8b12164477d8be51622)) (q (ReplayFast.packedGroup 6 0x2ac43a591dd1532010c46a8925096a15b62378f3c8a97017428ec74b1f8911560218c8908aa3ecc960441f8b4e38b409d414580ba1d2c5638ae513e629a4518814515c217d4918804115de2bb43288ae311f604246d394cb05c5051620f860f1532051456e8ac70a3a2bb442092e902262e5c6b4451d8b3a1944571801d2e55107e0a285770b8e2b1c02e89f314d228c48498aed0ca2196c32c8ae3003a2bbc6d392e918260b8c286823d03fa239c6fe894f0e5a3e548f6878b086215c440f8fa3241105163059093028a2bb21adc699194508b624785910d4617820a2c65115c600745778ac700ba27cc5348a311b4e4ba4113850d2dca08f410d8a990e5a1e2c40f91f515620dcc5ac405d95ca08b43ab8ae70c16100c577879500ba369c67c89d11bfa37e4819891915610176116860b00ba08b42a5814521ce2b1a0a2cab1045a1d5c0a28adf020e2b8c2bc8ae706760c7c637916515d108b65728add028a041c5718adf15ce08b41ad8ae1083e14745778da707c9107e1ad8ae115ce08b48538ab115ba05140838ae325d216645748ac715622b9c1238145062623cc577883f19ee45bc1f68aed1eaa269a1adc22d214e2b9c20f8ac703064ba4479835b15dd107e11690a715620c4c573824715ba1d040968145020e2b8c56f89f314d228c470e851d10822bbc6d38aed0f2a11f45f287871d520cac1948a1f0f0a21d4239884c845b2b9c56e814515be041c571857913e629a45188a99009e08b42fa873900ba409c5588043048e374446788cd17f231ac5f594cd15d202fc576865124260f3479386fd0652256202eca9915ce2b1c8e98841107e01747aa8aec845b2a6456e814515be013c573810715c615e4570956f08f240842e88ab1129a25548138ccf114e3abc563822d071e038c20f92508a0743d4627414595ca2f4c558814515ce1cec123860100ce2b740958a99008640846e88ae1119a16245f58d77299a3b34574414595ce2f4c5588ac7028a38fc5774145a38a2f4c55892e915ce1cec1238c1515ba140c57084790ada2ba437c878d137e55cc1f68145239115b61898ac71f7a2bb47aa89a707da33dc5724503a52a182460a85890a064704417849b0bc2179494b86c10ada5a5a281d5730a062b9294acc1515ba2f4c5588ac715ce2a646ef8ae10bde474a609caef13e629a45188da7044d2f4e5e9836f158e304c5708d4b15da3d543ac8fdf06e62a64573805d238b20fc572405d95de369c02e4c1397a60dbc974837315322b9c3ac8ae50c02100c5778da70f2a47125e9c75918f22b8477989bb15ba2b9c4f98a6915ca20fc8538aef15321e5467c8c3513a11f06b0697288a97429c57244138fb61c541b342b981fe024c2a5931c828b20f4574814515d60d0c15c8ae1082615a41458bd315ce1d3467e44138f822ba40a2834305722b8457586b1107a0a2c5e98ae70e9a20d420981d30de619e467e4bd3803a2b8c2bf8861a5d246e23e0c091012a05145758ae906860ae4570801d15c615fc41e828b158e0c7c8dc8ae70e9a4b549cb42b9907a304c41e83432752004c35688310f822a640a28aeb05162b1c00e8ae315be15e407182b91be91f06a478413251e1f021a1c14515d60d0c145883d00264ea4574877f0efa2b1c56e87430fd226ac5c189ad199e0fb4356801d15c627cc5348a3125d2523c20992e306ca3f440e98c630a562b7c2fb929520262a6438088608687321c0a28aeb05162b7c56e8ae1003a2b8c57489f314d228c456392e90afe1d0c3f58fc3135a26ac6678b83197e185c8f68fd120261c045e94145990a20f41458ac706862b7400e8ae30a062b842bf8ae90c9a19e433a8adf028a2a646a4893f17d644ac573874b19f90516b9d86cb0c1e051457352978d7e1b0499b5291846a3b5a4a0c94107c30f8411880f4a51f1abc0908cb2a51b03846fa52638cb2147c71e47a5943e1e0443a83fd0f4a207a926c32501ba0d02903c6b110690aee56392e90575440646582509d270c9c429884f1156440474951f79a0e4cfa5f4cbe908b147a67158a3301dd478e0ef93d8a3b3180c8e3c5bf2387163c07751bf81fe15243558cbaa34720ec419518f81ea1f8a387c0230e1d3d8608c8f6097330c845cc4ba981c22ea201ec01d0079435e3ed9590996b5d3465a48978b8e225a868c01d2d213fce07a8ff2a0cf597cbae456b863e15aa52dc59314b537fe07a8dfe8acb00742b248ed8b2623b2199d0f72b6108661988218820b04141994e4b8b26392a03dc01d00f5375e6eb898c9ccb1ebc3b8458f8b1a419a082ce650b2d03d62c68104811703d4045417582ea022a0bdc17b011503ae075808a81df03bc04540ed81da022a0c0c1810115030e061808a819f033c04540c98192022a062c0c5011504162c7808a8183030404540ab8156022a00cc0190209061600c8184802f005c0c24125802e049265acabd154a32d457c50cf958632d457f50b79572194455a45a18b42484a857c48b0bf6179a845ca951fda2a6275bc5e70bca1b0435f8eb6a08b15740f286eea0832d24b818e5b103d40e611890f6a04b416c87b4fc38af2193c22b8d529efb40ac18f8f131ef9340e07c86771a053e7634996888baf2cac58886510bad3e1e4c687e29ee30c7c8574f59acda2c3a7a5d15901e53c6e5a48b3b16522bfc4428b1c9e2b) (q (ReplayFast.packedGroup 6 0x2a045058a49064e010c5d988f7198624d409d924324ae038c06b8e9315a60a2c1dd8b3a82a318042fa88e900ba0c9c40c8df3040e182c307883f13ea37f44858151157a2a4c543970c82a3183c55286011612333c5fc88e90c1620fc982875918a205448348ad2840f23a402e88190bea18046f9860b0c1e20fc00e8a27040e2a6c6c28dfd12162e649828c5125362bfa5cccab3150e2bfc549d0ab22dd289e19389590df24a0c5498aa6840f11e4474805d064e2fe42fa86cf07da20643008df30c1e007418d8c9b040e44c42e88d650e72367c52e8f13180a3d844c18eaf2869081e3678bf90bea180423c88191be623a4307831b193601741938ccf07da182c41f801d12a225544918bbd1d5e361452e8a2515423c4c39c92592266081c54a930518a2563454b8787173123a6474883f0d9e103c3588831082200442a68a2707da20642fa86011be6182c3078a052ac24c14b8648e98a26289c40c85f50c0237cc305860f11d2260449a9399252a4042474c5f50a2623a49cc44cb96122c2c5788739099523a63058a270bea1b3c207883f0d6220c428986010c1e20646f983ed0f1623a43bd8b3725061ce44aa8c4f1d5e1f6c68a48e98c16144c9de46cf8bea1804305860f107e007467b920711d2289c41988352bfe1ac436782fd196a0cbc1d883a9034a061400b80cf0fc532d640c8df3106a1a3444b8951177a32d4406956c996b20646f98897129a2fe449a94fb003a404465a90431a9219446cf8b25265a2bd2474d20719ee17d4300860b0c1e23a494b917100ba20646f9801d25d24a6c8e2873915a64ac459151c5a5364aac8e28ad325632c2489b8aa4a38b4714a279282a5572c8ca278b2485f74a8c04a809105f54a8e7d49142a5372bd45648af1226e2a6a94bd29711d233dc305860f107e4a6c3bd8951166e2bec5538573157e4a763a58454a5374a5c9038cf7103217d43008df30c1e20fc94d8b37154e15cc6b2846f0e96341c79e529b8ef623a294bc8e900ba481c67b88190bea18046f9860b0c1e00748e292958ef64a0e57d8883154d3c9e3288f26a38b253470b8951177a25345fc8a4d150a283c5928afb16162a9c32884790e72081c3c38f2691d3017467b88190bea18046f9860b22e223a48e2956d1682385c4bd51c5907e471265acad50df24a0a474d171107e471459d40d581aa23a422b8c8920d632d28fbc57323ed0bee31882faa4a32a840718b04a4230c9c02e52078bea33dc9cc85f5107e2c748e2d3df106945c641f9165a72e481a87ac65f1639289e41f8a11944e284435850998afe1a4c08885cea0af1aac98a503d900e168a1ffc3ff22e13f8e35f90569e6f195c79b4fc58afe2daa639cc732aa93e8e403842699ab33543984f698d721ad40084ec787f6089a72acd8900b927e619489f899472d942f24c7596ca17942f081210c752d965b290f691df1a6c4774c6f98de075c00b4c6fac42075c0c24bd98bd6125c2f048f38e9e0222360c31f0819158634b83ff10410dfe1e59212868f21047bf434381c62f6215dc45513890516b658c74810b086c724405d80ba1d2c02e82bb028a123c85080850e5e44ec87b4145868631bc57682bb0ac248b402e8aef1b4e2a641bf8adf028a27cc5348a3115ba23cc66f8cd119f21e2c7408e551d8e0d1c11b8ea115622b8c34b86c091e70dfc56f805d13e629a451885750fba15e4b728ae3158e0dbc19c8ce48ac30aec9188ae485770d0c5768c6f15320dfc56f814500ba2b8457288f3003a20fcb9b8ae3057a0aec4e285731efe158455848f386fe2b7c6378ae12ade51c41a18aed028a2bbc6d38cdf11e50d0e637837f19462b84ab78ae52126182c1a18aef2d562ba401d878f1f4a2b8a651c04115c931be6378ac706e21ffc3078ae498df328c6378aed00ba17f43fc883b23063c2419d954c9e13183c8494ca398de2bb402e86cb10822b92637c31f067605147aa8fa11c910dfe02e874b1e122b946378ac715da01743a58ca3153205144f98a69146218042018aef1ffe0dfc75e8fe315c13c265f88ae49c5b086c81e4ca395ca01740668ab10c1231bc5638ca324222bb21a1c05d2e6e0d0a651c14500ba27cc5348a3105ea2bbc41f8c1898df01745728c398e96304e3848dab047208c46ff46c186261b044668c89187624347a98cad256e442484c46c18e961b025f2c3f903ce10b25cbc60121c1158622a8adc828b2b940a28adf0c9a01744f98a6914622e5c420883f15da2bbc6d38561158e279c06982e31d8244d46fe8ae315c2357c91a956f23ea0334558456195ca01740a28adf0c0215842c48d7717a71d2c6d54561828a2b7c572860100ce2b845728b9700ba051456f860125422ac4189883f1b4e2bbc4208aed13e629a456e812b1e122a64ab7804310fe2b8c8a596f101a6114409d88a31142248c485900723620c3c2b0865c90ff21fc8c04b9780ba051456f8ae50c0230625acc609070d131e2639142937f1d2cb55454b8ea2164404241458b3a017457281450a961d444ee860b2126100c5768da715de1944571822d15c251c4ab788f313a237f44a78da318721742479c05d13e629a45188ee11ea633e48d98b6f0f163da484b454b80ba0514a03854a8d3348043f1454b95ba0174572814515623c243a591dd1a0e2a642a586990d833e84960469980ba) (ReplayFast.packedGroup 6 0x109429f814707d208c411c969700e613fc2a2878b0f2a1dd455e83bb0522582a2a2cd2119f2275c43383bb059a2a1c85b43e9803217d467a88412eae4774b1281070a5601740a88da722d6348421283e906e214fc1a9870d2402543c5b484432bae4bc435587c487d30ecc1f482390e1a0b44a8787750f160b3485b89a91a8d14fe3f0859321ee08c41a9943d21c914ae8ee85f52eae33d44208151099a144e2128822899b0cbc3f190f704620abc51f8a47221a1f12212d51308070fecacb94c913a21dec6fe8df9166e40cc55f43179c1e24a2042ce4b2b1100660c185f52eae00643fc80851c960c5c20186d12676178c5199696880717d472581831d9203e48f44317803217d4bab80851c96060cb8f9172810b01040c181512e9a0ba48a89733080500662fa975700a2060c00c88410fe6051c084874b0e6a060c2fa815107d6109415a83171f0e1f8c1e5831f06ba118c32680850e1910960a8874b07d6060c3f1831d084a5c9c56d442582a2041c2128ac516562c441e58651101243cc5fa43eb9cb60faa212c10707f63acc85b8e3f1a8d100e411951326121dec55f83859c7e2cda18bc05d22d6576ca7f41479a1a178a00cc74b0e6a17d4bab8051030605440a388fb0bc6360c2f2868d0d56021c660849b00360c5c00c81f10da606143868ba313620b5c40b82e929420eb44119513218a4c241f6877b13a20c7c55f8b371bfa2ec200cc74b0e6a05440ad86f70c9a06c400c867526760ba43a5838485d30ba402e4385a942208ca898f1721890c5e53180fe828f17d43fe8183028e0c5c346852b0dea152497843178bea1d2c39a975702a20ad40a885f52eae1cd43a581090ffa050c18b8a05025a0c7c6748b49167a29645488b01158a2fd41e58801062623c447a8dfd07f20fdc6678bbd121635cc6c0842f1102064c963431782a201746d382e920e245bca3f95972ab2209a174d16b01020ad63918ad282a320fc0a884030ffa1d5c06a957905d2060c630814705690ba6289883f01aa0544abc84030eae1d640288c19003a1b3c17484cd00ba4ba429f8a4914162a045918af9157a0fbc569857f06261dec1da8b3b190e28ec2b5838512aa1f7c37f8701109e10942a2868d0d62173c16d83168a8b054441f8c190a261334b7544258abe1e4423a84ef0d1e15121c2c3b5070a3abc433833f25724334212453fa5d21cd440c878d0df214fc643877b22a514fe6f98ed0899b20fc50282e902a230649f98a0505d2035441f957927d60ba4367815108061d643ab8735003a14fc5598ab908f215fc266453f85d2054450286cf08061d5c00e877b15fe2ca418f85988a2b163c4c683b1002e030406785be85d31b3c41f80d502a23064289957908061d643ab8735003a29345428a0f164a2bec55f8b3715aa11e418f824705d21004502878b16821c7c3c2878712f6260c28a8c6b1d5e435c69f865710f10ba6123831f15f611e45078a85149a01745b383b524b25b3c47888f50df61bf466788fd177a3f04529838b2a3a360429f816905d11b3e28986cf1631144e41f815108061d5c2898cf7005252a444f46cf907e05442018759156e306458b877b299a2c744c18a051d5e41da15ac6ad0bc20ad429540d582a2100c3ab883f01aa144c67b948f29521ac486340d582a2100c3ab883f1832035435688370d9e57fc4ba483782a220fc9ab40d5907e054420187590eae306400e80d5162e2c8c59b857f23a60a2c62840d582a2100c3ac8757003a035455b8ab315722afc54a912b08f215fc4bf40d581aa2c643bd8a9f107e20dc58e8a0505164e8c02e9661159a2c0c1da8f6d1a79035606a815108061d5c39a883f18320074513890315ea2a6c2bf878d0ef62bfc502828b27460174564888306420ed46394903944e054420187590eae20fc60c801d17320174502890318a31decb864b9988f20354b674a2782a2100c3ab8a2715f503560a884030eb21d5c5cc8c510fb61f6441f815108061d643ab8c19003a2c5c5248a0b15022c8c57c8b3716762a9455e80430dfe281414593a300ba2b4c58483b51a7a456c5d480d498a320fc0a884030eb21d5c60c901117331be457d8abf1632289e8108aa691d31e64a7e489f8d620044049904c91370c0caca4837803a36549d18b1d0afe2ca2367c837291e431a200c8331062103c358415182a2100447486cf0c1617d441f874b23ee523c318440182a21d2c41f917b11d21b3c305860f291e0dd496a821503a6081c20081ec840f34c407f415191d201742fa86010c1e20fc00e815116262c0c54f889b159a44dc58e93df040d226e2fa815111d2183c54f860116060074589860b15e61b3c1f688191be620fc87a805d162e28f44ff8a75260a2adc0218741048e49ec88a88f111ea1bf45fc8c891e4e09bc161827091072c245788b0528fa2b2c190851482a323a402e86cf07da20642fa86011be6182c307883f003a054444f88f1129a225c3468207064e220c982958d13ea5bb46c2800125362974550868f0ca250d437d84531135220e40c8df3144e2acc54a88831579289e02e832724fd081e47486cf0c16180441f88310052469c6288a9282a323f42fa88e900ba1b3c1f688190c0237cc305860f107e0c9c1038af916122a944ac8151166e16043808a27157a4c1456983b51755289e089801d1646))))) (q (q (q (ReplayFast.packedGroup 6 0x565c3e3853f280e2afa29fc78f103234d43b48f47066e2d045428a0f149a1e6c3ce83fb147637f45088909120e31ac61d8a1f0f0a334429f8697021e2c947cb854494231e3c3ce879b066e2d0440c8d3507f60c4c5f29109261a284251dc3131216425c5f28b6e8f8f1da47a3878f103234d419b8b410f361e748278a3b0ca22c94226805d2caa0c8469e8ccf12121f1a51dc819209e1da47a388191a6a1e3c19b91d71681289e6638dd08ed325fc3c78b2f0c021ffc40c87691a691f1e3e587850f0e029c88481e72e851da63c7959712fe1e2c3e487c71f2239cc7fe846f1d021c247b3845104ea086c55f92c100861da2508c7852e850cde40c897f066e2fc46ec4337903225fc19b8f091bb10cde40c83371082376219bc8191a6a00ec4d28f470af21e3cacb8a1116321a445978a270ae60cdc8274a279632289c00f8f0c944f4a64b114a1192fe1fe440c85f51bb126963c78b24839b05445964111822207324bfc74b12eb565c48181511419240eb408b3c913f2cec3c68b4091371804a4687fe91075c0c59d483f8bea164c97885e50d5e4e5219cc74b067120de59a88279bb22dea40bc09504a652ba3efc7372b451dd63f085bc8e4744bc315862502da1a5476546f780d61fe2373c4eb047232442e0835508c64802275c4eb06ad03a607480091b251b4e347869311551b3e717844c8b331e6c34a8e328a731d2c8f345178a2e0c1e76c83df060d145e29c8517193d14e61f085c30a2f11acb1c43079db208e4183835909d72d7c90043079db208e42dd870c850f1fac4d68ccf1aa2086c4d58b8306fa4ba41da833f136e219c3f2837907de5bfc6aa8ecf2cc604bc11e830721160a1c3ad94aa860b123c182449780e238c2182c74d0e5e524499f42eda06e17ec0908d2d0bc1004e06a8ad700260bb456d90510b310bb61768ad901aa004c1824309906220cc2078fe2860b2abc56b8ad30e7e1fb44d58b8324b22b1c1c08ad085db2abc06a8ad700262b4c39f8a970fd20bb4567801d0d9d0bb64d58cbf17062b5c1238a6513de0bb456681130afe472c84c904685db26ac61d82ed0d1a1b4c6688ada85db2b5c4d98bbd13562e0c176810f021604244db8867135a2fe4402873f048e29944f78a2d060a01a41b187db06521c746f7846f0a820c2456585890bd10c261878651241e41240978308860b29944f78a2d07da07541fb88390f161c7c782846f178a179c56485f327950bb639f824706d20d9c1f681d50fb61b4c7838dee8027035456b8a97155e29944f78a2d05da145c0098ad90fd626b44d589b717f231ac4ab8c3b10ce0c14566849715b607546f08a8319a215846568069061e1a34568853902120d941b487dd0656090c43d8b6f115e2e4c427816d0caa13ac315453994ca27bc5168cb315923c9c5f98aca892f2abc54b80d515ae0bb428b801315b21fac1828acd135a31ac24b8ac715a23d5495c92130212318c5654497952e035456b82ed00262b6455785170fd60c1456686d3136e219c4d68bf9092e0424373449790262a5c5578a6513de28b43bd8ad50f5e50645db83ed002226941878e45092e263412d8eb7195207ec29c8acb1e4e2b22373cad715b20c1456686d32612204c3d79419176e0fb40088369047a3912369c6ad15a10c164d58cbf022615fc8e58e5d2132495c91d846f0d1a2b6c18283ed28324c22182c113136e219c53289ef145a0da4034830f047a090c92f8b6f060a2b52009c51705da2a5c0098acd0226361456386d315b6075444346d395a220f450840138a2e0bb406a8ad7155e1b4c56887450c3e2a5c53289ef145a20f49d486ad2d96336c00991af15aa004444d841118c632cc56392e9159649f456492b91d9e2dac7e18043021608fc37f8ba91d151b4e06a8ad7155e1d1428b82ed152e29945168adb03aa16646f0878b0f3a1e6c56886d3136626ac4db8c891876219c41085610d1a020c46286e71592010c960923904451b9e2478cb3243a1cca369cdcb21422b2228bc0d518b22b5a176c0d515ae2abc567851718b22a5c0898ad7003a2b6c2cc878b03aa29944f78a2d259e37841b487dd065608f417687eb135630ec65f8ca51dc217445b7846f109e1cc4832874d1591145e56680d515ae2abc567801d15b616640ea8a970da63a8428b8ac90a7317cc5684517863a1e2c53289ef145a010c3a487ef136626ac4db8c8912462e0c43391991e6a473491c823d0e6611bc24a84b7096a263429c8517158e2dbc31f89768da72b3c56680d515ae2abc00e81d50e8a2b4475088fb063a04246bf45499b121516226805c81ab0dd406a8aaf0a8a15245664545952e15145658b9715a115162a28ac90226010c2ce85770da62b6c0ea8887159e113402e92b911ea23dc6fe8c89126a27442e8881f08de1e2c399872b047a1cd46e846d382a22b422a2c7510ffe182c56840d586ea0354564926915a103565698a97155e40845668ad101aa2b6c82885448d9f0ad456d459990320754616456b88aa274a2a2c3750a8a152656885f521c115161ba881903aa2abc56982471c020c74706802d0fc50ad65698aaf10321cec15a453f8f0e5d0a295cd1f29910fa61c38b9b0665051e2fa801919ea0dc40a38589256a03ec373942a828f00642fa8cf510820dc40a8975723ba589402881070a5601746d3916b1a42) (ReplayFast.packedGroup 6 0x1f141818f2122aa055234cc74b1e9516ce079801b0bb65ca4386846b0b660abc52345b38bb61c243a58b8922d50ba6079801b099a176c5c48a6704620cc4384870d0e961fcc9d3835305d216cc7c3916a85d31c3400d90e52a1e2e7ca1e40f3899a176c07987a705d21134b94859702461a623d3c0f50f4e304c71587f304721b9c35dc70d08c6022a174cb2b0bb62e240798b4914ce2c44353865105d21d2c35d86e921ee24a48b546bb8bb62e2453381470fa90ba658885db1712299c5808ac50e0e1c24228821b05d2051c8ee87d485d32d9c6b740f3899a2b1418985db17122d2407982e90d761f3c4008b2b089a260c76047cf8bb62e242668ac506262b6c07982e90d76299c0a38b4900a21f3c4bd4983889a198413d80ee92f70f2c18983191a7e0fb44e48867085e07940b1815b0fe650bc0a987088d772d2456d83cb24c21aec38497290fe62cac4008d3f1c764752400c64d0ca22c4407a846301de16fa35dc21b1b4e334a174ca6701e6051c58f812d0bb62e24562831316021d1c7fe8ba30e1a2cf416b82cf043611e41748b3d15b62d245628a1b14b243443b98b2b0f16200435d824707f225ec38f40f38bb62e245a48adb07962b141898a6716022ab40798ba30e1a0b5c167821b2582233c6448ccf200a243419e805d084e0c745c740f3955a176c5c48b4915b60f2c07985a10f8f03d434ec4631f0d1686588844d01c6168459540f388a2176c5c48b4915b60f2c533805d24c203cc588950f01c6456c62191d5163e2cac32695b881e72b145338b010bb62e243a380f30e960ba2266ca6716022e5c3008c19167a133458f84790bb62e245a48ac50e8e2a4450d8a59048e1f1c556812b15b61fe418f948d16564a1434e86fb0dfa45ac189880107f20fdc4bd8d810e3e2dbc3c5884f0ee21dcc51f80ab054e11145d1497b879625ec4c18c6b1d5e219c69f90d7085e195c3fbc8bb03d51f1e58f87f70f8d13365cb86010bb62e24533814709992e5e5cc85f50bb62e5c5c484cd9832176c8e984cd22d52e666f98a6716022e5c55685db158a1d1c3e38b3d0e96450c951870705f2543c71247c7963e044c23c82471aca45844aa87db1d5e1f1a5cbc5db1712299c307814718321f565888b49020e2cac3288b01163e2cf423c8df3158a1d1c5488a1b14b245ac5cb832f06e22e645f988f117f231ac77a87d510112fce3ed824721ae2ec41fc83f711561b4c3cb8e6897334cbc390897a972f2b145888b49020e2cac3288b3d1be62c7c5488a1b14b22b6c6718d3f0f0a1e1c07289c310f237f486b9642971321047de8a9283b3076400b4a678eae49243ab8a67167a2b144208b4906261cec3838f930e1211440838b1104362cac3538651048e09ac5b3d3fb119d299e305875121262d245338adb00ce2c448738aad0ea23e3c384845104623cf4237848f163e37cc08985d1129a25545fc8eaf0b4636143288e7a94cf182c3a8909316920f2c562831314ce0c7c6d38fa119a5299e2ed860b0ea2424c5a49159089a175e7d085d6948f1dcc3bb85530a1528de1fa8b7b0102275c55788671f31267e52387c492ff1cbc109933e8e470ea46ee909b05fe1cb2372c05d01020ad230ec81915a62b3456781d5155e1b9491a44258e46167430e899f0bb61554b8a842513ba25fa4cfc6111652041c22689dd14ce53fa391c6110e46267c587806713760dcc73983ea933f1c8c2ed85550c22264403389bb06e625fe3bd83fb15aa3e0c55f472392fe2c1a30ec5db16ce1dec87385db16ce15e42aa86110eae285c52a8a8d15b20c7c72d881f1c0227444e789d7047a239c6fe90231262255c4cf88672412404c6af870101b60a3c30e8b1d14ce0b6c8f681170102213451b872296cf15545a0865107f60b341e590e715a9298e01d8a628293123c79f909d02920bdc8574a6384c604b42ed8555140e29145908af70af20c4c77f8b2d063e0fec700881f051e08fc4e889d71d462c54473902310ce35f4809842d2d1e045c5c44a539dfe2cb22edc5db16222cd49d1951292ff211460a45db8bb62cd228ec51d283925d6753851d0b45176ea738a531692176c502874b0eb251fa2edc59d0d4e281402e8041163e21045a18f09155a48446d38d85022636ec47b86f9126a2cf42e8846f0e5642748fb854d1a9e2b6a2aac3370aaa05445a1877b0aaa054419b8b4912ea0d1c580897f10821fec7848aad0bb62c7c531801f06de01745628d851507115447a4a63866e15540a885db163e25fc4ba8b491e122ab408988410ff60d1c5808bf11622413c1ba831f1ad20ed42ee805c94af025404886c51025294e00e803b1691293663e90da9477395c10a91a28aab1e2c4ba85db1bb21554b194a11951e2ca22aace572346078436285551f211f1e6b08b1e86c30c4c1f7832706c237f44858a571665176e50885db02a258c43e34a11866e176c9f187c68bb725d44bf878b0082376431a883b1cae468c9338cdb0bb633523e3c3371686054459747698af2267a29fc32f0a721f8a19bc81912fe0cdc29f87691e8e18243fc8a1110891da63c78337168216743e3853f0ed228ec19d9623089a26943288abf07f60c6251dc81912fe5c3c8274a118a7e1e3c19b8b41150a283c526959710321e2c8ee8e81209e08f476347c78a7e5d5c3b4c53f1032183c6ec453f8f1e)) (q (ReplayFast.packedGroup 6 0x12ec00e869901e61d64a2b44bb8e061a642ad84bb05ef0544590421585ee0852381c6990ab612ec0a88ccf100a42445a585ef0c0a18245228a07162a2a8c57b8bef04361c0c5968ddf21122aea381c57f064225646678bef0406086c1e090630226156c30285ef0d1623f4388874b0e16118c7ca823d10d223dc49a925721324194749870289772fe45958b350c0217d43078b110ca212ea2adcccf21f61a6447e8ccf18d60f0419087590e9603cc2ad81510ef60cfc4048b2f100a2d2c326858f06fa034c2e2846b148e0a44537838a8feb01f40b746f79e3a16fa34ccc6b1a7e148447e83f52936064419083c30d160f0466795ef067e008c43e88c517de07fc18582208d171a64544868b0dd32a44373c15114f91a2e3458a710d322a2404f809d18d60f041fa8d3f085619344838c3b0dce034c68746e79d9229d491a8a7d1d8229e234cc68b14e2333c5f790050436114423487090e6a1fa44d989231aad1a2e6358e4d0ca23b8c03b807500a623f466783c10642101419f95ef293603742cf816f12b222bc46f82c08b671d2425a4437886e40ba2b3c65718fd02963c280a51ba1156e00e80890ace03ca272c01d166a00742ad8b470c9a199434584e51691156e00e80f30b66156a345d17704725ca2308d24f002116ce8bb82352e51159e3ac80888ab7007459a45458b7616d437345138fc22eb487b44e59a9a2b6a270c80f073a1c344068ee70eb634aa21ac31d16c50d3642d8879115e214c21a91ce832b19840bf86a91a7504fe0ca8199027d048e00d8a4680db5ca4091806d051b162c00e87e30422030c88185c1108a1bda036c5ef00da3e4cb94960d0a0e048c24c860900ba14042c5801d051a138459a8081002608e4118834c89c308ac11a834d80e605dca2c428dae5258342838123003a2854362910b0ee61f143a5917b0e5e538c13a837480db3e4c304804f00ba5ca4b0685010a0e162c00e88450fea1fc433580df29ae1f8c74c8815142a0c74108911300da1dcc11d878b051a08f459a8da72c3906865558e5b163a207c08989d11f4a37f45948d850a8905263ab814881ab01341c2875701e60354040805d089a0524086804d070a0dd49349632809b0e14026810d01e6068419b834d020e1134270805d1b4e2dec4e889d71bfa219c6d883bb0ef6574a1a6c1a1021a0e14026834d0a2613863ab8f3e869b03cc0d08337021a0e141a68b29163a48cc555434d81e606841a68a8f0d224e621a6c1a101e60e1466889d1129e0d32212cb250ca22c2a1a6c77b16162a9c6e08b1883431d5c0868385009a03cc21284cd03421384272834d160d13964c785b2869b2d2c7518d951d4906863ab8d070eae06841c2804d0c1613042129269099a16cc79e932b069a217c266960d06b106863ab8385009a182c260842501e611344948575127637ac79e91bb08de122406280cf034113062b4846709c90686266893b275a53ac1d5807304b60fb40d0931b036a1e2c3268f8f08a2207c4e8894f1d4e1304a0e85499e9a2c0a260d41d16062a7408985d4884b1d5c3848707047208c4260846700e61174a328425127605d465e4425870a04343ab87070982041c02680f300ba109469087730f16155c2a68d3709c6182c96d44c1820e49ccb17442580ba041c07982911a420eecb058abd216e1e5469b4385821a1d5c212838513ba041c384870708ce1174b978a472c1a442c04a9272870b04342128757070a31b4260856705ee3dbc24687b10ab513061c2810d0a9210943ab84c11d021c1c079861100ba53fc9748da701020eec3458aae8c231134545927323f6096a260c3850eae0434212854918da3eac24486110f161ecc00881ef0d3211342608f868d3303cc02e94ff077628da260cc7b018a1c1c97d84c102b5152621287570f4e211486c848f251e1ec49f24385821a10943ab810702931c2438389b108ce1174523410d8eae03cc34c85490dd21f54086880102920ad455d8149094625ec5318384829338343ab814892f72b2c1fd831f1c7e0a3c584480186ea38323e7c73b13a237e4a148f8a821b03cc3ab86990a921f5419b86e90946365475188010f9e29f45038a4516422aec5838aa3162a2b445e0926f1f4a193c32989d1021a3a9c473894f13464c4c64748018a921ba43ab86990faa128c5978abb160e298c56847d58e1226c4383915f0eed1f3e5908b0715462c54568926f174a35223d3c75718e11ba63ab90ca8a931a6401785488d331d5c00f869925ea00ea34cc7570e121d5c77c90e7240208c400f865f223a36547518ba68bb31c24b06870724e6119c22e80952216291a079c0f3166916ce2cb87e2899b3e6c90043f38b1a16fc2de80f927090ba63a590a8843f03ec37340f394ce2c0456285db17122d2426680f30bea180430787f50daa1b7c3f88df316222ab43748455128a087cb52870708a2543c2d186511656165c321421f963e54e456d40f38b660ba4079801b0bb62e24533821f089a0cd41578b9f0ee6291ca8785531eca3ff479087c4843f16cc2ed8a67137e0ba493085db171201742d98b1116922b6c1e58ac501e607ec5338a911436296459e810716561a9c32892130bb20c648ea8b6d1386051c1f883f301ba039410f8ea7129e2c7c60290488b67176c5c482e901e61a642d989b122d608445cf87730aa6) (q (ReplayFast.packedGroup 6 0xe5c544804d14c21d4c53e85f51232299404f8a8d2306475c52e409f809a29841cb8a89013e1d4c2ad8a7c813f12dc0268a61072e2a2404f809b013a0dbc1b98a6514ba0fec18f842d121622846fe92cf14ea352c9728a70896f0e5c3748a88872f0e5c03c807700ea015c0298055096e3f7439b85db150a2d444d9899522821e2cb4387728bb701d403b805500f2014c02b84b71fba1cdc1cb823d013e02843c68979172112de0268a61280e29941cb823d0fd629f44d589b71706219c25b8ecf09722a4453483811519168687b82ed891e0bb225bc397047a176c1fd905f1215116e7d390f6872f116c1cb8a6d009a298404d80a10fd626cc8768923096d116e03a807700aa01e402980571fba0e5c536873d0fde26dc43389b3132a116c53a8a7d013e02748a086830f162a4435685a088b70e5c536809b01421fac4d9892308b60134530846f08f243b454044b788de116e3a184b6872f29f40268a61072e2a043aa807900ee01d402b805300aa1b9c34580930122116cba187c30ef62a34080c83d02023e3a22dc6e7072e2a043d7845b15211a2e373878b009a29841cb8a810eaa1d94008936d0d151d963c587bb0d171a2c54846e7872e4c6c540468b87f6314cb1d445b87f6116a1cbc04d14c229f41cb8a8d16a226dc43384b9192a29921cbc737013e02841cb8b5107de0fec4d98a691522265441e87d70f161002342c0bb18911a0e04f80a10e7a1fbc4d987951cd5116e8c8963a872f1fa43e6963a846705d40394229846629dc11480f4846703ec53b82332771013622d8a8900ea01dc02a807900a6015c0268fdd0e7e1f9c4d98c8900ea01dc02a807900a6015c0268fdd08b62a2439f83968bb329a45028a7c88b7116c03a807700aa01e40298057009a3f7439d809f0142264c3eb87950dd11686748883888b701d403b805500f2014c02b804d1fba1cec22d44b98796594222dcce700ea01dc02a807900a6015c0268fdd072f027c04d955e860f1decba1426d88b616f2026c5d90436013404f809b01420e5c536830715121d2c2aa8747097209b411e872f08de26648a04307872e29b43a485d904360c1a25cc8d722810e5e2ec821b04c639cc25c8397151112e637380d481bf113453c404d897201345448fa1072d013653e80df04c605442d0874714da013430580668b43054454885a10bb70fecb1d40df81be176625c870881bf086c06f8a8d14ca027c04e83cb085e545c48543978e8a0c1e3f48c2f2069037e25c870708a21c24131828d15120e5cb0191ab01be131c1ec8ceb0c9a0c1c2968ed714e21a0c71e81b114ea175e28987e2898f1c2406f96030e0e58342ec85252a1e3b64b1c40df9f8e037a1cbc26309720a341ce87070e1229943ea89b10c3e00747ae87730eee3b8c3d985250616211c0088a690cca1aa46eb8397287d0a361ce8709171220ec2eb87d51362131c5c6828d01aa0ba22ebc7070e12007c97a920c898f1c244d887730f662574383872f097a131a2d0c4b9013e026c485890d19ce26548a089e104e1161624a87330bc2478c2f244b98e961d3453687351512026c05087ed1366322449190351fea12e22b2d7472e2513e6520926f14790f06284868504f508b6039933b1879070e70489aa81e708b407981c3166a182c3ae84f924d108b6079822d21f22b6a116cb35038603cc3ac856516920f04556860f045a175a1e0c3c10aca2d241e5833b038603cc3ac90c3245a2c7c58885a115de498489b915b165611447fe8106878303cc77980f3166a1d6473e8aad03860f042fa8b1f022615945a48b1116020dbc56d831f079635a22b2c0f30eb22cd4420839c8ab721043fd43c18ab603ca1dfc7070e1211ac11582351bfe01ca0e1cb350bb6180407981c312323d2a173c0f3166a1984b94822b046a3fca116c1070ea615920e1c75901e50646a028ffc81d317cc11640bb999e0f04738819111fa31ac1e084bb0eca1dec3c388090a421a2c32b802510fa2384173816b0c46231442d8895043602ec2ce8ccf06420cec1be895912c6098c185950714b21d14836833f13da10fc21b80e913662d6c49190bb1601064605d859d18d60f0440485210f0e1a2c6678cf3004a0efa05dc58518d61d943c383c10ef6202447e8cf303862c4418580bb032256cc17381ff2032237205dc02518d60f0440485210f0e1dec34588fd0642216c43e8703115e2314470895904420b9c05d87f4838733cc0128c6b07821dec34588fd199e0c844ea885111b20b9c0e1833e8feb07fcafc41c398d6218c1e0880911fa0c842cf80dd12b205bc0e195ef29361fd4160458598d60f043b288090a421e1c3458ccf2426195c58889fb147221e41858e7118d60f0440486570a421a2c47e83210b0a2002173c3c106420e34ad982e71b591d9666787650642308c34593528ecb0fbc3b248018e0625623b2c80509760074a4588fd2bde0a443b987770f6a49cc80245b394a2284c5b94391803a2c8400e84bb18d60f044048b31100a2d2c1e08c6b140e291440486570b3a148434588fd199e0c845f7833f04360b2443e887911c2224c2c289590e06080c802870908a211a439a8af70fd226cc491839101d24e7402185b31f010e4647e8fd10eca0e422c2c6230b0a07fcad945b3887e16ca1c8cf8107211c0e16493d712c5156e27c88028977) (ReplayFast.packedGroup 6 0x2b2457f89f705ea2aca27ccb9f0a4e048a26dc04d006611e44b987ec89734cec89a44b7864e2baa258c75516a512767228cee872f01bc523434b98de179205bc04d006623f41938b7b19a210147cb919d081a150c44c8083016e02d447089591dca0e4c15f9060831f246c24041718e8a2ada0afcb1d19f62c3a06fc38b0726063c84340378e8a2ad201ac6ab0d5e0042019c03501be00ca01ac15f14a2316401b80351cbe0d9a06fc15f14a2016c2ba8c29226100ce06f803314b200dc01a89ab170635aa06fc15f20f100e624790a10b4244ec39740339472057c5288037006600745208579007228a41a580df093a28d206fc171147a037c524848f14720e5c516834b007228a400e8a410af2057c528874d267e08c438587451cd912766e58749135a30045fc821b1b890e5e31e80391452057c5288eaf136e27b201cca4501be29243a78a3901be29240b88a3d007228b470a80df149212741cb8a24893b17dc9498054872f00cc01a80e302760e5c44e4361891e1d545b28b78807305c451e80df149200e4247875516ca29143568b78841b1d5424785fb18e900e651c834b003a29042bc8033007228d410685a3128a248cb9084b486970074520864d0ca229146428a5482e305c451c420d81be502c52441718b8e057c5288c291791057e06f8a4902e228d4739815f041a32fc5e48a38841b291406f8a4902e228d43a8815f02a2182c8498a5914aa0834516800300ce0352106c04d07f628f448389bd006e00d44ec8a5f1afa34fc60d88f70d22065c95b8521126a2f2432e4171948a083406f8a4902e228940668a290e8e00dc019803523ba28b46e88cc710d105c60b88a59041a057c51e8033006a00e41a5869114822914b788ec108a2034c1b084b5124e229c09d4361841a1cd43a383bf14510d2e0af8a3d006a00e42e9895119120d845168a45041a037c524803700661804950834b14510d8601c815f147a00dc794434b8e8e3742106c0df14920834512834b145a1d2c01b8a4502a2183c7848a592eae29547f28a288697037c524820d144a477452242698e96315a106c15f147a28e42bb80df14921d2c1068a2d280e28a422a8951226108362bb8033006a038c09d889d197e44c20afc0df14921d2c0af8a55008229120afc20d1482057c516863d11e231ac6678d3f06fe3a7432690751471057e402815f01be292401b803506de28a41348a5902a214fc1b08a3084d3057c1b78a2901be29241898037006600d41fd836911ea32248698268841b037c5248037006a007452c820d0696363a106c0df14921d2c2a5849d14aa007452c8a2d0c7a23c425d805d0d9e11344c6820d0ac90d2e3a5878b06961644672415f81be292487085f51489037e06f8a510e6e037c5288037006a1fa44d989ab177a057a22cc5ed21dd0e5e5c1863c81bf037c5148037006600d439d8dd1119a2fac0afcb8326ba51ba06fc0df147a1c440af88eb1459057e06f8a3d129229540af8a590e22083451c8107148219444a48a55006a3af2106c94914aa00d42f785890c7a0c7c75e88f10796193466786f682bf037c51e87592462291206fc15f14b205c4528873701bd057e01c815f148215fc01a86910baa253c4e885c70f2a13e206fc15f148215fc01b80350072037c528820d0baa25445de871f02e21e5452c420d8d2203cc0b8c1511489037e0af8a410afe037a0afca4502be294401a803902e228d48938825147105c601b803500721cf43f389b313562ef465f871d0fb224aa0afc01d14b21c4401b80330072041c2c58a450c025bc433084510f2a057c38f8981124a33b4758415f8e7233b451a413781f621b4114804b06da07bc900892d02bd037e610913081431d342478cd70e5e136c385820d0a9a43dc2ef409f86525ada04dca5315a101e620883a9054e0eac0b880730a223c040bd843100ee3d14a0c801d0ee2203c3c5883b107a01e440a864d1db214b45968b071b8e3c043f190f70fce26cc64489ad17f215d42d185a501a6026c90b83551bca034c1aa8dc7025a534c6db84a308b224544398047013b3d0455d409b809a1f9c4d68bf90b46009c30989ab197e26cc5de8b1516422b442cd8f051ef901e6407883d10762cc203bc2af054e05ec0b884ff00e501d653d8b1c80af1d4c3d7801d0e563d249958e6480ab3f8ca004053809a00840198b94809b0e5c544809f096e29e40838a7d009a449c536404d896e29e41cb8a89013e041c53e96f108a23b04069804d01be29d403a807700aa01e402980571fba026c04e80a108f212c449388a7022604da25bca7d009a037c53a839715120544548811310fd01361cb8a89009a298452e837314fa183c7b540df872e2a240268a61013a037c1b7837314ca297425b8a8d1a9629c40718d0f0bb112de0268a61072e2a2406f836f14ca0c7c1b98a5d079612e4485890911ce31ac19f8d3d01a629c4b388ec881bf29f41cb8a89009a29842fa8f6a813f0134530809f280e299204fc4b70ab629d404f8a8d072e2a240268a61013a0fec9f38c1b1212241c0898699187629745349235019a037a2adc4b7013e2a340268a61072e2a243a98a7d0bea2464532831f0ab629c46ae84b88ab712dc1cb8a89009a298453e85f50ea62464532809f151a206404e859d0ab6194453c88fb089a04246d38c1a8ab7)))) (q (q (ReplayFast.packedGroup 6 0x280c19d831f11d62c4c01685ef21d6120a3a0c2f11652280cb8a8741159e0fec18f89150a1a38b4928474186de49a45904423a80e2c8a178c12b10822c82095c2f701e60fec09582f11646108c5bc879512924c1440f8d9f1a3e2b3a211c2f701e62ca41788b2302562a841fd8795103e27446fe8df920662ae49828423159d0bc60958aa105ee03cc3a5917b18320bc45898b211efe180457a8b051b2a1d045948a2906de47dc55c846f08aa36ca3a0c74b07390bc660c85f5164104ae0958b8f164504ae81d8af52e762ae417b80f307f6280c3a0824716f22ca41138acf1c3a04ac1784b798e222ae45bc8e3f00ba007c15a4b8f983217f436545398a7200fc3f14b898ef62ca25bcc327080a38125bac4912c5d0b0e7de82c296e723e487b4b6f936e219c3e591b092db25b44c64a458fba2fac65f8a4496cf2f6c38441f3a1d207cc6f3884296cb0424674868d2e112d8e6338c9896a734cc12a8257228a00449838bde9567433c5554a93865e0abc8c74a919746087e3048371043d2a3634190be95132efca664a8582a2472441d86c5234e499a540c0f50b8529f635f931494f716248834a7980e23afa10fc0fb043e4e9c07a4a77812a02448ba4a2795ee3b3c5518abb0086289a53ac5f100a929c6653966894db2a8c58a8113196d1b1636280112ad620d2534c5c50b823b646cd80f494cf19d440a4a65892a3e32531c0fb06da08dc2754a618d3a03d2105c5e32782082a2dcc5b9204d29763a38af2928f251c57b4a5995ee1d1c55d49478e822cb2479caaf0e8e2b2234ec255128d16e611b92a106de2ff42dc84ea8c375a5c0ad44df81fa137a2dbcc5501e913f6b06870c811315540444277829a050c2e0415d82ba056c13b837681131e3c59f406b8b163e1c0358b8d04f60a9c9b3406b88c6006c044806b02fe0244658832f0e0e23cca56408982fe02442c58d0101124d9ca2c90b9032a170c7c384fd0a1201cc15981af232906562c5869c8113162c34e858b1a0205fc044914d065e1c1c3ac94ac81130074079819502fe162c1f681e11a761c1c326866b0e961d64ae396e3104648bc4de89291a7e2b42035c5b700d61c1c044858b03c205fca2c85b700d61c1c47985c11a7629640ee81d3032a29747c78e870c3501ae0bf81e128b207742c5806b08c6263451980d08c3716d47c7861a94bb317c3f18495131916de0bf81e11a76516452c85b70b761c1c044874d14ba23cc02883772dad29762c5817f1a7619b41c38f8694b319a49d68239254e387c2dd88f30e1528768d793a90f6e1ed450e4a558b2e06043244a53ad2e178a528c7db13562e0c1af88571e6a1d92524c9ab197e26cc5de8a45ad6617420fbc0f31d4633444e8894f1b2a2c542e7810903ee1212520cb231a8a2bd20fbc0d506e607da51ece43162927d64fa8b16900320044574a399762176a51bcacd0afe2b3a161cfaf0eb22a4a138cbeb17062fb2137c24700863a9c6738df904de09c478282c3125928d61718dfd111528c63e685ec945b3c3c4434a2987f6044c9688887159d28964fd8a9d11d62b2a50ac6f70bd9279eba689e707cb0fec178c79507ca0bc455b43e587ca1e541238ea926ea38644e88dfd1bf240ca4f3c051162e2c8c92e83fb157a0c4c4438cd10212275c0b0886703ca10b24f0ca0500b90f9655c8ab307ca2ad24eccb3b163a396c5948aff07ca2c3a4eac9ff163a245456649a3854e2666790909a92fb27443ed897c931f0fec55e8b2323ea48d22d9cab715722af44428ab2813f2c5c5919233154900ce019809e809b01342d94703809a1c0a052c04d01490d36019804d0699260e019804d2ce91f3e019804d0f9d1b4e019804d0da52606019804d23c123a6019804d11d125ee019804d1d2525e60268033225d1c3e019804d0e1d089e019804d044d143602680330a190bd6019804d05e925ce019804d12e51e96019804d0f49120e019804d09051eae01987aa8c7f013431f4977809a425a4b1c04d006641aa4aec033009a2f12496c033009a3c9a1afc033009a0d7a2cdc04d0066166a3d6c04d00661eb2493c04d00663d8248ac033009a279a47dc033009a25da475c04d00663ffa46fc04d1869052e019804d0295135602684d48ae300cc02685708d6f00cc35b48d78066013495e4671809a00cc33848ab809a27520fac04d006607d226cc04d09b121960198864914f01346c34899806601348d0488b806601346b848818066013473a487f806601345f1487d809a463243dc04d0066222a1fec033009a0ff243cc033009a3e02171c04d00660b8a43ac033009a4eba436c04d21810ef602680330779218e026935090bf01349b743d3809a0f4a42ec033009a3dca42dc04d253d2166019908290af00cc86b4853809a00cc87f484f809a44f2426c0331fcd1976026865c909700cc0269048904b00cc0268898900700cc42c400f8066003a400c03310ad1fd6019884e8fab00cc42947cd806621323e1c033009a2dba3b2c033009a22aa37bc04d00662202374c033009a2172373c033009a21ea041c033009a020a345c04d10b51a0e026887c80cb0134032463d809a21e2309c04d172517b602688748bbf01347e645db8066212a2ecc04d178515960268b748ab711e4664407b8cc201ea2a6c04d006627fc5668ab705ea2c722a5c04d0066) (ReplayFast.packedGroup 6 0x41c17b857902562bfc59d8883028e2aac561804303a20cec5d4904115860c4c57f8739142e27444e98ce71bf2265455982410fae0b2428d930b0c7904f64508ce7027604f46e880d703ce177a0e8c12b028e2aac57f8ac300861fe44418125161e2d2456c802d01c607b4084813b113a30ec0e8846f19024bc20e8c125161e04ac0a38aab15b2038c5618aff008607b4084813b03a2228a0f6c12b0bea051c3fc802d11062d242f185e50d1a11bc9d881d1958604ac57f8b3b0e721fe4441894a824b2ccc2f7812b0ff2051c092874b0eb21f1c1f588230cee3b32092c2890256051c63c82f317be049404981d1040e07b4519933a85e73f7c63c804f0da21aac35787c70022405c179825904320dd453f8bca851304ac0a38fdf18f2013c2f787a70da21aac3578ec90b1e3fcc008808b0666126c1798375046a2d4c14447a7a75611bc5ef81090bde1fe45a48e5b0f4e392c98393d1202e215c4e88dfd1abe304c56c4857a3ca207c74d8b408f4f1fe45a4812b15fe2cec44187391d2a399c40f412b8eae2d543fc88570f4e17e442287571c162d2450b8b0f01aa098cb8a836f1cb62b6418f80e902562d9c2bc86530c9e23fc48388e3241259b431e88c3044207ec10190f7260103a6074810696cf1d5c42b8e0b0ff203541b78ad916922c3cb8a8aab01c604ac2bc88ff127e238c2d48fb32cd923fe5a48e5b1876410440f8b3b0f16335a42bc7f911fe215c06a971514f32aac58787f916922c7472d940715b23bec5d5844d076a017247fce7310af1fe442b971521ce0faa42bcb1d1556044c3fc8b491666182c44181a100ce449c56c80751af91fe60a88b328c431ebc396877305f30be469c448394f22e8a210c01b0926504a198c593125108be222870680db0cc45d6406189062aec036822f162a0bdc503868f0d26195c32a806112160c4c3c388070bda109c196c3f70ded08be0368b15045e2bdc17b8ea300c2270c2418abb0f0a1a3c349857f140e242c404877b0f0e0f3c597868b0bda1fe445e86f7165a5a6421081ea845f01b417b8ea300c2270c2418abb1a7e2b4458a87850d1e1a4c50390e7045e20243bd8aa3127e1e1c1e78b2f170617b43fc86f726b60fdc90a422f8eae2d54383911f160d01860368ea309062aec17b868d1bfa51dc58a8693140e1fe4596822f11d21e2c41c83ed0c420c64568806107760f341e7805d0c264d6c28892152e5e2a8a030c06d1d46120c55d82f728ee1a34117878b10720fb4310831915a21fe458a868f0d262cb44748a071d4e0c4c3c3885700c22dc448488fb08562a8c0c9821f0659215e3c387850c2518860368ea328ee1fe411782f7162a1a4c59688e9140e195432b87870c2508be58a806d1d46120ca3b87f9165a0bdc503868f0d2637e455d822f25b6195432b86211f262bdc23c871f048a20c637b87870bd91fe63a587af1f223d24737462195761cec52c8e73165908be03694771d46120c55d868d1062188439a873b14b22cb473987af045e3a04905825a8c4320c40368b1528ee3a8c6fc8dfd09062aec189868d0ff218841d983bb00ba0cbc9a0892920662cb43a587af28323e44740841108964ff49c68b668ff30bdc503868f0d263a8c55d868d07da50643fc8b2c906301b417b8b15140e1a3c34994771bf237f42418abb1d461a34568831907da5064596873b0ff337bc1fb88570ec91886aa3842689071d642418c5715a1120e03682f7162a281c34786930ff223fc4e1837f0f0e34fc58386210caa195c24185ed00ba1bdc1f8949a8ff30f2c3ac94f48d8b03740728a3080db01b4402801d108918be401910080db2e64346877b165e1fec3fc87090e0e1b14418801d00da5834317950f01aa12f490248318d1a3a8c418960d0f6a49ca362cba51d4620d441884110f6a1b125d2c44d0b162efa5cccb990d1a2e94751844d0b161dec5978bbf9bae1f8a5d2c68d106a20c420886c50f6a51da5ccc05d07761d2c5968759288d2e5e3d1884e972b4904a92466ba656126c2ab87708b63124477741d794d2034c2d8870d102a086c1d980a981521fa20c3c67d1db219ac9c381870f7d05860e781d702c12e4e59583fb05ee2c9c18989ed135626dc61d8867085a06fc67c879d0f3621ea5c7c79520652de63268e3c96eb28fc8c74b638f361f0a523cdf11f0d23ae4068b288f8f3f845b18ec889a711245ba436ba1ce1d5c001836f046e0dacb5284d311d5120e3ac87090e0e08ac3e343fd931a463a17bc12b05ee03ca178c5ef0b120f2c0a8880928ee19342de8ec90b1e32a42358a47042e030a095c48302560bc440c884507fa2ca4501878b0f2a2c8c3a591dd0e5a2b3c11e897d87f6089a241c12b05e22064422848312fa0ff42418ab905e22ca48ee9609159d0ff624183fd12fb2c8c3ca8ab90e760fec1238e050b7325f440f43fd90320bc42dc8b0516521d2c2418ab91542035457a8455138a1e144e9874714063ff4384845104364b0446a89252176401c237855f1f221e2c40f878707f916e63a585b909061d0630090e118260dd22dcc2f11032211409544838e822f5c2418acf0b72013c475c2370eb20dbca038c8a8b73120c5678c6905e22064095860f1089120e24197570c1e2c82241c48305e22ca450192511229120e3a08a6b009e0bc459484830b722b3a241caa107f6)) (q (ReplayFast.packedGroup 6 0x33e44e889cf1bfa12ec5668d85152d121e3c593ff04ea5ca2199c1490c1605442ce800301aa03ccb8a87570c3e1944242848709ea451c3bd83332a8913d60a4815101e616743ab860b01aa000c30f86512e2a121424384f507f626f461d89c311ce208440f868d0f2a0d8474f8aa489eb075427a89bd1876208440f868d06c2414227ad14726120cce1998f86890b187c2428acd14522a5a242c4850dc62a7a242c65123ad10d618f91da84bb097412f8301147d0fae30581510007000c06a436ba3760abcb80905a804f009c01185a88687003427a91ce8667455c87b42f389ce2e7a15dc2bb020d0906057818d02d905262ce8a0704820ccc568814901e60354b8a82f282930ccc56882410b3a007417b81492e2a0d0a0a4c333048251dc00e8148866709043ab83eb06d60ccca3b436b86d62aec120875707d6167400e92db165a51d439d94770e12580c383821b046211448d591890fc6233c87b8bf91b5e2c521b5c36b04810fae120859d100a3fe406a433380ae188217ac80102d90aee22687c12a1e3ff2137c407130109061208af70b3a201415d94070e962aec13782f7003a1134079884500ba337455187090436327215dc59d020e09bc17b424195a2281c2ce880504820aec17b801d089a03cc422805d22f602ec4848fef15760dcc179cbc11229090656883cb0b3a041c59682f70af20bcc120837f166a270c4738dfd129e0ccc2fe975701362aec18f82f517610cce030848485eb2b442fe81830fc629bc4c684352a1e110caeb8a5a857709bc568837f1386239c75382410ca2187c15d8abb063214742fe81830672562453742bb8e964bdca0e84511f6236fa137c24106e20bcc59a86510af22bdc50390f9157609bc58a806105762cb417a897513850bd63a5877b2d2a2cbcb9787af1e910aee32885791a8a156c4a68c6b0e42202437e83cd093509be1b890dd1866270c404969507660cbc1a98231237509061798b350ca22bdc55183eb066609bc55d8a5905762cb4a3a8241144e1e2c506831700b90aee29f874b05765a52179c61f0b3a0bcc56882f506870d0c55142f585e62b44328880510322114503973b05ea2aea179c805103221141798e1d08ee1b2c59642f395ee281c55190f91576296429c8b2d1fee0bcc67c45398ca2281c3a58455128a23d44e28de110120f34496449b8af22fe4635895711ca168c404877b08a6066431e85ed0faa0f9c76e447795ee221458a433395ee2a8c1378abb162a01846e0902112a24a74596426f803a2c842ce8af704de2cc487c833284df2c842bc859d25b639dc3a184511a8235ec568424195ee1ce4551801d1642281c1378b310fce26b44d98bf9177a0902137caf70e721674551801d164215e496d826f162a018489184790ab63a344ad8a4d01ae1bf43c387850e1d09be131801d1642167496d8af70e722a8c3888a0707d609bc4e192130ef60ecc597969523760cbc790825f20b50fae551801d16421674199c34315a10bce13789d0848309043c3892c8573573c3bd8afb05722cda06dc8050ef6036c5538afb057309bc55f42978e9614e2103cd0724024472017c075040e0fac14b93a3005d04f64ce8529057100be017865f159101064408426805f0bcc32f8a97159627bc0a880f300ba0fd4017927d24aa02fc02085f5005a252456a87350e962abc5698043247a365c4e8846f08e611dc2f2810902790a5e1f58075040e0544079802f00ba0ed419083f505e6126c2ef8d9506665aac2aa8b7b1ff627444e789d711ce37f447e88672dda34f41c5842915362a9c54f82970ece052a2efc15101e601744a48080893705440798e8917e10fae5028074869f0d946bc813a868f24fc4718fb686673a2407942f39082183c0a8918b2af203cc94c8c190dc9081e03a8841068e182c849875d040e55e40a880f3056a0544079808113c1081e103807485131f5446e42079082182c3fe90930eba197c1ba41ed82f60eaa0d0c9cf12ae274475386530b4a06343134125824a07aa095c79d04863802092c6e7117901ee2b18065127901d63fc8b490256049458e8b3300f61d2c03a81a123ba29ac56c91430e0e396c561831f047a118c18991f1134e29dc59483b514461b3c57641a180f62ccc03a874b0e8201ec59980750e960efa03ac1a1155601d4226805d02562bfc0928b1d00f61d2c53c8d8515062b0a0d0c075089a01ec59987f923ba183cbab94fe80eb07b40928b1d161e01ec3a58b330ff22d2403a936b13a237f44a790db08de1cbc7c8823d0f16068494391dd15b107b63fc8e5a80f71fe459d8e5b00f607b45a0407b8ff22d24092812b00f6041c4ec407b8ff20494599820700f63b042c5948d04f65ca444d834f0fc60efc4c694fe840f04ac3fc81251e3507b6095812512e22bfc3fc91851691074653b92a2824b2ccc3fc8125161e04ac57f8b49142e051c2fa8aab03a21d2c7258709043607b4561874700860c4c22a92c111ea24344e988d5124a081c6838e5b267e02ac6f08be5195a11bc7a987c3096a114c3fa42078bea1d2c384821b188207b63fc8b49281a31a472d8f5921ee3dc456c41d18256051c555804f0bea1fe40928b0f16922cec08382f70af207441318bd7204e396c82090f715b20c7c6328bdd13a224c466783c71bfa381c6af810b0bb507460928b0f0ff2) (q (ReplayFast.packedGroup 6 0x4ffc395839f271a0954246848903ba074c13a80c506360a1cb8a804b02b10c6e3a68c5684eb1d3462b93ff0e9a1cac1cf938d03ba074c7398cd7091a0a1c0259715091209543a687e3018605660ac815d04ea12f4385428788221cac2378215063628ec8d78ae515a20ed497495e7050e2cc218dc411103237cc00e83ed0dca054418d84d315b22c7455592651755134e9748f5509a6579c3f589ad18d602ec9098ace8dcb2c1c37280db00e91b965a58b3309a6353456846e38e9a1ebc25893ff0e56104412a87a88d9f08ac3a792f28cef020455741df83be3882232c0f50b7a16fc2328ff100e509ee035827b131a06041d89169055a004210bd0590f261f0a064cca910721dcc1d085890ee61dc4b5f8217010e118c06485e88cd748044fe402980522a1232fc5bf0b7a03e42358e988cb31fac5a246418ed22c322efcab9003a2b1229fc24f07ee0d8a212c9b710ce26ac5c183f9023e10a2112c2f7164e008455c8b0514062014403877b044a177c2128d470e6e407c567823718ae1c343ad950f03ea21b429f8ae3065e2e7c88e45df844a2c1432d8a030cb21e1c30988b905ee2c9c0108ab90e9e315c5678edb0e9e315c56782f7164e1f4418f8dbf184e334c66783f9121213d2112cb050cb6280c32c87870c7a230c17b8b270042086c112870304420c8c846855b92c2167c5b5454d8f9623a40dec427037a10ba2a5c7870e36150e31e81fd203110de80c863c84032c140718bf9199e169410088070689080658280e317f2280c2d3843701c62fe42d2865b0cb2333c3c385ed07960cfc83182010f9914fe42a8b02804327b418989b710ce3e8c18989ed136e219c2a08745136626543c28c89004226ac65f88051696193429f8787223617b4309855d100e22e449c842f03ca06f40f5854d1c66150c5c086510a9614d42af90db15ea2c4c35685f30ddd152e2a586f68a9b24e442c85370a970bac80785628a870c4c4f689b710ce26cc4ca87450a8214fc403842f037a1e1464480210f0e184c45c81eb03ca1dec21285ed223626ac65f88051c662e042a18d95160617342e7853502661bdc1758dd08a8715741f68b4b0c9a1ab437794190be6351c578855f0086441437b4541879e390229fc74513da26cc3c28313191200844db88670a7e06f4403842e8043008401282728a7f0bbc1f6853f10622c144028b4b0a861e5c3cd85410f22351c5c08633084a50643568b128a7f27b44d58cbf0e8a20145a586510f0e1dec2f68613084a1bdc47485990a8615046a38b8128321ab46ca85cd160514e64f689b710ce0c4c7d1451d917213d60f5842e89a72aa45758b0d164e44dc56b44bb95422b8ca708405064e47344c0449dad2e17a2243c7b71fc5121618f906e886f0c7c21b4403a70e0f9640a92910e110efe276864f0c4900f6235846308d2162400e87e30cd600f21c4c2af1e023d94091431996ba3e1a183c30706320cde3ac83be86330c1c0a880f3010201740ca833714162af41fd89150632263c069864d226a2c5a0cac1952de10cde0a880f3060e0f2c300833b100a0bdc19b864d1a7e38e463586910a9a162421a433781e60f2c18f83fb066600948db89ea86670fec48a8a3501a615d42df430782a203cc06d89fb020e2c24183956912f90c1e0a880f30eb21e5406d89fb067620141fd8a35103e365497b92ae85732b540718aa682933dbc1c440e9815a0d9206dc0db060e1d2c87c8d0701d200fc88e40e981d20c1c3a580db21f21c2410d814923ba054407982b915e627fc54f8ab707f64b0422a8a5d0626010c46a894511ea24344e989251bc22f941878cf919a23d4c84f892d10f50ae60a4815101d2036c18391dd0b3a03cc2bb82b905ee113415d805d1b4e0cdc5bd89d1139e0c9c7538dfd18d624c49ac8c9b1a2a22ac38086ff022e1f3215cc0db060e1d2c87c8d0705723cf2183c0db01d2167487c814902a203cc083974d060e183c1b8814713cd0c1e0a4815101e603a406d859d21f2041c17b8307029205442ce810705ee194406d90f901e6100c1b5805d261e0eec69b89c90f2a219c72843078af2167418383e5162d0c1e3488897181e334215cc14902a2036c0748d0721f203cc2bc865119be33e43c58e8104b60254a6a8ffc81b705240a880f306660bdc32880db0c82036c0748485029217d40a3818306660bdc328815101e612ec8a392e91b4e43aa06dc149090a17d40a880db1ed603a45eb875903060ccc17b80f31c96391c243878b0e520ae424e93071b050ae632889432aad036e0748485029217d40a38c4101d212140a4814703060ccc17b815101e61b9425d833701b61a5c34a82b913862744909930929920b2c1e8840b0f0a0c1a15cc14901d212140c1815101e60ccc17b81470dca12ec19b86510af23a9c013974d26120c7c15c40dbae9a19442bc90c513a23a9c01380da897705447c384d3107d121619982f7090a12ec27a44858292054407990a7090912ee19980e905f612ea27ac2f70ca220140a481510a9a03ca25dc0e905ee1944402814902a203cc25d84f5110a152a27ac14902a2263c07944bb9592221456942fb8e960bea243c74b234a4ffa199c59d089a052402e80e90576054407985551b7a201425d944881d316740a4815101e6182c4dc80d52e2a000c19982f7020e1134074805d090e) (ReplayFast.packedGroup 6 0xbdc593874307f62c1450181dd159e02bc18f87e915c626b45e38ccf05c62ca408d881507664e1c19e846b16c1077609b8af505ee2c9c3a183fb14060aa443687e915c630fc0ee89b313562c8c1d98c891876207c3c589a5065e04dc57a82f7164e1d0c58294070ee62ae49bc82af054e0c4c10d80f52676292c21942a9826e2bd417b8b270e862c14594811b12821fbc4d58ceb097507861ac835500da08dc07a960483bb0fec09b8af5160a280c0ee89b7073201a4290865c83bb0bdc59383fb101231fc4e189c90e6a131439e88e710ce1b4a09bcb0503c22c8c17b8b270bfe2d444d58b8304da2cac154878b03ba2c4c16d8ae3015e361492c8acf154204dc55c42db85ee2c9c5a889ab17061e2c3c68b2503ba2c4c3cc8797136e219c39b802110720fb416d811902261bdc45b91af16522dbc0f5853b06024f9c56742db962626ac5c1836506d21f6c3ee8717149107760108c6320ae20e408481dd257240042078ae285530bdc5938b5113662ef439b85ff0042280c29d8ab9048e0d7c38f846f05ee2c9c589805b0bc109b617b8c0b164d087607a826d08c907867398b0480570bdc5938b131406259c50f81588043280c17b8b270d1a0bfc589802115ea1d0c3f789ab13662ef40e98b23197e2e0c353802b154213246858a4e83a732fc88784792242174c3cb892680571a3435382ff0dc62cac35880210056180c17b8b2715ea1d0c58987ef135632fc5c18a0303a617342ba8729165221b457184011a021b448e341d38d620bfc58981e10d4e11bc23c8b23148603d4399823d1d9e2b8c4198f870fc61b441ae402b95ea2c4c17b8b270e861fbc4d58cbf221e26cc64489ad17f20b6c5018b051b2a37043198dd3148211bc23a8119022e0e7c3b287331572224c3ea823d0626374413584a9043a074a010c2f7164e1b8c59586b30d620bfc58981e10d4e1a3450186f5165213944d989ab10c62ef465f8ae3004215d46d2840115421b6436a86d100562c14319846f09c634b455c8b23299a466c592402b81ea340c154851480431b8c59586a703c200842ff8ced0da220ca010c6e30dea2ca417b8b2714062cac35886a709ca218c57189ab197e26b45fc82ff16261a345828d951b8218cc6e98aa108de042430684010db21b6c2718ab90042169406989290055138e306804b0eb6138a37ac6e30d9b2cac344c83d0de910661f980ee85ff0bdc59386ad1bda2caa0f0c68d05ee2c9c1f681e10832025417f870f16561b343448e7e8e1f1064353882d081e2b8c387872115711ca66438d948e430bdc593839f0dea2c8c5948737069d1c3e1a386f516511b4e3698ab88833078435884188d4f1a9c3718b2b0d621edc5928b890deb0a2c94c86e5959e02bc57146e385ee37b459346d39406089c62b8ace844f0f2c113831f2a511a9e3c582f7164e20a470d8b2a8d130bdc59387450e861cdc55c8af517f62c8a037c0f500de11ac2e18387216a030c1d5458381764bfa119c31f233901de15682a700ee004427d93290465139617b8b2716a213944f68b2304ae2ae2272c2f7164e27b45a88ab927fe2c8a269c785142913265898aa11b3e3cc2262c2f7164e1d2439f8af51ce62c8a260c0d3198912ee5718b83187612ec193919c897b1a2c45e4485880e1bdc4554481822e213a219d13f15410c0e1fc87c285071ac442441ffa3fa1d92052c2470149064e1898ab9061a0bdc5938b5113562e0c4d98bbd0e6e280c0c98583015a0a0c18141938bb61c6c38c81fd23da213a057c3ef076a10cc4db886708520c844d68ccf067e064c7f692091aa223f41c58de303fe06e4057901a887f1bf43ea443385ee3dd220fc36115e90d5e17b8b270b3a08dc1ab80d3044a37d21a7c01d05ee2c9c501886c868f0eec17b8b2714061d141898c7f0fd200844db859d10ce1e1c3c2831b8a82197218ac01d05ee2c9c39b8a03065e07d43f48b05136626ac5de8b83197e0c041148aa109b20c0e29d8af486030cbc38882b984ba416c4fe4267967a0074591421582320d940e58dd283a7169caf280e682b31fac4d58ca524c62852006ce730e9a128c588815903a637cc00641d389ca1d34850848f0b221cbc1808f692b3217a2006caad163e044c56d80e301e62d1c18f8711068e2e0c65f8e1306ce1214a6192570ba2072c3b288c918121204006843304a2107c133948682b32b6c7398b11155a038c0798b47063e286c3a6871109462cac3538159068e32fc0e98b1f0226530c84c848524ae174436987c318121204005800d18961eaa0e9c74d1ce62c4418f80e302b24284247872f047a0c041b38109166a509c659415997060d1a062c3352ced01263a68c57103239cc3a68215018a3d440ee82871be610440e9882b06061b8c1f682630e22128c9748159063605441bc82b9009208f487693c70992131437a42b996362c0c566831515c101269748da3009223dc7578935136e174408984bc8093368c47888f71d5e333c4ac8935136e57f421f84bd0226495c2408917123621cc024834f1ef2035c15c87010fe912f63f58aa8863739cc58a8e4311e2333c8334287984a09d624790f70bd1056606297150e9a3d4400e8215105607740e9804b04ea10440ac870884eb39cc3a68c970c1a13040ad81b119fa1a220acc21b15ca3c444d68ccf288103163a68e7319ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244124301a44a4802139c74504e50bfe08492b885ef20541d9908085531124a0942a18f9a22fc2f682210792407a136c4130ba1080619287d4830f496c06f415d8dce25aa08dc77d0bd902be476969680ef219445f40558cfe061a015cf0102aa076c0d2801680431564ae386c8800b2c841008acf015e2b8c13680210236204c0158005154217dc02a90f700ee2ca441e93a919b2529a03bc02b02360014550826d05ee2c9c1008acf015e2b8c01088130bee015487b831f00ee1fa44d58b83135a333c3bd8dbf164a086ca0c8c1f0189046e17b8b2704022b3c0578ae304da00ac03b87e913562e0c4d68ccf0042001455085f705422ca43bd8e9d1b7e2c94069821b023620e4375812103de178c0ae80c521ed046e08d8201159e0bdc59380770fd226b46678021005602bc57189ab170609b40028aa10bee0a845948e9d01ba36fc1e5831f164626dc4338c6b07da4c3451c855b10110a8650e93a9235e57fc1f68bd5225a357a002c201159e0c7c17b8b2704da01dc08d87e9135a333caaa91df000909be3f489b710ce26b4667805f0792404c072890f0fba0c8c19294871bea114c0cb87cd085e22fc189822084db2cac03b82f7164e080456787e913562e0c52f823d04de2ae4150826d16450a861008acf015e2b8c01590ed281a12544c6911c84df00ac17b8b2716560fec03b87e9135630ec2e38b931041080613782a104020bdc5938ab913da26cc5de8b23299a2c9412e832f005640943f1426f85ee2c9c1008ab913da26dc4338ae304de0d1c7eb800596520ecc00242a185422c941548b2b17120f6400242a980ee0bdc59389a51d2d0a86197802b223a416c1578d070e4a1dca137cae305ee2c9c4f689b710ce26ac61d83130056171c595927904de48ac2164201a80e2c8c100828b04da2caa112c2a71dad080611b807705ee2c9c08d8b290fd226b46358bf90b3a08946468ae3065e1c3422885ab29ba31fa09cc1e7021e04e20e3d4090bc101de015802105ee2c9c3a287370e862ae420f8b2280570bdc59381c7159e00ac3a2873708462ae2015c1c7159e00ac59480770a22457417b8b2702362c4c0e9c8150c9a3b5c0e9853c80ef071c567802b16520a2c595807705ee2c9c08d8b1314061fac4d689ab136e2fe461d8867236646b47708881084e0ecc40a864d1dae38f40e9c4512769071e17b8b27023601dc58987eb135a2fe44db8867235a26ac5c18c3b136626540158b29015e2b8c6af91ed071e4a1c0e385110a324e1c0e9968f116e203c41e8b2b236619c437b8ab9061a1e7420187350fad074e17b8b27015e2b8c0158b29038e14449c387eb136e219c03b89ab187610b41898ab903a62cac8f28b25102a2e5476b41d380561a2459441c782360bdc5938b130fd626b466789b710ce01dc18f920913562e0c1c791ed17f246b461d802b1652280c30988b903d610b444091b30d9900ae03b82f7164e046c58989670b3a280c3f589ad135626dc5fc8b8310ce46b4986802b159e357c931820127ce05be25e968e805705bc17b8b270236280c58987eb10c62b8c0158819136e219c4d58cbf136632244d68bf900ee259c19781c715720c4c29c8f990ef636741d98b2501a60d6410d826b047a091c1218b230fc6497c3d7844b08de4e6c2e886330a62072446b41c785ee2c9c08d8a0316261fac4318ae3065e26ac5c1807712ce0d5c1b68a0906d2472c11e846f03ea43b4591416f80560bdc59380210e8a1cdc3a18ab916462bd402481c6805701dc17b8b2702362c4c3f589b710ce4c344d58c3b135a31ac5958ee11ea600aa03bc16f00ee2ca20e3d419151d064e0e381cb203905be0b7883d07f62caa0b7c077165205bc0c98ed707b60f7c372419380ee23aa0b7c077101e2ca203bc11b162616740b783b3079e0f341dd83cb083a2b8c5678225065e046c17b8b270fd626b45fc83ed1c7a1dec6ce8b2501a63c0465e83a900ee114417b8b270fd626ac65f89b31912265450187850c2618f448987070e1a1dc439a95b704361e2c55c826b0fae09cc1758859095a2fa20b7c2f7164e1fac4d68c6b1012046c2ce8224826f0fbc1da831f135a26ac66788fd1706404cb7f8ecf067e489c1c680dd038205bc4ac88ad0af61f5208dc2a1159e0bdc1548b29015e2b8c5938b05026e2bd43a187e9135a333c17f8e9d01a6046c3f0831882370aa459482a1159e2c1417b8b27026e2bd43a187e9135a1dec592831f136e219c4d58b83199e046c595802119522c4c0c98b230fc6506407a83ed03f61ef20c9c2f7164e04dc57a82a1159e0aa459483cb160a1d0c3f4831f084a26b46678e9d1db626ac5c189b3177a265408d8a0303a614fc46b855f0f2e1f5c3c3819285ff2c143018aa10bd62c4c1548b2905422b3c17b8b27026e2bd43a187e90ef62c944d58cbf170626cc5de811b16560084501838f09b20fb4a0c8b2285532c1408d8c8716550a8609b8b0515ea0bdc593874302362cac1458b29069e2b8c19782a916460a84594831514210aa6582811b16560a2c59482f7164e1e1c09b8af50e860d3c571832f055226dc4338a030fc632a407a823105fe1d3c55c831326f20ecc49d8c7f0a220c6a17fc0f504620cbc530870b26f211ac49d42db927611ac386823106a22a02154caf505ee38d459341dd8bd638aa08dc13715ea) (ReplayFast.packedGroup 6 0x36c0a880f3089a00141fd8121005a035400197151596289418f828f160500b6010844d000a00ac09081230e96040c0a380850e1240e4016410382460084226800500560484870815101e60fec017874b249e1c4406d89fb16060f7c91a89d113ae239c4338227159624a41b781028243054407983fb005e036c2fa8120824700ac0a880f3005e036c010844d1612048c55a816f06d615241fd8cd113a237f46fc8b8e82df0084015802f01b61062091c02b005e036c01090f9083104863078a2d1605040e12d801480d724c4315820308821f52020c07501b62c1a015c02b00ea036c0108b0680570084035810301e6048c01590f7008204840e688150d0233444e88f87039e493c0b741cf889a007c6fe80f306fa1f9415a800501d215e4a8d928a839b01ac01590f71f0e4e1c27f8e530fc50486020802100d6040c0798123003e2034407868107663344226837d0fca275c433800507f6109c1898aaf251203a2081c83b0612040c243883480831f94346804102420d3a020c02b00d643dc00f802115a2010440a880f0d022aec71f8b2d249e3e1c0b7c25b092a16143f8933e80830084226800507f6007c568831f140e1a5c34a8b0707664e1c288816f103e27444eb88e710ce404c020416f805601ac87b816e824700ac03590f7003e008422680050c9a205440683b3270e20ec28880f307f6048c40f816f8f161f8c1cd877282470fec4e889d711ce37f44338b0715a2281c65b95550ca60c7c904816f085101ae00f8021089a048c035864d102a20341d9883b01e60fec66889d710ce06a42138313157506a60798cd113ae219c4e88dfd11ce0fec5688a6d24da388c0fb8373047a086c213875325b1055e2268d95000a0df43f280e915a101ae010844d00d6055c41d81cd1f7639920abc157024600842268d95000a0df43f280f301d30c7c6688d7d21fa380c4e889cf11a2082447389570c4e189405a81c108821f54456824101d205b20abc01f15a101ae0918021089a007c0358ad082470084226868d1d46048672b883b020620d2035c31f00d620ec161406b8e220014079806b1e265752081c7b5020501ae7518d9501e607dc66889d1114237f44a78b2d00022c548cc85cf20aa1762015c021089a340463d82af066a007c09184f9173e28fc886880d24e6148c3c5883b01e62b440c1831f07f617e41478e01133e51d413e8ef0804307641d1878b004215d42c5800501ea05540b2802b00d6240407990f1024101ae0ec802101ea162c0358388824320744e7895705e618b2035c1d9004203d4780858b07d20b6a015c1d9004203d40aa858b1e02069400b81cf07d200ac30093a30dde0e2449d8523173d00867c3812103b2393c1d38777088a008493a90b28043048472783a70eee111427f84e71a0201ac197816502ae0d74002802107461e2c3268687120203cc751862912a620720abc1211c9e0e9c3bb8445065e18042e080d302ae0e1a090c1d91f0e393c680812104f609dc2e085c30352180418c41a9835222ca13bc45f04ee01ca18cc06b1c9e0cbc2da848284f734040ec8f8700d60484727832f01a60e1c304815704f60c64153807308be2e8a18cc3ad0eee2f9c22285bc80d701ac5c6427b91660fcc0d4c80b1e063b620abce4f065e00841d1878b02a24e8c1e080f313aa00140a880f30d22320c0a880f3005e1824197831d1d3a3424bab861c824307641d18f871a02008409081af036203e40d483ad04f6032c156876f08c607641d18f871c9e00844b68a010aae1804302849f00221ebc1cb412183b20e8c7c38121088a1dbc93a85c282430e8c7c38021063218140908e650f6a127c7c6412180420e8c7c383190c121804680877700d6393c197878b01e63a8c254881c804316240108f870b1217bc2318a00804316247c385891a02055c0398465072a0e8c727845f09fe0cbc7f0896d0b62575c99c838726761254008812117be121c01043958182393c27f946c82af162468085ef03b20a9c0ab85bd1d920e5413bc98d088a52820abc1d90b1217bc1a583db054e01c41d2914d131a52845c6815708921a1c2f285e1107e09dc36887fc874b07642c485ef237a0d2e15383a9075a2634a508b8d08920d2a1d1c77316ea26341978a3f054e2da45d143978d86078a035c2ad054e01ac9109367002215448b48a55074e465a1cace4f01820ec20ecc3950746463c1ca83a31c9e0e94680858b072e07621cac41f072a0abc0918b9f147e52a48868525294e13121f4c2af09f10e56219841f01ea0ff472783a1072a17bc20b84230ef2111422485051fc228042e093ab0bca0fa408186c90da2561a1cac3fd1c9e0e841ca841f09762404a3288151db252a43b99241098b3ff43e244bb87fa393c1d0877700ea0ff472780f50866107c1f684450a0a040c07984bb0eea170432680d309ce00146718acd146e1a4490f9234897703cc03a86010c12018441084a993a237f453641038822103c08144658bde3dea219c41f125203d45498f2309f20b6a211c6eb23f1107e035801d23f2162c7088f86883b036c4c84419860e2b2a1efc44d15150e66011802506890d762de8b590b850d5e440842f2d320f1c50a435180ba2baa1a7c0f3168d0d1e27884ed14610c6e76c821c862b106477640e987920cfa058c0b101d102de6568327016e)) (q (ReplayFast.packedGroup 6 0x3344002878b1ada1a34396848904aa570c2cb81e30c8a06b40fc402f800e2c540798753005604b4001805d1c8637f44e88b7b0f1635b40a487708057001c0178041154600ac01e8997107603cc001805d07ea5c540668dfb160e281c4df826900762cbc0d1965f15a2001475189d1139e06841da8f7711ce408c47e895707161c041df8293113100f6003802f162a0104551802b2e2a2bdc001805d165a00f439c847901e60fd46cb8b2f0eb229acb55402f80562524020402b808200ac0338077003a00ba03bc00700ce000c72a4067800e2a8c1b8806700ee17f4870409b921627448d8842d195a1584092407780060174003807701e60fd40208aa300ce27740158b1505d21d2c01d8d07000a15b40464077800e0104551806706e245f2033c041000e2a8c59680671076387401e4067800e00ac551804102062bdc0838005165a2aec001805d01e61e545bd847713a230cc86e402b800e2a8c10f800715760104001805d0fca2b440338b2d229e0d3c01e85c70055019e0038aa30c12001c020800300ba1d2c31a8d888083001c03a80670082242455d8003150e0172033c007154601d406d8a6b160d01060038aa301b62c1c001805d0176087c568403d90761c44003801d00530b0c014402d8b8e00ac016402f9076001c0018fac805b2cb4003c02f01b60544079800300ba001c1fa803d00822b2ca03802f01b6054407981071612001463485f50c162c0c0168af0808300f401780db000e27ec02090a715390106017800300ba05440798699121223c47cb8915025e355201ec00300ba0544079802f01b6001c55a803d15961a64805403d800e00bc06d8ab5000601741dd815101e60fd44fd833b007a0fac5788147153a010c18987870e8e3274213890b1212339c6358dd1191a1dec3c281fd1616088c15d88c5000a195c341403d805e036c0038ab5000e00bc06d8151000601741dd80f3007a26a48ee8b08807b0c9c58183bb07ea27ecb768a9d11e237f463588fd1216274464683c3195a3b84020402d88f20232003c3370c020544079800300ba001c0168677007a162c8a586612e52163c3f18211018500f6189815101e6000c02e802f07760fd400292ad246900b6003803d005a087c0a880f30b8e000c02e83f50c022a540338113110e00142c58dda80cf0544079874b291a16ca016c21f0b8e000c02e802f0776054407983f5064e3f5c4858dfd187249fa003c0670c02000c02e802f02a203cc0038ab7155e162434c8434800f000c02e802f02a203cc01e8007005a2b32033c03d00ce00b455b40678c02000c02e815101e633846bb8327005e0eec7eb89a91aba2f4c58b40418a4223ea01ec601005e054407980671ce60c1c15a402d8b12054407985f5000601740a3802d1aee38ac03891bf1b564ed43a58c99064e1f1c5b287f30a8900b6001805d02a203cc01780811eaa2abc5648b9d11e6010c18983f5084e242c4838ce7187637445bd823d0f163a04828402b805600f40168ab7003a000c3ac87090e0e583493985511a4500f6015803d02a201046a58aba80830544a3b8074807b2c640108029800620ec014402b84c6000c02e802b005a26a451783b3240500b600185890bde00f46548a010b821c341088ecd105e030a015c151000601741938b2f14de2a2200fc60501a900661078bd080071f9400c834f02a2007c4808075000651da00fc7e500320d3c01580db00ea007c00e8151000600b441d80050bba026a00cc019008200bc58a8041005e01dc0168b2c80ef010403a802f003e2b44001803b000a15fc00c802d07f652c44e88dfd10323a8c3f2831f250e357c12688d1114d01061fd812313a2273c4eb88e71bfa253c635886702a6010404f831f1a7e0f2c8fa9287184636fc90482270c9a2f74126888b04420ccc03b9072813f000c984404187f6048c4e88dfd129e054c7c983fb024627446fe894f02a6000c10f8df9005a006402790270aaa5d3404f86dd00c201020a9c0db07f6206400c802d089a27ec5848d950a92222c56595fb000600b43cf844d0032439c6e4409f832a18046fc8dfd07f600640168003043e31a4033809f17da49aa091c02d00065322020c94f1bfa0fec44b8e370fba2a545d88aa4803300640018041083a00ba020c12300321134002802d0006010400f809a824700640018949083a01d204dc09b0af22c1a081d2370709006600185890bde048c00d84630b1e28042e080d302ae087c53587070eae014400c816f020600ec45987e310761fcc386831d01e6060c0b0841702a5060e01680032e4e006c0c290df02a604241f6852a82df01c4548410394d6087c32680750d0e007408182e682af17bc091858908c617045008929070d040e0168ce3056900b6081802d0e9639cc7fe846303a2048e4c68ca882430184086ce5d1629040e016810d0b12040a086c02d0ea639cc53081038ea606440164085a1da3c64318402d8056036c03a802f010a20ec83f80850056036c03a883b188a007c01640858056036c03a801f010a043417d818306723e1a042c0f3000600ac06d80750aaa007c017844d000a15e44a48cf91d4627444e781571bfa06a43278653162a2cbc5038ad1196e045c4fc831f078e408c518402b805600bc583402d8d962f3a015c003132100863bd8074800700840158123005e) (ReplayFast.packedGroup 6 0x19b400243df8c7200120b9c173000905e60bc800482ff05fc00243c18cde00121dfc6b900090e9e3548004874b1a9400243a38d4600121cbc66700090e5633280048723198c00243898cc200121c3c50700090e1635a800486f7142400243798a0200121bbc59700090dd62c8800486e7162c00243718036125499f4025804a152a1a6c02306990dbe1fd8a3486d717eca74412b881604aa09ed2a902790d763ed8a388673194476e433784ee54120d0c579034109be08c848080b3016413741118d2604420afc15f01b50cd68df856e8667311c06d431989ae01d2016d0f7005908b62ff822c860f1d2480742fb812a1082179c0230d890bc62c9858485d31edc4f242e7804a258a161c73b1b01018635f80608577162453042b7804a1c0a14bc091102d0a4e2c48bd8851f180c7ec428d8b1a3d7a141c58908b1015619a805482e305c40614105820a03d213ec6d7024509ee30c812084ef4fdc091426993be0482130cb4d017d096e5a7809e848b191c00242238c96001210fc7370e3500b6b4b802c8007000c32c41e180060782108c0030c8107e60018ccc83e7000c0f941f7800612da047c003011d0136001804c83db000c4c441d980064f2a0e8c0032da5073e00184be839b000ca2f41ad80060ada0d4c0032a05068e001948a832b000c20d41918006579a0c1c0032be105be001937882af000ca8341538006585a0a8c00328f50526001837a828f000c421413580062b02091c003166104860018a12820f000c423410380062cfa079c00306f103ae001837681b7000c5a240d580062122066c00315f9030e0018b1a817f000c586409f80062b5a04ec003155101de001875e80eb000c59c40678c4a18ac0e280b880c3122c2fd85e080bb0524395405795ca0e445684041976e28fc156801121ee3f8c282854f093900f60018f84807726340f6402f80061f9c5a2402d81d60342015d3d1282500a60018833050620e2010c00322f20a0ca0c401f8006284c5758b3f02d6059c1a3401d8006210c09e4007803a0012001c00700060174015812d005e2aec0168b150042390c6fe890b150e01d400f883b274a007c0038021005a000c02e802f157600ac0968b151c8637f44858a8700ea00a400e80050afe23dc49a8113241617443a5856c803f007c0108007000601740178abb005604b40168b151c8637f44858a8700ea274447b8935022629bc0798cd116f6068ca588ea30f163c7ca1987f308fe35b46fd8d66805b007c017802b025a0dd4001805d000e29bc0178abb062600ac3f2802d069e0074002803b165a270439d89a911e223d46fe83b307762fe4644890b00ea0274216883b026a4e944088b070c9a46d201dc02f052d00b6001805d064e001c0178abb005600b401d823d007a2dec4e98bf7253a2bda01ec78b1d0100ee003802f0056000c02e8327005a29bc096828f14b2289a016cb2d28ea11f2010c01f005e00ac0968374803f00840798007005a2c54001805d07ea00ac0178abb140e007c5968ff729620c4c39d89d113a6275c6fc899510ce1f5c213842d23624adc28d83bb03ce2a3437c963d0f9d007e870917b0e9600840798007000601741fa802f157600ac422801f051a2bdc2b581a2805b000c02e8007004200ac0178abb1c1a2bdc01690e30e962c1c06d807505d211544e98836805b001c0178abb0056383457b8043004203cc001805d128e3fdc5bd89d119ce0272010c03b004231e43a5802c804300ec0158007005e2aec0968003162a00f44f18a5915ee010c010823d1ba223345c18e42804300ac0038b15007a044c010846f195500860038b150056008409680030ba225547578e42807b001c58a803b005e2aec0158b2d1376408457b403b800e00ac0968b0701b601d441d87fb0ffa00ec30a8751005100ee003802f15762c1c06d807510761ff4001805d004200ac09685f900762cb405f955d165d00ee58380db22fa01d2010c00700422cb43ec802b005e2aec503800300ba0c4c39d803b01e60fd47fb8b7b13a2274c4eb8df9132a219c38c871b0fae109c21682450a6a146c31f81e70f8500ee0038021165a00bc55d800300ba0074002857f0af22c545838c771076449403a40218e96001c0178abb00561fec3ff803d165e1554010800300ba20ec01d80f3000a2dec2bf89d308aa34a201ec007005e15d4015812d0006017401e823d1e321cb4397878b0f5e1ecc0798d8900222deca7189d1092a37f451e403d800e00bc55d800300ba3b3c6fe890b13a22a1c03a87fb10760a3441b402f805e00ac003800300ba1f944a4875900ea036c1dd8b070b1217bc48c8a6f2cbe2b4405d88f1121231946aa834f003a0bc44e188e7067e04bcb7f402f805e001c58a802b025a000c5378e431bfa274401e94b101e500f6015812d0006001c58a8e4311ee24d4017801d000a048403a8029803a001c41d8028805f001c58a802b025a281c001805d005e007400280570afe2cbc01e883b0ae629bc721965f15a22e9c08988f111ee0ed41308bab0d1e23f449a8b0707160e3498c829902d62bdc832897a807b001c58a802f003a00142bf802b025a000c03a8061174d00be0038b1501e6000c02e83f5005604b401781a31d722742017c007162a03cc001805d07ea1d4c015812d005e12c420a8e43019637f44e8923516f6))) (q (q (ReplayFast.packedGroup 6 0x408c80981ce8347027c18f81210f061e040d682e312fa24544739023244e039444c414b8422052c09181a304cb0e5467542118296007c05f8123020604842bc803d01b60e041a781cd23ca27447538211013e33ac3268ed70cf208e45dd9500842347944eb88670af2273c4fc89d11bfa239c3be877f063e297c6af89591fa2404c179811b0c260d043e688b9056e099408a810b24ed06a638082f2829707dc1a8801f017e048c081812107de052c04f83b5007a036c3bf877d03520d3c04491e51c0227444739023202a073e913889883530d4404f83b507de02fc09080070af2040403a86f92dde59ac226911511c6039412684371c45040641e880f23e60b5c03881010e1a111c236418b874605941fe414b86a20fbc0fb801f017e048c081803d01b61dfc3be828b069e47944e889cf13ae37f481188fd10ce052ca0380750df208444ac81cf072a15d41d18815205a0ff20a5c35107de07dc0908135062637849ac89db236210b431f85ed11721f34085968e803f048c081803d01b6321c33a834f039a47944e888e71bfa12ec1f0846b2c7200f406d81230cea040c643834f039a47944e888e71bfa12ec1f0846b13ae219c4e788fd13a602243be877f083a033404f8a5f1abe007c7e980d3102a027c09083b3270e10a421381a9068a0c4c0c58542803f040c0918c87069e19d43bf837301ea162440a81fb01860ecc9c381130d2210a421382df03521f4c0a5801f08ea22321f0c5c50b7a034c1f0870d102a2dfc04f44bb8cea17ac30180c3013a36141c7835119d6027a20ec1031ce601d437c878d08d201d429d870d1b8e04d410d91ee834f0ed41a8402da11e118c90085890be2423c95a852d083a55d40d38231005912de1aa8359046e0522223c4471d890eb645980070cfe015433e880b01ea3e1c17d8b5f08c641f420c89b1075a2f340c281db107112a629384188783203440783c1270d127e2c48fca893b0ecc1e5881501b5126e32685a289270604068435386aa0d4c9f7844a815f43dc2f189cb015d00e63a6803889230dd43f1411b8efe046a23fc68d011d112e88b94eb00310e161df838500211006205959f00090aa68018ec32b820ff212bc38b072618fc0b487c2809326b463582bd006319444c8402980922b640148aaf013e1d143f789b710ce2a1c563840104ae00c400d803b1cca493c1544401a892012612b8029007600c400d8ad1107a1004024916484af00a4557809f15a200ec3dd87af0d622b549f5883d106a0fb48254029806200ec12b84490886112c5e6802884af00ec248872f013e00a411e87eb00761ee43d78ad113562e0c7678ac720fa459441e9448805300ec20f803b00622b4404f89ef0912124c564847f107a2b6471a84910e5a095c4318ac720fa00a2248c74f007511fe56884010062112c7624049abba4ff43f1844b0e6500c601d89ef000e00c43a7847f15b201245648491135a26ac4db8bf91706219c24e87af0916107c9ff83ed047a095498683630f520ca47c380f51596194424d920e893b11fca244491813e00c423f80491c6a2b22024cad900761d3c024930909174864010447f80762b44018874f107a4a644078ed519f900c6568803b00621d340808ad90c424c22080c74d020100c656880310076001c56c93090f5e39943b989b108fe3cec20b447f8a9e0e8617c925e85d30d1c31640c98df21e84618403b85d22b6498483a1158e0ba456c80c915a2027c12d8ad313de001c3b08b51135a26cc5fc8c6b12ae2ef43c38f0508fe2b2c0fa9213143e1e1456683b30bda1ab41f384831a02122c41c86eb007610c43e68339241d122e83e8f870f6a2da42d84483a1ee2dcc83e8f0088ff027c003847f159a1ab402d84818bd617847c3858f0892528499d447f935632fc4d98bbd013e27bcb16835f0b362abc29d8ac888ef21dc90943a185d22b644f7809f04b621b2174cad315a20ba456a8007107a4a6404f8c87159615e443042e9907a203c1d99299158e3ef48f982d71352138455740c995a21e2c94080c9107a40c48f940c9813e2b4c5a88ad901922b4c3cc8797013e096c4f78007136e219c1748acd0d261f0c3e587870f0a184c1e7854118fd0ba60648ad30f321e5c568878b0d1a20e41f689b710ce2f1c56c89ef10c62b1c83e82e9159625dc3e187cb2c510ba62f58cbb195212444c640c9a5021e2c568825b000e03241d08acd0d5a20e48d78ad908ee26b40be8acb14fa318c83e82e925c511de3f4809e82fb19442bc817c87430324940878b15a2096c04f877307422b2c3f389ad17f2001c23284511b5e19343288c8515b11196383870d0eb626c21d0c4690a7627c2064d2810f162b4404f8ad3000e2b241d084650ee2021c3b986ad01921784a878fe921ed0e8656992810f162b44564809f000e0e84232cacd0afe1f7a1d0c7730ee21ab42f588392a1e5afc1d08a3f2239117e4d586fb197e2fac2cd44598232294222ac57922da484a226c321268d111628d87d6886b07c41cb86ee80cf1f7403344338fb62912210c47912e501663a180588223079c08842fb8f720bea20fc39f13990a4e3558292883b187c34340178c3e005a0c2c61f0309106e30f8c7a8833187c28744178c3e142a002c6490009102e321800487fb19140024181830200120bbc17700090fae334800487d3) (ReplayFast.packedGroup 6 0x1428b8675002a07341a7809f003e03641a880ef0186338453d80f9102a0f8c76a82d1051a1dcc88687770f16105c0c58ffa81df145c00a809f000a07341a7801f01b20d441da831f01de1f841b980f5246a47c434889cf047a3e2447e8135071608ac9cf40ef8a2e19d440a8ed5051a0ed418f8603120a13fc06980ef054a1dcc3c594ed19f10366301867507e60364061858914f6340407740d98c0619d440a8bb5270e0dcc235923518b60f8200ac0050c0619d428b80150b8e162453d80f901b220540d38ed507c60b441468777221a105c07f83a30dde59641fe40d9800a19d400a8a7b01a6145c06c92e902822b6c5808aef0e865b7a0a0c0050c0619d406c8da7002a127c53d85890cbe11ac39a8d170b12180c66894c90d1a0a4c07f81410bc5036633a8005002a16243018bb4802b001430185170cea00543b08815076606bc97482a915b62c043a189e901a616fc534845101b10aa633a80050c0600540d78da705520dcc952805a8553145c33a88151daa0a34301890509fe03bc1528ead0ee506be40a8517176a4e1c1b980f500b64e2c2358a3f04561e2c5be81d715b61a4471941a78cea180c02d8d010629054e0ea9270802b001430185170cea069c56d8a1b16022d0c58f87431c6a0c7c4d689ab11fa2e0c8f680151b4e0aa45778fc50b02357c29e83b50e02045c4bd4015963e2c0471a89ab170647b44d68153063e1d0c5a18a1b176a0dcc07a85071fa214f40fd92871abe08f408b80150fea1d3c3e182431589069e0d3865f176a1cd428582a8834f0dcc009cc2b0955001600285ff0a2e19d400981cd069e027404f81a7018641c40d78351076a2f746688feb0d1a398403a41a7813e0c7c04e85ff0cea4b3c4788dfd199e274491a83731fa6034c0d781a7067d004e00285ff0a2e3e7c234853b1b8e075c00941af902a06bc1ed8b9b0635001633a8517000a07341a784f90b1217ac2a285bd0b1e11ac00f88150a8613fa27cc517013e0c7c04e867501860e3c08988f11bfa221c47e89d123ca040c40a83b30a023ccc1a840058cea001427c85390b1241c42f585bd102a163c23581af00e6150e16887770a83443420b453989f2001428b86750fd626b44d589b5199e2e0c65f8cc3000220541d9853915b62ab45808b1f1c26418c3a18113063e14f41b390650606489c3fa45398766145c3f589ab187626b447e853925d2369c67c92350f16428c57045398fd626d46618001136e219c4d58c3b07664e1c28883fb0a8232b40f444f9800a145c33a84f90b1241c42f580d30b7a11ac53383b3035e4e1c9748da71d321cd43f489e913562b6c61d85eb0b12532466882930d1a082a27cc5170fd626ac61d8b8309562b6c58f85071c25001628b867506e615143f589ab18762e0c00288150a0214e46688cf90d1a1e2c1fe8773034a0b441f140058a2e15143f589ad11fa26ac33a8a67076614046d3880d000a059427c8da718762e0c29c91e50a8500161b983fd000a4fb2280c675270e14047df454586e619d483883a3216a0ff22a1cad5154e2d0c0898e8283d3109c0f484288a832a7c91a8aac83d3079c0f4453d8fde26ac65f859916022c7c23ac4750d1e3cba12bc29104ad0aa61b982a90b7d14e65568aef1b0a2c7a295c32f00f21bac98b4525882e1de228dc007083215442a992d6880349bc58a4005800a400c1fe42a986e6100415485bc8a3310440c24515904e2b92287d18116323f54570450b8fde26ac61d84aba3024e0a177d2351629017673287af00b904ce2c4940281b30d3c06c8b010bfe11a40eb40d99686041440a83b3069e1fa44db8867135632fc4d9892301ea016c1b9857501b212bc25a85cd0ba215743468133085210bc1898ac504564e2c6d3413383ca04cca0f86ee81b30cec1a787e9136e219c4d98c89135a2d0c0fd846f08f211d42388b3d282a2b141898f99037a03642558dd104e608f4175821b018a1d9493088b112b103661a787e9136626543eb82ef01b21eb2284c34f158a26c474d911a8a0f0d3c5808e35135632fc5a1857f07ee141c06c879109de1a3c23a855f1111141e0e585c881b315fc1a78e35135a1d0c50d87c30dee0c7c4fc8fd10fea046c1e480d913d107a60f488808a030dcc28090b5000a0ff429293ec8a030dcc2df85c30daa149420540a98e0e1c3439a821b01510c0e1fb830289ff01cc76c975b0b7d13e6b30838d15c113c61c3840a89db0de43bb42b186f61dc2155c3792c5d076e22683790562001420581db0555031e15680c689cb0aec53a44e39e0a135c37d87d489af3c1438d8719049e2572264c73902d2059c0b586130c7a23a478287d50df611cc38c4255845609540624009801205b21c0c5f7006a43dc1c08a52898b575c5cf801106ee0e9c205441d870e52845cf841c897f1e745b1444d8f62113225dc77106f201ca25cc0350af911b661d8b8b1dc21f0a155c01105563892227c1210dee013406c85ec889b0e1c3b8444780e605e41fe441d82960ddc1c383a508150e5e71580f909710e062fb8e4a868b0de420543418e761cdc09a42118f9a046a0e7c64d236a0e520d4c18107f9068e00d849521ee113a0a5c391072e01ca044c6ff0351007e0a5809f063e084400381cd02060d3c00f80bf024604840d180db072a127404491e50efe1df470089d111ce)) (q (ReplayFast.packedGroup 6 0x2c7c0028b11160238d44d58cbf0376064c6f989b710ce26b45fc8743143604a47e181d31cee5794326881519d60ecc56d8c8f0a7a2204196c42f03d60cb445b41d3963e00145888b011c6a26ac65f81930e2226cc64489950e861d84228870d1aea086c562853d062609ac13982eb095a1eb43eb41bb963e00145888b011c6a26dc433874303765aac577874f158a3e647f683b303a62b6a0ddcb1f000a37cc5888b011c6a26dc43389b3191226544d68bf90e86286c0948fc3035e39dcaf2864d102a0ecc8c984270a7a06ec44041af800a2c44228870d1aea086c56283131f3209cc1d984ad102a06bc2844357872a073c1bc9638869314f4440433f8e860164af28adb0af2099219bc26300ed0b3e1fd82ce86470e9c00842cf81920014616878b0f2a1dc43b9950f0e1a1c1c10d82cf041e3b5c40a8323066e08ec57c8ae700ee38d411b89ad20a2333c6a8423ba23a35d41a4823a866f0e6c88e43238f161dcc3b8950f0e1a0b3c76b881507661c1c39a820f0f2a1f9c4d589b71876219c7cc88210d1a0c5491a8b171aea2ada18ac2b109760ddc0bb83fc80f701ec3eb42ef8d3604646e9422b9dae3562094c41d072a0bdc2628379270d0326002812901922d0c57d8ae9161640a40818e35135630ec6568f53103e26dc4338b831366248c4d68bf90e8639fc5078f97064e10343e182ef045602dc22b863f03d10bbe8d685cb22661ada115ccad1ea61d0c4c087c30af23f0caf286b6819304a4002822b062a2c041a78b111c6a26cc4ca87430efa1dfc4db886713562e0c5de89ad199e2bbc50d8da7064e3b3c18d8ac505de2cf40648f052372213442f85ed0772109218dcecf064e0c4c88d8fd7048610b42af863f023e1f0a18ac22b16020d3c0948e35136e219c4d58b83136632243c589030f221e4c1a78aef1b4e0c9c767823d27fe2b141898fd71fda08fc21691b1076e047c33888c10f850bde1ca881485df1d3c62b82a98e123f2456d41bb8d2606ec6e942a18ca64a32115c01f025208ac3a18c2b145504a6094801e8467503488e41cf87460e540d4c375081504a60d48005039e283c5a18afb16161d0c71a89ad135626dc5fc8c3b10ce0a842bc8fc30ac23d4c0eb8ad500b21664373876511025d0c45e83c7085e07acafb8c2708a604a20e7c1a9000a08cc1548adb16222c0415087431f8615e471a89ad199e2fe402c8a1b063e27e47e8877f05e622640e78da085430e8c15042a983521e3c115873516fa373c68c911d063a263424a83fb134243b2150c39506ea20548de83fc84670014100822b16222c040e58e3484571e3c74b41cb845626b20d4c01f035200140e5823315b508d63f589b710ce26ac65f8b83135a333c18f8f9d13f23f44904857084672c7c5808b111be62d0c50d87eb135632fc5c189ad00b20c7c10a89f90b021df43bf85708397072c3f589ab18761d0c9c08afa8397142c00287e7136e219c4d58b83187626cc49189ad17f206a414681cb15aa2bec58c8ee11ea636d437388bd1dc2016450783fb19a2357c1c785cb2d1e44cc1ab41cb8fce26ac61d9383000a1f9c4d58c3b04f60e5440a83b303520a345c189ad06b615dc6d491e50396333c0ea831f046627e42c08235067d0a367a38e96846b1f0c06e87f48353007c00282010fce06a44d68b1104572fe40eb420196fa501c6e741a98fce09944d58c3b135a2fe400281a903af33ac0d7ced7039e08e431b41a99616492c581405586ee06a2002c00500aa048a07cc0c70f5e0174015cbb7147e00aa040c74f1aea0aeca0240558a2e0204014805501f211a4739870d0a76371c10d87e9135a26cc6678c891aa2461a02ec7af0ee6399402e91490e9e0e82082c54f282503e604080550a2e00a40038005140e597c5728af7076a1d0c3f489e9135a26cc4d589b7199e23f45de8b8310ce0cf40c580f9165a3c4c53786e1241221f4058879706ba135a07cc0050102145c02a965f00521c4457283b514de2ebc3704055800a0154739853b08d2371c386821b0fd226cc6448abb28ea462202ac0810a2e00a40028af70e861fa44d689b3199e2ef402a8b2d035e03e407a805b020a4e2c51f881504361e2c1d9850281f300a407c81d700ee45420ebc0071db219f415394a12a4a44342318416835f001428b808100aa2cb40148af70e861fa44d98bbd135a333c5068b2f2bea389c3bf877d1c52016c23983371a02281c13181af1db208d45af80ab049a0a820d7c81507664e1c913846b05420c9417b405580522bdc3a187e9135a333c02a8f87035e118c5af87af1aea402202ac0f52716015410d938e835f00a43f18f87063a118c17b8d750759069e3a7869c82530c8c10040f9902a4e1c23580f8810306bc28b8005166a041c0d388b30a76075c04081291019075e5698ac707ea30fa0d7ce73034f001459a81071f7a22cc28a8d1315ed062e0b4973c82bb0fc4806400f8406176c00787f50626262c47484450f1105065968a6f162a3014789887e81ff03fc1fc967881ff0574350400b801610ec42e40f9863e0bda077cc2b08020bbc40d8cd081b31cd468c8b7c802b48d461f8b16800b19d464280150a2e00141a7809f1ce614ec03a8e3f0269001600a80050a2e036456d86031f3e11a46e381d681b3005400286030a2e3e7c73984690a76371c0eb82b4802b) (q (ReplayFast.packedGroup 6 0x4e00d80050026369c0318a1b16862c446f98b1f15de1fac19389ad135626dc2c08bf913f22e0c43391ad2572045c10840639856143c67c80051b4e06ec61f95970f1e1e6c3ce80990e9a283c58c8ae92c0615dc3f582ef064e486c4d689ab136e12fc45a818911fa2e0c4338cb911b61adc95c8ecf01be018c104829c83773d1c7554013800a004c50d8b43162237cc58f87eb135a26cc4d58bbd170632fc0dd8903167a1be439b8e290e3630443d18f0509aa07247ce9223109d072613288d723da2b6a0ddc00500262c4458f87eb135632fc4d68957199e37cc5a18a1b06fa006c251871103763e744fc81c915b60c7c30b90131fa2074c0e5c1cb09de1a3c92b862d022e0bd20e5c3f703960c0a0e9c7eb135a333c18f90130efa08d20e7c79320b2085c0e5c7650fea302408b90d50ba107260028b1103961faa009c013038f565c7554013802606ee00d82f713363e3a04ccf470f1e1e6c3ce904f16320fec30b831f0fd60bbc4d689ab136e1d946678b8310ce2324809838f14be19c404c41af86ea0e8c2f0418f8a6a14dc31940c9861a5a648d8968e81330824128407b888a01ea043c51f0a4236ba02cc3790a5d002e374800b031d00d624785f306c230943aa86af006a392c65184dd131a588417e91f90761006e00280c900b20d3c00d80750f2a021c1a883f516f627444e788e711fa026404f8321076a0e2c14887772a1e313204cc01b00b20d3c03a8795010e0d445bd89cf11fa274475383f5000a0324b5580770132030c05f8357046e15e438684512a1e25a43bb829106a20ecc0fb838a810f016400280c9069e006c04c80c300ea1e540d0809f010e06bc4e881cd103d021e94c8ed710161b7c36882a72942266404387e10bc106be4738ea7017e04a42bc8815093a4e1c6268451037644a404e41a1865e0f6467582251331026603a8795019a1ce405f81210aee221423c812906a21d9c1fa8b7b1d2a274482e894f1bf21bec2e8808d8bb21c7a00dc0c9000a016404680992d561d3c09a831302ae42ac0d0950f035e205436f801a835f1ddc1488351076642c20d0c70d18aa4ed411d8ed7102902661a78005013206bca8781a0835f1ddca508b9f1dae599488e41a182524a6438687071aea43244d8910d0ee61c940d086790dbe0bc420b41a18e1a35d404f81350626086c24e827e811b032402c8005039a02320c9cd75092d023605f80cd01860d3c0c996ab0e6a1d3c0ab81350626068491a808d13a2274c4eb8ea7132a219c0d791a91b5d06be09a831308a212949da822b0fad06861a8839505ee58e41d984ed052242c20c9c577025248d4348808d13a2274c0d084711d4e26540eb81931b5e193c04f923513ae219c4e8894f1bfa239c443869102420c7c87e92870232482410485708327114425384a50e1a35d44d881350ee60c4c796401b86ae203c40a8ed70cf21b440c987e321ee006ca0d82a50a81064e3f081c682c330ec5c18cad1ea615840ff8a5e81330cbc1ec8929062e43dc1578ddc80b3032400282cf16222c043a18e35135a333c02c8099035e064c0b08da7167a0ecc5808b1102520f649c3857915b62ffc5568c4d037717dca8784610ee2575cb178b9f2d2e00d42ab85e682c32c043a183ed1b4e001458881930252493c1ec8579006a2b6cafb8aad0bee291c3f090f716e608cc0aa801101d601440b041af80b203241678b011c6a26cc6448995135a333c228870d0e0e086c0d780772a4a08dc76b938f15b506be10d84510e0e1d0c3a78ac506264b041358273155a08f425685f705e21424098d20118aa447204cc059019200141678b11160238d44db886713562e0c4d98995135a23f4667874314361d84402809903260ecc7cc8ac502622cf40d78aef037615e4a4381c915b649846a8818b26c603747899209001d072606983b322ba08dc18092b914e610a40978aac837700141ca8375039e0e8c1ab83fd2a1e069499341af800a2c4471a89b710ce1d0c0c983b313562e0c50d8129067e0f642bc8fc315b62ffc213842906221a2c45e968f1abd04c65888b011c6a26dc433874303260ecc7cc8ac502621d3cb554193902a0bdc3268fb482632c445808e35136e219c4d68bf90252493c2bc8e770c9a205467583b315b63e642618ac5155a02b6a06874f0701026606482cf16021d0c228870d0e0e086c0568077046e549456d8ed7013102b622880051622115c71a89b710ce26cc6448995135a2fe450d8761100a06bc6ba8aef158a0c4c7cc91b1076e2a3202cc005059e2c445808e35136e219c4d58cbf1366248c4d68bf90e86286c0648df3163e064c59e872728a211e40e4913300b202b44b78e772bca12bc25a81310c9a157c40a888107660cb2056c059000a0b3c5888b1f160238d44d58cbf0192064c59e89b3177a286c2298da70b3604a202cc2cf163e00145888b011c6a26b45fc87431366248c0648193167a11e489989ab197e514439381c91be626dc4338bbd14360164228950f12de39dcaf284af096a1dc405681310c9a157c3c588151102313cb1683b30dfa10ac3ea87f680b30b3c58f800516222c0471a89ad17f21d0c4d989230192064c59e8479226626ac65f94510e4e07244db8867199e286c3868707043601dc11b952515b63b5c02c8d51102a2bbc1d981290692109a0c9c1bb1b4e) (ReplayFast.packedGroup 6 0xc9c0a040798016001c06c857900320a2c19d837d07b20cbc67580c70a5601e4795864d0dd600443f582311bea1dc428284fb135a02ac06984e700e6255c25b8189025a039c4488851239d032e1ec84831251023e3d78e65280e1dcc17c925f26361124a878131229100663f58019011e002c00380d90af20a2c4d68b2f165a385c57240198016006400380d90af2032c1ec832f019337d406985d6811f006406c80cb1896041c00580070af2168c2288c55223a48040d1851b0a4e0c0440a40198032002c00380d90af20a2c5038b2f162a2cb43f589ab197e3e7413e808e8033002c1458b2f140e1c4400380d90af2032c3f58df5135a26ac4db80d31706219c00c8ae514de0324370401985160f641978a570fc6485c036844b0032033c0748efc81930c9c7e8895711fa27e44ac80c9076e04743be8878823b18ac3b58392820f002c00283d9065e31743f18ceb223a144c0d88c550a5a47aa065c00b0516001c32680d90af2194c3278a07165e1fac4d689b3135626dc4c289f9177a2e0c43380cb04fa283459695f50efe1be48dc85ed24460c9c46c83470879032e005828b0195023e37c808e8197281c3888ceb15ca29bc06586e081d30bec83e40d980160a2c0028b068197002c00383271fa223f44fc8da101930c9c0ae8fd7071a05ac31740b7a77e039a047c9ad12b226cc5de89ab0866488c4fc8b9680970424047400b8016048c0058107073a1cd43f489ab1876012ca4b8b348153203440781b30ee61dc41688be100e502863b987711362543c386409984d227ba04acc9b13fd012e025800b020e2cd4855880f073a2034568874f1dbe2b948b393868097007c3f589ab1876002c59a92cb0fd6012c0058b35135630ec28a40599e8e356a025c00b020e2cd4002837d101a317432683c1101e0ecc9c385110a5a064c3868f8f03f60364680821b0fd616642ba89ad13562fe4667895718762b44054833d07320c941468d5300360d342b08f530f861dfc3fa845315f500d619083b5180e354200dc5790ca65ce200ac777082e0b5c773401382fe0e9c1fe400b80260d3c00d81cd001601d43ca8015013e0c7c71f81350eb6207c38483e513a2086c1d98f4e802b004c1a7800b00ea1e540e6801b002a207c0d089d106a2131c6fe81d10eb604d200ac013003d002e00580150035004e009800b0036369c01a8059012a4ba40258099167a2e1c5624099856a30fc1d7404b812a004c974801b001600d402c85f3000a1d6c68c83e50e120e7438383b31daa202c16a821b08ba3a640d5804b032202645a8873713563b6c61d8feb15b502665848ad3184e2a92025c04b0c35025600d800b002600d402c8da70b8e001426383570e6a1d6c3f489ad135626dc5fc8c3b1706219c7ab8cf90b32334461f8e510f3a3c2c34b8ae714162af41dc83b71fba378405b8f970c9e042c42540598be642843a6848f01421ec43848e4b035e119c20b960c806b004c6d3800b0036001400a803504c60164974809514362c445a18b3d15de2b6c37c91b916a215e409b4095a5d2565c40f89d1139e239c5e388fd0fd2096c61f8ae71c0235441da8a20806b369ca3f9597103e27445e38b510069016664a801a802b17cc3a6848f0e5e116c72340138016006c00a809903420724ae38423002604a42f98059102a3c0476b867b21ee0d2a02cd38707ba119c24b801702a9005602c80150016006c002809516222d0c59e890315b61be45a88737063e30dc4d6846f0ed217cc0d74095838e005600d800b0be61d340508e4b08ce26349c3801480b3006c00583d9065e005464a96272b2e302c01acabd0e8a3a5a00ac74d091e00d44bf872280271d6c77484028017006c002800b069e02fc06181cd002a0d440fb80130206016491a91f11a0a27444e789d711ce37f447e88672572045c04a809f076a0c2c9048e710716176c172409586a2131c64a874d03a204d202cc34f000a02fc00d839505ee0ecc02c915d013e055c5d5875b1a3202743848e9906ee183402582d5035606940ad8f6307f901662b4846700b1004e2bb812123ca004c4e889cf13ae027c6fe902313f2219c95c8d850232045c3e68c95116e047409a4015800a02fc2bb81cd069e04841be801f025202640d092350d2201d404f89d113ae35f407490fd0dfa1bec18f88e710ce045c329864f241228c2009d1e513ae219c2bb89cf13f227446fe88e7063e47b46af8a5f071e16044989013022e1f3440186f9116e232c06481eb1d6a0942005c01b0026002c00a87eb135a26ac6678b83012a1d343ad8f56812b2bbc26382a8802b30ac00584151b4e004c00d8cf919a21e2c34687710ee6032c00a874d0e123d24117910b012a105a065c7730ee20e5417b8379070e0b448ae8073062a11940d581a52b5e083c0f187090196133c26884348017004c3b0801b094600144028129034202640058b3d16222c7c56d873716a20c7c4d689b313562fe44ca8b83197e085429f8c050dee24dc4c381c90f16021c3c485630589072698b87731dae3a142324063863e185c78986fd0faa045c136400b802604a404c837d0036128c0028063001606ee6058b168133068400d874d1f1e1c24233845d270e100c4c689b11331002e2bc87eb0d2222a44d689ab0c66255c61d8b8b1dc220847a9800a80c704a458186911bd1))))) (q (q (q (ReplayFast.packedGroup 6 0x24c44ab817d115e0a543128cff088206dc004888e802b0dd41c485eb002a340414342dd87220de420e84c484b709bc38f421386ea0e8c0a5828d088d04fe739874f05760b748e8825a80fb1fac4da8cc3135a31ac3a28787008601f409f8809032e066c692407d935630ec1ad80430f0a084c30989ab187626cc64484bf0f86207c170807c84271fac4da8cc30d36084a087c787021d0ba66c6810e85ab0d8424786af1a59084e8428e7e802b0e8c1c480152269000e00189ab170630ec4d68ccf03662cd40e0831f1ce61d34850848f05aa06c41b8878b267e1cbc0e88d3d131a207c109896480971d3473990a1091e1eec3978fe3047a116c025886881f32c6407c8ae085cb1d342d090a1091e17ec69787b91fc6165216ec3751f0e0dec53242d7a49e02f216ace7317f64284612823d0f1643dc1b38e19021211fa167c59909a50b1e12389ad13560d7c4ac8b830f2e11641b3427d8e6e09f422f87ec858b0adc76d421da67617fc10e42b5844232ba154c9ed21790a6634d840910410a361ba8344851707245464287a38629ea13fcc3f0355095e635921304ad09f639e8fc484ef2cdc5078b1915f6584c26d8abe84eb064c11792a484af095c565402380461fa2139c1ab19422c22134c1a30d0a2bba132cfa10a19096e5328f8681331fac5e380991305095e0d880bb15bd07661f48072838b0714312402da3820c2483e848703b10016002802c84a300149dd424b800a542a010c00500410076002801c8007001400141f3800a07ca0afc00502bd08ee002889e846b00145174233800a3d62117c0051cb507b600281ec84570014abe4227800a549a112c0050665076600281d8842f00147924211800a3d92107c0050631082e002824a83ff0014b3941fb800a5b62017c005005d0656002819483c70014a8941d7800a42b20e9c0052879074600294fe82a300140a841cb800a3d6a0e4c005142d051e0028146838f00145a040db800a036a0e0c00515b1035600280d48367001455541b1800a2c3a0d5c005167506960028b32834700145a441a1800a2bfa0c9c005163906460028ac2831700145764187837a13d20b6c3730712102a0b5c405247d05a61e7856682bb00143aa84b10822122a0adc00524be56fc11e8fdb0041055e1898f5307f6026a0aac44d0c2105066d387eb01322f1c1714137800a396cac6413187f6089a011c9ad178e333c4c180231d39032e2bc80ca825f15dc094cf53021d03961e8865b01ca475208ec3d118fe066c4f4410f8fd626ac65f8c3b11de0562086c40b00ab0dec02a41018af21fb46a089ad0ca6193c6678fcf2aaa0b1c21b40ff9e0a161c10840cf819e1d5424783bf0c7502f61ba8385017903a60868aa281b33fac7dc8f97064e10140c340cf86ea309414384b1214a4c1c1bd8222817b13c41fe817f002102a6852822281430c9c2bc816b0216035c05e407d85d60c1a020cacb0aee2b3200cc5791e85005614985eb0b123984105400b8c261a0c18187c3118a0d8c1218220800b001400c800b000e048c41e9299101e3b5400a8005003d006e1f78d55084e07ac18884bc800b01f400c800b0052001c00280a1140e2c1c596827d0fd615e418f89ad136626ac4db8b6b23722fe466788fd132a2e0c65f8867165e006c29f80cf015206dc1fc8f9d03161bac1b28b1515ca1dc43b9810f00822a8a067c00b000e15e400c8029249a037410d8dc30b4d02a60058007003200a418f8f1312ae15e48dc8805019622ec3b280a9184e3b6c0f58d63001d02a6456800b003200a400383b3076a0f1c40a816d0c7a1934274862a8143033c0504015815232148f987b505a20052067c00b000e15e441e880f07664a6400c92e900521fac4d68bf9199e0cf410d870d190a114424d40a1801620f440783b3000e4a6400c92e900fa00a400289fb1612098456f87eb13523b6c4f483ef135a26ac4db8ab5043623f45c1886709c20e2c1c696ff01623554585829902ce04bc067407d8016001c00c802901b21fac4d68bf90202300c00d8ccf100a0c7c03e8b2f01422c5403fc08701d22a3203ec00b003200a418f80070fd626b45fc81011806006c2bc89b710ce26ac65f8b8312ae333c40c89f9023a01f403f83f91f3a03fc1b2920903820454174411d81b2002c0038101003200a43f589ab17061c440838b15023a09dc3a1871315ee3f8c6128bfb04ea08f4463411d8016001c2bc87eb135a27e4005801900520c7c00387eb135a3f445fc8c030036084406e902b223227a2083c5790fd626b44fc831f1fa225645fc8c03003626ac65f8957020e1d0c0e983ef0395041e18f87eb135a3f445fc8c03003626ac65f8b8304220c7c2bc80dd205627a432783c70ae1040600280d9160d028600c800b000a1ebc73290a12a1e35d405040e9878e3ce206cc00b107a4a6400c80050201033e47e838d02d20e2c66787eb136e219c214842703d60b7445b88d90f9a3f4401a40cb9e2610fc4ac401980160064145812280f30cbc0a4835280330014005800701b20a2c00c80790196131c39a87e7135a2fe460189ab170626cc49188fd0af2023c5968ae514de27047678327046e1d6c12789590e1a2bdc38a84512a1e3f0c25787770abe095a03cc00b000e03640028019011e0a2c03c84c70e6a1f9c4d689ab17f22e0c65f8c0315ca) (ReplayFast.packedGroup 6 0x4dc91a868d034a05b41c486032da10056015800d001e162400a81a3000e08947c38d0105f6118c532907d08320844293849f00dd00ae006831f001e39cc0d087430fd226dc43389ab170626b447e8ccf0e22062c1258bb90395008e5d08d50802b1624007800d1ce606843a187e913562e0c61d881907f6297c40f823d0f164f849ff8f8703a1003600a800d0132008c3a287430056312400383cb001e31ac12b877b06fe2c2c55a815d15e100ae5888b1f0fd6498c30b831f135a039466782b71b7d008e00a83cb001e1fa463f89ad0ef6008c003865104ae2c2c00dc7af1cca493c00d40238fd226b466783cb18fe193404c8015001e051c59a82691622332ca73831f02aa113449983a703de131464b96b10de5003600a8023001a00ac3a18b0115e23284003402b801a008c007801507961fa463f89ad0ef600d4003865104ae2c2c3d7924f005500d6326800f16220114a73865105ad003601187eb001e1d34247872f13562e0c22d82ed060a003416a804a8047008c007874d2142123c3c5872f047a5d1200ac3cb001e39cc01d80150e6a2df415d94050e160c7c10d90810c9a392200ac03b006a003c003837d002a39cc1e587e918fe1e144d689ab136e195c6678cbf10ce1e1c3bd8d1b0d16184c07c805d010222f42bf8abf06263e6418f8425085e0c0c0f5811324ad00d601a8015001e39cc2ce83cb14362c0458f87431c6a0c7c63f811d1db626ac212878717061e1432e8fc50a7a080c005403b806a005401d4057847a021201ac00f1ce6008e01187350e8627dc18f83fb04c900561e5800f0b12015c00a8061006a16240078e7307962cd458085eb0e860c7c63f8db913d101861128f87063e0bec2318a650952420202bc035001e39cc02280570e6a2df43a1871315ba139405d83ef01e6013c478917f278d015e0078e73006a011497483cb0fd231fc02b89e8808b286c5808aef0e8621b201ac00f1ce61c440228015006a2df4131874313ee0c7c1fd897d05c614340fe88e702c2241c09840158b12003c73983cb027e00543f18b7d063a263463f89e908c61934069849f03f1011640c8140807731240078e7301761dec577805d15d100d61e587e918fe26b44d589b70cae333c61d88670f0e0e641ff80259ea60b3a00dc021147e041483e400f818a001c01d800f01b606b403a831f003602fc328845519c61bec37e87850f0e0bca00dc00f00ea065c062803b001e0c7c03a812101b6001c01280c30afe006c4e188e71bfa24846fc89311b7e3a7429f91ed0df61bf410d8b5b019a11e446f80cd043601d406d87850f0e1c34030844f08a22314161855f10e20114259401b801e031401d80db00ea0c7c0038025018615fc0d681210f0e34fc79b87850c7a17b4461801b019a11e401a86fb0dfa1f5408b80611c46238c5c18cbf10a61a3c2ea40618436088419b8708806b24c482e890b014d006e00780c5000e036c01d8d3f024600f4326801b08d217fc4e384650eea163c07a88f90eee41f420b82110751006e00780c50076036c03a831f000e030c2bf818306a2098c05d83ef11e21e1c5d98d5f23da045c00d89c311ce24c42ed8dbe8037031401d800f01b602ec48481ad0242001c79b878500350096062800f01b60094112803c804b031401d800f01b60d4405d88f12dfe04246318122801f031401d8007006a00940e481ab03622d442bc831f135a26ac5c18cbf0a7e003c0c98c05042a018c3b2400f818a00940d58737000e00d40d8857900762d44081831f237226b47898959001e0ed40c580c70766070c24180b11f86193c0d08d410be606cc03084b881630094062803b035600d40d8831f000e15e48dc8b51135a3c4c4ac800f078e333c809828a801f2d444d98995063e1cdc0e48edb084a27a406e82c9001d009601a80c50076001c0128272806b031401d8007037a07240d58b51063e00d40c9857f04fa0b1c0d0853b032100d60de80c5007606ac5a889b3177a0c7c00389ad1e261cdc0e48035076a0f240c582250476071c07f8102806b06f40d580c500760c7c5a889ab170614fc4d98bbd0e6e07244f4842501a60a0c0d080350476089c0818f050166257201ac1bd0356031401d831f16a226ac5c1853f000e26b478988fd199e07243b082250316092c0e580350162093414441bd804a06f46e787450a762af20dec0c50076009418f83cb000e1e1463f8edb12c20474326821b01a62cb489a8b5b162e3f14384833705890096062803b0796001c39b8b510f0a31fc4d689b3136e195c6678bbd10ce1e1c68d8613014e22e418f8f13067a009418982e7085e06f483181ea804b0adc0124057935a1934069913500ad08962c481c30d5a12020e1c0d50059065e39c80cd0a760d02081c9b3177a06ac062803b0476089c112871503850316170819701b6048404f81ad00ea0d3c3ca81cd063e0dbc48a897d0ef6160c40f82cd0a1a167c11e810306a22f74326821b017e02740628286832f09fc0d18adb167a286c39b8b5107960c7c4d989ab136e109463f8edb023a26545de8b8310ce1e1c29f8785014e18f43098f0511861f0c1108247182e446a053c0a70a9a065c30942e182462cd413fc2e1013208bc13f42e195a6075461f425b9e0a096a143c0f523b100263b086510af21c4470c87850f0e27444e786830d16)) (q (ReplayFast.packedGroup 6 0x26cc4db8c6b132a219c04a86510af2484c1d980c8812b1d143c2805100ae2c244fd8adf07760c4c73c8787014e10bc32690452235017600184a300a20154003812d192a1fac4d68c6b012a4c3c02e8b08812b0aa44d98c89135a31ac0288ae713e62b7c5588737143e1e146ea87870113184c0514085970632fc136405180ae01540428dcf0fd226b44d989ab136a31ac5de8b83197e330c028808913ea00044318094812f0c9c13e409595322b7426c8ae08113000c2f58c630b1235dc7158071066a022415e864d03be07ca044cecd0005014600180851b9e1fa44d58cbf1706015c02a800714c601dc028891f011208d42bf820f125604241478daa8113000c531802b00ad0216001805708d2021400193b5267502162db89c681030bfc6314057834a2cb45728a0700ad01fe64a819480df000c23480fb0c0e16dc877406b8ca215e44d74063992a000a030cab51562194484a405da9de2ad202ac0550356068c0eb8c3e80ab015459e8a1b15de015e39b886c80ab083c6d38c3e809f349c379402b800616242f58d771b56010401580768083000c2358071008216dc116404b8ef612145854041800636ac386803b846e01da01ac09513f500ae001846909be0a0a014cf5302b1003e00184690506003c26f402395c251c456f8a1f1dc2056200acb15160e37ec174400f87d6414a006c3eb070a0a32005c33b0007000c06d81ad013e0484005834f000e0c7c00a837d004602fc2bc92130ca203944e189bd1392338c7248dfd1222219c07180dd001a030c8f6800f026a0c4c21781eb116e22ec428824100d5003e00180db00160d3c0038023017e06b404f831f001a1154061921313863a9c3288263001e10e46d7400f8006027c18f80db035a002c1a78007004602fc3288e49001a11541019213138637f406191ed19c6037407189c910ce039409087f50f9a22e445f81eb1ac60882006c00d0006008c05f809f01b6002c1a780070ca2338c071809d01a606b490989c910ce005400786ad05ca17dc40980ad026a03ac0288313024e058a011c00f0006002c1a780150246008c73980db00ba00f2011c5890bd61ab452340158006003c005834f000e027c06d871106a202ec1f788f112123fb400a80bf0ca22db404b9370802b003c0018351013e036c05d890907de3fb409a874f11e239cc006801500ae3b3a00ac00f1ce6000c005834f0e261d3c63185eb05261394725801101e6013c3679306801b003c001800b069e036c06a81450079002e40c8003013e048406d800f0e22073418f891505c6239c6fe81311212241c6358c3b1a7e1e1c7a98cad081a1e140cd8a148007000c0148adb038227bc007800b0e862b247398acb001a2b3402087eb135a26ac3c38c6b1876287c094400d8006003c014800b0e862b2456d90a103aa1e2c616400b8006003c0148adb038227bc3f489ab136e30ec4338f53001a2abc189800b159a3b841ad86e7117a00547398ac903aa01f40349276802b000c0058acd00522b6c3f489ab18763d4c4d68c6b038227bc5658041143e043a005c003001a2abc189802915b61fa44d58c3b1ea626dc43381c113de171c0ea8069261a32b4410842d2456002a006c00300522b6c3f489ab18763d4c5e3800f038227bc0068acd1dc20d6c3e181d515a2054c40f882112ee218c3c5904f0d1a2b2c563931704aa05b499d8054801b003c00180290e9e2b6c3f489ab18763d4c4db8867038227bc2e381d5103e01a49868cad10421e2c1cf841f0b5a4f440db800b859e21ea001c00d002a06c400181930fd626dc43389ab170630ec4d68ccf063e185c8f6901300460d6c1fd92cf14be19c40054023801a00540d8800303261fac4d68ccf063e404c4d58b8323da2fe40e4800f0e22068c003810700fd002e8f6800f0e220d6c7a98a5f23fe1d92001c00d001e000c3a287430322068416a81a48007003400a81b10006068c0038579063e07243f489ad136626ac6678959132a2e0c809802b03423f0c0118fc10bda0a2c37f89f901121f34657800b0f22157c88d400b8bda002c08a88528047003400181a3000e00540d8802b03423f0c18f87e9135a333c80989ab170615e44ac81c90322008c01a83c70c7a230c01d81c713f2022415a403b801e1c4c3d7815b04aa2edc9e84035801a000c0d18007002a06c401581a11f860c7c3f489ad199e404c2bc82c512b1008e4d58b83135a23f4667800d063e003c388818b0496072c1da80228057003400a81b1063e1fa44d68ccf202626ac5c180030346001c2bc8959001e07243a6848f05ca503c39781b30466071c11e8df704061bfc434864f0202042c1734003801a003c40c802b0e8a1d0c0c881a1041a0b54001402b801a0fec18f800f002a06c40e487e9135a26cc4d589b7199e248c61d8b8310ce404c90486c1103e297c3c584bf047a428430987332272068200ac00d0392003c73981a10e861fa44d689ab18762e0c65f831f002a064c8f6802b0346001c2bf8035038e16044fc803b078e0f243be85708077003400a8193001e39cc0d087430fd226ac61d8b830056068c003857f135a00d40e389f9063e16047e291ed197e255c0e48edb13d215fc3be82c90ec615c40cd818d0c5500d60068015001e39cc0d087430fd226ac61d8b83005601740d1402b832620641fd8cd1028e) (q (ReplayFast.packedGroup 6 0x64418991b10ce10126001803f000e008c02281930afe062c0e4803b0e22128c0288e73038e06c43f589ad136626ac4db8bf9132a32fc43383271f3a27e46068581039e32540c8824b0626446c3a2877f235a063c03d4045807e001c011818b039201140d083270e861fbc4d989ab136e26545c188670102064402481b11f86072c12583131fae090c18d842d23620edc31f811f0f861e445464049804601140d08743007e1fbc4d58b8303164ae40848c630349011601d80230e9a123c39787eb047a26ac5c181ca807f008c0c5803b034600fc0d081d7008a06843a181a31a2e06843a187e9001632b4203816b103e1e2c3e181a1136626ac4db8bc719122e0c4338fb9047a4ffc0c8823f0626026c7cc83b7118101163a181a30092064c3f789ad135623f461d8b831b6a101c14c91e51f723e5c3738083115e238402240498e86345c00183750e86068c25087ef170a3442022c32701be081414e82bf00be286201fc0230346062c01d874d007e075c193828504e900fe011803b0346062c0eb8c2b000639cc0d8874d080e47945bd8cad038e1e2cb01803f1e92064c03987eb05de06244d689ab136e12fc04188fd1706219c65c88cb1f72361433880d88047012401d8023008a028c4d6808f013d0116001803b0046001c024940700aa2df43c293f507de0c9c3f483bb1cf201a44d689ab136e23f45c1886707860e2c1c692b91b16188c5ab82df116a17b446c82c08047012402580a3135a31ac011806124263a3c001803b0092012c05189ad18d6008c0308651280e2df43c282bd0ec2484c1658bf90af2009c4ab807d00cd008e001803b0092028c4db8867135630ec4d68c6b280e008c15e81e327ea201c1fa8f99248d008e001803b0092012ca038b7d014626ac61d89ad18d62fe40428045013233e43c380350f3a21b401140858092028c4d58c3b135a23f46358b35010a201cb4a404b8006012c024803b280e2df43f489ab136e30ec4338da7008a39fc40f87871ea61a5c3e5842707761fa44db886713e646c4167407d8fd226dc43389ab18760ef45588f530626442402ec561059d012e0259477000600ec1b9804b0092501c5be87e9135a31ac15e864d29ce26ac61d8a2b136a330c89f801d28ce0004128877b00fa2afa025c0491b4e0114001803b06e60124a03805d089a2df403f87e908c626ac9008c3b0922207c66884990f161a343b982f90e621c140b7804b05a2082c1fe409f8006002c003895718d62fe43c293f5280e0c9c5be803110120b2c1e2877b15f6283c55f8b0b10b618f42bc920f04920f9c44989591aa60ce410d8453013d028e00182010fd10286452869e813f1f5410480b68133000c1ba83a30922128404992010bd20dec054409380060dd425085f7035d023e0478002810b2b945bd8405064e1e2c85140559cca1ebc3b9805505f2452492f407f80060dcc9da84df03b2170a030c9fb00c1007600185890bd604cc89a801d0b7901663288b0680ab000c2c486c70ee619ac17c93e08097000c15892010ee20de43b9804b00e607ec15280c106b1012e15881732b5e05da024c03b1ce6012c003805100921faa028c003000e1d343d796031e924c6c395903f091a1224292404b807639cc02a87eb135630ec02889ad18d6078c5fc8035057a016432d807f19a20944a398ca50d36012a02ac00300a200ec3a6848f21424274049855911da081a028c03b1ce6021404c80190fd626ac61d80511f1e114402a409980761d3424790a10e5e1ecc7d48097a80e000a042c00300761d34b018e73007e369c04087eb099a26b44d58bf918762e0c01a800300761d347c7870908ce1174118807306ee03c40bb818901a2364403fc03b1ce601fc57740818006501c01d403f80061d34248803f041a033a03fcadf15c251c43c3812880c32c441de8ade80bb0dcc03883eb03b501563f589ad17f231ac2d1964a80a319445889181160500ee01d805d00a2064c02a818b0366001c2bf81ab0e6e044c19380578fda26b44d5808512b1014601d805d036606ac39b818b0392015c02a800700a206843f789ad135626dc5c18867010206c47e1806104960c9c05080cb256e18f2030c1670ca60ee40cf405d807606ac0c581c900aa001c02e819300a2025c0d0405d8006015402b803b0356062c35685f700a22d444d58b83032a4ae4084919f0bc635ec35e81d31a390146001807f0077000c02a80071032014402e8dcf0fd226b45fc80991be600ec03040998006026402e8dcf0fd226d4661800100aa001c3c289ad18d601843288579242637d40ff964d0766034c07080d70596144c31e8e5f019500ee32885a308a21c3401d8706813301746e78055000e04b43c287e9135a255c6358bf900c219442bc80270ef6019e00592130ca20b2c2bc8a1f1bea1a2c0328895125e0ce4073406180a22dda02ec05100aa001c40c805d00c237cc3f589ad17f231ac4ab8035013219446fa85a324261e1415e81ff2c9a038406b845105961a2c31e84fd115e032c27393b30706019a04cc05100c201743f589ad17f200d44db8867135632fc4d9899518d6015400384a316122b7c1308b03153a0eec0888787191a1e1460280a70cae220403d40618006015402b86ad0be63bdc0318060812b315c00140618006015c02a86ad00a2001c03082a9135a) (ReplayFast.packedGroup 6 0x4c189812d004602dc0038491032600bc11781a3135626dc61d8867195a00a2022c22f187e068a016c013004602dc042809900c60454087870d01d606c4228950f08c214b406980ed290e0a5c2ba857904560e142054029834608bc7a98ee1236204942164019935630ec5e38013025a068c1178f53103e1f2c04d40138052006439a8013005a008c04a87070e122df40b8845108ce1174054809f01be03b403981f102ea1d140da8b79156900a600c802d004602dc083806f16f900660148019002600b4011877b0f0a1e1c022805d0afe025c3f489ad136e31ac4ab886700c209ec025808f161600c4032404b8052008c009801900ba15fc3c387850ef62c44025806580ca484a030c0c700be01c405480e680bf02dc08c933b02390176128801b163d0116014804500520064009812d012e1fa44d58bc71876055c55b4059816e1ebc5ba4029802600b403080290fd626b45fc8035136e219c6358023000e006409687850f0e016402e85df29ce287c18982dd02aa1a2c06f81b702fe22f406581eb1d2101760098007005a01843f580590f0e26b45fc8035135630ec635805d1b1a04ba02ec0130fd626ac61d8019004609441fd8f5302aa06dc4c040598f0e1e144d68bf9006a26ac61d8b0316220fec7a9835b1dc201a450a4029812e006601c801300b201743f589ad17f2255c01a80290032017c3bd87850f0e31fc032807c8113287c044407d80b20174014805f18fe004c3f589ad17f200d40a089b3191204b45818b0909b60292014c01300ba01643f589ad17f200d40038787028200a41338b1103ea2c7a014c013135a2fe401a89ab187631ac668807d0376363434d8577005101f64d68bf9006a2c0c5848f0b06bd017602c8013004601bc3bd808304ed01660098023016e021408a809900c6043c075870d01a61144230950f0fce03b44d689b3173e2fe45de84cb28e6169a022c69111a500e66e780630089009e07790f68027008c0168081016e004c04b803916fa024c3bd87850f0e028c4d68957004e023c72c8a0f161600c40328c7e804f004c01680390046020404b80a3136e219c4d58c3b135a255c5fc8b7d01261e1c3c2877b009631fc01389fb00b22c42025c651100e2ad46788b108027012c022804b004600b42fb805d00ee033c87b8013022e1ab45294013804600b400980810f0a1dec02587e9135630ec4d6895717f2017c63f82cb00fa009e2bc802700c901f65848e6316210176011802d0102004c025805f18fe0ecc2fb80b709460174356934106d602bc12f8105013e04c476980c51a850176011802d002604b4040804b00be31fc3f489b3191202942bc89ad17f2009c4db886712ae0b2c3c283cf0c7a1a2c43788bd008e01f4b4c805d167a3754562405d8fd226ac61d805c804b158401240a5859627ec55a8b09079e0292044c0891ba9017e09686510caa195c40389fb156a09843f48787062626dc3458867117a061a025c023005a004c04080b7010a026408f8063021e03ac1d98dcf0e1a1dec230950f01da2e7c23b8b0a802717dc05b80070746051c00983910296037c08780a914e2039c84d81430546179c386844301d9004e1ba83a30bee02dc02583fd00261bc437681790a46151c06f810f00e600440a780a9053e03dc16c40598ac20f3c012402d80be03740a2802d012e016401c8b7c80b31fa44d6895717f2017c06e805918fe0b2c583857918061e143bd806481bb017c011802d016e124458a8007166a1e1c04b87eb157626b44d5874517f231ac61d827b1ea6005202fc13f00de2df40638023016e017c63f83b300da463a02fc02d00de037409f805f28ee015459a40dd818e008c06e814d87d60fa407380a900e503761b980c7016e16fc2e1811d08c60374036814d092504fe04b802c80f302dc1b987e2805b00b403c813f028b016400c87eb135a2fe46358957006a20243c2877b0f0e2c1c032c12d1bea0664032863d125e224c059c3390165050655a8abd03ea2ada09fc007027e2cd203cc02d022a01bc5be8a07157601e4596402d81aa008c09f8b35005a51da09fc7eb135630eca4b413798162c2203ccb1509b62bda001c079000504ce22580028263315400141298b6e000a093c4b7000500160028002823f1af4001411d85b6000a08cc1e10005045e1988002822b298c0014111a76a000a036c06d0005043eb968002820f08a400141058a26000a081c4eb000503c607880028117022c00141018432000a076c0ed000503fe900800281fb35dc00140fb9b56000a07cd117000503de169800281e724a400140efa0b6000a075ca730005039ea80800281cb05bc00140e3a846000a070d6a50005002e00583d281bf24ec00140dda2c6000a06cd2a70005033e6838002819732f400140c981fa000a063c0fb0005031607b800281770d5400140b7865e000a059c00b01cd02c61ea8002815b0f5c00140a98472000a04fc2310005026611b8002810b0db4001408380060cbc15c4081800617dc07d908f0b120e5c235934480fb07ac0df81b90529019e3c187a480c3000c1c48373227d017e001864d026603ba025c3a30351012635d8002808b1cdc9e6403f8b12077201dc3a50645008e011818b007600fc0038045032601240d087430fde26ac4db8b83197e219c23a81cb0496361495c8119012e)))) (q (q (ReplayFast.packedGroup 6 0x50340a44021801e002c047800c80331ebc8cd8020801f002c01180b7001a1f8c7398ca901ea069c02c8019004a51da006c00b000e0014011837d001a07240d981ab001e06c45a88045135a26cc4da89b7130a2ef46618867004e071c11d86f9172201743bf824f12f21db414d811a804f00340d580050366003c5a889ab197e2e0c4d98bbd135a002c00381b10af207240138193248630140898dcd0826015c23d9223065215943fa88e90e35009e006800f000a008c0138013012a038413c80ee801f001400681b30356072401180b71952064c3f689b313562ef45c18cbf09b206840d284690262044410e400d8046002c003800d001e00143f489ad18d6005c1d980b7024e034c5fc920f042d005e0188808801f0034011800b000e001405b87e9135a26ac4da89b717f22e0c6618867001e049c06993ef1e46032c1f6907d0a62004c01a920f16122a746cc816900ba1e14986824f1429004e87b80f2801f002c00287e9136e219c4da8cc313662ef44d68c6b001a001c01183b301be484c4048511161227ec54e86570f0e18f4053800f0132018c3868af12a1e118402e84e3173e02aa006c00d0046002c0098005000e02dc01281270032032404c802f0822012400b87bf005900be0098023000a00340128019013202dc09380c907525a1c0248ed3005b01cc2358130804b037c339811c8033008c00580050292012c00380b7024e0394064809f003204cc28c80c08033001c05b83a907560acc06080910309004e0028023016e003400c81270192010407d807301520a9c02582d90502004a00cc0df015a0102006c00b004602dc6548007000a1f9c4d989ab136a265465f8cc300021e1c3c281690c26003458a857f213200643478113165a220449588e900f500660058007000a03a2006c0051545002e0028023016e002c0e481b30346006400687ed135626d44db8c3b1706330c4338f53045e017440f91e5195a1e2c0e38765262e00ac0c981a504ea4b3c01782dd0066052406f80730862038407880ba8033002c0d18005036607240068e73034208bc3f789ab136a26dc61d8b83197e330c4338f5323ca32b402e81c70eca00ac0c98113259e4194019400d805a002e005800d004a539a006c00b29ce003401180b70922002c00287e9136a330c00089ab18762f1c00c9383270200a661d8b0b07f63d4c4bb846c80330014739837319a21a340148389003100a69c08b2e801700143f489b51986003400089ab197e26b44ab8c6b17f2008c1be8761005600a45568b1f009e15fc0b4800b16221944909920f22220f3404380d708a217b41a68f8f10a20f9c29e8342801700ac58f8005155a008c73980971602052456280430226012c09d800b01a6017a027c00d005600a458f8005155a1fa44da8cc3000226dc43389ab197e26b4635804f162237cca61878700ba287c3c281130bda495c0504025800a00943f440298fd2003400a8005004b26d46618001135630ec012401580560014011804f012e0524070804b06ee005416e814b01be01cc0bc8028802b00144da8cc3000226ac61d89ad18d62fe47a987870029013e03c8022807f02b406481268057008c00280b7223a32a412a814901c100363f489ab1876003496594e7001b1fa44d58cbf13662ef40028023016e003450d8b3d155a00ac58f87e3022615d403080570ba2495c84c87db06520cac23d884f0aca1e6410f402b801a2cd43f489ad18d62fe40028023016e0194015804f162100ae0a3800d166a0014011802b0bd600fc04c853b01621c345af813d01c5019605b82130162268a006c7e9135630ec01180b7001a1f8c0308cd10d2206ea030c0b706ee03bc157825d04a613b406f909a801b00343f489ab1876334434a8697136e219c3c281691ea6302c1fd930d1fb900363f489b710ce26d466189ab18762f1c002802306ea0034668868d0002019403083ed187e25dc6568f53154a01743e1406586f20aac5cf822309ee0602006c137004602dc00682ad09da037c790400f956a001454e87e913562e0c4d98bbd2ad2324c782871f0df61f540858412801b008c05e8005001e00340a692a900fd018606f80b700c100661fe840b2d620062030c0cb075205e4a52402582d21e1c012405d800a008c05b81e707f204e421483b301a6049a027d21307663c54093403f8b1217ac07e803e809701c405480d8808b15e4150402f8046068c1178255103e20841bb878b0d1a04340a580b1054e1dc41ef80f8805b01140d54029816e53ac01d83fc8033051c0274013816e0392005c00501d22c543488b34800b004c00280390e8a025c0c84005802607240968023016e0df40168191062600a40028193003200bc4d689ab136e012c5fc8cbf10ce06ac3f1805d0362023c7ce8087038e1dfc030800b0c261472030c1b10326194c0ce84f302bd017606380f5025216bc08e806c805f004c017404b802600140c9802d032200a40e4812d136626ac210835f191232fc0d087990f2e37540378047036221ac7ce86f68033004c002802d032200a413a81a2800b004c016819100520c4c0e48023016e0df400281b10fd215e44db801910ce009c047907b05ca1f8c88e81c701aa04c43be877f0bee1ab42288d1d0a5214b437795e503ca002c2174027816e05443f1825d004d001604080048053) (ReplayFast.packedGroup 5 0x1564008809d207a07a2008c00f002e543c04c80850022102c12287e100c2527c0754011800201d41a787950c9a14b406c81ec801f0004001803d0946018c00080050006060c12e80ef0032004c06180b7002e39640038135062601d41a080bf0f0e1e1400e801f0bda00440078271127e2334483920f248a3752008c001002e02fc03a878b0f2e1e643b884e70dee00445f2886712bd007e0008003026a0c4c00b80bf143e48a4884401d8002000c002813500ea0d040c1801904ba03bc00987850f0e030c05b80171cb2001c05f801d001e09c44de88cd0111003e000800500ea091c18983f7001e37f46fc8def0e3e096c209400f8002000c00283f7002e02fc328895b1326270c3eb8a1f001d00760018001000a060c12e80ef0026030c05b8e5900ea04d412383410f161e5c3cc877109ce007400f8dfd1bf221d41b487db065209bc38e401f8002000c0028019000e005c05f807512b625dc00888e8803b0004002800300ea1e643cb87850f0e0d0409a8017017e0fe418186f70c2621ac50f80471386339c6ea4019800201d409a824706820d3c0e687950b7211f200bc003000200f40008003002e020c0c140178002001400187850f0e01d404c811500c602545af870d013a033439a80ff08a2005400b80071952030c2bf811308f2237c6b2891d121625443e987c90abe248c5de8be5221212d438f824f00a5005e0018001000a11ac5af80ff019a02743c2878700ea0d3c0e68795103e27444e78df911be23f4061801d071216ec09380e707660d442648ee4802b00040914011800619442bc81c52765003e309807b10b214cc312400d8002000c05f8cd102fa273a005c001003d001600081208007036c000c0030e6a00043a2809503210006001873500221fac4d68bf900d60014006800f0fd626d46618001135632fc61d89ad18d62f1c008800b0006008c05b8491002e05c45c580150aee23bc0338028802f003400187450bbd0046005800d006e000a007c0390005003604c908d0005002e0018735000a008c05b803f01f5000e0028023016e002c003800d0fc615d400181c90366003c0d887ed13562e0c65f8017038e00640c9841b1b82044c346868f0ba2204c2379413008a1ee43bf907d00221df408d8cb102f618f4429843100650066011800f0049005e002800d001e000c0d987ed135632fc0058023016e1f8c2ba80070f5e00ac00c81930836103c75d9412801f001400181b3004602dc00687e31ce632a402d80f50342069c04f81910226052426081028007002c011800d000a001c00780210fda26b463580170766025c0014025801a001405b911d01c2)) (q (ReplayFast.packedGroup 4 0x6dc45780b8802b00041a781cd001e04d41898017018600448c089d710ce109c1d98013016e039404f918e8023001c00980b702aa493c0bf801505ba00ec06f909b1e460a9c1bb8010802f001c0008003001e04d41898013016e124488e8ca901de0abc05f8259213607349294013800e004c028800f00aa023a009c003000a00041a8800f026a0d3c0fb840507760c4c543812b2162242c4848907052237f463588fd1876378495c91991dca32b42068109047a059405a84850202013405f80f5086203fc04580d08023052c086400f812e001e001800100ea003c0668739002e02fc0088135003201dc1898247000e1c2438386510436114413588cf17f24442008c0030002001401e8075001e033439c8017017e026438684512a1e004400386510eee1dc4148878b003a2e7c00980c308f24444526893f0d1e2fac65f8eeb2c5a023200ec00100060d440fb83bb07de307464640118002001400180990e1a11443c287870ef601d400780cd0e72005c05f834f039a1e5440f89d1139e3a9c6fc8c6b12ae3c1450f85ed0c7a0f9c42688930022194449680b30b51004600080050006005c05f8075069e1e5400780cd0e72073440f89d11bf23c143c38785139e31ac50f85ed109a275c4338ea7007a0264386950f08a21dc4b1795c70a62) (q (ReplayFast.packedGroup 1 0x40018007000a004c1be800f026a0d3c18980170186004434881cd2302273c4eb895710ce46c41878015017e003432887850f1633fc14a868b0012) (ReplayFast.packedGroup 0 0x2c00380130036))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h54 h56 h58 h59 h61 h64 h91 h113 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3103 u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z800 1),Z3920,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1545 27),Z2261⟩,⟨⟨(R u7 Z297 7),Z3382,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,Z4003,Z995,Z995⟩,Z1769,Z2376⟩,⟨⟨Z469,Z3596,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4112,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,(R u57 Z2506 57)⟩,⟨⟨Z625,Z3791,Z625,Z625⟩,Z1431,(R u57 Z2078 57),(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z868 u50 50),Z3941,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u32 Z1595 32),Z2280⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3434,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4023,Z1034,Z1034⟩,Z1798,(R Z2407 u48 48)⟩,⟨⟨Z507,Z3654,Z507,Z507⟩,⟨(R u57 Z1223 57),(R Z4132 u48 48),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u54 (R u6 Z1925 6) 54),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3837,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1465,Z2135,Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3302,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3961,Z902,Z902⟩,(R u1 Z1659 1),Z2320⟩,⟨⟨(R u65 Z399 65),Z3489,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4045,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1829,Z2427⟩,⟨⟨Z554,Z3708,Z554,Z554⟩,⟨(R (R Z1293 u28 28) u58 58),Z4160,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u7 Z1977 7),Z2657⟩,⟨⟨(R u7 Z697 7),Z3875,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,(R Z2167 u122 122),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3333,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z950 u91 91),Z3981,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u114 Z1725 114),Z2356⟩,⟨⟨Z434,Z3524,Z434,Z434⟩,⟨(R u7 Z1118 7),Z4080,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1849,Z2474⟩,⟨⟨Z578,Z3743,Z578,Z578⟩,(R (R u27 Z1343 27) u28 28),(R u56 Z2023 56),Z2700⟩,⟨⟨(R u71 Z732 71),Z3900,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,(R Z2217 u123 123),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),(R Z3924 u48 48),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1550,Z2265⟩,⟨⟨(R u71 Z303 71),Z3388,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z4009,Z1000,Z1000⟩,Z1775,Z2380⟩,⟨⟨Z474,Z3615,Z474,Z474⟩,⟨(R u32 Z1168 32),Z4117,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1895,(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z633,Z3816,Z633,Z633⟩,Z1449,(R u121 Z2093 121),(R u54 (R Z2778 u50 50) 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3245,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3945,Z873,Z873⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2300 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3441,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4029,Z1041,Z1041⟩,Z1803,Z2412⟩,⟨⟨(R Z525 u91 91),Z3661,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4138,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1944 70),Z2639⟩,⟨⟨(R u70 Z670 70),Z3854,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1476 u125 125),(R Z2142 u58 58),Z2823⟩⟩,⟨⟨⟨Z164,(R (R Z3316 u96 96) u120 120),Z164,Z164⟩,⟨(R u27 Z909 27),Z3967,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u65 Z1679 65),(R Z2327 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3501,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4051,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1834,Z2432⟩,⟨⟨Z561,Z3715,Z561,Z561⟩,⟨Z1300,Z4167,Z1300,Z1300⟩,(R u71 Z1991 71),Z2667⟩,⟨⟨(R u7 Z704 7),Z3879,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1493 32),Z2185,(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z972 u28 28),Z3987,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u114 Z1733 114),Z2360⟩,⟨⟨Z443,Z3568,Z443,Z443⟩,⟨(R u7 Z1126 7),Z4085,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1854,Z2480⟩,⟨⟨Z596,Z3752,Z596,Z596⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2048,Z2713⟩,⟨⟨(R u32 Z751 32),Z3904,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1531 u96 96),(R Z2222 u123 123),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3207 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z826 65),Z3930,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1576,Z2269⟩,⟨⟨(R u71 Z311 71),Z3412,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4013,Z1004,Z1004⟩,Z1783,Z2394⟩,⟨⟨Z481,Z3620,Z481,Z481⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4122,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,Z1905,Z2594⟩,⟨⟨(R u6 Z642 6),Z3826,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1453 u61 61),(R u121 Z2102 121),(R u56 Z2809 56)⟩⟩,⟨⟨⟨Z88,(R (R Z3258 u123 123) u125 125),Z88,Z88⟩,⟨(R u114 Z880 114),Z3951,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1640,Z2304⟩,⟨⟨(R u1 Z376 1),Z3458,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z4034,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1821 u44 44),Z2416⟩,⟨⟨Z529,Z3680,Z529,Z529⟩,⟨(R u121 Z1251 121),(R Z4144 u48 48),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1958,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3861,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1480 u125 125),Z2150,Z2844⟩⟩,⟨⟨⟨Z190,Z3320,Z190,Z190⟩,⟨Z921,Z3973,Z921,Z921⟩,Z1693,Z2335⟩,⟨⟨Z417,Z3510,Z417,Z417⟩,⟨(R u70 Z1091 70),(R Z4055 u48 48),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1839,Z2464⟩,⟨⟨Z566,Z3721,Z566,Z566⟩,Z1312,(R u71 Z1999 71),Z2681⟩,⟨⟨(R u71 Z717 71),Z3883,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1500,(R (R Z2194 u44 44) u59 59),(R u56 (R u54 Z2872 54) 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3357,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u28 28),Z3993,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1748,Z2365⟩,⟨⟨Z453,Z3574,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4102,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,Z2484⟩,⟨⟨Z609,Z3763,Z609,Z609⟩,Z1417,(R Z2062 u120 120),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z778,Z3908,Z778,Z778⟩,(R u32 Z1536 32),Z2253,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z840 u113 113),Z3936,(R Z840 u113 113),(R Z840 u113 113)⟩,(R (R Z1585 u91 91) u96 96),Z2273⟩,⟨⟨Z315,Z3425,Z315,Z315⟩,⟨Z1022,Z4018,Z1022,Z1022⟩,Z1794,Z2399⟩,⟨⟨(R u27 Z493 27),Z3645,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R (R Z1214 u96 96) u120 120),Z4127,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,(R u6 Z1920 6),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3831,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,(R u121 Z2109 121),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z889 114),Z3957,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u1 Z1650 1),Z2311⟩,⟨⟨(R u1 Z385 1),Z3470,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,Z4039,Z1057,Z1057⟩,(R Z1825 u44 44),Z2421⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3690,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R Z1263 u91 91),Z4155,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1968 7),(R u56 Z2653 56)⟩,⟨⟨(R u7 Z688 7),Z3866,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1484 32),Z2158,Z2849⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3325,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3977,Z937,Z937⟩,(R Z1716 u50 50),Z2346⟩,⟨⟨Z427,Z3517,Z427,Z427⟩,⟨(R Z1105 u118 118),Z4061,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1845,Z2469⟩,⟨⟨Z574,Z3735,Z574,Z574⟩,(R Z1320 u122 122),(R u71 Z2004 71),(R u114 Z2688 114)⟩,⟨⟨(R u71 Z726 71),Z3895,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1514,Z2198,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3375,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,Z3997,Z986,Z986⟩,Z1754,Z2369⟩,⟨⟨Z460,Z3579,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4107,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,(R u57 Z2499 57)⟩,⟨⟨Z616,Z3784,Z616,Z616⟩,(R (R Z1424 u91 91) u96 96),(R u57 Z2070 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z791 u96 96),Z3916,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 (R u27 Z1540 27) 32),Z2257,(R (R Z3099 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3104 u122 122),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z3921,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1546 27),Z2262⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3384,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z997,Z4004,Z997,Z997⟩,Z1772,Z2377⟩,⟨⟨Z471,Z3602,Z471,Z471⟩,⟨(R u71 Z1156 71),Z4113,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,(R Z2511 u50 50)⟩,⟨⟨(R Z627 u69 69),Z3792,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1434,(R u57 Z2080 57),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3235 u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z870 u50 50),Z3942,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u32 Z1601 32),Z2283⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3436,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,(R Z4024 u48 48),Z1035,Z1035⟩,Z1799,Z2409⟩,⟨⟨Z513,Z3656,Z513,Z513⟩,⟨(R u57 Z1225 57),Z4134,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1935 70),Z2626⟩,⟨⟨(R u70 Z664 70),Z3839,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,(R (R Z2138 u44 44) u58 58),Z2819⟩⟩,⟨⟨⟨Z161,(R (R Z3312 u96 96) u120 120),Z161,Z161⟩,⟨(R u27 Z903 27),Z3962,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1670 65),(R Z2323 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3491,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z4046,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1831,Z2429⟩,⟨⟨Z556,Z3710,Z556,Z556⟩,⟨(R Z1294 u58 58),Z4161,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),(R u56 Z2664 56)⟩,⟨⟨(R u7 Z700 7),Z3876,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,(R Z2168 u122 122),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3335,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3982,Z951,Z951⟩,(R u114 Z1727 114),Z2357⟩,⟨⟨Z437,Z3563,Z437,Z437⟩,⟨(R u7 Z1120 7),Z4081,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1850,Z2475⟩,⟨⟨Z579,Z3746,Z579,Z579⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2033 u48 48),(R u54 Z2706 54)⟩,⟨⟨Z735,Z3901,Z735,Z735⟩,(R Z1528 u96 96),(R Z2219 u123 123),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3200,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z3927,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1552 27),Z2266⟩,⟨⟨(R u71 Z308 71),Z3390,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z4010,Z1001,Z1001⟩,Z1777,Z2381⟩,⟨⟨(R u27 Z477 27),Z3616,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u56 Z1170 56),Z4118,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R Z1900 u69 69),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3817,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1450 u61 61),(R u121 Z2096 121),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3246,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u114 Z875 114),Z3946,(R u114 Z875 114),(R u114 Z875 114)⟩,(R (R u32 Z1611 32) u64 64),(R Z2301 u61 61)⟩,⟨⟨Z368,Z3443,Z368,Z368⟩,⟨Z1043,Z4030,Z1043,Z1043⟩,Z1806,Z2413⟩,⟨⟨(R Z526 u91 91),Z3663,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4139,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1946 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3858,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1477 u125 125),(R (R Z2143 u44 44) u58 58),Z2824⟩⟩,⟨⟨⟨Z187,Z3317,Z187,Z187⟩,⟨Z911,Z3968,Z911,Z911⟩,(R u65 Z1681 65),(R Z2328 u125 125)⟩,⟨⟨(R u65 Z409 65),Z3505,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4052,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1835,Z2433⟩,⟨⟨Z562,Z3716,Z562,Z562⟩,Z1301,(R u71 Z1993 71),(R u114 Z2675 114)⟩,⟨⟨(R u7 Z706 7),Z3880,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1494 32),Z2188,(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z973 u28 28),Z3988,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u114 Z1736 114),Z2361⟩,⟨⟨Z448,Z3569,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4087,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1857,Z2481⟩,⟨⟨Z599,Z3754,Z599,Z599⟩,(R (R u27 Z1348 27) u59 59),Z2059,Z2719⟩,⟨⟨(R Z761 u48 48),Z3905,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1533 u96 96),Z2250,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3208 u118 118) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3933,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1581 u91 91) u96 96),Z2270⟩,⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z4014,Z1013,Z1013⟩,Z1784,Z2395⟩,⟨⟨(R u27 Z484 27),Z3635,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u56 (R u32 Z1181 32) 56),Z4123,(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,(R u6 Z1912 6),Z2607⟩,⟨⟨(R u6 Z644 6),Z3828,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),(R u121 Z2104 121),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z3952,Z882,Z882⟩,(R u1 Z1644 1),Z2306⟩,⟨⟨(R u1 Z377 1),Z3462,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z4036,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1822,Z2418⟩,⟨⟨Z532,Z3684,Z532,Z532⟩,⟨(R u121 Z1252 121),(R Z4145 u48 48),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1962 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3862,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,Z2152,Z2845⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3321,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3974,Z925,Z925⟩,Z1695,Z2336⟩,⟨⟨Z421,Z3512,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4057,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1840,Z2465⟩,⟨⟨Z568,Z3722,Z568,Z568⟩,(R Z1317 u122 122),(R u71 Z2000 71),Z2682⟩,⟨⟨(R u71 Z720 71),Z3884,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1506,(R (R Z2195 u44 44) u59 59),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3359,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u28 28),Z3994,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1749,Z2366⟩,⟨⟨Z454,Z3575,Z454,Z454⟩,⟨(R u71 Z1142 71),Z4103,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),Z2485⟩,⟨⟨Z610,Z3769,Z610,Z610⟩,Z1421,(R Z2063 u120 120),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R Z786 u96 96),Z3911,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1537 32),Z2254,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z3937,Z845,Z845⟩,(R Z1586 u91 91),Z2274⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3427,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),Z4020,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1795,Z2401⟩,⟨⟨Z496,Z3651,Z496,Z496⟩,⟨(R (R Z1215 u96 96) u120 120),Z4129,(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,(R u54 (R u6 Z1921 6) 54),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3832,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1459,Z2112,(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3291,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z3958,Z892,Z892⟩,(R u1 Z1653 1),Z2313⟩,⟨⟨(R u1 Z386 1),Z3471,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),(R Z4040 u48 48),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1826,Z2422⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3691,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1269,Z4156,Z1269,Z1269⟩,(R u7 Z1973 7),(R u56 Z2654 56)⟩,⟨⟨(R u7 Z691 7),Z3868,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1485 32),Z2161,Z2850⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3327,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z945 u91 91),Z3978,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1721,Z2348⟩,⟨⟨Z428,Z3519,Z428,Z428⟩,⟨Z1110,Z4062,Z1110,Z1110⟩,Z1846,Z2471⟩,⟨⟨Z575,Z3737,Z575,Z575⟩,(R Z1321 u122 122),Z2005,(R u114 Z2689 114)⟩,⟨⟨(R u71 Z727 71),Z3896,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1516,Z2201,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3376,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z987,Z3998,Z987,Z987⟩,Z1760,Z2371⟩,⟨⟨Z463,Z3589,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4108,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1881,(R u57 Z2502 57)⟩,⟨⟨Z618,Z3786,Z618,Z618⟩,(R (R Z1426 u91 91) u96 96),(R u57 Z2072 57),(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨Z792,Z3917,Z792,Z792⟩,(R u32 (R u27 Z1541 27) 32),Z2258,(R (R Z3100 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3158,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z804 1),Z3922,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1547 27),Z2263⟩,⟨⟨(R u71 Z301 71),Z3385,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z4005,Z998,Z998⟩,Z1773,Z2378⟩,⟨⟨Z472,Z3613,Z472,Z472⟩,⟨Z1158,Z4114,Z1158,Z1158⟩,Z1890,(R u114 Z2583 114)⟩,⟨⟨(R Z628 u69 69),Z3803,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1436,(R u57 Z2081 57),(R u56 (R u54 Z2767 54) 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z871 u50 50),Z3943,(R Z871 u50 50),(R Z871 u50 50)⟩,(R u32 (R Z1608 u28 28) 32),(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3437,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z4026,Z1037,Z1037⟩,Z1800,Z2410⟩,⟨⟨(R Z521 u91 91),Z3658,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1226 57),Z4135,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1938 70),Z2627⟩,⟨⟨(R u70 Z667 70),Z3840,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,(R (R Z2140 u44 44) u58 58),Z2820⟩⟩,⟨⟨⟨Z162,(R (R Z3314 u96 96) u120 120),Z162,Z162⟩,⟨Z905,(R Z3963 u48 48),Z905,Z905⟩,(R u65 Z1673 65),(R Z2325 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3495,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4047,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1832,Z2430⟩,⟨⟨Z557,Z3712,Z557,Z557⟩,⟨(R (R Z1295 u28 28) u58 58),Z4165,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z1979,(R u56 Z2665 56)⟩,⟨⟨(R u7 Z701 7),Z3877,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,(R Z2169 u122 122),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3983,Z952,Z952⟩,Z1730,Z2358⟩,⟨⟨Z440,Z3564,Z440,Z440⟩,⟨(R u7 Z1122 7),(R Z4082 u48 48),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1851,Z2476⟩,⟨⟨Z580,Z3749,Z580,Z580⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2039,(R u54 Z2707 54)⟩,⟨⟨Z739,Z3902,Z739,Z739⟩,(R Z1529 u96 96),(R Z2220 u123 123),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3928,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1553 27),Z2267⟩,⟨⟨(R u71 Z309 71),Z3403,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z4011,Z1002,Z1002⟩,Z1778,Z2382⟩,⟨⟨Z478,Z3617,Z478,Z478⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4120,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,(R Z1901 u69 69),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1451 u61 61),(R u121 Z2098 121),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3247,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3947,Z876,Z876⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2302 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3445,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4031,Z1045,Z1045⟩,Z1812,Z2414⟩,⟨⟨Z527,Z3665,Z527,Z527⟩,⟨(R u57 Z1235 57),(R Z4141 u48 48),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1949 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3859,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2144,Z2832⟩⟩,⟨⟨⟨Z188,Z3318,Z188,Z188⟩,⟨(R u27 Z913 27),Z3969,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1684 65),Z2329⟩,⟨⟨(R u65 Z411 65),Z3508,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1086 70),Z4053,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1836,Z2434⟩,⟨⟨Z563,Z3718,Z563,Z563⟩,Z1306,(R u71 Z1994 71),(R u114 Z2676 114)⟩,⟨⟨Z709,Z3881,Z709,Z709⟩,(R u32 Z1496 32),(R (R Z2191 u44 44) u59 59),(R u56 Z2866 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3352,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z974,Z3991,Z974,Z974⟩,Z1741,Z2362⟩,⟨⟨Z450,Z3570,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4088,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1860,Z2482⟩,⟨⟨(R Z601 u5 5),Z3756,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1415,(R Z2060 u120 120),(R Z2726 u61 61)⟩,⟨⟨Z769,Z3906,Z769,Z769⟩,Z1534,Z2251,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z832 65),Z3934,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1582 u91 91) u96 96),Z2271⟩,⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1015,Z4015,Z1015,Z1015⟩,Z1786,Z2396⟩,⟨⟨(R u27 Z486 27),Z3641,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1190,(R Z4124 u48 48),Z1190,Z1190⟩,(R u54 (R u6 Z1915 6) 54),Z2610⟩,⟨⟨(R u6 Z647 6),Z3829,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1455,(R u121 Z2106 121),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 Z884 114),Z3955,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u1 Z1647 1),Z2307⟩,⟨⟨(R u1 Z379 1),Z3467,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1054 u69 69),Z4037,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1823 u44 44),Z2419⟩,⟨⟨Z538,Z3688,Z538,Z538⟩,⟨(R u121 Z1260 121),(R Z4146 u48 48),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1965 7),Z2647⟩,⟨⟨Z682,Z3863,Z682,Z682⟩,(R u32 Z1482 32),Z2154,Z2846⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3322,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z928,Z3975,Z928,Z928⟩,Z1698,Z2337⟩,⟨⟨Z424,Z3514,Z424,Z424⟩,⟨(R u70 Z1097 70),Z4058,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1841,Z2467⟩,⟨⟨Z569,Z3724,Z569,Z569⟩,(R Z1318 u122 122),(R u71 Z2002 71),Z2683⟩,⟨⟨(R u71 Z721 71),Z3885,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,(R Z2196 u59 59),(R u56 Z2878 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3372,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z3995,Z979,Z979⟩,Z1751,Z2367⟩,⟨⟨Z457,Z3577,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4104,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),Z2486⟩,⟨⟨Z612,Z3773,Z612,Z612⟩,(R (R Z1422 u91 91) u96 96),Z2064,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R Z789 u96 96),Z3912,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1538 32),Z2255,Z3097⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,Z3938,Z847,Z847⟩,(R u32 Z1589 32),Z2275⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3432,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),Z4021,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1796,(R Z2404 u48 48)⟩,⟨⟨Z501,Z3652,Z501,Z501⟩,⟨Z1216,Z4130,Z1216,Z1216⟩,(R u6 Z1923 6),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3833,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1460,Z2117,(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3293,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3959,Z898,Z898⟩,(R u1 Z1655 1),Z2315⟩,⟨⟨Z391,Z3472,Z391,Z391⟩,⟨(R u6 Z1063 6),Z4042,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1827,Z2424⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3696,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R (R Z1291 u28 28) u58 58),Z4157,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u7 Z1974 7),Z2655⟩,⟨⟨(R u7 Z694 7),Z3873,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1486,(R Z2164 u122 122),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3328,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z948 u91 91),Z3979,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u114 Z1722 114),(R Z2351 u48 48)⟩,⟨⟨Z431,Z3521,Z431,Z431⟩,⟨(R u7 Z1113 7),Z4078,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1847,Z2472⟩,⟨⟨Z576,Z3739,Z576,Z576⟩,(R u27 Z1336 27),Z2011,Z2693⟩,⟨⟨(R u71 Z729 71),Z3897,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1517,Z2207,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3378,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z991,(R Z3999 u48 48),Z991,Z991⟩,Z1763,Z2372⟩,⟨⟨Z466,Z3591,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4110,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,(R u57 Z2503 57)⟩,⟨⟨Z619,Z3787,Z619,Z619⟩,Z1428,(R u57 Z2074 57),(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨(R u1 Z795 1),Z3918,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1543 32),Z2259,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u54 Z3178 54),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z806 1),(R Z3923 u48 48),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1549,Z2264⟩,⟨⟨(R u71 Z302 71),Z3386,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z4006,Z999,Z999⟩,Z1774,Z2379⟩,⟨⟨Z473,Z3614,Z473,Z473⟩,⟨Z1163,(R Z4115 u48 48),Z1163,Z1163⟩,Z1892,(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z631 u69 69),Z3810,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1440,(R u57 Z2083 57),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3944,Z872,Z872⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2299 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3439,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z4027,Z1039,Z1039⟩,Z1802,Z2411⟩,⟨⟨(R Z524 u91 91),Z3660,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4137,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1940 70),Z2630⟩,⟨⟨(R u70 Z668 70),Z3841,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1471,(R (R Z2141 u44 44) u58 58),Z2821⟩⟩,⟨⟨⟨Z163,(R (R Z3315 u96 96) u120 120),Z163,Z163⟩,⟨(R u27 Z907 27),(R Z3964 u48 48),(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1675 65),(R Z2326 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3498,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z4049,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1833,Z2431⟩,⟨⟨Z559,Z3713,Z559,Z559⟩,⟨Z1297,Z4166,Z1297,Z1297⟩,(R u71 Z1988 71),(R u56 Z2666 56)⟩,⟨⟨(R u7 Z703 7),Z3878,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1492 32),Z2170,(R u56 (R u54 Z2860 54) 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z961,Z3984,Z961,Z961⟩,(R u114 Z1731 114),Z2359⟩,⟨⟨Z442,Z3566,Z442,Z442⟩,⟨(R u7 Z1124 7),Z4084,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,Z2477⟩,⟨⟨Z590,Z3750,Z590,Z590⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2042,Z2712⟩,⟨⟨(R u32 Z745 32),Z3903,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1530 u96 96),(R Z2221 u123 123),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3206 u118 118) u122 122) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3929,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2268⟩,⟨⟨(R u71 Z310 71),Z3408,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z4012,Z1003,Z1003⟩,Z1780,Z2393⟩,⟨⟨(R u27 Z480 27),Z3619,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u32 Z1174 32),Z4121,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1902 u69 69),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3825,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1452 u61 61),(R u121 Z2100 121),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3257,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u114 Z878 114),Z3948,(R u114 Z878 114),(R u114 Z878 114)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2303⟩,⟨⟨(R u1 Z373 1),Z3446,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z4032,Z1048,Z1048⟩,(R Z1820 u44 44),Z2415⟩,⟨⟨Z528,Z3670,Z528,Z528⟩,⟨(R u121 Z1249 121),(R Z4142 u48 48),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1952 u118 118),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3860,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1479 u125 125),Z2148,Z2843⟩⟩,⟨⟨⟨Z189,Z3319,Z189,Z189⟩,⟨(R u27 Z916 27),Z3970,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1687 u113 113),Z2334⟩,⟨⟨(R u65 Z412 65),Z3509,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1089 70),Z4054,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1837,Z2462⟩,⟨⟨Z565,Z3719,Z565,Z565⟩,Z1309,(R u71 Z1997 71),(R u114 Z2677 114)⟩,⟨⟨(R u71 Z714 71),Z3882,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1497 32),(R (R Z2193 u44 44) u59 59),(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3353,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u28 28),Z3992,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1746,Z2363⟩,⟨⟨Z451,Z3572,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4089,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1866,Z2483⟩,⟨⟨(R Z602 u5 5),Z3757,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1416,(R Z2061 u120 120),Z2742⟩,⟨⟨Z772,Z3907,Z772,Z772⟩,(R u32 (R u27 Z1535 27) 32),Z2252,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3210 u118 118) u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z835 65),Z3935,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R Z1583 u91 91) u96 96),Z2272⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z4016,Z1019,Z1019⟩,Z1789,Z2398⟩,⟨⟨(R u27 Z490 27),Z3644,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R (R Z1213 u96 96) u120 120),Z4126,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u6 Z1918 6),Z2613⟩,⟨⟨(R u6 Z648 6),Z3830,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1456,(R u121 Z2107 121),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3261 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 Z886 114),Z3956,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u1 Z1649 1),Z2309⟩,⟨⟨(R u1 Z383 1),Z3469,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1056 u69 69),Z4038,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1824 u44 44),Z2420⟩,⟨⟨(R Z549 u44 44),Z3689,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 Z1261 121),Z4153,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1967 7),(R u56 Z2652 56)⟩,⟨⟨Z686,Z3864,Z686,Z686⟩,(R u32 Z1483 32),Z2156,Z2847⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3323,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z931,Z3976,Z931,Z931⟩,Z1704,Z2339⟩,⟨⟨Z425,Z3515,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4060,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1842,Z2468⟩,⟨⟨Z572,Z3733,Z572,Z572⟩,(R Z1319 u122 122),(R u71 Z2003 71),(R u114 Z2687 114)⟩,⟨⟨(R u71 Z723 71),Z3886,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,Z2197,(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3373,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z985,Z3996,Z985,Z985⟩,Z1752,Z2368⟩,⟨⟨Z459,Z3578,Z459,Z459⟩,⟨(R u71 Z1146 71),(R Z4105 u48 48),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1879,Z2487⟩,⟨⟨Z613,Z3774,Z613,Z613⟩,(R (R Z1423 u91 91) u96 96),(R u57 Z2067 57),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R Z790 u96 96),Z3915,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 (R u27 Z1539 27) 32),Z2256,Z3098⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3233 u59 59) u61 61) u64 64),Z35,Z35⟩,⟨Z856,Z3940,Z856,Z856⟩,(R u32 Z1590 32),Z2276⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3433,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4022,Z1032,Z1032⟩,Z1797,(R Z2406 u48 48)⟩,⟨⟨Z504,Z3653,Z504,Z504⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4131,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u54 (R u6 Z1924 6) 54),(R Z2619 u59 59)⟩,⟨⟨Z656,Z3835,Z656,Z656⟩,Z1462,Z2124,Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3296,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z900 27),Z3960,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1656 1),Z2317⟩,⟨⟨(R u65 Z396 65),Z3488,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z4043,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1828,Z2425⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3707,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R (R Z1292 u28 28) u58 58),Z4159,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u7 Z1976 7),Z2656⟩,⟨⟨(R u7 Z695 7),Z3874,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,(R Z2166 u122 122),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3331,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z949 u91 91),Z3980,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1724,(R Z2353 u48 48)⟩,⟨⟨Z433,Z3522,Z433,Z433⟩,⟨(R u7 Z1116 7),Z4079,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1848,Z2473⟩,⟨⟨Z577,Z3741,Z577,Z577⟩,(R u27 Z1339 27),(R u56 Z2017 56),(R Z2698 u120 120)⟩,⟨⟨(R u71 Z730 71),Z3899,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,Z2214,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3380,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,(R Z4000 u48 48),Z992,Z992⟩,Z1768,Z2374⟩,⟨⟨Z468,Z3593,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4111,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,(R u57 Z2505 57)⟩,⟨⟨Z622,Z3789,Z622,Z622⟩,Z1430,(R u57 Z2076 57),(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨(R u1 Z798 1),Z3919,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1544 32),Z2260,(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
