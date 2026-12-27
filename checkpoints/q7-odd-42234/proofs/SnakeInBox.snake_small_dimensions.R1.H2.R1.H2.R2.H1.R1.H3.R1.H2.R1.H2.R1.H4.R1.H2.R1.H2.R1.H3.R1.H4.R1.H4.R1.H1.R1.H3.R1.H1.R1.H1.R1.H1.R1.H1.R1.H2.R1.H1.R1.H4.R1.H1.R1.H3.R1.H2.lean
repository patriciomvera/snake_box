import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2447234 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 1572999) (lf 141838207991812) (lf 141838207991812)) (lf 8560118009301034123428) (lf 129207314800843) (lf 16040927441)) (node (node (lf 1319057) (lf 116559507521576) (lf 1319057) (lf 1319057)) (lf 12953460911) (lf 186923151433796) (lf 3187075)) (node (node (lf 6789122479188201341064) (lf 1917156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414164371881812010) (lf 123709890977997) (lf 3473719)) (node (lf 8191210140627843104918) (lf 140200551866527) (lf 1013431976446263456) (lf 3424633))) (node (node (node (lf 1613957) (lf 16912539772) (lf 1613957) (lf 1613957)) (lf 837765199746654370) (lf 14832738507) (lf 16510501042)) (node (node (lf 7748434236364146507923) (lf 136351522422836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136010772) (lf 188022797156374) (lf 3195149)) (node (lf 102815008776339) (lf 846779546229620890) (lf 8265136760400524181660) (lf 3490121)) (node (lf 8265006124671624741008) (lf 869299194305118384) (lf 16712016101) (lf 3506559))) (node (node (node (lf 368657) (lf 14228267092) (lf 368657) (lf 368657)) (lf 11879686309) (lf 7449731147) (lf 136905708208312)) (node (node (lf 117110136283283) (lf 15033958496) (lf 117110136283283) (lf 117110136283283)) (lf 170428463513622) (lf 122610379350227) (lf 3522841)) (node (lf 10805813403) (lf 103916399665325) (lf 8523604047) (lf 3408215)) (node (lf 125905692565667) (lf 125908377182403) (lf 15906726117) (lf 1572997))) (node (node (node (lf 1302673) (lf 98966247473176) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 53331750412361) (lf 2089087)) (node (node (lf 87421443301523) (lf 15302557780) (lf 87421443301523) (lf 87421443301523)) (lf 106115288703129) (lf 53332555817045) (lf 3522857)) (node (lf 2080595991) (lf 9298010295745849426076) (lf 1585320401457348640) (lf 3514795)) (node (lf 95668787273862) (lf 44535120453641) (lf 9298226494919463764140) (lf 16912523388)))) (node (node (node (node (lf 1335443) (lf 14228185172) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 1679437) (lf 15906709681)) (node (node (lf 1543675923) (lf 15704850472) (lf 1543675923) (lf 1543675923)) (lf 12953460905) (lf 121510599237829) (lf 3260675)) (node (node (lf 7969822190145161560200) (lf 16644915320) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559979) (lf 139103053766869) (lf 3391803)) (node (lf 106113677910173) (lf 1144019871287591070) (lf 128108474179749) (lf 3187075))) (node (node (node (lf 319495) (lf 10201735192) (lf 319495) (lf 319495)) (lf 1417261) (lf 15906513101) (lf 3080313)) (node (node (lf 29139004465171) (lf 12482838586) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447589) (lf 136903762026649) (lf 3326221)) (node (lf 837756402579759250) (lf 33539064504349) (lf 9298167940976408625308) (lf 3342667)) (node (lf 12013838499) (lf 869298094524989600) (lf 136355080077480) (lf 1187845))) (node (node (node (lf 1417361) (lf 15033573472) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 100949364644900102929465414) (lf 68726792364093)) (node (node (lf 117110136348821) (lf 16913006716) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 121510733439131) (lf 3277083)) (node (lf 10805813397) (lf 139100906021021) (lf 123710025195679) (lf 3539287)) (node (lf 125906229469349) (lf 1026937276495052932) (lf 139104127639781) (lf 14228168788))) (node (node (node (lf 1433735) (lf 116558433779736) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 14027448525) (lf 210015244501054)) (node (node (lf 86871553228934) (lf 139652204838996) (lf 86871553228934) (lf 86871553228934)) (lf 136901614280857) (lf 68725718605901) (lf 3309867)) (node (lf 6375596055) (lf 4228341791) (lf 123710025212113) (lf 3457383)) (node (lf 10920724719606218145828) (lf 1477224663142154248) (lf 1648386740299874350) (lf 1187847)))) (node (node (node (node (lf 1089541) (lf 15033491552) (lf 1089541) (lf 1089541)) (lf 129204361732267) (lf 5436448837) (lf 130857723297968)) (node (node (lf 10403094675) (lf 102266661453876) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 990910679573217476) (lf 3416479)) (node (node (lf 50031738707987) (lf 139654620758136) (lf 50031738707987) (lf 50031738707987)) (lf 103916399583387) (lf 123709890928845) (lf 3350935)) (node (lf 123708011454623) (lf 106115691389105) (lf 127558718357668) (lf 3416479))) (node (node (node (lf 1368199) (lf 12080783412) (lf 1368199) (lf 1368199)) (lf 7315267629) (lf 8707854109071898132676) (lf 25233924152)) (node (node (lf 46732801155093) (lf 15302344762) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163571348) (lf 136354006204568) (lf 3260687)) (node (lf 2214830107) (lf 68723570810925) (lf 8523620447) (lf 3342673)) (node (lf 801734203301724323) (lf 14161633475) (lf 131407411765419) (lf 10201636888))) (node (node (node (lf 1679533) (lf 1917073) (lf 1679533) (lf 1679533)) (lf 3288719403) (lf 16040730831) (lf 1711436585126035516)) (node (node (lf 7822230220957683957892) (lf 15033172040) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3825541145) (lf 122610245001371) (lf 3178789)) (node (lf 14832345237) (lf 139101174472877) (lf 140202699612319) (lf 3490139)) (node (lf 8412526037914533249156) (lf 5302198343) (lf 139104127639725) (lf 15033475168))) (node (node (node (lf 1695919) (lf 15704719384) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 14698586323) (lf 140204310257855)) (node (node (lf 18143619768329) (lf 136354072559706) (lf 18143619768329) (lf 18143619768329)) (lf 136901614182553) (lf 53332555767837) (lf 3391797)) (node (lf 12819112095) (lf 8523341871) (lf 123709890961617) (lf 3195245)) (node (lf 10920724719606218129416) (lf 113813212455107) (lf 17114718415) (lf 10201653272)))) (node (node (node (node (lf 565253) (lf 1917063) (lf 565253) (lf 565253)) (lf 102816082649251) (lf 7315497029) (lf 129757943038128)) (node (node (lf 12013723795) (lf 119858847760436) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 990910679573102740) (lf 3547567)) (node (lf 120407194837147) (lf 102816351084699) (lf 139103322218653) (lf 3375433)) (node (lf 123708011454617) (lf 106115557171361) (lf 909351) (lf 3359103))) (node (node (node (lf 79791760533807327459983364) (lf 1573009) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686315) (lf 6376005711) (lf 136905775325369)) (node (node (lf 99516071190675) (lf 139650460008506) (lf 99516071190675) (lf 99516071190675)) (lf 4228325399) (lf 1558297154291458122) (lf 3227925)) (node (lf 4093911069) (lf 106115557187765) (lf 6376087631) (lf 3473749)) (node (lf 95119098552483) (lf 1459208065542299652) (lf 129758144315562) (lf 12080685108))) (node (node (node (lf 647185) (lf 16912621692) (lf 647185) (lf 647185)) (lf 4228243499) (lf 16040714439) (lf 16980476092)) (node (node (lf 2080579607) (lf 16912449608) (lf 2080579607) (lf 2080579607)) (lf 66524279119913) (lf 999920078253801626) (lf 3375401)) (node (lf 2214846491) (lf 7084401006900703232156) (lf 1144037465621381278) (lf 3375457)) (node (lf 335911) (lf 13356253318) (lf 16980484301) (lf 1917061))) (node (node (node (lf 270353) (lf 98967321215016) (lf 270353) (lf 270353)) (lf 97318524526761) (lf 14698569875) (lf 140204243140798)) (node (node (lf 88520954912905) (lf 15705309280) (lf 88520954912905) (lf 88520954912905)) (lf 1116994424494424216) (lf 68725718556701) (lf 3522869)) (node (lf 14966579355) (lf 140200686117051) (lf 1013431976714764496) (lf 3482023)) (node (lf 128105521160357) (lf 129206375243971) (lf 1144045712696787118) (lf 12080701492))))) (node (node (node (node (node (lf 1204359) (lf 589831) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 129207314768067) (lf 16040927409)) (node (node (lf 1450129) (lf 119858042454056) (lf 1450129) (lf 1450129)) (lf 106114751766697) (lf 186923151433748) (lf 3195139)) (node (node (lf 7969714099905612644488) (lf 16644866168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414164371881811994) (lf 139103322218715) (lf 3506487)) (node (lf 1318945) (lf 864796144299262110) (lf 1013430876934635680) (lf 3449251))) (node (node (node (lf 1105927) (lf 17046683655) (lf 1105927) (lf 1105927)) (lf 1053937981860438178) (lf 15906480331) (lf 17114800375)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 101716973740197) (lf 188022797156374) (lf 3244301)) (node (lf 120407194820755) (lf 855786745484361882) (lf 9298167940976811344028) (lf 3539273)) (node (lf 8265006124671490523280) (lf 869299194305118368) (lf 15638241449) (lf 1105925))) (node (node (node (lf 630801) (lf 14630469649) (lf 630801) (lf 630801)) (lf 12685025453) (lf 6375989319) (lf 1121531562716496056)) (node (node (lf 99516339658901) (lf 1867968) (lf 99516339658901) (lf 99516339658901)) (lf 170428060712982) (lf 122610379350219) (lf 3162395)) (node (lf 10537361557) (lf 103916399665309) (lf 8523603999) (lf 3424599)) (node (lf 125906229436579) (lf 125908377247941) (lf 16980484331) (lf 589829))) (node (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 53331750395977) (lf 69826438225983)) (node (node (lf 711652314142883974) (lf 15705210964) (lf 711652314142883974) (lf 711652314142883974)) (lf 136902151184565) (lf 53332555817037) (lf 3162411)) (node (lf 4228112411) (lf 9298023808193998979228) (lf 1585320401457250336) (lf 3359079)) (node (lf 95668720124038) (lf 1477224663142154308) (lf 1957999) (lf 17046683653)))) (node (node (node (node (lf 1597587) (lf 14630469639) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 5436448843) (lf 15906513073)) (node (node (lf 1812111379) (lf 136350717116456) (lf 1812111379) (lf 1812111379)) (lf 7084346957107568115856) (lf 121510599237781) (lf 3293443)) (node (node (lf 1269787) (lf 16913350780) (lf 1269787) (lf 1269787)) (lf 105016045559963) (lf 121510733455517) (lf 3440955)) (node (lf 123705863954589) (lf 1144019321196232862) (lf 130307497435301) (lf 3219847))) (node (node (node (lf 581639) (lf 11274616849) (lf 581639) (lf 581639)) (lf 3020251173) (lf 14832738501) (lf 25233924152)) (node (node (lf 46732801122323) (lf 116560715481146) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447573) (lf 136904298930329) (lf 3162383)) (node (lf 981871590655615122) (lf 68723570860085) (lf 1826911) (lf 3359055)) (node (lf 11476983971) (lf 13356277955) (lf 131407546245323) (lf 1089553))) (node (node (node (lf 1679505) (lf 1867793) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 14027448523) (lf 208915598770268)) (node (node (lf 6641530511650192507012) (lf 17047224446) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3825639465) (lf 121510733373595) (lf 3178785)) (node (lf 12684894365) (lf 106115557138605) (lf 140202833862863) (lf 3359067)) (node (lf 125906229502117) (lf 8412670172895966150788) (lf 130307900350669) (lf 14630469637))) (node (node (node (lf 1695879) (lf 119856968712216) (lf 1695879) (lf 1695879)) (lf 12819226795) (lf 15101206735) (lf 1720444884026638398)) (node (node (lf 1253401) (lf 123159932829786) (lf 1253401) (lf 1253401)) (lf 106115288604825) (lf 68725718605853) (lf 3178801)) (node (lf 6375858207) (lf 8523341883) (lf 123710025179345) (lf 3506535)) (node (lf 10920688686960707141640) (lf 1477224663142137864) (lf 17114718443) (lf 1105937)))) (node (node (node (node (lf 73733) (lf 1867783) (lf 73733) (lf 73733)) (lf 102815948431523) (lf 6241787981) (lf 1071986469257216176)) (node (node (lf 12013707411) (lf 12886376500) (lf 12013707411) (lf 12013707411)) (lf 12550824099) (lf 990910679573217428) (lf 3449251)) (node (node (lf 10404224882845128286226) (lf 139654889193596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911276715) (lf 139103322218709) (lf 3547567)) (node (lf 106113677893785) (lf 106115691389089) (lf 129757741613220) (lf 3441021))) (node (node (node (lf 1630343) (lf 12482723857) (lf 1630343) (lf 1630343)) (lf 4094009381) (lf 1695823) (lf 25233924152)) (node (node (lf 46732801187861) (lf 15704997946) (lf 46732801187861) (lf 46732801187861)) (lf 828761849185206420) (lf 136354476007576) (lf 3326223)) (node (lf 1946378261) (lf 68723570810909) (lf 6510338079) (lf 3375445)) (node (lf 1351717) (lf 945866985711370435) (lf 130857723322570) (lf 11274616837))) (node (node (node (lf 918828892453732484) (lf 16643981329) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228259887) (lf 14966972619) (lf 1711436585126035516)) (node (node (lf 7822230220957885309060) (lf 1867848) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8120639529) (lf 120410684874907) (lf 3195173)) (node (lf 14832607389) (lf 139101174472861) (lf 1144037465621479630) (lf 3277149)) (node (lf 8412526040113556504708) (lf 5302198343) (lf 16980484325) (lf 1867781))) (node (node (node (lf 927837191354318982) (lf 136349643374616) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 14295916739) (lf 140203773386943)) (node (node (lf 18143619751945) (lf 138553095848026) (lf 18143619751945) (lf 18143619751945)) (lf 864792845361676440) (lf 68725987057741) (lf 3424565)) (node (lf 14966595743) (lf 8523341855) (lf 123709890961569) (lf 3342701)) (node (lf 128104447402149) (lf 120410416455883) (lf 17114718383) (lf 11274616839)))) (node (node (node (node (lf 1122437) (lf 16643981319) (lf 1122437) (lf 1122437)) (lf 129204361715875) (lf 7315628109) (lf 2023635)) (node (node (lf 14161207443) (lf 123157382692916) (lf 14161207443) (lf 14161207443)) (lf 1387141674337476644) (lf 22952001606) (lf 3383707)) (node (lf 102814874558611) (lf 855787295844221098) (lf 139103053717709) (lf 3408201)) (node (lf 7084274890716363292816) (lf 106115557105825) (lf 581671) (lf 3383707))) (node (node (node (lf 684626317392527492) (lf 589841) (lf 684626317392527492) (lf 684626317392527492)) (lf 11611234469) (lf 7449747535) (lf 136904835801273)) (node (node (lf 117108257235091) (lf 1572936) (lf 117108257235091) (lf 117108257235091)) (lf 3825524759) (lf 1558297154291458074) (lf 3375385)) (node (lf 4093878293) (lf 106115557187757) (lf 8523604059) (lf 3490133)) (node (lf 99517145063587) (lf 1459212463857246212) (lf 130857655943338) (lf 12482723845))) (node (node (node (lf 385055) (lf 17046683665) (lf 385055) (lf 385055)) (lf 7449468971) (lf 16040845519) (lf 16980345020)) (node (node (lf 204823) (lf 17046683720) (lf 204823) (lf 204823)) (lf 66524279119897) (lf 990912328639266970) (lf 3408169)) (node (lf 2214846487) (lf 9298023808194401697964) (lf 1144036915530023070) (lf 3408225)) (node (lf 385063) (lf 13826056326) (lf 16980484269) (lf 16643981317))) (node (node (node (lf 401425) (lf 102265856147496) (lf 401425) (lf 401425)) (lf 106114751783085) (lf 981901281160872082) (lf 140203706269886)) (node (node (lf 119307817394325) (lf 136354475212896) (lf 119307817394325) (lf 119307817394325)) (lf 1116998273120665752) (lf 105180088500219139439820828) (lf 3359031)) (node (lf 12819095703) (lf 140200686117039) (lf 8302034753247350751392) (lf 3252619)) (node (lf 128104447385737) (lf 129207314784459) (lf 16040960233) (lf 12482723847))))) (node (node (node (node (node (lf 1335431) (lf 1105992) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 981897982156300482) (lf 16040730801)) (node (node (lf 1712273) (lf 123156577386536) (lf 1712273) (lf 1712273)) (lf 11879686313) (lf 186922681532436) (lf 3219847)) (node (node (lf 7969822186296669536392) (lf 16913301628) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414163272302936090) (lf 123709890977949) (lf 3522871)) (node (lf 10625473221738958618640) (lf 1144019871287689390) (lf 130307766132933) (lf 3473785))) (node (node (node (lf 73735) (lf 17046757502) (lf 73735) (lf 73735)) (lf 1053944579064430763) (lf 14027432133) (lf 17047683319)) (node (node (lf 29138736029715) (lf 139650057355316) (lf 29138736029715) (lf 29138736029715)) (lf 101716973740181) (lf 136904298930389) (lf 3260685)) (node (lf 120409073901723) (lf 1548349) (lf 9298167940976811278492) (lf 3195211)) (node (lf 11208532131) (lf 869299194305052832) (lf 136904835899561) (lf 1089543))) (node (node (node (lf 9887797121271134814212) (lf 14630920282) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 7449731143) (lf 136904768684216)) (node (node (lf 117108525703317) (lf 1917120) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973103722518) (lf 122610379350171) (lf 3195163)) (node (lf 12684861595) (lf 139100906021045) (lf 123710025195727) (lf 3473751)) (node (lf 99517413531813) (lf 954875284410613892) (lf 15906726093) (lf 1089608))) (node (node (node (lf 1695889) (lf 12886147096) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 12396576851988690042896) (lf 210015244632158)) (node (node (lf 83573018345606) (lf 136353669906516) (lf 83573018345606) (lf 83573018345606)) (lf 101716973658265) (lf 68725987057755) (lf 3244331)) (node (lf 6375596059) (lf 1564735) (lf 1585320401323032608) (lf 3408231)) (node (lf 1384489) (lf 12101424440460528091144) (lf 8523735119) (lf 17046741118)))) (node (node (node (node (lf 1597603) (lf 14630838362) (lf 1597603) (lf 1597603)) (lf 163830319906859) (lf 5167996997) (lf 15638077617)) (node (node (lf 1812127763) (lf 138549740404776) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 119311307415701) (lf 3326211)) (node (node (lf 50031738724379) (lf 17047568510) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648939) (lf 139103053766861) (lf 3522875)) (node (lf 106113677910169) (lf 106115691421881) (lf 129757943210180) (lf 3375485))) (node (node (node (lf 1122439) (lf 11275477032) (lf 1122439) (lf 1122439)) (lf 7315234859) (lf 15906480325) (lf 25233924152)) (node (node (lf 29139004497941) (lf 119859250413626) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 136354476007636) (lf 3211535)) (node (lf 981886983952629915) (lf 68723570860077) (lf 6510338139) (lf 3178833)) (node (lf 12013854883) (lf 13624713411) (lf 131407546245291) (lf 1187973))) (node (node (node (lf 1417373) (lf 1867921) (lf 1417373) (lf 1417373)) (lf 8707709976289488486564) (lf 14027448519) (lf 208915598770236)) (node (node (lf 7822122132367603810436) (lf 14227767368) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3825639449) (lf 122610245066955) (lf 3211553)) (node (lf 14832378013) (lf 106115557138589) (lf 140202833862815) (lf 3391835)) (node (lf 6641602578041397330052) (lf 1026937276964839556) (lf 130307900350637) (lf 14630821978))) (node (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 15101206733) (lf 140204310388959)) (node (node (lf 18143619768341) (lf 15302606938) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184553) (lf 53332555767885) (lf 3309873)) (node (lf 10805829787) (lf 69823216705583) (lf 123710025179297) (lf 3539303)) (node (lf 10920724715757726105608) (lf 1663051) (lf 16040943823) (lf 1187975)))) (node (node (node (node (lf 172037) (lf 1867911) (lf 172037) (lf 172037)) (lf 129204227498147) (lf 7315529805) (lf 130857723101360)) (node (node (lf 14161191059) (lf 12080185396) (lf 14161191059) (lf 14161191059)) (lf 12550824083) (lf 972894631594852500) (lf 3482023)) (node (lf 10404368998033204142098) (lf 105015911276699) (lf 123709890928797) (lf 3178821)) (node (lf 123705863938201) (lf 106115691323553) (lf 1062977070777794724) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 12483436602) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 5436465227) (lf 136905775456473)) (node (node (lf 83417800140907063963435012) (lf 136351925076026) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846776247694688404) (lf 1794139) (lf 3178773)) (node (lf 4093878299) (lf 11658617006051033448476) (lf 69825498701903) (lf 3391829)) (node (lf 29140078370853) (lf 1613893) (lf 130857723322538) (lf 11275378728))) (node (node (node (lf 253969) (lf 16644186232) (lf 253969) (lf 253969)) (lf 7449485359) (lf 16040714443) (lf 139104127525053)) (node (node (lf 1237015) (lf 1917000) (lf 1237015) (lf 1237015)) (lf 8120639513) (lf 999920078253867210) (lf 3227941)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 1008928926708908190) (lf 3342685)) (node (lf 1368103) (lf 598087) (lf 15906676941) (lf 1867909))) (node (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 14295916691) (lf 140204243271902)) (node (node (lf 10330428896601853558792) (lf 139652607492186) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1116998273120764072) (lf 68725987057693) (lf 3473717)) (node (lf 10671579287) (lf 106115691405487) (lf 123709890896033) (lf 3244399)) (node (lf 128105521160359) (lf 129206509478091) (lf 140203773485263) (lf 11275395112)))) (node (node (node (node (lf 1220741) (lf 16644104312) (lf 1220741) (lf 1220741)) (lf 129205167055019) (lf 14027432139) (lf 2023603)) (node (node (lf 12013756563) (lf 15302295604) (lf 12013756563) (lf 12013756563)) (lf 1387141674337476628) (lf 22952001558) (lf 3178761)) (node (lf 120407060603027) (lf 855787295844221082) (lf 139103053717661) (lf 3424585)) (node (lf 8264866511433774596240) (lf 106115288670369) (lf 7449665575) (lf 3408255))) (node (node (node (lf 756683911430455428) (lf 1187912) (lf 756683911430455428) (lf 756683911430455428)) (lf 12684992683) (lf 5302214727) (lf 136905708339416)) (node (node (lf 99516339626131) (lf 14228652116) (lf 99516339626131) (lf 99516339626131)) (lf 4228177943) (lf 1558296054712582170) (lf 3424537)) (node (lf 6241361941) (lf 106115557187741) (lf 6376087583) (lf 3539285)) (node (lf 125905424130211) (lf 117111747289283) (lf 1941613) (lf 12483338298))) (node (node (node (lf 647199) (lf 17046839422) (lf 647199) (lf 647199)) (lf 4228243495) (lf 8781650092566125297862) (lf 139104060407996)) (node (node (lf 188435) (lf 119860995244116) (lf 188435) (lf 188435)) (lf 66524279021593) (lf 999919527894007962) (lf 3457321)) (node (lf 4228128799) (lf 9298023808194401697948) (lf 1843297) (lf 3440993)) (node (lf 96218610196643) (lf 44535120453701) (lf 139104127590605) (lf 16644087928))) (node (node (node (lf 663569) (lf 12886278184) (lf 663569) (lf 663569)) (lf 11879702701) (lf 1744981) (lf 1148553160883421374)) (node (node (lf 101715094446217) (lf 138553498501216) (lf 101715094446217) (lf 101715094446217)) (lf 1531963) (lf 105181121531399715726917660) (lf 3408183)) (node (lf 14966579351) (lf 140200686117023) (lf 1013431976714764448) (lf 3375481)) (node (lf 128105521160329) (lf 120410416439491) (lf 16040960209) (lf 12483354682))))) (node (node (node (node (node (lf 1597575) (lf 14227767303) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 1053955576194228418) (lf 15906709713)) (node (node (lf 1204243) (lf 15302197288) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 1531274456545656852) (lf 3227907)) (node (node (lf 7969822190145161576584) (lf 17047519358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559987) (lf 121510733455565) (lf 3359035)) (node (lf 88521357631641) (lf 1144019871287689374) (lf 130307766132901) (lf 3506553))) (node (node (node (lf 188423) (lf 10200743953) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 14832771277) (lf 2039929)) (node (node (lf 46730922074131) (lf 12886425658) (lf 46730922074131) (lf 46730922074131)) (lf 99517816152213) (lf 123709622493337) (lf 3293453)) (node (lf 120409073868947) (lf 33539064504365) (lf 9298154428528259072156) (lf 3244363)) (node (lf 11476967587) (lf 869299194036617376) (lf 16712016041) (lf 139269))) (node (node (node (lf 1286289) (lf 15033171985) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 7449862223) (lf 2072701)) (node (node (lf 117110136316053) (lf 16644571256) (lf 117110136316053) (lf 117110136316053)) (lf 170428463366166) (lf 121510733439179) (lf 3244315)) (node (lf 14832345243) (lf 139100906021037) (lf 140202833862875) (lf 3490135)) (node (lf 125905692598437) (lf 1026932878448541828) (lf 15906726061) (lf 14227767301))) (node (node (node (lf 1302663) (lf 10201137176) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 12396644407632502292496) (lf 210015244632126)) (node (node (lf 86871620378758) (lf 138552693194836) (lf 86871620378758) (lf 86871620378758)) (lf 136901614280873) (lf 68725718605909) (lf 3260715)) (node (lf 4228112407) (lf 4228341807) (lf 123710025212121) (lf 3424615)) (node (lf 22542605918217) (lf 1477220814650114056) (lf 8523735087) (lf 139271)))) (node (node (node (node (lf 873787397950718084) (lf 15033171975) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 7315497035) (lf 130857723298000)) (node (node (lf 10134659219) (lf 139649252048936) (lf 10134659219) (lf 10134659219)) (lf 12148170915) (lf 121510330671253) (lf 3350935)) (node (node (lf 50031738740763) (lf 138555109113976) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648923) (lf 139103053766813) (lf 3277117)) (node (lf 123705863954585) (lf 106115691421873) (lf 129757943210148) (lf 3391869))) (node (node (node (lf 1237127) (lf 12080021521) (lf 1237127) (lf 1237127)) (lf 4094042157) (lf 15906611405) (lf 25233924152)) (node (node (lf 46731190542357) (lf 123157785346106) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163571364) (lf 123159866671256) (lf 3244303)) (node (lf 1286173) (lf 68723570860061) (lf 69825498701915) (lf 3211601)) (node (lf 12013887651) (lf 14161584323) (lf 130307900137643) (lf 10200743941))) (node (node (node (lf 1679517) (lf 1916945) (lf 1679517) (lf 1679517)) (lf 1433647) (lf 14966989007) (lf 208915598639164)) (node (node (lf 7822230218758660702340) (lf 14630469704) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8120639541) (lf 122610245066907) (lf 3277089)) (node (lf 12684861589) (lf 139101174472885) (lf 140202699612367) (lf 3440987)) (node (lf 8412490009117514285188) (lf 1630279) (lf 139104127639757) (lf 15033171973))) (node (node (node (lf 1695903) (lf 15302066200) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 1008921229322190992) (lf 140204310388927)) (node (node (lf 13745439023113) (lf 15705260122) (lf 13745439023113) (lf 13745439023113)) (lf 136902151184537) (lf 68725987057749) (lf 3375413)) (node (lf 10805829783) (lf 69823216705567) (lf 123710025113761) (lf 3178861)) (node (lf 10920724719606218145800) (lf 181424653697099) (lf 16040943791) (lf 10200743943)))) (node (node (node (node (lf 303109) (lf 1916935) (lf 303109) (lf 303109)) (lf 129205167038635) (lf 6241755205) (lf 130857454665904)) (node (node (lf 10403111059) (lf 116560312827956) (lf 10403111059) (lf 10403111059)) (lf 837768498751226002) (lf 990909030104334484) (lf 3514795)) (node (lf 102815008792731) (lf 105015911211163) (lf 139103322218701) (lf 3195205)) (node (lf 123708011454621) (lf 106115557171377) (lf 909383) (lf 3539325))) (node (node (node (lf 79790579942186610048679940) (lf 1572881) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 5436465223) (lf 136905775456441)) (node (node (lf 83418980732527781374738436) (lf 138550948364346) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163456660) (lf 52233044189211) (lf 3195157)) (node (lf 6241361947) (lf 11658900734477227884572) (lf 69825498701855) (lf 3424597)) (node (lf 1315075283132653572) (lf 46734412161093) (lf 1071986469458493610) (lf 12080021509))) (node (node (node (lf 385041) (lf 16912449553) (lf 385041) (lf 385041)) (lf 3154468903) (lf 14966972615) (lf 16980476124)) (node (node (lf 1677910035) (lf 16643981384) (lf 1677910035) (lf 1677910035)) (lf 31339638497305) (lf 999920078253867162) (lf 3309861)) (node (lf 1302559) (lf 139100905971869) (lf 1144037465621479582) (lf 3318163)) (node (lf 3154452519) (lf 647239) (lf 15906676909) (lf 1916933))) (node (node (node (lf 139273) (lf 139648178307096) (lf 139273) (lf 139273)) (lf 1369121227842879504) (lf 14698569923) (lf 140204243271870)) (node (node (lf 10330428900450345598984) (lf 15302656096) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1116998273120764056) (lf 68725718556749) (lf 3506485)) (node (lf 12819095707) (lf 106115691405471) (lf 123709622460577) (lf 3285391)) (node (lf 97318121808009) (lf 120410282221763) (lf 140203773485231) (lf 12080021511)))) (node (node (node (node (lf 1351813) (lf 16912449543) (lf 1351813) (lf 1351813)) (lf 129205167022243) (lf 13758980293) (lf 1728691)) (node (node (lf 14161240211) (lf 15704948788) (lf 14161240211) (lf 14161240211)) (lf 1387139475112755220) (lf 22951804950) (lf 3178765)) (node (lf 120409073885339) (lf 855787295844155546) (lf 9298167940976811344076) (lf 3457353)) (node (lf 8265006124671624773776) (lf 7121298999747529801888) (lf 196819963920422) (lf 3441023))) (node (node (node (lf 237585) (lf 14227767313) (lf 237585) (lf 237585)) (lf 15906218155) (lf 6375989323) (lf 136905708339384)) (node (node (lf 117108525670547) (lf 14631305306) (lf 117108525670547) (lf 117108525670547)) (lf 170428463513638) (lf 1558297154224209946) (lf 3490073)) (node (lf 6241624093) (lf 139101174472891) (lf 69825364451407) (lf 3359063)) (node (lf 99517413499043) (lf 125907840311491) (lf 200118431744044) (lf 1572869))) (node (node (node (lf 9961593105864873607174) (lf 92369177608216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 1712209) (lf 139104060407996)) (node (node (lf 253975) (lf 123159530176596) (lf 253975) (lf 253975)) (lf 106115288703145) (lf 1810525) (lf 3506473)) (node (lf 6375612447) (lf 9298023808194401632412) (lf 1585320401457348688) (lf 3490145)) (node (lf 92370185240710) (lf 40136939708425) (lf 139104127590573) (lf 16912449541))) (node (node (node (lf 1187977) (lf 11274879016) (lf 1187977) (lf 1187977)) (lf 11879702697) (lf 51132995510293) (lf 3162371)) (node (node (lf 119309428007061) (lf 139653010145376) (lf 119309428007061) (lf 119309428007061)) (lf 34638710399003) (lf 123709890978005) (lf 3424567)) (node (lf 14966841503) (lf 140200551866543) (lf 1013431976714698912) (lf 3408249)) (node (lf 6789194545579406164104) (lf 129206509461699) (lf 16040960177) (lf 1572871))))))
set_option maxRecDepth 524288 in
private def p2447234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a6654d8482952f028c05882b110610f2e260804b008e14842b38527152e187c30d88410a56137c32a8a99105201941e58a870e7e1a6c3998aa10d0220c2550c06300920d1411085b910a12a66420808100fe01843f68a99153a2a82517ca2f0e8d2a66040807f00c21fb4550808100fe028c24182ab0e66041c34d80d515312a860818a9f813603a254ec0470f5a02540684a9b95121cca54cc73f09392a36546829c952f003400484c108f52a5604280830bd6170c30a4a9387aa20f2548c5e30c252a3e26f857e951b287c3774a8b8bc61992544c69b0e7e2a1e06d849c950b178c30a4a8385ce18fa245c04b008e122a540c5030cb5122e245852094ff101c26e4a7d8a62199253dc2c90c5929e6169862e94ef036c07a4a7589de192a539c28f0522003a538c6fb0f361aea057c0a7015e24ba537c2e3107129b61768838930b0afc4c286fe87bf127c1ef80f48d071e2c34149339266017a535c0db093d29a6173820894cf02b414e4a6581621212531c2df10711a7e34f804494c314ac2bf4a5f85b618b248fc91f0f011a0605884828cff1a0433f4a5d87aa126a4d4c7871352120a52dc7930d271a4c3c0862c898f02c414e43cb8c420ec452684c70cad0d761d6841f07950d6e1ae804d06b5296623884d69393295c4d585d91391295e32d86590a3a27fa3ccc64f0f1a1a6c3cc892494ab0a7c15082c9064a0ea2500c46d140126ae1a989aa94a710a4212858c949f293c528c5170bba195a527c9cf0cae196428c89aa949b257c2024a4b88560f12523ca430bba177c5234a499486176c2ec8a479272014c522c3530cb5290e32b865906a224e6287893894831154225861693d7053421789ea947f0a241d04a3d84d2183a51dc79f13ce18a251cc7790e3d28de2de858c946b0dac4fc4a3393421dfa518c73b145f18ac34b87869457091c0294a2385d2190250ec2e90c7d1b6e3ed86db143a0b2406d87af144628aa516c69b0e7e126a515c2c90c7d27963258973932e1e3236dc7db12e61edc06d87af002e0054516829f0de21bdc34886970db61cec51589e50c8928b617787be945712a44fd4a298bd6258a513c7930c95289634d879913f1281e29889f9130f261c24d49db8f061d0a4b9c0db0f5e0ba400b80130f7e289450389ef12e61f1c4e087350d221b6c4ed4a0781b61ebc1748a2509521f1c50389c0944b18fc511c6450c4612a425587e30f8e1f0c3e783d5138214c4510c93d0935287e3cd873e940f1cd43488a0692e718743d48011018e25cc1588247056528762d087d29437072450cc5a30b1d285e2ed83550cb126c600b8015136128560e485a3142717042c749f1887227c2508c2df13ad283e16f89b8939b006400a89cc941b0a3419c82ae8d670b7c144839e8d1f017c34786b294170cac1814a098a5a12ea503c6db13cb005c00989db93ca276a502c5e50cc9280e1a2865c8dc3175402946998d321b82500c5d50c3127fe2ec89ea923b247437949fd923a1cda4fdc9c10f8d27e6298866893ef09bc03949f589ca15824f9c5350ac627c621d866493df0b8c32049ed8f221bc24f5c5db00a527a63c386bf8ec21afa4c2c9850ccd279e34987808d871e2436149e58b4e07643d949e382fe0e224f0c669088e199a4efc28d0639277602f81150d5a1b163c586c493b707b42d387b293b3126c222866493af0a241d349d58be2274e235861493a30f0c02946dd8dea07b434ac6950db9273e2ef8052939b13bc24349cb85da18fa4e4c51b0cad271e32789c58efe270e3c8878e9383006400a8484937f0de449349bd8a5e19a24ddc97f03d926e614483a8936f11c427f84d68df31a6437c49b585da0a2410349b38d361e6433349b192f60a7a4d7c691135b1dfc31649ab86a2014a4d4c6970e75269e39d89a58ec21bda4d1c71b13431e4439a499f8ba619624cec2df039208024cdc66713331df44cbc79b0f312656272864e93271c7c3bc87849323199c4bec97d0f31263e18087078d361c1a4c6c017002a0a7a4bfc97f0db9262e34b87209313172432c49878e8626163c1879e93070b8c31f45398a720f5c24d49818e3e25fe34a87850c5d25f634d877d0c5d25ee317895992b21bc24bcc34f075125de1a786588dcf1ddc373497586560a6a3b1c79b0ec525ce30e861b09261254158815312e310ac029496f82a61494210842f0b7125b61e1848d056a0d341a5805292bf10844af496b8b22163c21685d700a525a62c8858f085a0f124b2c45912c9259e10f85ba92cb09cc03949638c4619d24b0c49d01b621b24afc4230cad257630f830f09ad256e2f8867492b31e443bf495781be03744a949558e021da63bc876892a7076c491c923000125460d98592929f0264310494d863a05fc26b494b824e135a4a4c0db0581251e0ec82be928b1274241893d927a1cfa4a1c42f0b65250618e861d0ced24fe34886f1053924f634d87329277164c2c685a5039924e62868052926f0d242e849358b6a16ec125842300a524ce3568685808a1a14350467f8cfe0002498c4030b7124be00080450cfe1e2434f492d857e1df4495c79b0df517462e885cf00a524a6200854f09a9249e1468339063924961b586669247017c341878b0d592486356805e923f192c48ec6930f25246e1d685b29233031c24a49178392164248ac2cf1125) (ReplayFast.packedGroup 6 0x28c14e4b3587422cd41044b438f161c5a5a0c33f0cb106b6048814301a106ae0d681ab06352cfe272864a967b1e443c7864c967708ec18d4b3983aa0b0a59bc21f06352cd619281b305352cce0e48a0c96630ce41d14b2f853606cc1004b2d82da05040ce4b2b832204940c04b298b4a18fa593c3250c992c96191831b028a24d2370c5d70dc1027e04f862096470dac1814b2188e2142432d8a59163f1354125814512be014a1c3c52d11310e161c3806d07092c761ea86290e6a128257cc7930eba13d457c864e96370dcc2a18668963309b41114b178a3a146c0294b158a2e14640294b1385660abc0a780cc92d325a40108590962310a42374b0f8b4e2a0a586c3dd0abd2c2e0de858e93ef00c44fb4b098be60dfc33b4b07903a01ca582c4d709b20ec42034b03828a136a580c7890d552bfe1d6840695fb00740a789fe95f70074010849695571cfc3cd8aaa95e32bc424d4a738c4618f2428c84d010a020c2d086190fdb170442847ad8f5a1fb453949fd93fa120239bc7830e6d29be3a387610f42199235ec7830d791c8653787208e3b1e0c38e4acb86ca2b2a57cc1390ac11c16389870495ef07240ff4af5813a04a2579c5e30b692bc63b4874495df26643324aed852e1882025c04b10992b4e32587930f061d0c24d49798bc6199a098c28d0c41012e1e5808502620204023804b12f21604292497992f202140418ad295d718a4574ca3309012a56148862092f3178c09888450796021404089790bd6217457488550b022a544244ae98ba62aa604280830b42186254ac52f134b28ec332497980c6019455e85f88e771cec4d2829c82632a5442a804b008e04c42528527095620a4420884509be2aa442e853b128a20c44bc8838955304c454a8855095620a40258047094a149c42083cb09be188c33c8365107225e441882cd155125e6041808105c625e2562c345133d11ee004800d08f52aa606d80b109060b044958732952b2114023804b155214ec42e8ac5152a149a573c2bd0b3d1abe357805e958b2114554853b10ba04c426f851310b202140418abd15892b9648f862895c7036c570c3d5093d27164e286288acf0b3c2b3883095532aa416788310ace04c4023804b0a4e129c16a8828955318bc245c77d0f361cfc549849a82632114040807f008e012c42485210a4a122c0988aa9020212a4164883d10aa2b7e29686318c622b763be8ad58f361cfc52e4aa990920f2c56a8855107a14b456e83d509361d1c3b087a115be2a845544adf9516217256ec623157a19d256dc77d0f361cfc56cc52d150d2b5631384b28263035454a885d15aa14bc3f4807509be03ac24e87410e7e1d1c3c8879b0ec21d343ac87a1097615842af89f90cca04c40ac89f104c22b5e02f86b10eee1b3c0c24ad580c21fb40734ad38ba61852568c36b0cd22a8c1604acf8b4e18fa54aca9510a11d7e3b0875e959b002c0938a7e959703541604ac98c3e100c498831909b92b1e34d8560957716f42c746518656193a1e5c4df15760f2c3288838958b185455fc6290b7a247a348c6910f1e192a55aca5b0c951a6e50f87588ca32164042808301022ad434d83a7075219cc19286170c2a16f4328878f0d221dfc3148aa110a91a6e041808105920b8c170885510522afc06d864f0c5a0c943be83a50d360d9437d82c0956b21640428083010201240238831158a19cc33883790c2e185441a83610b7a0cac1d48653157e215431d8ab4958b21640418081074e0e9416483250c9e1e3455f869b10aa1bec17682ef105a20a4561c0db158307641614abf8592296a55ec5eb10a10f2e1e5806500c21424289855495770f2c03280610ab213fc2ad4a9f953e167a55cc0c702112ade4b9864e956b2a8431e4ab393861d6a558c365057d2abe06082b4955b0bd406382fa95571df43144aa9810a020c30b4aa781620a7a551c79f0dff1e0c37f4a9f8f3e1a5e3c187668acf020c04082c912f220e21e5c06500c20f2c2b385588797012c02383cb0a52151c29343cb8ace1a5c1e5862309590f2e2b38697079612b454f8aa2954b04042574aa38c7e2a862d0884c953f18ec2578a1d05e206a442685d30b1d06a602487ad0352073254ec74714df1d8438143cb879618822b3c5670d2f210453788550d2e14ac26f8a9d10522a2616a862f15121df254ec08100fe041c0818a978592028c4d4c9a90c5929be420807f0d2e020453781071052190429584df00ca018430e86230ab2156c54385030e7e216434d87330f1a120c54b8a99864a193a53dc339071529be420852b09be29bc54e8828944328842414a6f94de20c44a2c0b115311a5e06a88410a56137c040807f0d2e20c454f8855093a251439f80a301621a6c414877d14f52a7e42084df0a561a5c41880d5153e20a40588944953f020403f80610fda03a40478109153b0bbc41c4697810201fc03087ed0d2e2a7442a80e705d2042254ec0d5010201fc03087ed093a1cfc34d877d01ce29ee53d8108935f0b74317469781aa028c4a243cb89be01843f6804b008e1304290856707962a7c34b4735943e1df234bc8410c36187c55082c9010201fc34b88290206028c54e848314461cd44d788548d2f210430f8aa10106020434b83a510711a5e164852b06ca2a1c3a386970e062522550c52b010201fc0838829152e)) (q (ReplayFast.packedGroup 6 0x1a1c000496d804225b24abc02712ad254e0148952965b18b447d40f3810203ca04fc09d013d2b3623c8acc939716944e549b1859e26c213bc07b04ed061603c8184816f005405b41b7802e06da1dcc019077100e6009803888cf01f4233446580fa119205ac01501692c461718a0c94970b7c599446f810a2c421ecc021149500ce01983d887b700cc1ed43c980420f2201ec02d0079032e042846e803b007406540cf803a033a066c01d0199034600e80d08517020c145419b8102066a0d0c0810341068e04081a2807700b401d419d810206724b2c03312c9038e01780e281cf00bc07340e5805e03920f0c03103c103a601780e8878b00841e240d3803a034a0cfc081033d077e01881de83c700c40f143c780420f1a1e6c0210799074e00f81d2839f007c0e741d1803e07420e6c01f03992bfe0408b2c835b00740d64783883e2bfa1aec02106b91e060a985290df701441b14037806e0de4474878311ca1e04164880910820dd41bb807306ca2d2446f846b0df52d264be8b3c8f0300dc1bc88e90f0623945ad88df0f022cf23c7c40109a91e0e3c1861b006e0de4474880910820dd41bb807306ca1f2417682890b4e290459a86450b7a2ce45b388e70f1e237c255803b040e08240d281e28f1f27e43ce87910f1e192c26f84e5169126462bf8579033212c23c1c03706f223a4404884106ea0ddc03983650f06237c2358acf11ca2db437dc9910512178c37d861696b72db44048841006e0dd41bb807308d60a241bc88e906ca2d6c5b5899096db0b3c16a889710d20ce40cc8a0e96d721043e485e30c2a1c5c4714b5b867a065c1d44acf85da2b3a3c1c78305da2d6a5b4c5c30cb12d9e19f80f307512d8e20085b28f072b3c5ad47818f3e1e0c3c0862911c92d6e472803706f223a451d8b3d86ca27e259cc45b089e185a59ac61108a21862593c7810f061e7c4fc4b018802117251fc2cd12910e661cc862c93e70dc433348078b5e136a3bcc7790c591bce3c186f28e7f14ec46e471f82820e8a369c531169d0eee2e585b3083e16321cccb3d0efd0aee0bc831c806f21043e482890e7e00dc15d88e50da60bac43482df112e297c3c087830f3e1dfc3c8878f077621043e486650a56201c46f871f064a0cf41cc833b0c9e014c26f89eb88da15fa38fc2bb11ca0eec36982eb10d20b7c44b8289006e201c46f83a5032e06444f588410f921c7a4f5c8091082238c2f785ed00e5201e52f87798f021e0c3cf8a7c806f0a2442087c9006e1cfe473833f074a03ce32c89eb0cb500de2f182890576239446686d305d621a416f889714be1dfc3c8878f05920eec42087c9006e0c9419e833b0c9a014c2de80f30c2a11b446f40378bc60a2436982df112e0eec15d88e5119a21043e483a5030600dc46f81970e3f238c38b86150b6a11b410b80528e2f17142e380528de3085c18d46d38576239440488410f921b4c46f828907420e9c19c8199112e00ec167862b0efe1e443788b350df7168c47046d3857623941dd88cd107e1f1c40388410f9218a43bf87810f221e0c3c786f10eba1e7c14483a1074e0c9419c833f067a0cec0c1889711ce014c167803705361934204823516be2d9433389f316b51ab6580805e8d5708fc11143bb8576239446688e907760bac43482df112e1a8652f86498efa10ee3cd873f15c50eee15d88e50776225c167862b0efe1df43c8879b0de21bec21d88df0512202442087c907420e9c1928199053621a401d81b301b62ce40ff443b857623941dd8897059e18ac3c087830eba28fc19f88e7087616f414483a7030619242f588e28c9319ec30a852b08be158a21dc2bb11ca0eec44b82cf0c561dfc3c8878f05122c9c1d043bb867228fa079c6290efe1e443c78b650f021e0c3cf8b5f0eba1e143bc871f0de2079441f87c7100e10ec333866506e214d402f86ad0f161a8436983bb0c9e0cc40228415083215941f580f3036e0a7a21dc6290f021e0c3cf8b5f0efa1e6c37d875d0f0a1de438f877f0f221bc43c780370d5614d421d84450abe0fa432480f305391aae5b085e30b7a2d9441f87c7100e017c356878b0d420eec470864f0b460cc4309804508be10642af83e30cc6167415f43bb89e6192402280ef846a0a6a01bc6290efe1e443c7877d0f361bec1678b610bc61e043c1879f16be1d743c287790e3e1bc40f2883f0f8e201c4f9805f0d5a1aac3c587890d421c5c34e8b630b7a23842d1861308be158c2b2866309e619241dd82c1053a03bc01b43bb87760faa5b2c4f50666193a5b1c64d0c960ccc19884f300892d86130825f057d2d7e1b98b5d8a6e19a2056c0ad06660a725adc37112652d5609e829c9693135446e46a7808a1d5c3534b2f8a76126a3b3c61f06391d0e27288dc857721043e482ed1692239c2d38b5511d20a241d083a7064a0ce419e833b112e014c1448b570bc60bb446689cb0c3619145ad87670f3e0f543c1859f0e861bcc0ea82bb165d2d6e5ab85e30cca29f4295853b11be23742b9857709aa108c30c47678eca1d9c3c887830f1e1e7c3268a7d0b7a237c5acc5770c312d5e30884290c2d1d0e3a1849e96ab169c1768b538c4618fa5a8c173074d2d3e06d82cd05862a742504b4d8c9e2d2e4e1874096930cfc32c865b07420e8c122842f029a014a5a3c19707491a0e3418000968b) (ReplayFast.packedGroup 6 0x1f9452447dd918e21543ee8a4897d3095412f81e897cf02ac4d44be593ce1c2a5d3c9f10abd1ed65d387b497c716844614ba78a622e9a5f0c50f14892f7e0b082c097bb2e945c9856097b7168431f4bd9842a16d23dac7b510f92f5e06d885e97ab0ca4059829c8f6b1ed44168a4897a7001c001803097a30a740998302979f17342c94bcd806a0faa590c9130a622e9c4464b1f8cb6195c58f84d69607174432c4afb8a12196c32b824b08e22bec5908b030b9217740298145029e136c24b8bcb88a61e0a581c5090cb6195c125847115f62c84581814f00a6257c26d809110312c0e12584710a122bec24b842d078e014c1d68b0297930ed42424bc785b21c9a5e1c9a7090d2ec60eb892295df2bbc31544e389c62e5e231855e94f3060c1d2481f8b22163412481cc8f8b294c0654727864e06d414d44358b9210d458b8656886b177c32c8247047a164c2da85b907821154526440b9702102c3e2843511ce23cc47e88a3103e1f7c48984e1102a10f63cf87a10e6e276c21e443597022f0c21a891111fe1f8c411888f11d223d439388a4886b2f0c5c0843510f2228440a879f13ce29e221acb8117862ec421a888511f60b645cb8b2c97632ec44414435902a1e7c3d0873713b6279c3af849b00562f1c31682d911021ecc21a4bc7805623943ed8434945b28b43be443589c210d25dec65912be2ef25e1cbc30b422f044864bc585de232a5e1c5a11782227c5e08b81174e22225e0c5c90cae19642c6842b177b054c2904b898162138424147c588162e045c487c5114622344898ba7902a0dac16581d917791f163e28ba6977f12a44224bbd95460afa5ddc5a10b1d211617786448f8b2e043e247cd917e21143e68b8d11dd2ee61b582c0976b1a943d088148f8b16842e9858d076a1f141ea849b0e8a1a9451c87a107c6199422f85e30c1d1f1645d88d50f8a20f45c64b8997022e24451890f111a244c16c862d0efa265c5da4b899712224c3dc883113912e265d38b8117722e244454bb9970220543cf89e7175a231c42a87dd13912ede23983c107652ed616c86650c5a1df450f8bb38b2e126a5d8c8f105b22ebe3168b97972e1df2205c2fd0816241446187d5109a2e344804bad85b218b25d5c111125d2ea62548b9e974f1f9442e890d171a232a5d2c07d00f2158a5d1c5c30cad2e365cd851d0a3617444d58658881722c45c6840a974321140038003000a01ca393c2d909c218b43bf877d0f0e268450f843d8ebe126c21ac3dd0abd102e47087d3102623dc44e88ed09c2102c4d087130906120425c80ab081a10f424d8a1f0eb2157c21a8726887b1384240840d090602ac40987d3087a1c9a205c7410eb6126c270855f086e204c3e983dd0e661c3425d84b90222102c39343dd8906120405583dd08222e625cfc2ef0c812e7631186789737195c32d83530ba12e661dc867f0e292e5e4cb8814972b257c1d9842d0856195a5c9c18517231a34367472787de1a1c3934b8f91be14b446e4b8d91da14b447b4b8b90fa0b644494b89902a2e1e3cf89e7170b18b45c1c2d3059e21e25c0cb810a6214ec4754b8191fe14b447a4b7f91f613944784b7d843e2c925bdc0c9069a0ac25bcc0db09412dde16a82d310bd2dd630d848f075a136a0f8c2dd006a07c25b9c8ff09ca23d25b8c17303392dbe37080530786164a5b6c26d04e206c25b5c21f0e2e16d25b3c7170b652d6e0388453169316ec3d282209667115c22983b2904b05f4073482191f21394477481d902a229a40cc179025120561b58668902301b42ac4557851e18822a9c55700de154a406c06b00ce1562404c4730c41201615882b7051e073a01ec07f0079200647b84e511d91fc606d886a8f231e443f8864a8ffb1fe429284908ff312540a884908feb0a4423a86208f930f2c28387c88fe31934195889b09ca22623f5c2390b691f0600482910f811f862c987a3834e1e8a3e4c4c30a161e9402947c181821ef615982b1048e073a3d8c47108060fec26183c709211e463c8864a8f57100c1d947a58b6608fc2dd47a3847607323cdc91b078610142d94791915e1394456400f8f92003a3c5c7c10f451e263f0879a8ef71f443c847778fba1e2a3b8c7e50f111d863ec877a8eaf1f143bb47518f721dc23a6c7b10ec11d2e3ea87568e8f1ed43a847118f7a1d32039c7cd0e9500b63d587468037006c01640238f4a008a008c0110e2100f600d803c8077006c01d403980ee009401c4007800e01ca002c00500e5000e0018072801f202400747a39002003a3cdc821001d1e46408800e8f1720740074789904a003a3bdc819001d1dde402800e8ee31fe400747618fe2003a3abc815001d1d463fa800e8e9b1ff4007474b901a003a3a3c7eb001d01a6034800e80cf019c00740318062003a016c02d001d008e011800e8e231e8c007406b80d6003a017c02f001d0116388804480031c44000468b8eae1a2a02fc77700bd1a363bb868c8d131ddc34446878ef61a1a36ac77b0da91ae63bd86b88e571e2c3b847258f161c9235bc78b0d6d1b8e3c486e28e271e443a647098f221c22224c79b08911c363cd874a8d831c4c38646b18e261b02354c7610ea11a963b0874688931cac224405f8d62017a022c6a900891a8e35180448d1b1a9402240018d1a0002345c68b00011a2634480008d0f))) (q (q (ReplayFast.packedGroup 6 0x27c422183e8956713d4197864e84bf2acc325425584aa097c0f74bf9875a2fce20f83c697df1d0c24b4bdf84a607ba5e8c3c50b25247648e8650898f0b5c2634ba7923a0a725c8c47117012dd606a849c96ab1c343ac498f931e1352590c5c10b191ae627786b894cf164c52dc7a30b712896105830093bb00d41f3498f82f2136a3a1c14301220072393c143092d1bd62e4865c88c70ca45aa440b8652299a0b0c161081622942318897105e1fdc3db889b10f21c9c37a879f0f3a1e8437f89c30e121d7c3a184f309ea0dac4ec869f131e0b4416080d70cfd263e43084a9131d2766196864d045a0c024c7c861131e0bbc449498f8c8a168444e492d86de0db449047439386193c325832d065e14c43a1836b0f230b444a44743905e1edc1b581d9058e037c2b0855f030a10545c8472782c21bd43cf89e70c52228237ac1610dea229238ec66906da0dbc327864b0abe1ed41968415126512de0ec892d0c55118e43c84b705a2226c277882f0f6e1bd43cf879d0f421cdc4ed89c30ebe193c325832d065e14c423146f5946a226a361c41d019512de44d836b144a226c1b584ef096e1b0c334879f0f421cdc37f875f0ac20b0407684828d9f20c40018007000a1d42361c531113512de277864f065e0cb4325836b105e1edc29889f90f3e1e8439b89db0ebe118e240849d0ac2106434686cf02b606120b0c40b02c2118c44782cb111e12dc4748b730ca21e4c4f389db0dfe1bcc195829d014618b44888b8116ea1af65438876896f2c8447f446382c2102c25b82cb08c51ad6277874288c705842058463096f2214441816586d60592231c16108160cac23188eb06d61ad437786f90e0e265c3cb83030cd212dc32846b586d61c9c35a88eb108e1f3c407832b05fa1e44328841b09d61a8c5c086690f3a1c2418181110d0d1ad63c68997170219a2349c77f0efa1c244cb8303096e19a2231c16108160dac2318a2502ca11f435e446386560dac0b287cb1016210c46e84ef0ca21e3438389970602199c33489e104b614dc5d3416589ca14bc32889730cd105860b2888f059627640b288e908e2223c42d87e311fe12d4205832b0dea2f4423186ef0df224ac383879706060c04328864d045a13cc34686c9058202360b0808d0229118e474869312222f4442d87e306560a744c787930f1a1bfc38e870706061ad42318bdf17dd1ad604580b70d6a1b0c16081610229263e195829d01462f4442d88230fc6194426f84f313b91a4e4bd86930d73296c328469386560a743938bd110b61f8c27986930d461c2c35c83030c5a236c5f7808b0f0e05840ac80b70d7e00d407b46f593b20594474888f11fe102c195898f12221bd43c986f30dfe1c7414e80a316ea21dc2318bf90de60a7443b80a5111e216c41187e317e5118e46d803508c6302e1ea83e896eb223c254803d11960bbc08280d515811bd6474888f08e2263c488832b0ca22d9432684f30b7a2dd437a8769121a241c2d0858f0f4616d446d85e318130f54602c1d90b3d2dd626f885b10461f8c14e80a313bb124c2548877014a2fca4c7ca5b0ca22d94279897b06561a4c385885b10461f8c393829d0d4e1ba45f9808b060a1d4e12c820c82cb276425a840b16ea22141b582cb108e1f3c407832b0ea61e4c3c686f30e0e265c14e83030cce19a44f081330116179c0b289dc8ea70cac328864d0836263c27d8137027a0c0c14e86f30e1513ee27d868d0ea52fee4bd829c96eb2764205832b06d62fec4408c05059214c4334879f0f3a1bcc4f389c30e121944181830109be042c105862911162dd45ffc2cd10bd2dd623884a90c82124c248861d16ea028c05d8a5909b61d1c5ff82a0980f00143a34c058f6620ac1958bd10a6219a43cf879d0de6270c384829b0ca20c0411584f318071a8c600c6d5036d2fee1658bfa97ff114c0d98559036201b40f04bfd800a1dda5fdc4b5144a1af65e8832b0ca21934279898f0a6219a43cf879d0f421af437987090ebe263414e830301162e943428bfb0d452f461958bd097f72fbc39786b900ba05840ac80b70ac603dc01a846497a32d943c9878d0de61c1c5e84bf996ca24740564b9789e62e5a5c9c685124214d43da89f109e62e4c2b14a77802a004c53b4bf787f6032a5fac6f70d7e03d25f9c727125d2fc61e0849097df1c9c14e868d01161b2408a49d98816276447f888f16430b2c5904bed82ba1582590c4ef0ca21e4c379873710b6208c3f1832b17aa1c9c14e80ab090219fc34f83b711b52766205832b06d62c843e7884713b2016c2a18bef0cd1276644284b517da0b2c42387cf0656179c4ec866697db221425a8bec97df1e744e187090ca2193418084f709f208b435386e904192fb640787cf108e0b2c1958ba713c227663cf879d0de6270c3848bd50e4e194418184f713b21b0c34f4ba78656017c35686c9174e194432684f709f21a7c4c7c727045a263c3774ba78f261e34379870713b20c0a590c4ef0ca22896512878c93b32f5414e80ab0229261e05584828fa315044ec4445888a126a3dcc541130e28123dac535174d102e20587b50f71177e32d86590bbe24e23dcc8a3112620c43dc8a488f6b102c3da88fd118221243e88a488f6b1ed45904beb876a16425f0c99714691ed63da840a94872f842e88a428f6b1ed43f2c8cb10ba) (ReplayFast.packedGroup 6 0x20c040877f0efa270c4cb864b0c9e16f4192861519fe0e92685c5bd0d231a443a04d0989f2193a683c4f7076e120212ecd0110ba097442884ab0795341625c864b1a070fb42de85b29a0302140418abd0c2a1fb63f6884c90a311f41e58851096133fe1b2897899fb11dc3104445888e11123e8ca1f132e1f424a5c479129533ee0e182b499f31e7c3ce873719ef270c3b1848099eb033415a4cf388061352678c84d0ba6195c281804a92b30b6c4ac4cef8a12012a57bc127064120c6041807f00c6078c16982cf105a20e457b883081a703fc069491f89de247a12ec25d10a91cbe56e862888cb1cbc2324ced89ce192a675c12709b533a637e8948929f0e9c1bc83608137026c4a74a9388e62fc251bc3b50b191d8e1da8a370c95150617588388917041c084808f01d1097612e848b0c510976314877d0ec6265c298884900c2018c032853b1742020429580850af613fc420850310b2137c2a085430fd201d43d4862915d61dfc4d089c31526120c325864f0276106411b86851242179c2cf825d0ccd339e063849299cb0a243084bf392362fca671c15107b2002c0664ce1843e16e266cc2b3055e053c66c4cdf851a0abc66ec3410686014a66dc28f05660abc2c78591029e10b466cc24b00a5335e10e85f70b69335630e831d0646054c11e805299a710bc0a9805299a305040954ccf9996146458a89ff199b0d1c32c4ccb8cb6195c1a489fe86af17441ab865a99932e5c2af856108c204e44994cc785121862662c0450ee616fa2e6c4710b9a2962661c829000a001c001874c99830254067497185660254589401f803e25c21aac01f06a930a600f8c28939f007c4e745cb803e172a581c01f16052e3600f8b8c9457007c51549d1803e274258fc01f163d177e00f85de9487007c5214bd3803e2f4a5b7c01f16dd10d600f843496d7007c5b54b7d803e2df2034c01f00d1203600f880c96cf007c5b347c9803e1f22033c01f00cd00be00f802e80d7007c0354031803e00c2079c01f01e52c5e00f8b168dc3007c3704b15803e2c52592c01f16491c5e00f87169627007c5894a57803e295a4ffc01f13fd272600f89c8948f007c5234a4f803e293a4d5c01f1355292600f8a489273007c49c496b803e25aa49dc01f1275014e00f8052926b007c49a45d1803e174249bc01f126d32fe0a98147063d32f621683c69977107c2024c5d847a317265cc145025132de11d8220996b05241d24cb3828e04aa658c2cf12f52bde16f8af6995f0ac415a82e7039d2e6e00f8b9a9467066c2bf448594661212656c5a70c89247648e8974995717f42bf4ca987aa14b424d4ca78a822812652c53b093927c64f88466994714ec3344ca18a5a127264fc4d502bf116c2d9415d82ba057c3344c9d89be192a64dc43708cd3266273864e992f139c2414c9584e60e22649c21d06fe0c8a61bc1b5125d0f462a083d109351bde3be8a1f0f0a28e41ea8a5d07c614ac22f857887bf02c461b829d0dde1bdc50f86bf07bd32462d382f28e7702c439d8680991f1a0429d8a9a94e303d453882c2991b0f545a74c8b89de12025d3cba70c99322626f864e990f0dcc16081690cd1321639a849e9907168c2ca4c8188e2125a63fc52f0cd212ec1b2810b063931f62418ad50e6531ee495894898f30acc1c682b48d730b3c35c4c778e0a0b0a63aca5d0ead31ce30d867497db14cc5f64c7181be1272637c0db18db1df4635c92b05850cd6346870f066931a62a884d492af255c2cf4c678a9a19e2632c0b1185d318e1be867896bb0ce418d436f86de2d72630c4110826120262fc13f0276120a62ec30d044131662a386788fb30cac1cc47d586e22d843334021843a16d200fc021003e31643ea85c10fb1316e1b5894692f725ec14d4c598b261f5262bc17f02f20c7a62ac54b12b5314e082816f01d12a360588a8d150d31460388382989f0de433c4c4d89de193a625c1830ac1173622984da8b9717342e580529893076416180dd0d0d311e1748c45818e0ac2621c32505692f161eb892286ab0d541ab805292e3196432b835506ae25c2515c6590cae163c0a98a2a8e43236c46583d5178a0ed416482ef05da21dc44780db03b200d4161872107cd31062e0860e986f02c439d8484978b2f1461b4c3b828e0c8249fc93f0df930de30d863910ee30dc06d82c918761bbc49582c303b2223c61fc2ed119530f630e831d064608f41b14c3b8c6e0b2414f81b30b22241a61cc31d047a0c8a61bc0a30162125447446ab93be0c8413586aa986b07242c747b188e2306427f874309ae1ec426d4c3382e6066a618c849000a000c3bd4c2f8656139c4d3c29d134e120a616c2e1141905ae221816b124130ae052829c93a3124c24a815313a1161e2c38589086130a60028007005d309e29f8a04984b01f403b83eb1075308e23685829843174c32b4c1f850e18524acc0b114be256414e4c1d845608324d9c9b30f192aee0d98aba97eb005400986db131a2fd43d747978f1a1c3425c46c18d821e5a60dc1990af9306623884ff0925305e28c865a982b276c52e4b9b9736146460a49cf8bba273a609c3b707c5304660885c9003e00842c943cb9826020404283cb0b0530565cd8b0306a22c52609c081010a160234ec02b004e127a01cc69d007130464c48353149d303e0c883a4981b)) (q (ReplayFast.packedGroup 6 0x2d7c65385e70abe2be4327864b1242318411b868495cb0bb46564ad7801a0ffc1114ad3803a0fec02985050232135a55ec29505261d42424c17510912aa608f8320954309f430a4a8d86fa0dec3674a7b850e0ea2536c01d0c22183c143846d162a26ac32f4a6982f6028212fc6170c22117c2de825f0abd1b0e22586c2943b0dac16349f782c222424a7c01d0ade065c38b8614927f150c334816709452176210840690b305ec1c1485589ba13540a38128909b01342944849812e04a2420c01d000630a235ac6b511be139c475483d885614a241cc14f06c520d62fa8674906317dc33b482d927e2522414c01d000a001c00187888fdb09c42f4c01d0bd11ea614c87a88a4700740a180528a3f147c02785228fd300ac5e247a98cc205823bac02917611ce61668a8c8e4301e456b46f388b62d6a0b5c02b02d51bb63118720841b08b410646dd835e3172358c1a7196d1a2e00e80050006001c3c54631803a27da2f4c00517a5165e4e386328a8300340e6425d839a164a042c33f0cb5007600e883c8107028c243404b8526188200ec7ed003a2aa4426401d8096216400e85bd0a820214041825c8acf13bc575404b809621522a0c85d10aa18a43be8cf115a90ec629784e50abd012e02583b50ace0ec43f686568763137c677862f15d221021cfc9a10901097655e861484a706cc65840d78bc629f204cc78309a901fe50e84ae80cb1e8c18d404b809621343f6858c8097213402585a110a9018e1d8840480970f5442685a30fda20b4169804b0b2606cc31981d90fd21ea43c2877d0d2a1da44958a1f0b3e11145f485e918921dd2025c04b109214c431840618e0a2ac433b4049806a1b74553401d813220e400e884d05c6011c3118a7a808f16844c1401d808e20e400e884100962124277864b0f2a1d7c3c987370092019403180610d9e0074420804b109213bc32382cb105a150441e885d090214c45868ad28093019403180610d9e0b3c42a4047808e0074420804b109213bc39b8a26808f0074420804b109213bc51380d710aa019403180610d9e012400e88410096212427787e90f52276c3408483090220a405183b500fe011c310862310ba14c4569843d0103165c53e404788f2011a03fc84d00962124040807f00c601840328ba119420354080810305e218ec31c881f08f6188206bc01d1082012c42484ef15690126024809990aa0074420804b109213bc572409386562e9a024c01d1082012c42484ef00c6018403280d70012002c049829501320a4441a86cf0656194c3c986f3009220a40d4c0b1059a0a72024c84d010201fc024810102060bc431d81cd12d1035e42685a101ae18744c1883881af09740258849003a2104277884d00c6018403286cf03520e7c41480b1154216441da8bc304ba20b41cf8829003a2104032806300c21b3c025884905ae02c427787e90f52131c19886810e661ce439e892b0d2a1ac441e803501ea076406b82bf03de1a2c12986ed04ed0e7e00e804790720bbc02380d11a3d097600e884100962124277884d010601fc031806100ca169412e86cf10720bb410481b30c961e4c37987ad073e20a23d6c2cd154d150612e82ed129d0e7e023825d01a2020403f806105e2347203ac3c1092d0076426801d10aa01d403185a5010601fc536820719fe078a12ec84d0b4a020c03f8a68803b012c424806300c2011c03287ad0d9e0e7c4148a5f193a1dfc3be89c3132e2cfc5d08541003a1d0c049864d0eda0c9441a883904ba0c74295836506f219a442e454180960e7c032806300c21eb43678829193a212452f877f13862cfc5d084710c4e12cc24945358a6a28121cfc0750a82213403a8d25037a20c40d9806500c601843d686cf0c5a1dfc3be89ed12560e7c41c4d2580ea150403a884d010601fc2d182089a47031c531c2e505651eb642680750392348c3d686290efe270c326832514c60aba691c473109a0f04313804b1a4a124424b8d231a4f031c2594d23909a0f042398d25092e028c03a806300c2019436786290efe27b42d1884d0b2206cc167829e993b327469187929a4b137c5724d2393ce297a534c1c914d11db6195864c83d314c45bc4075905a012c42487e900ea1ea43b6885503b20b4c315877f0f0a1df44e186951256193432581e909e613d462486a283d308cc11781e88edb20b4426883d07aa348c414808501061684692863f0c2e0b242f181d901b6167c63b876c9a4b21342d080850106018c03286230c32185c2e085f89a47213425485a1108a20e2690c6231751347e040807f00c2347607481009a37069c0e74d19843e16d268bc0c70569253e04180810092011c4a783a89a2b17ac689c3790ced2b2e149831a893312cc24c439f8106020403f8cb1053e0c94051839f1596040253dc0830102018c03083a714f60ea2688c00b00392ade55b866695a714c42778ad29a1f106c20a85649a1b06940e74d018c6a124267fc08300fe08240d2820699e3012c2988848951314c44a48a9d16f10f2e29d8a5c84bb049c52c404b84ba21041e580850102012c2bf84a510aa129c414852b1511012e12e884109fe012a12eccf109be0972428c66902ce127212ec83910a209742558855107a18a43be8a1f08fa02144c8852b14b933c6680885d10a209742558855107233c442c8629010a) (q (ReplayFast.packedGroup 6 0x10941e34db19b0636746e2800504d609cc2388db1078616d46e1878309aa001413982671b8e15646e4c56b0c29371e13382730a8e032c30a4dc582fe05dc52c4dc388e200242498d911ad536c66db806d1b3a00340048d6b0252013c1e34d9d9b0600346d88d9d0b123704002812502fe13643c183fb07893706149826f1b7f08640d84dbd86fe0e040024dbb9a7a18aa6d8cd831b6136e60b08b85116936de139826b0b6936d64478911114a0b6444784b7122136c600683c9078a1624027841f1b6236ce0bf817709b136c600480050c6204a413584db0c3e06c26c8c1430251360e0378d8300e236441c54225809a08926d6c161116d36466d684711b0601c403780090a9e24a426a85cd07e61154094804d044a00341e385890b46364430e86749b5b00346d683f30789121624286289b5f07644424dad9b0601c4037838b1b0601bc00680091b5236ae094804f078936166c288e09b53153c26c4d8380e20a4c6c185cd062e36a42c485a31b2136a600683c71b4f107c67089009b4b01c403783889b470e4430a4d9385c231126c1c00d1b0616841e44d8380e201bc00683b5078a107c6708d831b2614ac2a28da314920e22319cb8b0c65368e1b28d9f12163686334879f0e6e279c31488e5191623ea6cfc911122623a42b388fe9b27367400683c5083e168c2c4829300e2364c26c4d838a9e17c46c14d9d801a0f226cdc0711b2136062a78d809b330b9c1574d97922614c447e4d958b3e0f5446a4d93862e36460f081b09b1f23fc64588e89b1b0a4c6c34d8b8a6223ea51dca3b0cd1362629888f69b0f18943104d8589de23da6c1c00d078a107c212803308b9360626a8d7f88e20f226bec425078935ee08f814f064135e60a8815309be000c003861d1af235ec388862d0efe1df44e1892b0ca21e2c3a882b105c20b7c6618ac30e8d35e6003800302a2054c6bd862d028e013c66a8d791ab20de43454d79809a18740a981470642088c0278cd506ca1df44cb877f1386137c00180070c96199c33485bd0bc614ac2d984051af214143bd4d79809a04bc0278007000600b4008861b05fa047c26b89390a163354414800f06ca14c46bc495392a60afa6bdc61d05920b3c15887509af319a43cf879d0f42279c4e1875f09de18b453a864f0abe0b3c20a8d249aef014c1fd8b669aeb0a342da85c50e2e2aa665b8aa89ae705ec0ba8322812f05d404b80e89ae3013c02883609adf0a541914cf388ee33ca6b6c36706d2248260bc1c905be0ada527cc17149d35660028d589ad711c42e6878309b535a66a582b497f7125c0518bfa939f142423885df0cae17244e78145029e173426d8783092d359e30a860f04c608e42d1828a97e72d9c38b8bf29a8f014c6a18d469acb168c66e4d63837a25a25d5c1c5056d04360868baa8d830cac3b686c10605358632b865b06a6273a6afc5f30ced35761438b710749197e4d5865e9ab7099c30a4d598006001c3b84d5788b605fc13980049937100c5e943eb87ce326c1f54d5580a60f0c2484d5393862cfa4f4c2dd006a18cc4f480f493770b7401a89ba9aa3129c61484929a9f070c1594d4d807a041a569c54915a5352e148828f0ee135262178d49074a0e840a682ef00a608fc18f831b15fe05b414a850302553526217824500a6051c65f831d04c60a4c2e18222982731846094c85990a18a26a3c0c3056135161a28a030562030c4ff44bd89ce12f26a1c34d0696014a69fcd3f09ad35062388a591a7f135408f83fb00a534f616a88649867160c61985789a73295c69c86590cae146c1aa4d3b8cb6195c69cc5d906a934de0e185929a6b17c40024d338c3634cc2f985f1000a319e1be8c668437086c0024d338c3631cc33b817f0a960dec0024d318c3619da697c33d0676014a696c349068e014a556c2af155a0ad2695c2c905662e0a694c5ed0bde000a669c5b30b7209b42f68848803b00746694cd5803a335266cc01d19b1337e00e8cde999f00746674ccb803a332a66dc01d19b52e6e00e8b9a803f007400f4355803a0d524e7c01d139d172e00e85ca960700745814b8d803a2e32608c01d182128ae00e8a2a93a300744e84b1f803a2c7a2efc01d0bbd2bee00e8afa96df00745b74435803a10d25b5c01d16d52df600e8b7c96cf00745b34005803a0012001c01d0005001e00e8006962f007458b46e1803a1b8258ac01d16292c9600e8b248e2f007438b4afd803a2bf252bc01d14ad27fe00e89fe939300744e44a47803a291a527c01d149d26ae00e89aa949300745244939803a24e24b6c01d12d925ae00e896a8077007401d4965803a2592029c01d00a524d600e89348ba300742e84937803a24da692c237066932ce190831b02ee32ca68fc01d0a16141c0294d1d818e052c0a68c450c3e124a67fc24703a533c600e83550cb233be12482b497fb00740038bfc960f00742a78551160d337600e81c9186a16442168cd8996f007466e4cad82a60d7a64ec24b04920ada603c01d0ba216d2424c01d000e301a071c1471091023e04780e2857705fc15d4c5d878e125a614c01d0a2214540294be98a0e136a5e9c5b90b6609b41104bc5803a001400180070e212f0e33785b2976309ac1104b5b803a1434287835516050d5e00e83570cad2c360a882b0948700745214ae98f3e1d742988a7d09de) (ReplayFast.packedGroup 6 0x3470c86f302fe001a593c4cd164e11c41ec4b27899a390c27f8b269caf12241ec4b279bc6382c6288db70b1213341b283d9091e0e141c58e550b4605846dc88af164e22e272ace1b0c3a31e26f1ce0b099a378c26186730b65378e70584cd1c32378c729c4ff07b1394645a86511141378e2668e0b1c32390c6f18d1e938f271c3144de39c1617ac2d985b5080208e46f14e1988ee3862727ca31001d392e16984b69c3718842ab829100cd386600584031c31382e7058e1b1c961332726c5450ad2356c0034e4b82fe376c1c5855904e6099c2b486149c8b14140294e0b9c16386c0bf85470a9e001c714cddf1ab5382e71484cd1c8613fc7058e1a9c5313347218d1f09fe386c2a78ddf0ce605fc60f8e449bff01a46ff4e1b899a386c00584771c51371639b89e71b89392657588e69c5705440a982b49bb701bc6ed4e1b9c361334721848f18a213fc23885890856168c72383851b6231e42b3828f1c55391e0b088b29c67036c4314e1b899a314472184711c26142468f848f0a1613fc2c484df06ca168c2d08e1b1bbe11443068071089619d41c184dd0c3a04a463c8009044e09341928909170638cc71c4e1b9a3e11c4723837b1c46386a723c4711c2639166ad83829c870f642664e4195d622aa1c9c3930b0128c651884809c67193c71a87929c5737ac26e4c51899a38cc715817f09863144713891b1c7f116c0034e3d8656224a71dcb8b118d31ee63d877c9c73243c25b888c9c6b1bfc4f3862b128e222a719c4cd1b0613fc7198e351c1705fc7054e379a860ac26adc2731ab538d66c18e3308e238d4709838a9c6b13346c1847100e21e0c713800b1c3138ce2668d8309fe10ac715817f0ce6153c6ef8d5b000e0f1a718c10305e538be0038e2d800a3732715cd8308e21334713800b1c530eb470c4e27899a389621583c69c4717c460f4e218c521dfc70fc9c31c3b193c4644e1b9c261e0c0018e198ace1372709c06f02ee38463c184dc9c1715646edc07107153716314848111c9360e266842b0799159e0a38177025113361b28d830ace382c6ed85891b6e13341e08dc51c2638646f8806b1c2138666a08a59042e0c2c2da8e178c060932709c4711c2619cc3388e190b69384e2388d4114b2085c18a85b50cde1882266ce1302fe159c6ed8db7099a360c1b28e030b66116c0038e118b423842709c5671c16380c70944cd9c16159c70b86730ce216cc2da84cd1c330c4c3104e0d996e0ad26edcddb1c16159c2388bf91c1a136a70bcd830ace382c4a58cf306f21e2a70ac5eb0b69376e70585671b060d746d98ceb1c2638542d9845b1bb53856139891b00d1384e26c8e0d862e16e2705ce0b1b8a159c6db8e0d071538460018df49c1b382c6e285671b6e360c70686f30ce6151c2da8ddf0442383e11c86149c1b36dc52c878f025201345d885b50bd60e2a705c5671b6e360c705817f0de6001c6fc4dff80062ff40038dff001d382e2b38d8319e637e23c7c4790f1e000a704c17700ce11e426b4df99c0637e41e24dfb85aa21ba6fcc05117a5314613985b28acf195c6c1890118a20d942b383c108e235ac7028127062a188433885a11beb1dc42958a3b0eed159e48085a11b0624042c48c511bf237d41b285671bf6381c2958df11bd6382423b83bf09b60c5c185811f00a60a1c1264e098eee28ec3b84e079296381423b87609c0b252c6f584d49bf7159c6fa83888acf0de42b34df980e209ac1338dc10f0633ac26d80690616047c1df8dfc9be3000c2298ceb88f233aa2b3cdf5076a0dfc6f8854f0a8e2c1c0038003105230c42b3800e9be30dfc6fa894b1bd6374c3454c518cae31426e7c9111bce18aa6d8cd43155f0a445574dab91aa22246fc887098a324042d08dab1bea0e2c03887831b06370462889010b120d946d8861d09aa136c6e38c791be136c66d589011b060d946e78db11be314ac2d18b879b6a24245c386689b63360c6d58dcf1b5637d41c580710f06360c6e08c51120216241b283b50b4636c46f882c905c237ea6f8c2b71b8e136a6e7cdf5071637046f84dab98a224046c18dab08e20f0c6b58dcf0cde19c426a8783089637ac08e8dec9b9f37d46e38c51120216246c18df10c42153c3398547013a377c14b8d431b460ada6d5c37b1bea36ac6e7867109aa380e20f83ad078938066a182b49b5711dc23c8dd11bd61e2400785a1076a2ff46d58dff8a8e159c6184dab9b5613626e7cdf51be2153c6e74c5198a20e126fec24d00a537ee29589090c561e143be8a39132e19a446d888f10ee37e61ea89dc94ef29dc3d74c5198a219cc6fa854f0a8e377c6ad83829bef1e24007877b0ace1dda6fac06f0f0636ca6f9c161117131466c18c5108ee11e46e080670705314626b84d502ee31443c14df18c42135c26a809d1bd537be2ac880d08b6113c1de8ded983e014a6f5c783075a01aa6f4caa30cd5379e16788a49bcb1c1c5054de39bbe18526f0c2e50561377e21280ca9bbb2fe426a4ddb800e0f226ecc915118d375e48686690f3e279c6eac62b1211374e2a784d51ba311dc23c806a9b9f001c6e6c0030ec1372e65c865c9b8f02446c84dc188ee11e40344db184ce09cc6a18d9d884a18521afc04f00a20d7a6c1cd831b3a37140028db11b8e16246e04dc79b0636746e2800504ce09cc0068dc38c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x58445a88af0ef222e2091c5a300da07841978471131e2cb42f186030b62048c52c852b06bd048e0918dfd00ce0d6c14781b0989b31345964e6d9cda307c11e82871ce715bc1d24e6d844239b41408dc9092537e62388c9f189a16d47128c7b14b236842498e8b0d1536862b58b2c98f73a6c5b782111b0531362f7868a965b359c2da435f9ce21e7c4ed89e70c52297446b432f8a922964735816d0c0215fa0bac4cd0b4602742c48307076a380c1e28df90b6616e421285e30c0617b4105821b035e3ae41af8ebb1b3e10241928d7102ea136429581730cca0e9c3cf879d05920b844ed89e7138631ec74e8c4d165905d66cf84ad007a042c0ba816d074e0b241708c7b1b423a7c3148ead0efe1e143be801513861c2451c899712563094298832e86bf367c1af81611d5e39ca6fece6b023216c46fe4ebb874a05cc0b684d89d73152426c816d0afd3ade0628d50993f100464f4eb58bc62bba759c21104f709ec1264e7785a639da758c21b0361057e200815e9d5f14c44574da19b4222d2756c629090a1dfc455870906090cbe19788ae95ab2bbc56a88da9d5710042a284d49d5322f44648c8b1181027632b809c9d4f135c26d854f0f050276634809c8ea70c143a983029d4b04640294d81912e322c44d4c698aa201bc18386790c3631a426b841f0f0617ac735409d860e3604238809d0a8e3a8426a4ea38006047474180529d43151c7498e978bd619ea6ffc98d0f6d02766c08471013a24a46ef84cd0bd638942da86151ace0a1c14082208e3f051438f409d899a36042d1803d08e235ac6e384930b120c1c6ff854f0966377c04e861d0cda025c30a8ea1023a3a5c14080050ec13a865b7827d1b053a5e0a28141056a2bd617a8100813b168c01e8dc70c422bd404e81450282025c0808e91074a180c33b4e9185ea0a3c3c54dff88e23a4c26a4d81860e3a4423c861b1d2e0ed42a78d811bfd3a7e314877d143e3a742428aeb014613bc08189609d3b29744664e978c3619e2748ce9112523a5a65ac14f19693a6e026811d00d2088274ccba5108d3a5e2f58e251bf137fe2a78dff0f113a561d083a505d62bfa749c7831afe153c33d4e919c060f1426a84db009e10942a78d830be6185414088c49d1f03743f44e8d85f61ef26d0cd8b06d63682745ce8907f638942da82111cd93a262d9826d0b713a1e03682210b693a1647388a314ca21d2741c5f7042216d2740c12300cd39fe33e8d7f09a939f60e282ae9c6b0ac40fc82b49aff11543c144cd9afe13321afc35f056a0abc05182c91c6a22d424288aa9c6b24941b58e350f3d39ee6a182110476000c6ac8bc5056e1ddc3a382c91ced39e619583049cef0dac25b4e25843616d2266ce25099939d610a85b89cd704640918e6b00a539ce0b088b511722e2c5774e71919639be53e88c09cdb014c11080bf00d1375e26a8dd709b539ae5ec80669cd303043c54ddd9b8e0ad26ebc1791b8d13366ee84cd17f20f1c26d804f1032189404f4c5398a6375a733c36b116d314e1b588b08f8304243e08c5298f722dc487887506d618a45bb8c7a865f0dac59189251772321c4ec89e1065e2d8401389329ccb2fe41e3842b09a939564fc88f8899b35fc2664e29850218526f7c54f0aa238ba6c1c003025136066af800497cb2f943144b27920623846c28aea899b2fe41e383c90b52013c212842b17d236046348129000617cc13f8614860f0c1c2d08b27060e395423b84cd1b06347c24784ff1c7e384c1d583ad001a169c7328e2907120cec6f78e4d03a2396e17182b09bdf13346c18d1f164e0c1c72a84771c7e384c1d683ab1cca13fc71483890a1600340058def1cb539961bf8e431cc6258c22880069cc3151422e4e55860e13342158ccc9c9b0a3472a4ccd8b420f1a183cb27099a0c1c5c3cccd12710c1e7308589164e0c1c23b8e3f1c260eac1d684cd08562e1c28280531c9a396e23b84dd062e0c2c126860d1cb52e1e73084cd08562c9c18383ad075611dc71f8e13078239942d1858906ca14a408f815109ba38342958b869ccb11dc1bf8e43000e113c23584dd028e14a271fc3ad08ee16e46db891b062e13740bf8e3e9cc70dfc2a780069cc30c1c1d68b27099a360c68f8e5d1201397e167889c9cbb085c2dc4e5b849a356c301845d000d390e1bf8381000e153c2f8845c860f133421583071c4f168c1e34e1382fe384a183c4cd1c86347c2478b2708560d9471385891c1a0c1c19d8287049a085c708c9091706382e25b8888860f13347218b271c4e162427f8e0b1a3e11c471483890c4a01bc092817f060e3842714c0711c51395614981d0860f085c31085b50c060c1a705ce270b462c9c2668e571c860e04713803d09fe0de4285819f091e10ac2c48e0d05ea042471d85091a3e11c470588c69c33228c51f88749c172c9c5c2877d12560dfc0f0858906f2133426f8e21064a39543108e190ce2377c306844b1c16093272ac29505261e2a70cc37906ca18843378d6703620c8409389490e992c062a785f5160138361468e0c9c170c5c26e484182f621026f1cd791051314649c83470bbd0c1e189830704992c9e266842b18a216247058db71bc6386472b8b270b4a2f4401e847109fe123c1c2838b02f605c472a81031cb30584646c8af10f622e444888a910c607642988c8c9c33) (ReplayFast.packedGroup 6 0x334c20f84d11c060c7418f8295042e014c4068eb71cd9334e675898f0b66334c3bb87510ee2178c2674d8d8a5617ac2a88b6d1c4a1ddc3978756989b2574132802f013a027c1838c4d18d2107c2688e03166231a4268852b1b360c8c6c6821702fa019c0298da1829e02826cdc295061a1ddc3b88b831d6a16d26c6cc6909a20c8c10b821d0b62014c6f8833d029e20346d0849298d3136c18885b8989b00bc64f809d0bd6151c2da8ddf042e35dc19e8b2c96630a4c5984b6d8aa20a540938c931be1257601784d5083e389c6268265013a00bc69f821709ae049426a8401060e257418d85b51c9a385a4aec94b12ba091c3a58b7d16da0012626c09d04ca00bc69f82170b6a162470b8265013a00bc26a840109ae049469f82170b6a1fb42c4894b12ba0cec1e4878a96e30a2c30a426584ca24024d2c6150bc626924abc5f31c5109962c489570b46099404e802f1b192cee2a28c4c84cb0274017829318d22cec2a785471bbe099259dc29309aa2b543c182131b352b5626a84d7083e299608f805292af00bc04e8e05179633ac3b044cf85b22bba1e4c213036100be23883c90b4200ba21ccdab13462b52017c471079211c47018479013e0ed401787770ea21d5c008802d059e0f5431787850efa28e43b48a1f07c629745708761087216cc2f18956805f02742c4802f08e235f470184ad1b7e187c6708deb13222312017c58908f211c404f83b5078a013c06886571676133c3bb801b001e1d4401782cf0c5e1dfc4d08a650e9a040c0cc878a899f02742388e031b7e0f142128051009e187c04f8307099e0d8c6f58990899f187c18e84cf0af12cee32b847908e20ed46fb84710cae380c04e83b519c23132598c21f0645027e04e8307051a027c598842b091e347c65b8b3b1c192cc604f8471013a0a346d38b310c6a1882598cda7013a027c2388e531d0e339c18384931cca2fe474f80c916e20f1c028898f0ab201c422d85a7051a188431b8dc316620a2a74fc471051a188c3104e87813e369c2528c1901920c1c2388c7b013a394c5fc83c71cca263c02884250a8a3a1c2d381cf162230ca743c28d000a086418d83391865394e14685890786188431b8cde9b4f027404f8da7091a394c5fc8ceb1d0d3a4614683391b253a1e4808ce10e9539b62958e6c9ca716241e18e0c9b4f027c238849301820324673809d060e394c743841f09aa14ac736809d013e11c41838493019203047298da71d0f0a3465b8053063639ee109874a9ca70a342c483c316de32dc7294e6d8eee1d5c3a680db1639394e18d82171ca3084c3b0409f87b2027a6f5c54504c9027e04f83c8940713bc4714265800a280c5b682650c292c9e59389049b7f04942a484d8813f168404f4a039b7e001204fc589013a0c1c04f8ceb14060ed41e2804f19ea37ac6268ceb19c21e2a6f5c09d060e027c6758589078a013c67a842500a237ac6758cf5118937ae6bb8e890bda3ae43454cf5851a0ce46168cf498b3151c2bc435d8bd635da04fc28d083e0d7465b85890636277c70681270a46085c1098dea813b027462c847117da33345fc804f0856390431a84d509b6027c40c481180e22042720c4711bae124a6dcc61d0c6e36e412382b09b73187431b82b29b0311c46eb8d6b0f0601bc6e34d6985a22a2262cc3c917db168404e44cd856a0abc17480cc8247188c62c409d813a048c28483d88247048c04e842b099a16241da85a307b2123c27f8bed116a05844638db11c020a3c3bb4bed89be347c27f82290c521dfc3c2877d0f0e270c51c89970ebe309472082871ad205846f987bb0ff622a445b88af0c9e29f44fc85310bce2fb46644d699b62350c7008d69049a0a3c033806b1cf636e23b2caeb1179048e183809d099a048c6c08d1f091e142c21584df0b1239b446b890f07aa168c44581d9118e3a1c2f18e530b3e350c3b289c31ca139b6183809d099a048c6c08d1f091e142c21584df0b12168c3148e410efe270c74385eb1ca62a644854e53850e0e941d0824d1ca639b4745c18d05f13a1e60f867b089e377a736c5f30bd617c400282269ca73804170861d16e219e2720c8c90c521dfc4e18a991c82392670d864e9c830ad415b82911d21386e71e88a69b0310ac26f8589076a14a46c0890f11ca120439b87931ca238ac14782910eed36060a9815109be39043148e490efe26844e186511b0238ac15b828f05220b2472741239ca6027632b809d099a048c2d1890d1bfb36e44844df981b62ee26dcc8b31cee22226c5c60d074d31ee2538ce6989b31343148908989b1dfc4d08ad5921623e464588e29327264c5e646dd81460ad21afc61b131d0d6e45b88af09de22aa0bacd8b1221048e04e84cd0b120c1c2d1817508e20f0c64f812306b60d7c2da8e2518f629647368471193e15621afc5ef1a5200145e28d59109239dc3bb435b824613340ba8471193e16246fc8ddf1899048e266817508e2327c1e1809d0b461624183806d02ae0cbc6ef812306b616d47358a590a5605cc31286211c361b740d78db902c20e8c743877f0efa1e1c3dd87fb106622d4454887b116e22bc44888b9191a0b2411489c3132e1d7c07584b706e22d945cb8b9286b70cbc238898f0bc6180c1ad8a590a5605cc1d283a71a860b246dc81610efa2b5445a435b82da37f41d38d430592)) (q (ReplayFast.packedGroup 6 0x33d42588127159a30e42358392813f027c1b28e1095eb1ddc7258746957b072c2c94765848e0c7a0afc477000e049426e409d8be619ea017c02f085602741e6802f085602746ae815e8e9b08f432c430786d6232a113c03d15e9057e3a68bed075a057c113847709ba002c0178147025205b404e84df060e0ed413d867b0c061d941d382c9121228c447142278e9a2fb41d6847702be1374005802f028e04a40b6809d0856014c006858909be0c1c1da8227123624c4301823d074a1d92113c4dd028e04a4036842b00a6137c1da82270eca0a1c1268d4315791d963b288c69b1b32dc14684cc999b15d41d2474d8b421d32637c28d1b0d31360ec88808e9b0274701802f0856057c1e2847709ba051c0298e5d09be0ed44848aeb11c507462358e60813f0a1c69783a50742066417c409d82be0c1c04e8b9d013a057c017842b0b4233340058bf909fe347c2858471060e137404f81d1025201bc0368ddf0bf2307c46241d183a2230a319ce0d051a08ec6c641d1850e34bc1d283a105de2bfa04fc09d0b422fe4238815f09ba00bc2158ccd1a3e0c1c48d89311d1217b4301823d000e05b41d288c2813b074404e809f120209ee2f5891a842717c433d409f805e10ac1e3809d805e14241e0809f09fe0c1c0e88489013a162468f848f0a16057c21584df076a19e42d1861d19aa00f404b81270996049472e827b033e040c71d8633042606c418d81d5064a1d345c2890f10e6193c06d8c6b0f191d363c28a391b5518ce3a387770ea21d340ec8c6f175909ee7288dee83a3074431988c283a300bc31984ff1a3e11c40af830703a20eb426e85a912020a1c498823d1d290746319802f1a3e142c2158307013a027c7138d2f03a209ec18e831b024e39ea13dce4d05260a5413d806b00ce38ba0e8cd2f042e2cdc0e88dee8c6700bc2848d1f08e210ac26f83070b12168c1e0809d013e37ac6f78ddd1216313430e831b064a193c3c989e70c6624226eec4ff1a3e16e42658ddd18720c7c14a8d9b0ef614c43b84def850e34bc1264deb8782347c238842b0426085c6268cd5024e1d82626cc4d052a18826aec5a10799203611e85b883e734bc18f415f901a00bc2158307199a07cc017880d0b4210ac1e684ff1a3e123c28584890b4e1314183815f1aba391c6dc89ef1189357666a88c51a5e2ea46ae415f805e20342d0842b079a13fc68f8ccd0a560c1c48d893102be178c301823d0ab205cc1d28e710f3e276c6e2ca5d1175367e52488c4957b1894576480d90322034006802f098610ac1da891b1262057c74485e31b3a001c55e8d9f17a6013411e86590a51367e2a8852b09be085c49c8d9f0cca37143cf4abd901a00bc2618e8902be001c2a885091262347c11d8239047a085c24781731236178c29584df060e0e9455e82b70592232c40e8aef0f3e305446b4abd919239243c9878d13ce265c3148665122120360178307013a2af421583c5098a347c27f8ddd18720a544064ddd8526084c191480d80d237bc4064c4d8c420a4c3b04abd805e0c1c04e809f0986137c1da8c4d1bba0a5455e85b90eee0b3c10b8d1f1c9d377621584c519aa130626086209b9712a46734dc3894a15f26cec5450a92001a665ca0311f132e6146833905c6314e18d8263074109ee697827b00a507ce31181f29677058445841f38a9e154433b85f3000d00be0f985a1005e0eb46698900964f187418d41f3805e0eb423b81f309a926ee65c8ddc934b235444489bb10e110e6306857e83e700bc1d68477001607cc21c84db131e372a40cc52b134a242221ccb270a8e153c6ef802f08ee0eb44c7800719a607cc00584db1032050465c8dd7060e255c46185f3076a16241e085a30cee00f4256861d056a025c17a810708712c9e183802f03e611dc1d6898f19a6136c0058cb91032050459388c50a560e8c1648c5312192c9e1e0800b075a11dc26d88190282263c65c83b51676001c4628aa185020e920f9cccb03e509e652e88d483e700bc23b83ad09b6047c0f98547131e153c0038ddf15420ed45938aa10be60ef42d4805304f21852550c3bf00a617cc5504d8d996e0c6a13dc20f04f5269639788d4861f0b4c43e41f3805e0eb423b84db131e334c6c6811f03e60a3429583070b523674003827f061e0c6c65b8909120e10944d241f383e600bc1d6847709b6263c6698d8d023e14ac2d4890d121236740038ddf04fe26926cec3b51676113c1de828500a5113e227845b0c2907ce01783ad08ee136c4c78cd31b1a14ac2a28007005e0eb4669847709b6047c18385a904fe07cc187831b1212241c46289a5084a34ba187c20f04da367402941f38b5209fc1878319121a07cc1268053084a269448141f383e607e413a83a10bc6231c6d3c91515dd363608f8477076a16241e083bf00a62cec003820f04fa09341878d8699a711dc4c78c9f1d12001a4aec623161106ae39c8870805f00bc0d582658b422402017c1ab005e099426a841f19990996183809d189a06ac2d0809d17f233ac3a541ab860e0274132895d189a14ac017809f0355313667084d1166106ae0d58e27009e014420f8ceb131e1ddc3a8806900d60b3c315877d132e2a2e1ae8d771516356259bc293166d06ae2d485a30b122574132802f013a027c1838c4d19a60a4c10f81ab0361334e64f8d8d0a56) (q (ReplayFast.packedGroup 6 0x347c5f74049809216144f885c101121a3c2c981cb03862f4c2018d4b1b361dc2347c9131172168c2e08585114a0cac2c98911111e229416c81b312f502264f885c10092161404485930396070c5e984030e021a3c3bb47018b0a02244f885c10b26072c02481c30b462f4c20187010c4a39dc3a384791529133e23880c9099d1cc608e84d68e031c44347c4790522361a044c04913e217042d180890e02235a233c68f0e62119a380c8b51142243c195888b03b20dac16582bf0dfa1c0438487690602082c2da85e307aa167a385c70b0f3e0c04333820b15e5022602489f10b82168c2c2808896e30cac18047fb98921aba0b5c1d717bd02265c2877d132e02240b5892481132e0c5c2877f13da37fc3be892b0f0a1da43fd883310f622440ec84b705860dc4044816b8bc61f842da408995de167c0b586830112254414f446787ce0fa4208846693e3243402485a31bf92596169887a8b0b161401748199a7e136430f86978b5e0c822c3c33b047e0c6a024c0490b7a17042eb85d50dc2182430388c5103234bc08f830b0b0e26446ef458789be05341d482c91baa0ff63bf89c30c96242a188c3a1074a064c17c430b9a3e2962109c3fd009200bc2c9821303860c2c1bf837907020c44234cdf112950c464b2868a861700bc2c982130386072c14683fd00920c2c65b833900920c44191822319ea370420e84da8623049c092831112ca168c0ef868b0be601a413a83f70c1a161a185c28d07260c6c093811f044625940298dc100d20fdc4f84213805e164c1fe85a300921e8c34b81cd08d2073400487a304260dfc1bc830b12b60a2c6d485f108961852109c1a505260c8c08f812517da2b74002854f04252b762f9828104e91a5e2d187a30092090412381c11516259434b895b86ca0dfc1c0895a92cb36ac6e9495b97fa392c42446978f462a2c3b2831b1b6a05e430e852b089e2c245fe8849000e0b4c3178add0ead13262a7895a898b0f5446c43fd805e164c26f85a30092259448783fd0396070c2648325196e0ce42138cf50c9e1e4c34b84c506fe0e041458c0515eb17c430a44c5898a01221fec5a300921e8c1fe81cd1a3e384457a43fd8b461e8c0248241048e07041fe89d51bea2a2c1bf838117f9259601785930b4601245db81cb0386132465b8339084e108467a86290f0a1da4262837f07020a2c30a89650be2390c6e644c5851a168c1918127098a049433d85e30be617c442481d91b2913261468393023e131426480530c42109c69a837f06f219bc5b84d35863619ec2f98222976f168c02487a31bd60ff40e68d1f15eb0a4c23481530f02014c1bc84270646255c26281251a6a19ea234c29306420c6c08f837f06f236f4029828b0be211a430a43fd8b461e8c0248241048e07044268a8b1bea0d941bf838115ea001c2f883fd0c2a11345db4df58f461d942628db49bd7168c3d185471c2209041238a8b170636d41b2837f070227546eec4b7109136d618d861d0cf101260248c5198a2195a6cdc4791b0d302649c865695ef265c72a4a8b852a2bda4f8c3db076527964f28666899f347c24b44c188ee135c26a811f07ee014a113c127129630e418e84dd1a3e38440a9809f884214a2024c02f0b46027c0248df71c2e35641138df71c2e356409284c1166227c2260c3651b69012604f8e171bee168c0178049099e3014092817f16622a2c14689df18721302545c17f13e3164c3b2c7a30eca0732267c049013e168c01784cf051a164c0e581c313e20aec260c343196e35dc1fd86010862189426049f18a56385c6fb8007000637d41b286290efa265c545811f0686277a49fc2e11a8d133e70b8df70fc214ac49885b50b72178c26884cf02fe315c5988d9b0645133e295800500061b3c26787468093027c70b8df70b4600bc49f8c050092089e1468593038627c2024cdf71c2e30142c9812503661e8c49885b918120fec0e680531bba0a4c5988d7b1a8235cc1bb8171044e01226eec7a318120734029829302a60c82604c24703820c8414a8776980b000c5fe493f813e168c0178c090b26072c0e1828d127e27c66c3847708f2019a49fce17051a37dc4148007000600b43a3875700460f54314877f0f0a1df44d08a39132e287c6538ddd08e2297449f8c05001e14c42f185e7182630c42d98d770d1e384426983430e6227c41f480351986065406181549bbb001c3108d3f1c2235e461885311515302604f8e171bee168c0178c0893370d942f1899a981318a46048592980b1e143b48c0498131e143b487a3126216d42dc85e313360d946048ddd024a187c1914ddd87f61e8c60481251bba135c6f58cbf0a51302600280030e8e30243ab4e178bde0082708c5011c8937de20085ed0b653776092876515a52a861ba8aa0813f206404f4d278662193a04fc90d013e3772375c4911a4e125a13bc6ad0dd609da6f5ca59063e31be1238d1e813f027c238802f09fe26dc2488497094e31bc3a1409f813e377e4868ddd921218a43be8a1f11f214c413c4dab87fa01aa6aec3fd000d2136028884c99eb2c646b3439393be0c841358222813f0e4c4a585a3118a2644236846b160a047c029809f039633d2024c8e51116235c45088730596076402449a5911207644d24bed848e0d8a1c9c5010a0a014c2d188c5013e0a340e58cdf185a) (ReplayFast.packedGroup 6 0x1c5c2f581f90cee19d42648551098616ec10d8bb083f3054c30e81f883f707ec15b4afd8bd60a341a1811f1b9a2aa4649821f1032186c33881f91a7d20661c08675099214ac731800318e912de30d84d70aa219c413a800483fb192c4644031837201242f584b703fa1eac69485a905121854018804f0196374449447ab86fa154433d447f88ee1eaa0fec4b7037201245ad85eb15fa20640268c9b0b6a07f4314877d143e2c4c14781bb117a18a43bf89a116ea028c15a83251c4211fc7544b75890636144824b138f1602f402682211d361e2c6e0829109ae02842958b7483fb01242f585b515fa20640268c9b1a3607f46958009051e0bec5894d2b8f160a4474141fd9032013402485eb0b6a346c57e8c9b009e12dc0618e8d051e34a42a88e6b09ae186c695867906ca07f2746c0c3009a088474d8dc100d2135c148852b01420354314877d143e1272741c0bd1d192066024835d009212dc2f58bd91d6900c61ae85eb17b207141428df70b6a16cc741823d080620640184eb59bee16d42d98e83047a08ec201878b103311e440c80030aa2135a57ec4b7009217ac1468afd009e013408f8dcd1552324c1c085b3043e11a4759c4030f152bf6024835d0e6216a225bcb5b096d2a5e1c08dbd000e000c00744b78372213402485eb0b522a5c64d84b702a616d457e828f03f12bf60a9822100d20a440fc4a97851a12dc0a981f8896f21341ae41fd896e21f20dcc0490bd6151c48f867b0cea18740dc8df71b6e16d454b83791a861ac42d482af03fa2bf254bc5eb0a8e19d430e8c730cf62f0c6db85b508063acc26b8a9711793ace735831707052a5e26f8e11047a08ec1578a9705693ab610b8c9d12621dc2755cdd719013a7e2e8850f126e196a743c7431ad5327610b8a8a900f047c4038aa896b72d6c1ab4755993a347a27ec0450eaa13f273dc2cf058139de10f81b0831705240a582b0809301240c5890689a7171426943c985260f22738cd291ab21dc410e8a8a9cdb0a4c1904e618a06195c4cdc607133627fa6f8cdf106393956135831c9bab0fcc6ea8430929f0a042f7894e9bab17ec22e4d9b8e0a0b1257ec289123e366c5078dd50c62065c3ee805294af142452b8ba30cae27fc57e81451ad6320260dc4a71835394e3a18c809863001c6184e519a5e0dd41d24d87801203323eec2df038a07fa0c5c18b009224020c5cd870fba062a6d5c939098639726c3cdab0092361c0c54e4f82da360a726c07d00f21592579c4ff08e2124464080c90e2e014c57982851b9137f60b38b1c981701f403b8c0a96f30f545bc4deb9a5e36d20c5c0491206062c6d5c0490e5e234a6cdc91f14c70a2416f8d430741247e2368daa831701240c589028373181c2e381b90e2d1cc62e38dfc831701240c589008e03227c19588b2831714ac024818b0b7a181c2e387170e02241447081b90c52247c47b470188e2347c18584d502860cbe5fc8c8083733844531418b837214ac024832f1936062c2388d1f0e620c2a0c5c1b9009222c4482862903161c0444e418b83720cbc64d852b1bd601240c58d888e6313541fd805302320474694874a831700bc6cd8e1100a6062c398874a8e030dac3804d299bee1e3e3c7800483f3054471581f90561326e0068c9a8e6311e4398418b83161804531c5790afe0654258418b9bee0a3c0dd8e25031615f425880c314c51e3e2f78e24865f06e429580491bd624146c488b110961f4c114832f11c218a43bf89c30f1e2274328876d19ea13dc662478f865e0a1402681c51a521e3c4614d2989be2a6446182df141e391c15b8d2901993176457865111350cbe238805109fe26dc679832f1b8e31723c7c1c5050a013402882df1a8637547238eb3056e1e3c0664d29832215d469486149c8f0bac722c1990751390e20187a49bab0644507481985223752018c06700d6006c01881ff05be1a2a0dcc52b009206e42e38717023e18a43bf89c3120a16f4325864d09be0c9440c4def823e384440c899b829615fa0dcc0491bd614ac017862903723622269c3fb19c106e63be89970efe270c4828e3b1b3606e470880531296047c4cd874a837338ec10b84d30372137c4a584d71d561d2c0928e268373193c46183251bde2a2c0dc874a94d3003c277877a89a7187c2da85b90bc6134c33383650645089e14a822714d2000a71dc4031bee385c0af4b0d961a014a714c11f09b92aa61468aa900a5266e10f8b31133616d2713ce170009366e2368d9a9bfb0d041428217038a09325bec29316f937d614a82269be30dd41bb8c049bd701242d44d419a3e35026efc4cf00a5364640a88ae95e729646798af3190239ac6c84849800621226eac0910569373665b828d1b6b0c7418d811f1b5136ae2e2802f1b3536a610b80529b3717141fd85010861361e69a8d889a9724e469f4d358a062e8a4f9c5e713e5342620c864a99eb0ccc6844c5f8476346a5fec4f918be193a5efc16d176f05040cd4b8588da014a579c0c119012b9e57381cb12721bd2573c2470b92070c1aa83fb17a52546164895116ed2a56037854916090126024858513e3174c2c986570bbe091c49c497b8ba6140c32b495181860ada48cc47112311dde0a384dc8e1727b44e1876d12ea16f44a847018efe270c4f3832b0eda16f4385468f87aa2b9c57040898616)))) (q (q (ReplayFast.packedGroup 6 0x1f82043c0310b0a27c401885a30b0a012404386790c3619ec2fd86010be6180c2f585f10b260674485867b0be217ac2f9861b013e12b470888c50ace091c60744ad89ae15fc154c16d0282360a04fc1b30c3618a43bf89c3118a12b404f8325069a0aa432783a709be393c26b409f874a0e841708aff09ae13740a6809e895b18a43bf89ed13862e0c47c84ad0c9e0a6c2778896895b0c9452a83c6833b1c2c4858593033a18a43bf89c3095a2a6452c8c810922371c3a1816d16e92a6626f850b0a0e2a641888a55874a3a2c1d0470b89fe26dc640857f0d9b05b46e344ad8c521dfc4f689c3036606745c18e4909be3204051829f113d06760e58d1f0dd5021e0188585009202dc48580490062161405b8087095a1b341be837b033a11dc23c8d330ec106762b3899109aa11b4235819c8acf384428285010bae0a1c4ea8310895b021c02483650062168c2c284ad0ace02dc366837d06f61c2c30d861d14aa135c26a8dc71aba31e40e581c3157a29a408e800317ef0fcc0294abd8c521dfc4e1864f1c160c9416481fa94ab187430d86290efe270c26f884d0c9e0c9470582c916ee07ec6a38dc7134b108426e470b899238ba366c585016e23122b3c5a30b0a18a43be892b0efe0d942b389a517061b341ad870b057e076443c46cd8c520dec1be80b70efe270c01e864b0c9e16f41e385f118e613542c9844b03661b324d2c9c317162fdc7244567816e18a43bf89c3007a137c426864b0c9e39242de837d06f60f1c2f88c730b2606cc0e680090ace137422586cd8c2a368c1ca848b13490f1e367832b178902de2f585c11785021e02480310b0a11f42388be509fe142c68f85070dc2302448580490062161437085a30c521dfc3c389c313da1d7c55e84df0c9e0c943708c0918ba3924143837d06f60c44711845f0896164c1e3856509ba06cc29981830272159c1d4808705f203ac0c286cd0d6e02dc52a889e981317ac5e14bf786b61c2c44b84ef11352f9652c8c8102ee371a5e1cdb70b6a2ec6358859296eb03fc1d34af39c2e1c5c08f8af28eef10045b68777125106e62e181b8806300c44814b6d8e2e37da5adc1770e9900c6018890096930d9433d4b1d94ba234a576cccb12152b7628181f494ff17cc512c0050006001c3a549c580de01c42f883830cf5181e005800d15d90c466c1800714fd07d60fa861b163d07d633a85fb0cad06766ae8406806301242f58031033a18242e187170b8a181c0fa83791a2a34bc30e8db484eb065c2bf41f580921eac2de8a250a9e2b744e2837b0cee186c314877f138607d4192864d120907d61d083a5062205040fa84db0b5e09d24e2c9c510512c4e17583a6938b2f1436789c50ed92b760a6815307520e94164837b151a2f143ec8828944b1eac63986750cf60dec314877f138628944948bc5151a1db44144a25828e137420088290d2f00146bc4607833a171c38b86070092289434b85471bdd1a5e024819d144a1c5c08f8af30bd6171c2e1803115ba1a5c580c54f15fb15443454af399261874584469798e619d469f84dd0c3a1e0434b4add833a1c5c512811f009217ac2e384710a16350449484db0aa22db4201868b06fe2df40344a25833a170c2de80310c5223244a8c77f1386229c40cce3d0c991d3623884d71b8e125a0cec031009217ac2d4819d11860a2430a81ff100e34d45f2874c900f201c2a780ca83ff013c0ff48078bd619d433d8bc31bee2fda3a6c5eb0f56151c4ea867b06ca0dec54685b5178a20a41958a24837306e4604435d8806334a0cec5a9009217ac0ce828906f2185433d854f0a8e2fdc2d9419d809217ac0ce835d0cf636ac32b435d8bd60dfc1c08d290c521df450f88190c3606e43388d4a833b01242f586290efa287c0ce867b0a9e154470b868a833b17ac1bf83811a52067440c861b0ce237dc1ae8de31a7d133e1bf83810d150f1e2af8c5c854b1dfc4e1821b9c9223220dcc04d0bd61d34603419d8bd6085c2da4031809217ac0188471033a1c5c2e385c50a160324126880709262fe41e385a90b76136c26a800d176205142a38677043612ca0cec049006217ac01785a9049a06e43d5835d05be09340288731038a0d2c5798a0f056e031c0ce424d809a133a0dcc049037207fe028835c8373014c14287310bd606e40fcc23d126906e60e28bd9049a08440f181b903f20ad41488eb3169107e606380c100761e2c0ff82a5101106e630e85b3056a100c7344031809217ac01885bd0c121c5c2e385c50c521dfc3be89c3143e06e43d5834d03f20b7c50783a102920dec15b81bb03f619d4264852b0987000c0038c7483f7187415841f98bd61eac5ad81f903f634340e78d1b0b76100400284b786f62b720fdc34d0f5607ec33b84c912a20d941bd80031bb907ee30d861d1c02050c65a867109ad07e61a684df029a0ea41d282c906ca192c71c41b980922d6c0dc85eb006218a43be8a1f0efe270c2e285c70e2e181c30485bd0b5212b457e81f911762414326832503f6003414781bb00662c0425b86770cea15443188eb0896f06ec147861b056a33646eb814303ea16bc25b41fb89862c4c33b8675176214ac2a88b1d01aa07ec0d0815509a216ea0fdc2e503f60412261c0bd098611dc3c54b138c36187471a84c3817a3acc6eb421b8c3a030c6f041f98b8e) (ReplayFast.packedGroup 6 0x29042c687c50dc2185c38f82730bf1351e0b089cb05120bb430d8a8109aa135c5208aff0f060ea42c681450dc11cee3118b9d098618fc264837d05920bbc1e38007151a00140018cc314d21cec007412982522322694cd2914b5346e2558d468253038c68d81291af207d46c188a71b5700ec6cd88cb06d6324e43288bb192621f26cdc1c905ce362e66d82058412081413f81e29b0712ac17486449af3188c091867504e608941c14bb78afe2edc26c41299a3604a40714a5b8b8216342c78e0314b504a60fa81289a8f0bc432241299a8e186c6b481ad012e04a445388bd10ca22ec4498e3d01b60b341ef412989561914178803d020606540c786e1025216340058e0307b213526b4c61b09ae13747088e031a97175c2c64d478c7e18f416484ab114e22f443288bb112638f46694d3592d61b8412086189a3707d40718d1b118a34ae2e0858d0b1e380c0e581c317a5346e68d80e303ea229c0b088c51a5317042c6858f1c06071c0de8bd29a3728a44624d0d9c06342e74486b10b7133fe27788cb19f228d21adc8af06b622e472485310f1a265c40e49fd917a230427788c50b8216341da89fc97d706cc5f549fd93fa3922151c14d030106860aa8171034108965ce862303ea18fc4b185f314522c3c0f082a30c3e11e423b8067038625ac11281b08547384c31082a30b21038e071890495f712ac42240e381c60b2447088c305c60bbc458889d10de234c06d832b07bd038e45880e311852af614482070412069467f81d3075209245ac40e383ea038c32284ab00762b7455e886f11a6241c443836b19252b761448207041206940f1827104de185c2bb83a6957b188c09184c90986084a552c2cd10c9038e0718a29120118ee123805281c7230c07181fb154a23dc0fa80e303f62b7430d84d709aa2af431d8904957b042c4828907113a22c41b58abd0ca12b760fa863e8c7713bc31d890105120fec20080cb0c3216ac30b41fb83ea260c171861b0c8a135c26a84af03f6350c1fd8423083a0fcc307861904d217e2066c091028603320fdc1fb01f6371c0bb83a281c7038c4614aa585da2cea540c841150214a2420c42f1081038e48081f501c60a2417688591503054c0a683a890b31c5c2948841884e186231dc1611155038e31d81f5007a038c1778e5881c72134322863f095e186c420852916da35dc21085ef09ba038c15481ad020121060c9815302a20e8c1d481011bb60a04420463b83ea0b8c31d86448f330d340a881fa8c7707d44c1861d0c360b8c42684df007a12bc6a3804f0b8a10840b48b6d17a63a242dc84dd01c6178c00482a91a3613340808325014618ec47b84830e66265c53e89068c77239c455879911d107d63668afb01a31b345408add0062169c68586cd00622a044b18b9d04e6188c0dc8a49007a07d4286850f070621640b88177165a0344552863b1c612a965528640965b002c23c8b2d09b92a0601885a11501177e2ef8c0906a92a0601885a70d9a34347308a809a1b2cec685c6cd19af285c49c8d3a99a7036c1ef4ccb84de078a64dc47109fe12942484c9387aa076463c4c859a86062c1d140e781ce028263bc36b140d314612082430569303e16880db18ed1b3601885a1181e28a448386cd0062168448246cd8062168436688c28f83031c17484a90f811b360188c0f18a21b3451485a70b42234c458888711ee0f540b08c8510de0dac6b44c8588e22ea406384a919ce36e468f4c51806231442d088b10b42234c1ea85a7110e0dac0ec8c7910de31d44614c7994d6036c1688d9b0e9131d62d3803d05de066425581070b02122c0bd8d8a98bb06642558107091605ec1d14a0787aa281a628c0310b421f4c40988d3109622c447b8d851b1229743a089db13861d743cf8af90e391b3623884ff136e12946e186cd0925303e132803098131774286865695332a6433d4be588da350a5bac2cb1141038e26a80e309b92d8e1bd837d18092cb622a8406957b37943c64a9989fe2f924adce1109ad250e2fa8b628e8f38947518068888f10043d2421386fa28920fec2df1c6d05a61fd8942813f0dec1be8828810f01c4037838280630124018808711ae05a40fe890f088e14ac2a38b07013e23ec57988e514ba13bc6858212888f0124018816903fa021c2d1895b088e07f42f585c10e8d256e04380490be231cc3bb89088e8f335c71d85b5180a087c52a41698062021c02481690a8e15442a781ff121105a60438049006216140b48908898717cc1bd867a82d317ac05b867a810f00c4024808703fa05a4295854f0aa218a43be8a1f04f217045798e270985027e024854703fa168c2c28471013e084c2eb86e11a3e1fe464080c5096507f62e98c5082d300c404380490b4605a40fe8447842617542fd8acd12b619ea0fec0490062168c04381690be219ec6398379042618a42de86e10efe047c4e184d709be07f20b4c5eb0b82335c71d85b51bee087c52a80030c5200b401187570e8e00441ea81d905a61e143be8c850ed224ac50f8a5d02d2167c6248b61088e1aba52ac38100ce27c623c8df4900f0de4267470b8bae1b8408f830a810f01240438547006215442a7852b0c521df450f827903ff17ac2e081ff100e16d47128b2d183e159e4ab8220833b0e9c1d1828706c1027e23885470bd617042da87c90dd6)) (q (ReplayFast.packedGroup 6 0xd0c08f8aa913be08641c4806f080e36ca6d0ce091b42378a704c04d039625aa6f1ccb700a6047c1c94da18baa163420f8da08bbf189c02481fb0bbe0a342d089391bba170470b858f0386072c6f18dcd196e014c71f83890576019c23c80bd044d378e1fd8da1877e10ac675878a9a5716941738cdc97670a3465b8cdf0562072c06180528f03164c017858e83f7230c31380491bc607ec5d985e30b4223e42e089390b1e385c2d985b5186208ec0928d2b1aee11e414a8781057605f46d04bb38c4e01244618de303f622f44648df5119614c45f187630e822eca6f1c6270092378c3cf88c114fa232c6fac62312ba13242678def8d16154433c4de59872088a6f1c8c30e6e07ec75483b51bba23126e3c6231b8d37762d08b209b8f257426486cf1b5715446c5c3810cf12a5e311895d09922a5c528855117392e1e5c3865694ab0e040928b3100da154452a8d798806057a6b6c4030b752a5e1bf8a969a9f10042f68cfd12ce01aa6a3c6690cca0d942f18b7c9a7710047148b6c8f0301b409284d709ba10843c0884d0a520c840a882271a56101c00682229a57100c10f8066990b038c2a4854505c6151c2d086451a5615b42b58c8505020e9c1398616990b17e41c58c8499ff037c7474b3b81c6151c2958b3b120d2ed66a183a89677234c5da8a5c8e771c5c30a43dd913a2cec44f40d1914e371c46180e30a8e16846c18daa809303441ee88e5114223ec67f8911009205d448189090e76243c277876319f21d04694cbb30cc933fe67f83dd120634a4484476389de26844e18763191534a62f587ab03fd2d8e69484c9160e2d8c6af4d298cf213245b14ae78392362a39dc5c915ce1cec2c2859299ff0f744634b4d8b4216321eec0d107ba2d346948cff116134a606883dd169a34a469d85a11a5623544868c7711f134ee48388f706d6281c4694d299a8e038a67fc5a11a5622ca642c5a105c6260c307861d0baa32143704b4d81c622445a681610b4e0f1a5a6c54f0aa22e9436743dd914e03441ee889319ae22f446185a1118233fc46443dd81c6153c1adc5511186231469d868a81a303440d583dd0a9215142a38c0500920d6c4818909050217042f7861087bb06ac45a88e5096a0d6c52488fb1036214c3ed83dc86b7231c0d5c0d105320d6c5a685490a5637745248299035635e2263c19905de378a0d5c2991ada131c2d08d290355131e01d8299120a234c437832b14ba1d044f684c71a9e221a6f1c4ab0915377614c8dc79186168469488c49a93352431e4dc185e619126c0c0db10cd35e647085a11a52238a6b6cafb03320bbc25585a7007a122a6a7c5a7157b0bb455e8ae49a931bb4322471584fe1c521adc35b01a12d46177863e86b70a641ad8b4d916222cc59dc5a11a510d6e6a4835b149214ac14c8b3b0b420f1c0b04b3b920a361458e832b169906ae485832b03550f1e1768289167215640bf8b5086b7352414c83c7116207ec1ad88b693fb1ac42da43c79a920a644fe81fb12022cec2d383c693fb0a640b085a70532230c4fe88c89a9335246a3c5510a9e2e946a34d498aa2153c3118d470be6357c13388c30b4211be30b846f0c21351e0018007000a1d840ff874a9a77188c4e78d5e90630dec4184bc38d0221da5d2c62306f6357a528c003000e29423abc003000e00143ab4a51800a003a4e7c5c11b6d256e121861483f716840fd47158b4e18422cdc59b093d034607180d11212240c14c8d288e0f00ec10444618b8217ac33d85b31c062f0a1eec90f09de0cac32787930f1a1e5439b89db0e0e1d7c64589cf130e19fc34386830d961c54363895b08220f741dc849f08c202346b68a0a939f02cc27884828cab19545a04435939e10d250bca17162a34ea527ca4f14a226aa4a9c2c101be03744a9471d974a1c72664cba519912ba64e68ae883ff24e40ff4227824e089a1eec02b07b935160268dee8f730f5c3dc4c7598ea2bea4cdc01d133509de03d827698a70dd46294393851a0e4a686c28d1a89195632a8d4899e301446784c6b83b231aa355c28d0d551dde2a7877699730dd465c463380a218ca671c48f1b012f060bf8e088fbb10d45e0428385061f7266dc5db183d2fa62388be899a70a646ec4cd1851e353a56bc07115ad32ee2478ce298c705b46684c09875a32ea00ec24b0039256e340855f0aca14cc0c249558b92163a0acc159022924e62e08df6905b17242c68d0d0b1d1cee2e48ae70b1d0f1e5d185030a1a143c49c89ff0cb2090c193c619166a032a071c0e3149207d446181fb9812174c515412992aa167a071c0e303ea04a419382e303f62bec4c1861b0c3a0f1c6a1850109aa13f670184230b190f1e15782b1039603344ad43298386336a163c59b058d07ee0fa80e302520c9c1718b53130607ec3cc86e10a5210ac2c643278252038c0fa84b50e76157457d83c7116e1f7c42b88e7114621d416680db1a8e244c7338bb9105a1bf4193832913421a04742841709f90f1e0fa8d29116607d41e3890d11c6227c19581f515f60dac438882d81620b3441643c795f6188c0918c63098618fc264800500060f1c00382c9151a330c0078cd30ead1cee39d80e303ea34a44854d478c462e74264809e8e77038c0fa8d29116607d407181290e76351c177863f0c3635e414481609af32a0426a84d71c06) (q (ReplayFast.packedGroup 6 0x178648f8deb0c3e034c69d8b6d1449074606b808f199e2bec06989f1155203945958a2508d6185c30782871c22178426083f303a12aa60698b6d144a11ac3f6860e81a715142a48a24819f169c55e8d1b0075023e06b85a115f600ec5408a5b011e11b469780cf0c222eec14387a315960732067c46d1a5e175c370860b1c22065c08f8cb502a9023e30b860f050e17543708e111a5e065c08f81550afe160c1d18a95019e023c660854501a52a061768add15c90f361e68900947b19a44b9864c9467187410e8b24879b08742da85c50e2e0f3408f8d6f16fa11fc03441d1806607423f6cd450e2d1d9e0378b6d0bf1019603288c28e2b09240e946ed8bde240210cc61b19aa135a0cdc6ed1149019606b85a1033615142a4871504321a2c0328767192a099c1358a010c22175c55447678ece047c06686e10c66014c2368a3d14011d9e14689df064632dc1318a0080cb15242d082f31b8218fc2b58065192a099c30b42198e2a035c0cd85490a8a16842558d830c7a296c30d8e2f00ca32541338617140218442b486e1023e136c7018407001a207a032c61d199e086408f896b17da019210cc61d0c3630f419185050432136c701881e8e2b035c0cd85490a8a168468d803b0bbe1a2c13f8a010e2a141408f8767064a217430e82950c7a033c2b681548ecf035c0cd85a11a3600ec2ef852b1a3622f44328739112513f62e08e168337168406b8ccf09fa1fb4038846b071227c43b38b05033614042828e110dc22f0459a82f30472090c593863e8ecf11ac2d08d1b0336141470886e1050a2cd20cdc57f17be066c26b814b0ecd1fb606b84fd176e1fb45828cb90d1628cc28085051c222b345e04a33929628cc54081c30396335a107c94b0432083c66bc4c100d128ce65b834308da28ca65ccb050b42333c179868b1b8218fc30d861d1ad2047c370896b0b1a2fb43d18e03063613542b88d5a960b00f42d08ccf0956360c31e861b0c3a35a408f8097035a1b844b581030b1a2fb43d18e030636135464a838904ce15d430b47ed81ae2edc2d08d1b00761a2c13f8a010e2a141408f8b048e2b09fc2d086e100a61c540e387ed04052ede6ee85c11c0638ec1ec83c508da15e42558bb689fb168406b8ccf00de01b40928d690c7a32e427e85f90a0a15c4370860e9973377459e8b6d1c060f646d9448b95f60bbc0cc84ab0916169401e4c9d82920ea262ec2ef18b931a610b85cb0b71312e6a5858d0846014a5e0c1cb1b192e1e7088d3e96db2cf409289f11662019a59ec06d00de35e227ec1251b7e13f454a40d3852a049c00180a110ba053c0694b1d8fae205c4278932961b1f4c409884b1265195645187ad10e9021632a8084952f2a8c40e4a81851a133408f885d9caa0c8242cc6190c1e09a4145477b8a1e27fa3b8caed0c9d177e2d28d9a88d3137442e84d684bf092c1b142279d3e2e1a070c61b0c7d035e07086270092089c06b828d16220ce412f837903f6317c18d43c798960e8a12fc22711c2089c47b80d701c2189c024822712020b8c14683390562028c5888a4902be241427783c70906317c0e787330636171c75689971679035e07082270c4e012406b8623174a13246d58a2481af177c0708a49044e238c47b8905113a13bc3e98813120e11a429882890b4e10f406b825e8bbf089c470822711ee089c0708a490c4e012448283c708d313bc3e988131096227448388870a620b2c3dc843d14fa2c6c2f386af163a1d243828c48878f292414485a705da0f1c31f8a810c3634ec69f84d70b8e049470b8a24844f03843138049148e11a4588833905c6070c0e585a116a632e411383931bc6049c2ea8a530b1a183c1df806b0bf1089e2d081cb038624e46ee85c1076a089c6be860f0bc6177c3b8877b14fa1e7c39b8c8b001e2c34528477b8ef62c3461847718ee22c3473845df8f122c3441444d38802374426d446981c2291c31380490b4211a43118379152e2e946e38b53099219e46d582ef0a5620a46188cc309de2512234c0e1148e11a447188f9121616843b1874104f214c448644698b4224e42e08a5b0b420a24155c7c50c31089e1df8e3f1b9907ee3118b0e81c303842ef890081c3189c02481fb02be37d4070415f851a087c5b68d750bda0014092832109a632da070c1fb19ae177c3138049051a2db4634815f001611e409384691c16188403780e1044e02f467582ab0c6e32744ef828b10b22f02675c28d16da11a40378479024e038411380a319be0abc1fd83251a9e33aa634c627009207ec5b6828d19ae0b9c398815f08f2049c234806f01c22c341138d9919be028c19285c507f631a46a7c4df117a120c39b87931c3911a60938389000611a418e801d1bed2c360938479051a01bc0708227055a2a2c15d8b0c844f049c23c80a1104a089a070c0b901c202820afc627009207ec5b6828d1a9e1e2c30d815e96db17bc10e8d7482bf100c0fd8cd70c4e01241468b6d00de263c0af84df0a560aec1928cb7085611fc1e7849b1c3e1d025b6c00707122db40278dcc9a9f33f46a7806900ce1a2a155c127051a32dc15583fb0142209426e4e0b98be073c1238a8a961b049c23c828d1a7e27c426e830907f62c322efc627009237d42ef4da1851a070c73b45df8c4e01240fd85df0b420a347048da1001a070c4b5804f1c56) (ReplayFast.packedGroup 6 0x9fc0ee8471095a01bc1fe84c199e6135426b83fb02321c5c735427f8b8224e43e2858f0b6a184c358827f0f4512b606984710eee0aa404c803101a607742f5837f07fb142c28387170196183a1bfc47119e639943a6431193fa163a154c0d303ba17ac13ec0e11a81097e0e58bce841f11c472984d683bb07742a3854f0132083c58380310981083e0ee80990a8e15442a7852b0062133a0eec099118e14ac39788ba81a7034c107847103ba13fc26a89b7013200c4261825f04fa17c46bf82a9095a1d34236860502320df402983a50696181a13ec47109fe135454c867b079a1e0a12fc379024a047c750825e841f11c40ee80d309fe135413e81f50622083c236846b0f0609340298e0912010c4613e847103ba034c27f84d5136e083c2358783153217cc154857d094e2fba13ec1dd01a626dc092847109fe1354107846d08d6101c6ae837f0139083e4db84ff18b215fc2538bde81a70264484827d041e141c2f08d430a12034c0ee81f51a3e142c26f847109860a1c19385bd049236c437685f106220df41d082c907fa18b2376c61708de1eac22588548bc309f40ee80d303ea17841074673850a071410445e19a3e382446142a588be2a4213ec20f0a12034c0ee81f50a0e347c26f82a5050e242c55f832681a7026410785071a3e0774069837900620a1c33d86790be2187406585870c31034e107827d0132141c68f81dd08e200c4461870b07820e0c3c5812701a62cb426e844b0c2608e41218a8a84fb083c13e8d1e896700ec101427d813200c46a58900841f0264018820f08e2077426b84d504fa178404b867319c61e0c7498a4109260e44144839509661b3601e81008ce711c40ee84d701321bac5ad860794ae11c426b867b0be20aa43a68c81092204643a180ff0339178613e80990062083c23881dd09ae13542f08ce317f235fc3c1841f00de112c24984b30c0e19cc30e8e0908d2014c145811d0c26162c4dd4607813209f42f0847103ba13545fc8a570062181a339c0871cfd181e48a862d0efe232444f891513da270c4538819157625d22f0c099006209f430388c284fb0264018847103ba135c26a811f0bc209f212fc67b1896097a2f0c47117f2381456a86e1070707042c7427d88e2077426a84d7023e02640188c4b1201097e2f88a7e841f077426180990062295c23881dd09aa01c43c1806d09ae1bac3a685f300e20dfc08f820f0cfa187418d825f06c6035c13e838283bb151c2a780990aa200c42f080990062151c2a785510a560774267c4c1099d077604c80310a8e153c0ee85070196347c2858b010be609f430986e111850e4e06382b683bb151c2a8854f013200c42f080990062151c2a8854f03ba13041ad8e2c83bb0264018839314ae151c480860719c635ac1e083c30aa2153c71685470a9e032c33985bd0dc2162c08e806903ba051414782b483bb23244a8862d05922e2c0ee827f040119ce2f9860e8c0f11c464084911bae12cc0628c4a8727151c2a8854f013200c41c985e1980a231c260c5f3050211ba1c9c09900621784480866d0c3a151c2a784710f8a183c2ea86e1023e13041c945e18aa2153c2958b09099f1cbc3ab44c18a9e047c0a784db10ba0d6c203446985ca3372152c2a50c510e0e0658612811311c4044435b8a9e154400342978006001c00d426581761252112c4a908e2339c06382e90eaa12a41748919005e190a0ffc4a905e5026614b8df5013228a42a3855103fe0a5c46141fb97f216ea04cc62309920a5c6fa81fb095229cc52b8099052e2bf436641fb852e37d404c82970c4611c4132822503f637bc1c1867302ee181c2344225852e026413286231202168431f82f3044a0d6c33c4225870619cc11242658c46258c33b85510705026604c86230be6357c133826508dd122e2de8d5a813311c427f8c9b0a8e02621c9c4711d4e320214bc3931a42188c23884c9174a2b3c0028849000e000c3ab8cc307aa188414b83dd8b421d2a14bc62313060a5c3a881d9189e14ac5a743938aa20df45ce419f92d2207c0e680510789062e0c5819e83a301b40338295024506ae3a0849a8247379419140e3978623a2070c2170b8e16d2069c12701a6252a06bc04f0df5034e4d28acc81a3035c019854701c6188c62781230992133a047c5a71a35019642e8a8b052601a2019c0d70c4e00cc0d580d107ba321459d88b08067035c0328033051a2c4419c82e30562023c069803b019a0c8462f85a71501034e57d8c5d0b4e00f2047c2e3011e0ddc19c8b11008e122c0e181cb0c360334708839309b6380c6ee408f8672249c1d18199019900ce03280d7011e0ddc1ba80e1144a034c23589010bda1fb401983cc81c3035c2d0848b00762a040e8846b0a8a0f3422a80e1166a175c3708e11032e32aa0e8c1d114a10f3623585450c2e0a1c1ca8e110afd074666187570d9e212406d80b1059a00d40ec8a70811f01940e8808f0dda01940e8808f00e20f6c1e6408f8502035c2d0808f140209b46978e510636065c30e86e116b218f20e8c0d7199e074403284c101a61d9c51285ed1201130606b85a115f600ec5408a5b0bf211ac2a2845501c2280459a8d2f073b2d1c37040e1850e38442bf84d5073a03820e8c0d7199e019404781d10bc22402019c46b183e00bc70884c10afe00cc0cb8dd500a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x317c2e085b28a6714cc104475182a6149a212c425085615fa3a6c4a717e11d1e47484ef12251c0600e81530e011c2e00e81530b261c0621583ad101a014a37dc4730782125c00e85928ddb12a417786450da7168448344bd9086026442d40459386268464c864b090208dc09d8419008a1dcc4d08481083216fa21fc08b097a12ec21f83ee8d6f161464d46b582fa041a34bc5a11089181e21585248bc3129460c45598b7a2cfa1cfc39f0e8115565b989128aa323242a7c4e5117d151e2de864c8a530c8418d8177192913c61b2831b099f0c1c45344cd9192139c45e44c9987220e418e44c18f261d3c40a87bf106e139425d84b9090b192c327840f026a3492230ce7d00a50996254847504c90f7e35a88f311fa138447343cd917222bc44886d310c50ece0be831086c3187c1d943118aaa02642ac42838506014a155c4830d6a1384479429784e22d5a122c00b01d1089e228845b0b0107761718b7a8213032417484a91a3a04220dcc16900e209a43e2860e82d32cd415540d3903a25cc724409d8b96164c0e581c317a61084029409981320344069809d0a8e06e403885f509e205a20dcc0d3013a151c04c81b903ba17ac74b87ab06f2118451241b981a602742a381b90132118446142138b8e1fac30841b9813a151c2f58c7301c22e1a069c909042602742a380d303ea06e42f883cd0cf506e6109809d0a8e2714069c0d3042606e404e8e2f118a0df40c8822705920b4c1d382891111089e71788c50f56178c113888903b218bc3c287691b29089e717809d03220df404c88e30512284405a8701113e21c406d83df11a908660e3896a842706e41098e2f013a151c018846b099217c430786170c360914708857f09aa135c0a08bf681a7034c4854213813a151c1c081251b56086430d850109ad034e10980d30372027462a897b1449084e04e854701a619e428181771b66257c54a41b9813a151c1b040d38c3602742a38503163d02d60c68b12813b0264068809c813f38ac266409d8132034c024809f090a02d404e80d30bea05a633a84010c36111c2dd83110012088204fc099016a027424280d30372089c10984c103ea027c0b4836506fa2f140028c31052e1ae47258a8d10920b7c573409f816a027c74b44c194a211a61be8e96844f121410980990372034c05a88bd03ea089c26083651192230445386b91c96224c43e85c11869089e04c80b503ea22f430e88c911821d8c3bf862d1b762454234830e84270274461821302d302d474b848481a7121404e80b50132133c11380d30bea10044b38dd11ba61374426811f02d2014a267c485099e13c62fa840112ce37443bb44cf900e1214267861b0c3a13c42fa8943125200740b48db489e3133c0dc80b5090a026404e85eb16da20a430e861b164a085c69f869702d214a2267c0b5090a13062f5867c837306e4242c0990982121402444c1816a12140fa8d9f118a0274278890b120223e445986b9113e133c44482d30c5a13043bf4533834a078a278c09911c5133e14482df133a0ca40f14485816a367c4628379006219e433d861b0be2133c48084850b19133e04c878309ba135408f883c895b07242ca44378476088a1adc1c905ca0aba04ec09901a202d404e84c3118d027604c809d016a10dc0fa84ad06b6130c46488c10c521dfc4d088c51916170451b44c18ec623e2256c0b50986230a242c6e10baa047c10c443795e602d41b0c4c311890d6e26188bc849f25ac0e3805282b714cc638409d816a17cc018809d18e6099c308877b163d02d604c80d10aa2153c05a800506b6000c61880990a562c1c0ad882914d200140018031144a18a43c3875f0abe117c3b085eb1881056e05a854f0aa21a2c5238a24816b02d404c80d0816b056c2568af30132012405a8a4306f617dc127852b09820a040188b570c22185c1b0845f059218b43be8787143e1d7c24d849d0d3a157c277848481db13bc3bf877d0f0e279c4d08a1f0ebe2be4241849b093a1a742af8561086e03b2260c4ad15e60264024824f0a561f3c423862907af1df450f849b19fe12720adc099095a2bcc05a8a4311ce237c024837b0bee14ac14080310c22185c2de845f02b502d604c84c10a5612b45798049117a093c46088370ffe229c46486b90c521df44f38a2d143e2be41eb83d5016a1272260c1b9095b026406888c506f6153c04c84ad009217cc140803116c62d5c308861d1a5e161c5328df0895b0264462837b0a5629242f9828100622d5c308861708be0d84164862d0f0e1d7c47c8aed0abd0d861d083a71a5e350c125814b06c1121647e83d70abe158c54380df09e21c820adc6290efe1e1c4e1875f0c9a158c1928a7881db056c076872087731df450f8dc4816b18a43c3875f0efa287c54380df01ba248435b8b43016a121413f83b88823297446843fd9d4a0c2a1bfc01d19dd0c46037840110a90aa616782d510c109fe20b84110abd09ee2c7861304c61ac20eec37b0bee19ea069ca55180902660ee80d3013211c413d84ff136e24a467984d507f617ac01884c104fa0dfc2e08747062109ee0ee80d3013217ac01882a904fe0ff425685c112722c8470483bb0b1e16d413d830b0e8e1ac21fec47100de13042858d1f0a0e1c5c5ec80cb0c2608e4121824112622abc033427f81a617ac04c80310552) (ReplayFast.packedGroup 6 0x54c42c852106b115c632c80e71356230a1cbc53b11d90a2e32b865902a618f41458053048618642b88326851718fc0a980511082145c28d8427072e21642908b0f06b1039e2e985a101cd05a60b4828b0b1d24563118d1290ab0a041bd83a6909b0f042c94587885e00742c3435186a22c52424c1991a990d461a88a7a870f0e1c29880991149173e06d82d1150e2a745dc45ab8b56173a41ec17f0621207e2d28a8286af0d3c4ff85db0c123274402428b83720904145409d851e0a44033401f958a17241ab8989003e054c04e40bd817a019a2bcc54b0af11c5630e8d2a8e1717045dd45cf8b92262432b815300a6091c3858bd08b57173c32b836992be10ac1b445798a9a000a032c06510ba06bc14ac29500cd153e2528d488a3f17042c6858f1a161e8c60484550b6912ce0258621103e0a541e08066871b18042c181730af10e162f685ef00050bde569898e81fb17042e180fd120903fe146832081fb17ac2e089070bd6170c38b85c10b5617bc2f680030b8a0e340b8817f02ee17fc2fd85ad0bc616f41b2854f070a1f1419081e30c3e187414684dd0e2a03f431f866713ca1e7c26f89e702aa32ac1ef8b7f018a36ea07ec61d01fa18f417a82f3095612a407f851f02a90bd617884b281fb0bd417b89e50406137c07e81548a9f178c1b283770a9e22c44d985bd0eda22722a7c5e30b7a0d944f2817102fe05dc26f81551b6632ac06483de871b05c40bf85ff0bf6178c2de801d1b6632ac192836510922414426854f1a5e0e34322883d0952081c72c483d87be20f2426c343069a0e12424c32506ca21246a1884d0c9a244c479890f11fa228c29782cf15dd21261928365070a0d0c424864d109b1e4c3c689e7132e199c6e74849922623cc48788fd0a5e369a2a7c365118223242a7883d956e241a41cc5b508aa16e241ac5b50b76108c202482982fe000a40cc0c502a6124a082c4a905d2031c082480d977e23a23fdc713132e31fa3f6c893128a2192290c0d10a3e14842d388c3025a2312290c0d10a3e0bb419f8b41085e14840a689b88b0f0c742c3814700a51fae252879b09262fc405fc0bf00cd1fa6697831c8557276c39b841105563a72057cc971a0e02ba3e2c21f1cd90db62f3836d0ccd1e5e2728797167d1eae1be837b00051e6e6148d548f17163c2c681cb0786014a3c4c0c90eef1454249476b8c3e25c23b1c52f11bd19ce48388f70a5e23b223cc377063511de1bb800280d311e423b806780ce01a2230c2df16f6350c230406b807619ca034c06b00d2000a3a5c64b12251c4620e85b28d57046426d468f8b8a11b430745339a5e0ddc1d242078b4e12a401d8533040d1a2e47284e711e1119e2978b5f04c23322221c8cb013222fa216cd1f1d55098633282610cd10d9e17589d684ff16945a9411182221d4a0b3c62318ce20c4001854b106904ee30d8d8318f6031c6dc8c28825b1724073c6570b1a10ac515409f8cb614645814087810e19dc22d8678805b01bc09680e680471244249842d0a45006e1a2865b0046006c28480d080470d1432c865b085e2b14146800900462c0c02986ab012233c2011c04d02a232ba00dc3450cb2196c2178ac5051a32cc11f8b1700a6027c0a881a7195d004613f8480801f00d42334007867e2da2002c2d318b5000e0198c05003621240078d590c521df44cb82d31256001c0028003005a00440118e4b06e204ea0a1ca050bca110c2cf413b990e312465386ae801f001c00280030e96001c002800302761e240b38ac5000a001c0018143001e02645d0801b006630141b38c3109c22bac1da813b0f1238bc2e483690b26101402881cc86d31724533436782ce001400380030276333c3c441678132001c001800502761e243458a4d1c5e17244c4835117a504ee00280070006050c0078099174200cc60286290efe270c64c89a1192e04ec273864b046e00440168aeb083233120a1c143000e000c00287110066301431480991742006c424802d0022008c169877d1256076415f836706d2287c29c87fa8287050c71740398efa24ac0ec82d30f0a1da416182bf02ce167c50f86950d1e036c06e87e90cfe00e40b541438132006c0038005000617042f5879b0b6a03842d98593080a10740e68d6706f2050a00dc01b0d151d5e3148be10ef91b3e3da85e98e42158200dc01b000e001400185a30e95006e14485e90066301400280070006006c10382df05d61b3c66180db0eae2b8439a8a5e8ec32aac1e543dd95e2167a0cfcca50a7629ba039c737171100ce34587570066188c3bb89830d9e17a400380050006006c3bd88490ee62d446614033800e001400183dd0bd2001c002800300361dec0cf86cf05c6356442489830c8a186c30e875700e60a1c3b180331a3e12945bd831100a613541fd87608ec71d5c1ea81d917420f2c3a287690b3e289471785e30b8237742d9879b1c0507a63b1874080e717a400380050006006c3bd819f0d9e0b8c3228d5910920f543c5876b0d4a0f2c03980330952129466181e918611e2e0ec859f144a38bc2f185c10c211dee2d389b4833f0a6400280070ef628942d0819e8ef721243ab877319860bbc25486450eef1684512477383b20b2c06d8ae3153a0b0a3b3c0c5032a040a3aacafb0e860b8c3224143924e0ce40958c63009e050c35984051c1a)) (q (ReplayFast.packedGroup 6 0x299e0bb800894cb0a34222821f126a1f1252dc5b50b721154202449b80a210bc42c439f873e126a52bc733143e329252ac4a513dd06a619581a893a302f4050494d929a217426b84db08a6000a4a6c12512991bee15981cb13a2125415883c101390ace15986fb056d110e29685310885057e2388dcd02be0fec2e2850709b60d7409346fb8df602722eec4e51a4d097602885dd04b929362bc8d8b0005131e0a7831e82cf059c263884892bb17cc2bc481f8322000a263c167098e0d94255862312ba207a2d5c01f0b55207e52688710e92036c38282c1103e0b444e5888892bb059c26385c11b6e15e4514481f947e324c40f889282cf24040b388c2898f25742634a5185960b444304a4d91aa2b8c43844c78092131c25584a50c460264016890b11de238c43889010b4218fc1648c65113e011c4624a4990d602c446e495d92ba15e45ce4a47894a191206cc53d01b21272017c02f193504165df85a70209290e2f985a90c21269625589a494832c242bc86748c0b0644302846d0a6517e63088b350bf128de1778b52946314b45a74a2d954628d2515c77311a9289e2738044944b26cc4614a2382c20122428c54310a127f6255810893e3350c1d183a1032e2796143805293af15e433d49c58a5e2eba0c5c191031503be19880ef0c9926ee1678c8686cf06641b346d9894a18f224fc58f0f16072c0e1863a87cf155c03343cd895234420f4c4ab1445012645388a903d222ac06888ad116200b42d088b709ce012457d8e3307aa127c3a089a109020ed46ee88b2809322c40f488af009212bc45888af00921684572864514e60b8c64641ed8b4218f20f4c1e9112222c42d083cd10f60764454810507aa218c71982d1006a31ac36c871903da2fac1f341e9916216841e6887b114e2efc0f443cd879a0bb445343cd916222a42d28b290c8a188c38a84a5095200ec1ea83cd114e26e60ea877a936f13944dac52d158e32a24d9c4a5134b2b9401e810883d3218c3b988a880930bbc2ae8627005a168445b884516a622a42548049170222ac0f48a5c887f12a432141f98b4a163a04fc5eb1746146458a81f9013d017625d84b9087e044c02e83ee933b18b43bf89c309ee3424518497b8a6e05742b040459342011464b4973832215fa4b8c4a709262a4c05d496381821882260c53109811fae06087ea885b11c4216463b818218ea420c00d108111d60068d6283a304840e8416f88e205ba095cac905250306239812a80cf0304033411b8236019a090c12100cd02ee05d8066817302e40334127824e019a04ac09500cd04ae23a806681230244033400b801604aa004c009025503a600480e892a3220c27388809297133445f49438526188232ac65511cd052e0a581410f8920c62738c8e81cb188c41886750cf217d41be80328137026c07247f5818a12a408146b5893a29746c0463b8a2a1faa2fbc86505a221f2155c0a30556289a263c623173a19dc2fb8578888b1fd4404806685ef399c70c42959c220bda08ec11d00cd0a4e149829481db1df4076899704c10a46317826585a61df401c892b143e31ac06f8c49088a2d84357416f818a142c249410985de066426386b518e9041606382e9095200f40848ab9020a05bc13280e90f820a441e18c450c760aca132c10505d212a455c816f04ca03a228ec4f30c950d1e28e8347126e2c5c32b451d8cb6147458145e98a621ccc4d08737132e1f443ad8af9163609842f4492986f20e8a48fc4a90c8124662d380d1094a191406882f105ce2462237c5a705da2b94144820700e211ba112c2e708e2089425480c719ce18746f08c6f056524662f08c9b09fe3a1a34dc0991195158e2b1869b150d09be13781e09093168453948418b4a358a3b1cacf02c119ce31e8c910c810d5e1ab88f88ae717d42fb800286af0d5c471451b954a224a1abc87111de2e2444f41f78a7622fa073c8830a76223a016c1f7005a039c4e488e085172274030c88711a61dcc437402d8a3600b42d380e703ee1d8c0308ccf17360d5c48388ed0a760a2a1abc06103ee00b42d3803d05de131c2558c7502fa2122030c3570ec6146c073867300c10d5e01681f70b4e039c1ab43518ae60d4228bc51713551d8e0fb8623174a2104001847d18aa1d8a420c1f70c4611f463387638a36039c4808ba30b8617ac5de85b286af0b8c1a783570cb115c63b188dc810b0e1430a406183ee00b42d380e7113a221c46981d905960214483862307aa29741ee87490bc60182042c0e7005a169c44382cb03b215c415f836506d60214458457181ce148447b851b11da234c38186a5195114865cd89008a37295c068428b916622242e7887084d301bc03685f88143028403341f781ce230a0d1c003062217cc4b1418b86fa0e9207dc17f0ced00b601680e70b862402016c28b0c46187432b865902a6039c2b8805112be210428b850d0a36109c30782690a4225dc00d885905ce1914483802d0316068c03780fb0bf2342c159402d8c46187430d801b0cae143428b8b8112ee133c2f1866b0f3e276c39b82e7003625dc32b851b0a1a145c5c0895f0cb2054c26f849d093603541e78b95005a028c24188bc805b09a41598d0b037607dc2fc8067020200b2290c60f0bc6188c5c080e70a422d041448907113a221c45882cb03b20dac6f482be8a43) (q (ReplayFast.packedGroup 6 0xdec001857913aa11ac2f88287072a15fc2c08c290b26395c70183ab08b9062e08686470816130c74b867b0be238bc2c9858f0322109404c86030c02062c2bf858109121d42205c10d0a9615e42f98957050215a42b5856f074e0b242c9810d013202941da8c090b66242446a86f70c5d0e5e2f585b50f46096e2d18ce484af114c6048592821b02644e1832b0c9e04344758b650f9602945bf876d083604444f682cf01de3312086c099014a270c195864f16fe0b3c19589c3132a1f3c407864f09d61db420d81110e1227b44ba82350d4e1ba408687528353334c5fd40a5814a05644e1876d12021c242de81a8844b08d460141a98c46059c51485eb0cee0d940bf8b71041616dc22981a2814b07e40d480a513860cac32386d30aaa169c2a741f9835202944e1832b03f223d464c88e883f306a44e1864702ce1b8a0d4c159014a026411282fd01a211c40d481b789222fe472041a9814a27b42548877036e1b4a0acc0a513da05640d480990da603442548877036f0b344ba81b30e0e232a0d4c9c30ca206dc19580a502b206a40b386230c8e0f7c25488cf10d622fc4e58773110506de19580a502b206a40b389ed0c8e06dc1ef84e5095221b446882cd12ea06cc3b98821110a17040fc41b7938619420d4c9c31342191c47a8555094a12ac47484e701c505660528a7e8253251c0ec8128814b06a40ac84a513da0cac05288c30b4219141648975053a06cc0518256814b05640d484a502221c244f6832b15ca26cc2058975053a06cc0518c19014a095c476881316460dac0db8b7084af12942d081ed0c361ddc4b541b793da129457289b308160a740458133014606cc4c689c3186e1a1c27486e50ca616f460e825704b60afc37f879f0cd62eec2528c19072d02964f6832b08160a744ba898d0e12217c3f9836b014a2dc4115867f0da206da205c29914a22ffa0acc6d511ee1b5446087cf101e06a438489ed065616845df88d110da2c8c1b580db059a28fc4ba840b18561c0c0d986bf0d4a1c1c65288850d0e00d4363815901ed1b5608889c306562d943b6864f08361b5400b82350d4e1b5c3d481e5036d1b563b785a113860cac32784df0eda16f44ca81a90cc227b414d82a101461e9c45f8b81177e1fc436a886a8f4f0a642388c8109260f0c254851b0b420c9c14487a88edf270c195864f0eda106c5b281110e121f4c66286e786d6276236ac2cd15a106a606889ed13861b5446e88ed117e1b9c3b781a910d51dbe2d08afa8dcf191c371c3df0ca11b564f686d5117a23842d0816511be2bec43482cd12ea238c0d9870a8dab270c1958c988c87190c24982c91689044641b86d5107e044442989ed0dc61b9c4ba470795ca169c176828909521c1a373c1b300b2015c02a8043007e0104425870b16391b8e371885b0ede1ea457284a90dcd1dbe4d986e7859a209a371c6231a422b3c41382d710550446021803f00ae01640208055161a1b5441f89ed13860cac088884308e21db432785bd09be1b9c24b83b5059e1b8c31646e781460a840d987808223270c088876c8dc71e1451c8c2482231f9c02187a700821c2419585bf0ede1b8c088867e8dab270c328847d09ce210c36a80d110a51b56373832b09ce270c3b685bd0c4e210c4f689a10daa02ac15081b3109600c45e485948dab270c3b6805700aa00fc38486d50d8e1b9408a820d1cf11b5602089ed06561b540db82cf05351b9e4e184e7097a1db402b8055007e1c244f6832b05b20dac14e8b71141602ac08a86c90dce0832209c419082e194a1f5c035179a0fac20a84130ca5149e028804d0a4d13f657288ca844b026427e890680d7169c112806a83371b4c173819a8d732024033469b824e0c8227ec0990d3613f43f289128d3702640188abb0da5020e1da808289fb026440684df0d36244427e88a51c12347c474862d0efe268467b44fd81321a6c27e89108d370264369821901a113f634d8299013229ec27e88e904322afc6f944fd81320a6434d8a7b11fe191c40684df0fc6208c23e86b90c5a2f9c45c877f0efa1e1c4d08a1f0ebe2a9427e893900060ddc5b6852b0abe363c6308a5d173129ee40684df0132384428082870bae184430c8b350aea18b43bf89c314f618147288002957f347c2858d4b0bae0cec4b583c1070608ec0938aab85260c8210ccd1f0a160862406c099155622945578de7059a244443b88cb0b4a203455ec47d01a12aee2d28030955f1b4c44782d912212aae164809915562abc0e486d3111e0b4c4884aaf856e00743c04aab8592026455589110da6169438a863e955705443138aab0396014c217842b00621632555c1510dc21e02554c2d3111d1f9604c87e4954b02644864aa3938633d2546ca8d0f012a664c7831109a915562aa864f12251aae0348153029e1aac20180a094f729ec45c4a95801a296a548c247029e014a546c1bd038e014c08e830a83ef07dc3324a8b872e2a1c43746ed8d6201c460446d3911e1b4c43b8a6f11b51b4e36986ed11952a0e1e089428da7236c3698a8191fe00b448988e910b61f8c06888f51952289c3a046fb818e1bea4d1c9a3179929ee32888a48da729ec36988a5120e29fe2d08d488da7236c4478a6f10ee1b4c6c14a7b91b6223c2558a6f10ed29e605d849294df0f540ec8a6b181e1d22534c1910a65) (ReplayFast.packedGroup 6 0x34452382c90bc2028c0148025004e29c43f7415f81a202644118225101e14c4128874913b61c143cf881705ae1fbc4fc83650132208c014802700562d3c50e87f702be012216bc4a9108a1ffa128c0991046203c298802700561282112c813044a168440d4225844a204c2d182d30fe5089631787350d39083625d82ff0cd107de034811d014104b61c3889a814b087c10b8121022e0fe4029407d8b8625dc01689030cae262409689ab0b460da203cc98701ba295a03bc049124a1e7c3ce86ff014a0bda021c0d103ed004e01f8013004a24ca01fc03f10a601e442180d1008612941124043807e214c03c884301a212f403b882b108e010c74c8759132e29f42f1846f106d01e6128807900fa083442380430ac5083612880eb041a215c01f885300ee20ac0b3885b0a760894252883f107600ec27383d51442212c05885df105d089601f822510a5094601f885300ee20ac4138251011e211a128c03f10a6209c12880d1108620fc106885709ce01e44da883a84a300fc42984a9044b01dc4158ae5106d083601f8224838b144461140f394822c242f88a4c807f00fc41d407b802e26b202cc66d0b0e155202bc11b00a5015630d84a71aa203143cd403f807e0f5410640438a5a14c425e404183d6071201fc837007e0b3c417403f84a2211c03b882b007e198425e80430082215a021c34f01e6283a020c4e500f618a201fc85b04a2211c01f8757106500fe03b882b00b2015c02a8043007e01045258b0c84a30b2403b882b059e0b544178827106e06641448367027a0d941928d43069e0ce4236885704a2216c12c857f0a5605fc51e848b0715096626f842f150a2ada128c46d10aa0df42bc80030afe10bc57a423585121df44cb866706ca28444f88191070a2404115c5a3140107ae69181bb018107160638d23038a354203dc7870ebe393203bc1eb10a601ec03b82d303b225fc0f741eb90760764115807b00ee302c391884f0d321c2c0d981ea8457015402b804100b200fc0218b0c844b00b4429420d80ee01f44c083e883533a042a484d6833b005c16c89ac833706442ba8084827b0b84722413785be2832054c907005a244c08a86d30b4a23a446d80a91a3621dc09b8b290e2a034445283d511ea02c4535893d192d04de61f86d2825f16342c783c3037a071c31d8052822b02a425286d3120e16940f6819b148d043e0de81c70fd502a636980a909f902b624a88190c0d02a605484a900761b4c46582ed05121dec2378271040d02a654088da80b71b842eb8eb6802f0cac4e189ed0e12062c09e801700b6208c0568aaf053a043c23181330152194c1818e7904b21a1c372820c8223264c4d7410f814a062c02d8911015a27b4195813d111e2f1c00b811113861db4327841b198902b605681e504a102b60c5805b014a24444f689c306560a643278de708c5016e08780ad13860cac02d864f13da0a645c581a905ad043e4e1832b014a016c32789ed03ca09446698462815b0294463805b8602016c09e80170222270c195876d0c9e08d420d8cc5014a1c244f6832b0c8e0a6417e812f09ea04dc23188fb06060b240cc83650339016e4e1805b0eda02b43d481e50656193c20d813d002e04444f682cf08c60892056c9c3014a016c3b6832b0c9e106c09e80170316044447d8b65044a0a640f2816080b702941808873059a0c04052887313da0cac61580ad103604f400b81110e120dac5b8822b125e270c19580a5027a043c18089ed10e602b4615870916460dac5b883d30ca613a41f586c70dca045402d8c1c87d7206c00b868687a706cc2de858f12050c064f689c30656193c0d482cf05af118c128c111027a005c4e1832b0c9e1db420d8224835304f44e1876d046a0cac327841b002e04444f68250821f157409e8017022227b44e1832b021e1db4327841b046a06a4128c2d908c633120d4c0a504a206a4018886a835304f400b81a884a30cac4ac8300821f0294439810f1116168c481410f814a04f401888f1022227b44e1832b05ae02b461584eb11ae104c27480350ca61054207810f07a614fc2f284490e320f92087c0a5027a00c44f6832b138623c408882d7015a30ac27581b5002e206c34386e50e121d4c087867f0e5a1a0c46b8035082615744968775084a2dc412881ef0dbe262c1f544eb9036005c61b4301827a270c3b682350656193c20d8017022227b416d80ad0c5613ec1b5869285430664722846b166a185c59c801d195504f64f6832b0542005408889c30eda193c20d813d198a27b4195829b059e270c052870913b2062c1b5891084170e142da41a993860cac32784eb0eda106c08882248317270c3b685bd0316270c195876d0b7a1c2432888c50b6a082c0d48b49060106a6195810d13861db42de80a5118e19443278099118a16cc323894b09be152c2a68e25181203040d446518bd623122aac4c30be2207c655454f9a660302212c81b0fb6248a205c67b0f5627542358287072a30a42bf43978cee19d41bd85788317062c480810d01320294389870913da0cac2f585b307da102c33b8e9713ae0e5c30d852b0a96255c14082c9181215a42b58a43053a12441758a490972139c470440b86ca2dc410585b4872f17ac74b89d7129e21520c5c0a513da0cac14c818b03660a6c1cb82cf1211062e086818b06fa)))) (q (q (ReplayFast.packedGroup 6 0x2b941b5804904d20cbc3a4833506bf0b9c46a433591320f2c44a432f894a2b9431180a906d60124134828b113e1c142528ae5136604ec2d08a4705920cbc4338ac310fd0cbe2528ae50c4602a41b5804904d226cc173c8890ee621c2134c28b0276168401180270b821c2c3d18268851704ec252861b0f120f4a09dc8d305160b9c09d832994de21ba173c28b110e169c1738a468517289425288c315ca0a2a180c8d910ea1dcc45142c581b60b44162403f807e3312157c03f144d009601285e884cb009401f8264808b00fc0224285804a119a057c025007e02ba01cc025007e00e213ec03f0909003e012803f001d09de01f83d6849b00fc4a94249804a2e62121c03f066908fe0128276847300fc692421b804a00fc574420f804a31220fbc025007e2e4a0e0c0250e4106fe012803f124506e6012871c8003009400041b1804a1a220d4c0250d0d05ce012867e82df009401f892082d3009401f86ae823b00fc01286ac80bf009401f805e817f00fc3464093807e1a8a044c03f0d0901ae01f869e805f009421e402381a2187430d806b070e178464d84a5011235ac671802f0046092c124823f0636326c48c826f0792049c7038d9d06ea2312017c0d100d6326c1c380891ad612942f0802f0eaa2312044c06b01a2129464d83870112170435b8a9307861c2c097849f0f4606a2044c0d1094a022404785a7148e0b9c3d8408981a2129464d808902de04245f9408981a2326c1c3861b094a1ec45fc878906be0e145b3407788862302035c06b00ee175c0358b4d00ee01ac3c0824100a21614193407780ee01ac06886230c36347c0498781011216146b583c30782014c291811d023e046424981bd0c7206e40b4838b0e3d024e0358077017e034468f802d0c3616f40498d6b0786008c0298639023e05cc3c18a9882e7188c054804906d6042c6ed871f11921b0444f40938b7a01ac03b80bf01a2347c01686230c3a186c6408491014618d431c84a90b22083c3a1881109b617340018423080e05fc0b98a91001a048c1d180491192146c0498892817f034468f861b017e06c426d8d6b0846377a0d8c0d11a3e186c01186350c720ca40d8824d1902312c0488a99166613520d8c61d0786162c66c40bf81a21e040e180890b0a35ac1e0811d0f15022630d8d010b1901de03580d10c3a186c2e0878100ee347c1ae8c9f15320fec02980890192070c0fb811d07660c2a044c0d100d6186c2e080771a3e327c54c83fb06ba1e0405f80530c4607345118d41023e20f4598407780d617043c086230c3a071c0e5823b0382091c498869b144501ae06886230c3a186c48080890bda0f6c03b80510b8e032c0358a991cba16e473a80491a1608f411c81b1007a05843e082b5197611fc03341b18b4e1862035c90101120e142f1802d0c4602a430e861b0b6201ac092832306420d940bf832509ae137c55b890480d7240404485b117f2100c2f6807700a2032c2e385ef0bc600b406886230152186c02489250f3a270c1218491092a137c0358161040e086a035c0d10c3a019c0df81b103c20b9c03542438c46187431a86390c320a141208243055e058203bc90101120e142f1802d01a2188c054861d1a3e0d7c1fd8bf90b620cbc02983fd049a03146bd852b009201dc40a889507b21e7a044c90101a2186c13e83e51a3e022454c84d50b6610b418086f2811324041f28d7701a2347c31180a904fa01241b5802d0c361b0c5fc832f0ff20934062863502c2022430782070a5616f44648e3d14790f962e387a50b6a1b0c707427d81a2187430d827d01c21f246bb811f09b625340a7832e87b3276c5bc886e840f11bc57282ed051217bc1034301801a32f205fc61d0c362a340e381bd0766134402980bf014109a62c683c3078206a42c784a50c46187430d8269052a30a43cd84931af6052418042958c46187412382410a520c6c1ba85f88353186c52d85b5070e0e140d4838305290426084838487a71684195c6e10f150c0e05484cf10fa07644c24301844e156c2be41298b42370408481670602089c2ad8128860315d40a6849b1a6a014a094c5a11b820424322802d044e160400185fd04da16342c781290a4e15041ec41298366059c26f82c90bc6187461482470a5213c4024818f111a1314094418f859224744494109895600f4084802d02ce01bc134818f06060c0431b832b0b0215f42fe838711861c2c2c687a3181216e21c3c4ff01a10cae31284ab007a04240c7861d0a9205fc0be81790206132428f88c28603063c255810706021912181c18f09560ba46c18107060318040be858085ff0ce423c42d799c2108454a4291807e00941878290857316ec229883484a30ce4629418d81320b8419c828d137e0de4128871f031a002c00480b90561094619c8928844b00941308af90d9d08060068bd282bf14ec40a40f9994a0ae4651402b83920b7c14485a3065208241008029182e332c01d80f90d6500a62d181c9069a25aa013c5c11bba183c2358c090b6500960af880b044a00a401280270056094440d82d709461d1451c87690b3e204c2f188170b8216341da860f08be0f9440142f7807e139459f864f097212ec11b840f026a331216bc53b0a5a02a40b3880e82bf057c40d82519006009c314877d143e2b820afc22502be094457d87fe84a3) (ReplayFast.packedGroup 6 0x188c0118001170202a402281d501020376254886710da1ebc0ad40818c46008c0b980a90f7205640008b810c4e077404086db01be03740ae879d13861c4c325864f097206a41998331081e024a040c159000205cc0ee804502120b2c04088f9040e2212040c623015205940248623004600045c080a901ce1d043ce80810945039e311802300022e04054861d13861c4c32784bb064a042c63f831d0f3e0d9437f89db01cd04260ac8623004600045c080a902e6077414c861d03ca059402481f9138627b43898b65167e193c2ee8dff097612e4207832500d6042c63f831d0f3e0d9408441f98dfa1d043ce82c30946167453e41e582b205cc0ee80010f9e188c0118b8111a20f542518741138627b4389864b0c9e03bc25c840f066600fa0eec1d5008a05cc01180010c36137c41084e50926124443680c511ee170454983c314b602ec10a805283ab05640b98623004600045c080a901b60b3424e819f0e921c142cc82c283630b340758ad917ea06b63a0819593861c4c17b415b89ca056c3a089db13861d743cf864f0bba0a120adc4e507a232840ad81950f3a1e844e1875f16ca17742718bdc832b03740aec261037d01160ac81730c46008c016800107be011203cc75d044901165c080a9032a1ee402288df1d3a23344ed89b7140e1e7c57c815d06e20702022c0250f9e10440228740804b01e43dc8025139a00bc0d48b1b04c205a20cac0a901d6323c2578ae5027505ce0ac8623004600b40008b81015223ac479817307be23744a288ef004a12041da8ddd11d905ce011800102b2188c5c088cf07aa23b42d08bbf10d600ec3b98b4f1372220a0acc0230c3a056444c817303ba0f4c4764173805a008c0ac88f3000223ac3118b8101522374087874113b626844e1821a82b30564311802300022e040548173032a19943cf89db082106561718623004600045c080a90c3a178c47c841113b61e7c6c88669067203846a383651cb6277c1d181490a4602441fc8b6682e7188c011802d00022e0405481730cca1e7c3ce89db14ba2b6446c87c310ce04140c7c2af119905ce1718623004600b40008b810152178c0b988d911aa13940c7875b0f3a28d44fc804906ca0ce41e3418f89ca188c01180011702270c38984b907da15642d9417385c6188c0118001170202a430e8a5d140e1d041b2836b0e2601244938251141a0ce4085871f063612fc0d3823b04460fb45b341598c46008c0168001170202a430e88a31136139444a8a5d140e1d044ed836b0e261e7c02484b914fa31fc1f6889f0bc60cf45b3410f94ba233a084c9db0dfe05cc06e80e7858e128a030c1b10d9101763ee85a50b55000601680230c4602a40c7800103ca017401e81ad0602023c073806109ce0752073c8cf1062219a047c89514de2182030c623004600040f2803d035a02a402e808f03b2039c433806107aa0b9c2d083dd0bc6009a073c0230c4602a46478a6f119d023e0f280e680bb00040f281588003063c0848023021e188c05480010e7e239c44b8881006e233402483d503f206aa000c18f0212008c08780011106226417688cf07aa033c42085a515f600ec435820514d606cc3a089ed0f5900060c78623021202a400088a3112a21e429d84e707aa2b941cf8635113a0ed42c685c1113d000631180a90002236443f84e7191e023c43340018c4602a429d818f0212043c52e874113da0004482890b111a17042d2858f15f606cc32a400193422704389853b09ce005c64b8d0700f202cc00081b10e521b2402e418f821e065401e81ad031e008c10486b50e822684120888d12a222242408269110d09060ca803d035a063c01182090d6a1d044d087490e0a0904435886710ea21c42738329090209a61da8ddc8483076406d82d1058508263118195007a06b401180a901cf14ec07388cf03ab29bc43541ad93fa04220d2c74f0f261e7c25d84b9102a09f20cac10915ca042431a84ab00760b8c144877b0412069466581e3052e298a0c7c10f0c3a056469588e082b3043c084803d13fa04ea094c17300d50426094887d117604245378864827722044348a6f119904a609488c2825f00b446c41298212008c08786230152187469588bf10ca22f4449853b191e1ce426f894b118a0c9437a4109811e12ac08482e917c61912084c8c302121c2c46241098956168432282c9005a043c30e87a3021216f42e085d502522a4405181ad0642242c70d8ba7112504262d0810f0b1a04241208859039a11b400683c482531e8c0d984ab0b421914016803d0c3a170437085d7032a073408180e902fa35cc2be804909be063c48541098b4228043d184ab0c8a0b2408786230b1a18441e285e3021200340e682950605043e011861b094a04ec2d0828b04d2043c047805b00aa16342c783830782090405d86110252124a087c269051604ec2d08a47059200b425280230c4602a430e861b0076370409785c10dc21454249810f029e05242c1857d08d6182c2ad82030576075402484cf057e242c37e870302b21a9419a426985161294011862313662b94197838703b209a4430889507aa31e2134c623004604ec14589b3094a2b940168301065e0e1c2d08a470592251c37e8159009209a41af438781ce21e442f887f147e2a745bc430186022232197c6230152008c14589b3094a)) (q (ReplayFast.packedGroup 6 0x2a4128886511820a64313852f01cd02be03f8175118501fe01388bc8087227c0588870804f02bc23e807f02ce02a400080d10476139c08980470b4233e402185e3004e2312089c47d015e01fc068823b09ce00040f48b0f02ce02a4461898305c627bc09a85bd1202044c3a787930f3e326419281a3100a07840e78b11009214ec10641a380a20a1c4f881a306ca25e430a41e1819a0c940b380a90f8a361c024819702a208341d4852b0871068e2bb846d1769044e03f8167022602a209acced0f26044e4ed8a8a819f05442c140af80fe00040d18113157a08ec2738135015e1e4c39b889d0d0221ba057c07f157a08ec6768c99046e04d40d180cf113a33d43e988d310de221c01f80af083210544d141a3826a230a0b1c0010ce504d655e823b09ce01fc0b380a9000207b4255853b0d6a1d044ed89c30e261e7c64c81350c95044e2558b9e81f7077c0f0826f04e22df2053c3ed19c1021e51485eb0002021c07d81a280ff044c053847d0002058c42485a100fd058e48081290226029c04c82e709de11f40008647145217ac33b817f0346114c0b185bd0b8e171410486f3055607920b1ca2908a617ac2d94133847e07ba053c0a70226026411d82e7000222744698ca90e82230c08680491a2a2402053c2e7014e04a40898099047613bc0b18c7d002a04ca0b1c1130b4228dc45d413399520abc3a040a78252044c04c823b05ce13bc09981630f6e2a1c3f6874113421c4c24184810972029c20682cb03f221e45378248859722740b1c1330252044c04c823b05ce2a6c5c4413388fa044c165886e822711f417681130f3e1cdc3ce82e709de120405489c30a5e1c4c00c82f682270b9c25a830308fa13bc000816309020ed46ee88c5008e0bc417783568117022c099811282c702a429784ef0e661cdc38687930c96193c09ac237097604d42de84b9081e0fb4334866504c2058c2f184410b662c72181cabd04760b9c054852f09de0c2c3ce89c30e26192c32784b90976103c09a823706050c2e17380a90a5e13bc33285e306161ccc39b870d0f2612e43258d0312010c2e17384ef015214bc5af826111a6341c29a816f0e4a1cac1f784b90f2e1aa42df8795046e193a181c7d3007d0c064cb870d18fd0bc60008bda85cf230417382ef00022f6c47b42e791820b9c44d8001008e23da173c2e708fa0bb6068823a85cf21b40588c9711ee1cf437c87ad03661c2c47c42cb895e2122163c02d05290afe090831c852b0a544824297945a2ee214ac8c90002168456789830c7e0bbc18041f5851e33ea094c29501cb01dc29580e5025202a2095c001159d04a609480490cc22e0403b80010a5607d44c18762825319845c080010a5604ac06840ab815602cc094429591f214c429680a9013208ea095c02308e2350402583850b8e085c721812b0b6e1a6c361895a816b0df405a428b807218ba142c2e1072509fe51989d684fb1854235846d14d2000a134c5a704a108ee11d88ec84a30004178843e848300042d281bd8b82163c2c681bd07820a4c4b1423b917e189c47880010482011c11d424180020bbc5ed423b9132233c47880011396220c3b9886a80bb10d402e422586c20a4a10dc28d16b9083e038806d0621082623d8556840f222c4398a6f11ad0816389874083f30bb413f41eb90d614b443641e5851a259c65b8cae83bb0004146821f12c506a60d483ee83ab030424b41d185ca2eaa0dac0c70df6334406041b18c3e07aa0d4c72502dd069606382e503920aca0adc3c302b505d600084a503d905ce69b80c082d3342c2c94165818a05520aec09d12d9056e2ea859482b306d41988cb080df06ec09b4031996e2172011c031004611c459e8403131e347c10b8e5d0496315a018c8c5006201bc480412392120b3c44f406f86ee008c09284710806263c5f48d1f042e07ca011c29308e201bc011862080df11c4149862101321892018c12500de11c40ad815900620a4c61c83231a3e0c2c4c7817d0246101c0e88423034e1e02091c125063a30e41fd8b310d56014a018c0310b8224c41ae82171a3d00c61e0800d02b60564092806d02460a34018830b001a01b42388d1f0446263c24b8c5707ee34b40a78d2f06c5056e092806d08e2008c025815b1a3e0c2c4c7815d092e250c1fb840300a6088c0a78c5682bb11c4541415b804611c454185a11a9505660bf812506160564018812502fe0c2c0bd84710b0a384c1e085c105260e0c0504159824a05fc52c830b091e00c60188d4a821301a409384da81bf00bc33440ad91f605d4296809911e102065c18b75111501160e18c2c804b1df449582d30072083c5b08168800300b402288c9008a000446080ad01d60004311802d008a008c5c080a90f7e22fc2a88081117a00940d289db195222ea040c023008a22fc3df80ad01d600043118b8101520204449815b1175020605684a9005a0004011861d0c360202056c0010c46011401688c900462e0431380df117e02b446080e78362224a06fc04510c902b614c80010c46011401180a901b622fc4608ca113b61e7c2604081988e031c0568dca808b188c011802d00022e040ac829902e6011447e808101be21d4262803b060226e451840df89520f7c47384c5073e24141da8ddd12150206016804502b20a64482869715ca0c02022c17302b2) (q (ReplayFast.packedGroup 6 0x8244ae88f48413024c05281bf11e600a42f1823b15de23c20dfc5fd0bfe17644ff89ab0a32065c1d2857f02ff09cc0bf845b0005050e01480a50b7a08ec55a88f0814b029447640f793d6197a05fc2890455029647780930bc608ec47880f711321f2c60885eb070a23cc47a8191005218ac577877f0a56270c00b88ad06ee18142bf84df0c9e0c941998331017e0e9459b84090c060a1c0a1858e812703dc44c8093014a23cc0df88ed01ce23bc2e081f10efe005c4568b370b6a16cc3d18057063a0a4c48d8592837f029447980f7113206fc2368d2f03f322b400b877f03e300a415e41bf814a23cc014823b11e203dc44c81bf0b7a23b4370833d0fb222b20dfc325014a23cc014823b11e218541cd862b0b2e1df426f8a1f0afe043e295810e814b293c4764057843a085c052800307ea2b5c02b419d847626ec478411188521c42049c23b11e203dc44c82cf01ee226411d88f1033a23cc049846b026a01ec4564093847623c408888f5033a23cc049836501ee226430a85bd156a18ac26f877d132e24ac334852b0afe39ec0cc87f0833b024c0ce81f90c2906761b2819d08da26aa0cec9c901ee226411d88f10c5e1df449589471106044c104413586ea11da088c09306f20df41bd8579115a000c088846b13aa185c09a899b0cb5044611d88f101ee2264479818b1359024e049826701ee226411d88f1051211ac306860b1106000c536837711e6067445640938126099c2bc852b06ca23d43348999037d024e1448883050e0e541c8823b11e203dc44c85810afe0d4461488f311ba04440498bac82230d941bc88ad002e1bf44a340f785b600a411d88f101ee23d4088888303b218ac3bf877d138624ac50f8ab103e214ac2bc85f305020bb409e822f950e21aa0f8ce9711dd04fe235846d0006350c261837b050239ca088c02b11d903de16d8029047623c44be823b11e20b6c07b85e3124a22b4332852b0052044409f8ab50322181454741e585120b7c1d0411181ee178c49288ad067208ec47882db0cce0d94014862b03ca220c09f8111032221ac17083a283cb0b7c11a4111847623c416d80290c561e1451c86950efa03dc2f1866706e2199458d8111119d04fe1c288ee822300d460682e3046208fa07bc2db005208ec47882990f9618ac3bf877d0f0e270c35f82e705da04f443581e505fa08bc22f88cf007608344418035022204fc2de827d1542060c3f880f6827f18ac3c286950efe270c55a864d082e04fc121823303e108be30a88ed0b8223ba0f8c22f03e10bb61928d430c9a11b42de861485cf08ec47882db005218ac3e5828904ca220a171c23b11e203ac0f880db03ca06cc4f4828d06721b7216dca1711e50b2e015888283cb24ac11d81e511e1086611d88f1005218b44f386470f9623ac1ef81b88107066425381c51572350c507803c8053020c10c823b11e20b5416988bf10d6220c0cc8a0f005223b211ac5e30469020e11d88f101060b4c44141a589de271a041c2190c8e069446e83df11da072445f81bf0efe26844e1864f0c960c942de8c170106164a0d2c23b043223c416a886b034a23b210cc89904760b3c47841e7851239120dfc23b0c5223c20a1c299039a22fc1448aa10a662cd400140938efe27b44e180ef047623c447a877d132e24ac3ea89bb0efe270c67a847d0f9606fc45f81430f9608ec47888f50432220c3be899712561f544dd877f138633d429a89e103ce23ac1b2809306ce21aa0a1c7cb047623c447a877d132e24ac3ea89bb0efe270c67a87850ed203d60a180f484331df44cb892b0faa26ec3bf89c319ea1e143b4847d02b207640a181bf82de08645f381be857b08ec31688f0817f02fc01f870f156a0cda155c62d0efa1f4407a41e7857a278407ac11d133a01aa049c62d0f0e1afc3bf89ed01621eb44d480f503ce024a14ec02306ba0a4c09383230b9a0874001428393ce068c03c426f813a1112128c5bd0b960e640648c4283731d743c9879f15f2157c325864f0372105411c424993861c4c6824241883200fa10cc21909d2139c3e3808884331f2c46e84f70111024e27c84f713da0a7c14e83311802024a106c46b08da298c6a18a0f02e2065c3188282841321ac16d81f914be1dfc46e89ed154e23b40d98a1883f3170c47741e990e622d447288f111420b3463241e590d622b416a8df883c30dec1be8003071e007457a41db850e14ca0d6c0c312d5068e3c3875f0efa265c4bd413599b62c52099c9a111c6120424183b70155044e1448e46821b05640ec813281cf168c144839d19c9004e07380af015222ec01388bd00260f5409484a910ca2de443289db0f3e19942cc8b4e81cf009c45e8013015e12a445d88c10532000404c823b19521d04461810d0b42012431f82f304822312009c0131092230a009c8bb0f7e02bc46080a9002608ec29781ad1951004e0098027117a11c4069c0af01521ea40248027117a0a6446180010b4212ca009c8bb004e22f405788c1053200042d38a7304a202a4432851b01ce08ec23880d309be13cc27a84930252028c1ea843b16f2036c5a78a890dde1aec4ed81db06e6190c07a879f0662281400940d3804e22f42d38a7301ce08ec23888c301a6086424840d3804e22f423880af01520a6400083c10252250c06940e7804e22f405785a714e6) (ReplayFast.packedGroup 6 0x37425489150aa62e3414a80e501520c64003821d077a12241d683ab1236014c56781550312000c22e845f0c160e8416486b500ca1d244ed87050eba0b0c1d88dae81bb2e3400080fd077a246c06e80530926053431e8609074903f624887fd085e10842d940dd80020ef448d8053196a182431e40d78002129461486d9175212442498d111236182465a40958002006c5be896280cb129406d80dd10c1008e10e82170046350468f800308a61734084831919f9013e00d8b7d0002013c0328d6d0525019640481270645013e00d8b7d0002013c032880901220c8a032c065009e006c5be80c1051a0a4c2dd83ad092212a46888743098d0196027801b000232fc04a80530b6a092c2e8831b063e0a54292828d0e862ea4057404f80ca013c04ac42f084216da027c01b00ca32fc027406580362df40608001092e2a0c0fd404f81c2014a00dc00100360c544b1800100360c544048317009611c4533804f14b603f4000804b00ca0de423880a90036299c18a8135028e052c0868809062e042c4b382b907da112c10c8b81097e1c4c3ce8d4680cb006c18b8001009611c418a880902ee058c41a82b91452369200dc0650036025410f87c503ba2a5441c8135005a035a0eec0950f8a077419e871683bb02543e289370b7a0c9410f800d00ca0d940ee822b1b7a17d415c8a2884570a540728a3d0151077604a8065043e00340b38da501fa20d20bfc21f003a0b5a04ac02d012a006c0b8c2950026224a04ac0c10002250c09a800110120ffc18985ed0b75006e000828d1012006c19c8e5b0f8a02541f3401b80ca001c00d829500020d940bf80c103ba1f141928cb7068629942f18d5702c605c41c080a90cce1e744e1871303f20b5c670814307da107410c80e50972139447b4219894a15ea0fcc547052905fe000813082c715cc64a40658002026423880230096058c1c4806504d603fc65b83fb17d1058e238813509a6100468f84dd02fe111a032c00108e2012c011809906ca36941c48c9500ca296426d840303f2086425281628433008c1884065813202a41a3829509be13fc68f8e4300ca0c94327878d132e04a433441f9818212a453c41f1967e23020d7c027058d069624883cd092d067602488b4831702a448841698112119208dc5c10b6a16cc3618d6682230eec2d1825c821f343c28e410d835e0302065c65d0b6a085c58b40ab92be16ca052c5eb0b861964696834912be2d9a014c5eb0cf6185422781110195001e45f802911e6029400388ee814b23b401488f31ac223bc2e489891356257c21581688127168c4164029834a22640fc88ed012623ac08788f5033a14dc11d80ab11ba07c43be8997119e14d40d288990efe270c5b287870ebe1e143b48695005223c43e589f30432199c1b2810d1106168c477818b0b822c841e083c30526029408d87e8821b05bc0ec8159021a167c04483e1006a13cc0e08564843308ec47880930bc6198c72588ef1106170414485a3041316cc3618612833b024c08781f10efa265c46788f511d614d40d288990efe270c5b287870ebe24ac4f680290f9609845cb819d02de03bc044410f847623c4014862d0efa287c1bc88ef021e3a5a055c209047623c404988eb034a2264014862d0efe13bc4e187cb0c9e0cc40554209847623c4014809311d618b43bf89c3134213bc32581d588321202055c9a10156120a0d2c1a5041223cc11d88f1005218b43be8a1f11de08641bc8e97031a14ac11741a5915a06940ea88f4834b22b411d88f1041223cc04988eb005218b43bf89c3156626843e5822b11ba0f7c0d284810c960cb4120422b8456187410488f3047623c4014862d0efa24ac477818b0466364c43587f112920b0c1b281d903ca220a119c5eb069a350c1a589350e2e04442b3422b84560862118c339051a0ad415882df039d075610488f3047623c4014862d0efa24ac00281d4843323d410488f3047623c4014862d0efa287c4cb8299012623ac5c08a35043222b4748822e84570824479823b11e200a4316877d125623bc3e585eb0cee0d943d58433049908260df88ee83ab0b2c47641bf869e2da20d7c8ef0317075411d88f111e600a431688f3037e06bc476818b041222b20c5c77d12561dfc014823b11e206fc0d783650316226472582c1051e070c4418d230fe108261bc88be837f06bc1b288f50412087c0df88f303e21df44cb86670bc616d42e088ec837f23d40d78365012606fc3be899704562e44334422b847600341048625128506fe11d88f1037e18ba104c8ad041223b20d7c8ed035e3a5c006823b11e20824456821f166e2cc419281450b96029416b805102862dbc1298898841323d410487cd11e5082611d88f1005226b4014823b11e2005c44c862b0efa24ac2e08a1b000a220a0bccb37166205e40a28008835f06bc04985eb0aa506be0068b7d0572069c0d7820903aa08ac2d98453080a108411d809311e600a4478861b115a18b4115877f0b66005c229889918121baa115c5bd115a08ec47888f300521f6444c825111d908260498553001a0ae40d78d310c4107565c688be837f08ec47882d505a60b3c45f886b110622641a781bb0509024e04988be828732dc1e1859303860ab40ea40a59b52296a049c093014a17f40df88f30286137c10482750e2e23ba104c0930a56))))) (q (q (q (ReplayFast.packedGroup 6 0x41c701848d020101fe2f585c10b661b0c6b3804680bb17ac2e085b3008e0264229820f18122ec2024c5eb0b8216cc36185eb0b8216cc02e800111ae0fb40568a5d040a012202ec0470b8217ac03e8d668093000404c8007015a243c5bf84b8808f170470a402d85260afa013c5b500ae16ca00dc27f01e5004e2f980028003006c009802700fe04140008b0f008e21bc5378886804f006c0098001005a011c14a802711c1004e00d80130092000402e809901a22b3c043817502c1021e00d805d013203440008acf00260124047808709fe0582047c01b00ba03440008acf0132004c02484a502c1021e02e80d108e2004c0db405d835e021c2ae808f112e004c024807f171e29743a0801711c6238402e8294811f00b404386270136062c00d8d21052a0004567800700fe004c0248ca90e82005c04788788137021c03f801318ee0122043c087014e026c44f40a791f2021e0d780070036004c024808702ce02a404d8897134a14ec252886115ca0dac2e783868137001c0b380a90026012416380170e820f2c03f4087835e01fc00d80130092237c44d8b8d052a04a400b874114b901fe03f88cd004e04ba03fc01b00260124000807f11a2059c1638ba914aa1294054864110ce22541b582c9002e33a203fc01b00022ea403f887f10ce036c1688087000e32843a487051581021e009804901320a5c08a407f8256006e00d88bb07aa021c449404f8132001a00dc8c500360004587809b025201fc0548013099e17dc54b804e812b0a9c35c407f80020ba448f802d00fe0a52043c09b00260124016829500ee005c0d5404f802601244a38bd71771006e0b380870027004c00d8889005a0a54013801b11c6013c00d8001175221c404a801b1455004e163809500022b3c00940958036013c44f80010036011c480404f80362312019c1a7086d006e04a801b0066013c1638027000207b4255813a812b00cc1638027003600dc057404f858e009c00d88e08067006c0168295004e23840168295004e006c01980370002170404a80a9009e178c2da8d19042e011c0e6870a812b00cc0008d14809f00b414a8027003603442b886650f3a270c38980270ae2237c3e382f7000d00ce0168295004e006c45e4023917a1384460401b868e00cc072802308e2043400d80c116622cdc085832502f2013c2f180010cf202a4332879d13861c4c0fc80a7097d00ce00d802301822cc42388b37028a00240b6817f02f2370a011c04f0002012c019802302420e12011c033003600044048319012a16e41d68023197e1c9a011c0330002202418c80950b720eb41fc804b00460a3406281a5068e1492062c0330002202418c80950b720eb414684a5092a031468840958e2e013c0198117070900ce000804b009e006c4a18809051a00cc2d6831f0496007404a83bd0782014c0f981d3029e17bc2ff85fb0926078c31f82f503fd025624b8491029e0f32019c00112862024025803301ae025424a8497068e12940694095877a025402940d38002008c404804f091214941fc80d281af0004025801b1286008c0198809051a344425480c5068e035c10b8053077a24ec0008ba91185035e18f85b912de0eb42484023804624c2062c0011752026e05782c68067000400d804f009600cc0a78151018a052418f829d013608742d880dd091a035c07e800300020e3436c40fd88b611442bd40dd8002013c4a1880901a7089422c83da8067000400d804f128600cc1d685b1197e125a019c04f0bd6000400d804f1286034c254809b094a012c2dc8023000e20241868e890bc602a42a98b81006619740aa829503060e140c4866501ba1e82019c489029a08940c084590065034e000804b0036013c2dc8023009a124c614814d01a6035e2f5855303020e12069c007009e03542f585e3033e02a204ac293075a3972032c5b312360fe43fc8052809f013c04a8319061a0a4c000801b16fa008c10e8217018201942d9891b07f20ffc02980330ff21294254809b1282154c0c0814d0292125a032c06501ae0f6a032c04f043a035c01985af0b7a019404a8319061a0a4c146800100362df4011821706c20ef4029802d052a03f4244814d0ce603040008269007a1fd40be867d01a6224a07ec0fd030e059207ec007000219cc252848d01ca05540c181f10f2a03763af89f51181035e06b8065012a0a4c146804f042e006c5be80c101ba0eac24b8b1702e1037606b804f0b5e019404a8319061a0a34000801b16fa008c10b80c1058e03f44a080dc81fb00042528d510ce5037605480070b7a154c22e81f108be1e543af83b11181035e016804f0b5e019404a8293051a000400d8b7d00460a542de800716ce0544062814901ae00041b0848d0ce5035e00083cf08ae113433e821901522cbc5a581f080cb013c04a8319061a0a4c146800100362df4011821d042e03045c68915052a035c072855301ba12a404d80651a2205240c0800307fe16cc2de85c1100203f2032c001012a006c5be80c1009e085c0118293061a0a3406b80dd0952026c48a8553063208740328497021216cc1fc83ff00a60a8c019410980362df40608065092e137c0008095009e085c0118293061a0a3406b80dd09522e3414a80e50b7a03f634886b480cb006c5be80c1009e085c0008023012a0a4c186828d01ae) (ReplayFast.packedGroup 6 0xac404380ce8207065c1ca873a81ef053c0f88d43050e171c0cd83a881bb04bc2dc407583ea0ac4060807501390206013892680f3047c11a8b6b024d0006040810700f2168c000407981ba01e40278189011e02b408185e30cca30543cf400181aa084c04080dd0512184c36185b30001037603c8189042607f404080d50592079c06e81f1029a091c11e809f0b72380c641804681bb0354040821301ba096c08340dd83120354164808103fa079c0cc8079009e0d9c07b809900ca03e4697819d002e1e746ed83650426040c2f182730cd6000c2958177183615fc06e86011c06163402340f9829e35c40f1813480f3062406a8079013201f40004079831207f407582210206057c0ce823b015214ec053807913b603e40ca879c8477062410981fd0102035416481e706ce0c2409a8839013d01e63cf853b015213945af807882bf0624032822102be040a11ac13b0b65089e113827c82eb085c72e813502ea07ca119c149026908460a4818319c20842117c5b301c204bc0294189820e02042d18213010206242f18ce501a9062611780d50c521df44cb82cf030e22943338365031108be16786290efa265c0c388a514fa226a115c9970fa22c6c0b742258cca0a942af42218036027a109c213020d064e3708193067a0e8a08cc1190301086623a80688427170400040138512339459a8012842307c4034820782920554072420586760cf43cd42038efa265c29784e5050507fe09780e481ef26ac1a9833f13fe145c2368ddb1ab620a407b40e985320b6407441fd85520194166806283f704d418e41f9824e06020f8c14f02a6014a0f6c46b08aa09d46f641eb850209b430a41e9829e054c4f28b350c3204d466641e388d605542bf41e181360e8a0efc5a305120644500853283bb044c2d1828904b600ec2fc82710405057e00b879d02bd074e25c8b550ac1073e15882b5039202ba06fc0a9014e02b406f41b98b4618642fc861104e609b418f811f14a6045a0dbc3c10b1906ae0bc81aa835f14bc0dc41ab82ce014a0d3c0ff10ba00ca0d2c6590cae059c4d5419f89ce09220c4c2a906ce02020c3c01b113d03b629880ec804f34640134183809a31a2004c4b50011002e25a800a800f136c003418189ae001a093c127000d05fe283800682fb142c00341798a1e001a0bac4cb000d046608c8006823f047c0034125824a001a0b8c509000d05a61fb800682cf143400341638a92001a0aac545000d054e282800682a3140c003414f8a02001a0a6c4ff000d05262008006828f0fcc003413b8806001a097c3fb000d01a60348006825b11c4003412b884e0962094c2cf0fa9048e169828a8243191c3b840bd813a02f2014c029014d045e2d1824e81070b840414115851a0bfa086c4a70ecd0426239874c820f397c023410592ca0672081cde7031503f64d880a681d32e0c05540e589aa001a06ec4d9000d035e26e8006817b014c05e8e0103fa073a000c001024503560008dd88103000404040ad800202b2069c0010931034600086ea818b00044c840b780022ab2057c00105f502ae000888a8153000447d40a780021f6a052c001118d027e00089088137000417c40998002243a047c00111ad021e00084b080ff0004472406580022282031c00110e50176000862480af00042d4402980322bac3e3401b800200a402b801b1205015e2f585c30cb2015c05589aa80af2e8c02b80a50bd6054c1ac823d180d015e2e185eb0cb202ac1aa40498c5a1dfc3be878713ce270c3898d53143e1d7c57c85dd0972103c52e853902d2157a00dc029003623dc0148099000e241429685eb0052026400384e50132001c314877f0492241200dc0290036230a00ec0011a7a231a00dc001003a006c3d5846b0bd60e5c33880290b52183c30b82130e2e0e441ca82750f3216046148151010212c436680d5008e18bc3be8c6d143e166a00ec00100361eac23585eb072e19c414489d50e2e171c0cb82750b02078461481130961006e0148b9b0bd63a5c00d89d7129e0a0442a83a5059200745b3834d008e18bc3bf89051162005c44e40478002240a00ec5eb13ae3a5c4a7885505920a041d2854b0a56006c0148b9b072e186c04c8c0900921c5c2e285af003a0d3465a8405096e125c006804703bd012600082c905021534295809912ae18446e4813f0ad216a4248804785d6011c317877d143e1ad2023c00103d2243a014c5eb0132170402385b30052015c12d80491d2e275c229854d12ae302409f87e0809317ac0148057072e01242e085b3016e19c42058e0280af00a42f585c10b66011c04c8d6708d6302402b89cf00060e0405b4057800200a42f585c1008e359c23585b3013211b40318405003619ec4eb809f0a5615bc2b5854d0422023c03282450b4600f402b88d7121e23943458c7d040e028c0814057861e0ee43174029805201fc024c0470bd6170468c85b300ae02641bc825b137e3a5c3b282568053021c02e80490bd617042d980470132023c2d186c300521ac42c9841f1c0601fc74b8c1f1b460d9433a8b7700a618745bd862f0efa24ac50f86b503d628fc09640298b82011c13582630051023e2e0858f0dda2c82043c5eb0b8216cc02386c304f617ac2e085b30d86017402385a3007a01fc74b895708d2307c6d186150d6208841ca859301d2)) (q (ReplayFast.packedGroup 6 0x1df44cb8535111203f45af802482cb17040b2812d037e06ac093817d00a5064e3dd826510f5059629785c1137a1994013cd4706ca178c0708027039a21345b78293067a0c72069c0b101a60594452889b0ef2178c08d889e82cb034c46580d302f218b43be89970efe034c058801702ca0174462817f8b4606f20b2ce6f1166178c08d40d38162168c14480d3114a226c3bc85e3023e227a069c2890162168c069823b04a218b43c2877d1472265c33282490bc617045908613076a117c119801f07c5047e2e0820881a70a2405885a302ca017406983c307820a4c0bf890d04d6066c370812d023d05fe2d185c10c422c2c06040d38162168c590890d01a60bac2d18b210c5a1df402e81650512066c57b812d06ca012c0c981b704d602ec0bf8496823f047c134426b8512168c193426982fa0712133c17d02fe014a069c62d0efe27b44e180b10b1a16442de81b30c96137c06980a3053d066e316819b11f1059603d88b9021b22a4757872e812f30a40cc815f1a5e014c086809702c9098e0a681be81d330a4143833b01d102c60588046803f007c262425d803e1d2a12cc01f0999095e00f874684a7007c6564251803e365a127c01f1b59093600f8e668497007c3ef4249803e242a04cc01f0131091e00f88a2848b007c43a4243803e239a120c01f11f908ee00f89128467007c46c422b803e24120ffc01f111907ce00f88b68163060c46180b1120e18ac3be8a1f0796234a058c1f3113a02c400f814d120a18ac3bf8017116224040dfc12d00f206fc119800683e7230c00f88f7120a241c44e87d301623624316877f0efa24044e18713002e265c45886691a8e0d9406082f7037f06ac03c8d2f03e60c7410b829300a604ec0be8006833714bc0cd41ab82fe17141094021804209f20d4c11302be34ba07cc3850c1e184423580f8834b21e43db826483471dfc00b88a683371e1c3af877d132e1dfc4e18b3f09ca16f4112402d805a000a08cc163023104a60cb807c81f30a0400140b1808e2384000801f01f21f4c4828d8511ee2274469862d0efe1df43c389a113862a8c4cb892b0ebe2404327864b00360cc401f8907076e343c0d187b5090e02c409481c082f3007c46440b5816a004a07cc0f9008d02ce19984f90166269a0bbc5431bfa28ea07cc18301f100a62738029026503e644e80f9120d01e608f871700f103e646988c3003e2414314877f02ee21bc3be8a1f0796005c458819902f20d9c08980f91a5d05e63e9862904ca221a0bbc6490c5104ce099862882eb18b43be8a1f132e21441554167943e24ac4cb899d0fa22144044812902dd0546316823d02670abc3bf407d867a054200fc07d003e293c09940db81b63292099c01f0a4201f2074c19b0749022e09a800303220e8a03ec07d003e06fc1a7899f120101f6045801f00fa027a045c01f1392022c2e980e902ea05e40458177003e174c074800102ea358426f88b30c5e1dfc4f688891bfe2f1c09988d48117007c4e481670116060e00d89008117241c47b801f01160cfc5b480010c5a008c4714179830e27da0bbc01f02ea26245d18369135503a65a0801e811705d40b08891115603a4045407380e61d3a0bac01f02ea293c00f81750ba6168c663828902f105d60ba89010036241a0bac1751201022e29d84e10c5a068c4be877f0efa098404586c5045505d600f8b9b003e27240df804702ce05d40bb803682eb00040ba41798ba60c9c2138c2082ef0004317802311ed05d647b89c51161059e00f81a50bb627fc0d58a4482a304d41d2412782ea05240c141259b122eba083c4e10601035609d80d68197049c0c081250005028641280a080c32684045898700c1007e00f809380362312011c4e10a5e1dfc3be87870346268438989970ebe004425c8261184e06a200fc0a51196024c000801f02a2032c3df88bd1182008c449852f17ce18b45d7877f034601840454093814a232c461801f02a2032c04988c10046229c06a8345051a1dfc3fd877c8127007c0a88307047628ea00fc0cb118a230c083801f02a2229c0498160820f23142e18167118a170c03c8d2d0f8a01a40bb81071b6e278a083cd2d063e085c083865c82ef170c03c8d2d02ee035c10b813b1555059e0b3812f04263384034417783fe0604083c17900a5004627680108117268404540d58ba618b46dd82c901aa05dc6868bb30856041a045c7130906022c25d41ff82ce07fa11ec0fd0f6d082e0b1820a82a302944628a17000218b466788cb099e1df44cb8ca302a22e8a0fec12502c606020fcc53b175d05c60b180028297087c016411180d207e2065c0a503fa230445d80cb009e34e406a8ade819707f469c88cb0196230406a862d0efa265c088852f1039044606588a703fa232c69c889301aa18b43bf89ed0f52230c0b885d30b461974192829b0366255446240cb83fa230c2e988c1119634e406a86290efa265c11e814b137a178c1b288c516fa032c69683c3022108f609688c502e2170c32e82131a5908ee29788c0842704bc003807980f204941c241fd8a26308446141c5800e2f2c0c041958702002a0c4c80907ce0ad203bc4cf00ee28ea0bbc30f0149057e0cc84a70389052e2978aee824f0524072400d88d600341498b6b12ce087c0a5833d08a630ec2bf41078b4612b2067c053127e) (q (ReplayFast.packedGroup 6 0x1df44d0869514721da450f853914ba14f401388e909ce038c0128265111d009e46d83d50aba01cc03d8877111e003e007803503ae09542cf4021802e0014011806b004218b43bf877d143e009c1e587c3031d009e05881df0c5a1df450f8997007a00fc03e837703be06442e0802701d2012c530403f8322057c0ed80968043001400b802100d618b401f8151047a09944404021800a005c01180b100f602c4316877d132e287c010807d8a7609e2010c5c1070a009c01080e10b6614ac61483f503d901ee05f80d3051234bc03e8515032e394403d407d817e1b8402981c703b901ee14485a3017e000c08b846b167209d2039c4a7035206640af803d1a5e025c55085d7050e089c001404b86ee06442368d2f03c100861c28003050204a43708020807f00dc00ac4e70c5a26a43bf8015055d005e01f819d000a01940478099002e1d041e5818a807f001401f88a50ec2225201fc03f009601ae119805f945e0f2a025c07b0ec222a201fc0730475009605f8d2f0225007e316877d125637e2002c005014a001400f8023016200b404f4005803e008c0588005119600b44864005803e008c0588005112600b444f4005804a231401180b1003e00940028179117a18b401f877f138633d44d089c10efa17041088e170006058c03c85a3043206040f8822902cd00fe316877f138633d44d089c10efa21f40ac8166804b02c4011801f005a009400288e30c5a1dfc4d089c104ca2222016c5c100f2084409a802d16620e1403481fd029e049c0f84025817e168c01f8d2f02a61b840f4401f803e08ec0c580731149007e002801f033a029404f80b10b82019404c80170f3a0dac33385e304b616d42d987a31c06164a00fc005004a02c402f8247048608cc0f9801f0c5e1dfc3c2877d134227b451c8997143e304c5ea824914ba0f442a181f304960db4025816f03fe2f1c044405f8c5a1dfc3be89a113861c244cb8a1f00d61edc44b8891112a2ff41b687b910a22b8402f81750d920cb40468399045a0c12035c62d0efe005c3dd80ef1155012e2e085a319ca178c1268666800b00140528005004602c402588c5029a04b40fe85c1070a017411a894280970014012c62d1126068c0bc400580460534058812d009600140ce809900ca023c00b83d50e36009404f85c1040e01f42e080ab011e0534096806313ba0ed424b85930e861e8c1058180804b009404f40058162008c025806b047607cc317877d12560924012800503fd01ce03d88b8809705340df803f009501ae01180b100d618b402581a50c5a1dfc00b88b900e600ba025c14d025a07f40568003050204a409a86e100ba012c4b8809b074e0e841028d2f0aee15b41e1843102d20442056c14d025a11ac0aa827501ca1b840a381ec80e70534096855d04c61704103807300fb129c60d81090926058c3c780ba80e718b43bf87850efa005c34a8a39132e22a443d8863194e0f540bb8035001e179c0b5866680d7008c0a680b1004a18b401f802f113d00fe14480bf1a5e06e4370819703c601f2017c77f002e22ca012c5a3017e053409680250232045a012c5c101f1008e0588025005e058401180650316029403f809f0152026427780a700d61e7c3ce873713862a8c53a864f066200fa035c19d0b8202a404c84ef0a6a2d7c059806b01be059453e406b8a5e199413085e30b660fb40e984b900e60702011c0231196008c460802501fa008e012811b005e00940358023113609043e788850c561dfc3c2877d13861da44cb892b19ea36bc4f989bb02b203d2011c025005e01ac05880ad049e07fc124862d049617040118e4b06ca00b42f18122815b009401780ed00d7225c12187c711be2204315877f0f0a1df43c389c30d2a265c495875f16ca14d462689f313760564161811d00d608fc36584f303de2ad468780f1030900be01280cb0316029403f80650162047c04f82890152026427780a70b4617040a480ad01be00bc332816586ca178c016414982920abc3ce41498a5e13bc33282250bc6067c3ad411f8152026427780650162168c0ce891d0366284c04f40cb804a032c08dc8e9047623fc3f18257114a18b43bf89a113862a8c12e864f046e00fe0ea803e8197032c4608025019603f645e817901db03b431640cb804a032c01b862d0efe26844e080fd11360904077c62d0efa287c4cb88510efe270c67a89ed13e603bc15540fd804a18b40658037051202c42d180fd01da092207ec62d0efe26844e087870ebe1df44cb89c30b82008c07e825104c209da07ec07909de193c11283250a561f1403480d4805b01e459885b50b6608bc11a821d02920cf401640d580f2035c09d8149052607ea065c025019618b406a80fd112e03b412340fd8c5a1df450f899700f6094469440d5915603b40f940cb9136090403d88ae804b00940528025016201940658161033a062c056809f004e1e7c60a808e804f170433280270cd1032e052818b0196027c069c05d02fd032e14485a3015202640ce80170f3a29f404f85e3023d009601288cb004a034c0b080b1114e18b43be88c1132e231406580c11722351a065c11b0bc617bc33286670a5614bc1b280cb035601e466a80d512850096069862d004a223c3f18264804b034c0b0862d004a1f3c1328884804b02c431681930efa265c0b2889f0c5a) (ReplayFast.packedGroup 6 0xa3400040778682000203ac343000101ce19c800080d7072c00040658386000202fc1c90001016616f8000809b0b840004045800203cc30d828d018e31ec6a8837f0c663144403866f13a5010e02e80428033005c0bc8001008a004c1468041004e005c00c805d118a0126000828d01f63684222404380860002022c001002e004c02e88c5008700f40348130804f00041728026806327ec01840198032005c12c4041802e230a002c001051a01e401e800480630abc45e4019802e006445e400780020a343988079007a07c4002c069000e00140978030807f24040098029007b000403c803c80530004314877d132e004c03c828d00d200a407f885d13be0d944f183890cce035c0bd85e3027616bc02c822e807b087c3e28cb70b8a0372014c0010c521dfc4e18013064a32dc4e381210b8a137c10940178002004c0c68001007a08ec0098017051a0ce41ad8029008601aa01ec001002e0b840098bb3051a0ce4158804501720efc051835b1d221754014803d033211b4550808b07e210c402684df11d22aa44d4403d8c521dfc4f389a10082325c3e340298002005c009828d008a01a402e8620802f012403280430002004c032818d00923a4419c803d002e04f402f8029007d0196115800100260ce417081e700ca3a4400bc6290efe279c00b4049845600040098049031a3a441708339007a18bc3bf877d13ce265c00b8199027a0e8c1b2803f1946241a00bc9a11202005c4fd80418266010447440498002004c74882e10672079c0328049045501960008289067226fc1bc8e948093004c01b862d0efe26844808049002f0004009833900f2249c3e2890706ca01a451d852b01a9004e009801b002e2312030c4e700332bac00c8132802f0184009801705a6006c4444061800200ac0c1801280bf0b4c440405993a20002021c2d303fd0106157802f11bd004e00080170592004c187801d099e232c0bc80430082230c2d18a15039230d448b8e0912d606b415b89690b7a0ebc0a2832504a628f429d81c48083000400e830f008206c406384a7013a31ec6a8849503a21c04462404380ee232a01dc2d50489004e0008013002e0b4c0ff802b0455004e0008017002600ec0218b771552020c026c6290efe1df44d08a1f13f604cc025c3cb1199010e000803b0026005c1648b771552066401e803f1c8a0e9c1928d4306ca04ac2368a61147500fe000808305020a1c01f81f1009a2f94062403f82aa05c201dc001002e00ac6fd8001007600ac009836706ca241c29d8a3a80770004009802b009600fc01d8629041a1dfc4e1864d064a283c0f28191071609cc0818900807f0004144803b041a010c0b1803e8097000401582890026005c164808306ce079c1b28325069a350c0a7846d018a14ac0b1838b007e356c38b8a3d1219004e00b80731552004c0398065002e2ddc314805f155203ac082877d132e24942f1805d0592012c01a80608097000409680c70566072c133800100b201d41a6804a80cb005c554806516ed01ce000802b00e6241c032c62900ca23da039cdfb002d01963be89970a6a1e1c3af877f0e12270c07587d3021a2acc1b6836f0382043c37381f6802718a43be8a1f0026279c101802f05ba1eca030c5310efa265c501828280bf0b4c442405b80020b8425381b480b3000424b84930b120f040ae405586ca19a435e404d80020b8409e819905020a1c0f183a3000605ec0b18101018a030c5c2402389ce008a00fc00100d206ec3b54017802e024c00f400f87aa14e400740279aca0002007c0d9001d005e00080270056005c00f4049938204ca013c183003f009c267801f0002392c43e8a15118900d600085c1046a16cc04e862100d2380c69b40278002009c3f1801f005600d2013c04903f2009a025c32b0001009e000805d0c561df44cb801f0056012449285e3004e170411a85b30b6a0274097862100d204b469b82151c0608041e2402f804a00ba024c01f0c5600040158192803f230c0008907116204941b58e4b110e0a2400f886f0106391c6a181f9175e053c236852b0189010e000890105be0a2410680f712e600fe2de8085120100be27281ae804b0a64000402186761bc2002c1fd040e000a000c0010009004e1e588d0800b004c052800500360924002801b009e00840a888e2804300140c38021003600fa010c02101620014009802501e60154028804d022e08f4148887c804b00140c3801b005e18b2011c4e511bd004e0028221000a008c0028013002f006c0134013804a008400281870036013c05885a30026005c144836705d60a843d54025800a006c01280278fae009c4444025804202c400281870036009401f4013817e168c1bc80f303be34bc30e801300b2039a01fc8d50d4221c2012c2890b46153c02d80b480430084002802380360922010c005009e006c0c388f90fae13942968048802f22cc4718043185d001601080a50042062c03280a70132005c17e8005016214ec011807f09ce023c52e87410e2612e41f6809f00c217040ab83850b65008e0108017004602c4047802500c6012c0ef803e8097023c012806300f600fe53780aa804b06a4039803d007d008600280211196017c45d4021802e001401180b100421f8c452802503be00d6447802784ca18ba012c7e30476236c317877f0f0a)))) (q (q (ReplayFast.packedGroup 5 0x22f2002c005121a18ac0018013011a001400b87870d7e001c53b877d143e24ac44481d9150e00e433182c4800b0014007c013002a010a002c00300260234315877d143e1e143b48a390d2a00644718007000a2b6c007877d143e01f200cc0170c561e1c35f800314ee004c3be8a1f003223a400f88df009600b200fc9e7002600bc02140198006004c046800d80ba0122003c01710e1000e115818300062402002c05d0031000e0018005002e18a4030877d10d223a450f80da800b004c03c8007000a007c0f84007800e00344654007802600f40348079002e001c03980d5010a14ac5bb83650c5628ec3be888f10ee24ac3c8401f80ee085c05d400d807e000e009800700060104006400f802e223c43b800f11b5003603d812d035601e404e80bb18be02b2001c017000e004c5bb803100e601ec315877d143e01744048029070a000c0068ab50b7a3464060806701ce024c0698c5f004216dc2258da2801b004c018807b00ba20240148003070a007c272802700ae03e4006868f0b8e02f2014c07301860ddc0a54027802e258429d88fe803f004c03d880900e6005c0968079007a035406b80a0800f240400d8901003e009c00380611179001e009801f004e001c01e80291195007e4808013004e00dc314877d132e287c0308013002e0164039801f00f20354042852b00a900c61ba821d0191009e480801b002e009c018801c808318a43be8a1f0081009e013862b0efa287c0188041802e232c06d88648063240400980b700de0314069805d0129009e480812d0026005c03d8007016e06ac03c809d0172014c18e808902fa068200cc07b025a188200bc0190036092400c80130062011400d801700f60104013830f009e18ac3bf89a113f60abc47140318026006400b807b0082009c187804f0c5a1dfc4d080310082004c03d8027002e033c3e782911109033e00c804f0026006c00b807b0082009c187862d0efe1c4c4e184e50c9e0c9406f80ef02162822000c0cf000103be0d3800081db34dc00040eb94360002074c1730001039e0c480008103020400040e5839e000205ec0bd0001038e137800081bf345c0004095812a000206eca15000103660a1800081af0f9c00040d384620002068c13f000101be03780008197097c00040c984360002063c1f5000100ae0158000818b04dc00040c3822a000205fc9bf0001019e0338000817703fc00040b988c2000205bc731000102d60688000816718cc00040b19c1a0002056c0b7000100960128238813b32dc000409b99be000204bc5570001024e3de8000811b292c000408981920002042c9270001020e15a800080f7) (ReplayFast.packedGroup 4 0x36001800d0086027a006c003014a000c04f8003001a178c004802b015606740c5808f07aa076454f8924801b0034004805d0069003600485c1025a017404b80e3078204ec0658bd28017276c01740098006011a003c003014d001604c8003800e05e400380170026001400e8009009e000c03d862f0efe268400580e50146325c45e400b802e001c0048013003a18bc3bf89c3064a027403a800b08da021c6448c32801700140278023138d002600480070026000c006800b013a1754007851101b1003e00b801d001d002e0098003000a005c0578015009e01ec07280ad0112019400580ef032a0242005c04f00f60c6c18e8223012201b4005400f8006004c192809d0b2e0f0c2ea84df01d202d2004c01b0009001e009800506f2032405f80730006005c03d801b000e0334063808301662c64019867b00e20a04550820f0ade04a43708956800f001400d801306f2032405f804f0006005c003814102da2bfc3708009001603440f5822300ce02ca003c07300f60e9455082870066020c0448b6e800b005c0028245007618bc3be8a1f0476004c12480db008500160028003000e005c00e40078026005c0468b76800b0014462800f000e0014462401580a201ac04d400d80be168c075815b0dc202240584007800a000c00980dd001a)) (q (ReplayFast.packedGroup 2 0x62c054852f020e1ccc3c68759002229d464c856102720092007c003013e0014001800d031614ec004800b00fe139c2e0808f07960f543a0839f0e260ed425c80cb01da0fb45e9400b80060294001809f00060024006818b0016000c04780dd0156016c53780628017000c00280070a76023c054800b14b9) (q (ReplayFast.packedGroup 1 0x17b40c886050576022c2c0804d010d000601885c100e601ec2d980e1010209f409a8395072211ac1fa8000800b000c002800700e601fc273807b05fa) (ReplayFast.packedGroup 0 0xc1108003014a000c04f800f00e6002c03d800d001200c40028001070a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447234 : (runProg 6 (evenMask 217) (s2447234,get4 s2447234 0) p2447234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h43 h44 h49 h51 h52 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u113 := (R u49 Z2488 49)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u57 (R u49 Z2926 49) 57)
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u50 := (R u57 (R u51 (R u49 Z2490 49) 51) 57)
  have u53 := (R u57 (R u51 (R u49 Z2499 49) 51) 57)
  have u33 := (R u57 (R u51 (R u49 Z2502 49) 51) 57)
  have u17 := (R u57 (R u51 (R u49 Z2503 49) 51) 57)
  have good : Claims4 f s2447234 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z3954 u32 32),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z999,Z1892,(R u120 Z2891 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4037,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u120 Z1198 120),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3318⟩,⟨⟨Z574,(R (R Z4148 u50 50) u53 53),Z574,Z574⟩,(R (R Z1450 u25 25) u61 61),Z2357,Z3577⟩,⟨Z735,Z1576,(R Z2486 u128 128),Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3976,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1051 u69 69),(R u70 Z1940 70),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩,⟨⟨Z417,Z4060,Z417,Z417⟩,(R (R Z1294 u25 25) u58 58),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3373⟩,⟨Z618,(R Z1479 u125 125),Z2377,Z3658⟩,⟨Z790,(R Z1635 u128 128),(R u120 Z2684 120),Z3885⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3994,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u7 Z1974 7),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z457,(R Z4094 u32 32),Z457,Z457⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2303,Z3439⟩,⟨(R u70 Z661 70),Z1512,(R u43 Z2399 43),Z3718⟩,⟨Z878,Z1727,(R u120 Z2780 120),(R Z3914 u32 32)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4016,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),Z2016,Z3211⟩,⟨⟨Z501,(R Z4116 u50 50),Z501,Z501⟩,Z1413,Z2330,Z3515⟩,⟨(R u7 Z697 7),Z1532,(R (R Z2458 u44 44) u64 64),Z3763⟩,⟨(R (R Z949 u91 91) u115 115),Z1806,Z2804,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,Z1905,(R u120 Z2898 120)⟩,⟨⟨(R u1 Z370 1),(R Z4043 u53 53),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u120 Z1207 120),Z2154,Z3323⟩,⟨⟨Z579,(R Z4159 u53 53),Z579,Z579⟩,Z1456,Z2361,Z3591⟩,⟨Z768,(R Z1585 u91 91),Z2583,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,(R u70 Z1947 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z427,(R Z4078 u100 100),Z427,Z427⟩,Z1306,Z2265,Z3380⟩,⟨(R Z627 u69 69),Z1487,Z2381,Z3670⟩,⟨(R u65 Z826 65),(R Z1639 u128 128),(R (R Z2697 u100 100) u115 115),Z3900⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4000,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),Z1979,Z3178⟩,⟨⟨Z466,(R Z4100 u32 32),Z466,Z466⟩,Z1375,Z2309,Z3446⟩,⟨(R u70 Z670 70),Z1517,Z2412,Z3724⟩,⟨Z886,(R Z1743 u100 100),Z2784,Z3918⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4021,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),(R u120 Z2040 120),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4122,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1417,Z2337,Z3524⟩,⟨(R u7 Z704 7),(R u27 Z1546 27),Z2463,Z3789⟩,⟨(R Z973 u52 52),(R (R Z1824 u44 44) u52 52),(R (R Z2830 u53 53) u56 56),Z3940⟩⟩⟩,⟨⟨⟨⟨Z35,Z3964,Z35,Z35⟩,Z1034,(R u6 Z1918 6),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u65 Z399 65),Z4049,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1252 121),(R Z2164 u122 122),Z3331⟩,⟨⟨Z599,Z4166,Z599,Z599⟩,Z1462,Z2366,Z3613⟩,⟨Z775,Z1618,(R (R Z2591 u113 113) u122 122),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3984,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1073 6),Z1952,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z437,(R Z4083 u50 50),Z437,Z437⟩,(R Z1318 u122 122),(R (R Z2273 u100 100) u107 107),Z3386⟩,⟨(R u6 Z635 6),Z1499,(R u43 Z2388 43),Z3696⟩,⟨(R Z840 u113 113),(R u65 Z1684 65),Z2742,Z3904⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4006 u53 53),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1113 7),(R u71 Z1994 71),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z472,(R Z4105 u100 100),Z472,Z472⟩,(R u27 Z1383 27),Z2317,Z3488⟩,⟨(R u70 Z677 70),Z1522,Z2424,Z3739⟩,⟨Z895,(R u43 Z1751 43),Z2788,Z3924⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4027 u53 53),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),(R u121 Z2096 121),Z3256⟩,⟨⟨Z532,Z4137,Z532,Z532⟩,Z1421,Z2342,Z3564⟩,⟨(R u71 Z720 71),(R u27 Z1552 27),Z2472,Z3811⟩,⟨(R Z977 u52 52),Z1879,(R u120 Z2840 120),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3970 u53 53),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1041,(R u6 Z1924 6),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u65 Z408 65),Z4054,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1269,(R Z2169 u122 122),Z3339⟩,⟨Z610,Z1471,Z2371,Z3652⟩,⟨Z784,Z1625,(R u51 (R u49 Z2607 49) 51),Z3880⟩⟩,⟨⟨⟨Z163,(R Z3990 u32 32),Z163,Z163⟩,(R u70 Z1086 70),(R u7 Z1967 7),Z3088⟩,⟨⟨Z450,Z4089,Z450,Z450⟩,(R u27 Z1328 27),(R (R Z2297 u41 41) u61 61),Z3415⟩,⟨(R u6 Z647 6),Z1508,(R u43 Z2393 43),Z3712⟩,⟨Z872,(R (R Z1716 u33 33) u50 50),(R (R Z2751 u113 113) u125 125),Z3908⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4012,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1124 7),(R u71 Z2003 71),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u43 Z481 43),(R Z4111 u100 100),(R u43 Z481 43),(R u43 Z481 43)⟩,Z1390,(R Z2326 u125 125),Z3508⟩,⟨(R u7 Z688 7),Z1528,(R Z2433 u107 107),Z3758⟩,⟨(R u51 (R u27 Z907 27) 51),(R (R (R Z1796 u100 100) u107 107) u115 115),(R u120 Z2793 120),(R Z3930 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4032,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1190,(R u121 Z2109 121),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z564,(R Z4142 u53 53),Z564,Z564⟩,(R Z1425 u91 91),Z2348,Z3570⟩,⟨(R u71 Z727 71),Z1564,(R Z2482 u128 128),Z3830⟩,⟨Z992,Z1884,(R Z2858 u115 115),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3955 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,Z1895,(R u120 Z2892 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4039,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1200,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3319⟩,⟨⟨Z575,(R Z4150 u50 50),Z575,Z575⟩,(R (R Z1451 u25 25) u61 61),Z2358,Z3578⟩,⟨Z739,(R Z1581 u91 91),(R Z2487 u128 128),Z3861⟩⟩,⟨⟨⟨Z88,Z3977,Z88,Z88⟩,(R Z1053 u69 69),(R u70 Z1941 70),(R u121 Z3026 121)⟩,⟨⟨Z421,Z4061,Z421,Z421⟩,Z1297,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3375⟩,⟨Z619,(R Z1480 u125 125),Z2378,Z3660⟩,⟨Z791,(R Z1636 u128 128),(R u120 Z2686 120),Z3896⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3997,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),(R u7 Z1976 7),(R Z3102 u122 122)⟩,⟨⟨Z459,(R (R Z4095 u32 32) u50 50),Z459,Z459⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2304,Z3441⟩,⟨(R u70 Z664 70),Z1513,(R u43 Z2401 43),Z3719⟩,⟨Z880,Z1736,(R u120 Z2781 120),(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4018,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1139 71),Z2022,Z3231⟩,⟨⟨(R Z522 u107 107),(R Z4118 u53 53),(R Z522 u107 107),(R Z522 u107 107)⟩,Z1414,Z2331,Z3517⟩,⟨(R u7 Z700 7),Z1533,(R (R Z2460 u44 44) u64 64),Z3784⟩,⟨(R (R Z950 u91 91) u115 115),(R (R Z1820 u44 44) u52 52),Z2806,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3961,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R u6 Z1909 6),(R u120 Z2901 120)⟩,⟨⟨(R u1 Z373 1),Z4045,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1210,Z2156,Z3325⟩,⟨⟨Z580,(R Z4160 u53 53),Z580,Z580⟩,Z1457,Z2362,Z3593⟩,⟨Z769,(R Z1586 u91 91),Z2586,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3981,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1063 6),(R u70 Z1949 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z431,Z4079,Z431,Z431⟩,Z1307,Z2268,Z3382⟩,⟨(R Z628 u69 69),Z1488,Z2382,Z3680⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),Z2729,Z3901⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4001 u50 50),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),(R u71 Z1988 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z468,(R Z4101 u32 32),Z468,Z468⟩,(R u27 Z1377 27),Z2311,Z3469⟩,⟨(R u70 Z673 70),Z1518,Z2416,Z3733⟩,⟨Z889,Z1744,Z2785,Z3921⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4023,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1150 71),(R u120 Z2045 120),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z527,Z4132,Z527,Z527⟩,Z1418,Z2339,Z3545⟩,⟨(R u7 Z706 7),(R u27 Z1547 27),Z2466,Z3791⟩,⟨(R Z974 u52 52),(R (R Z1825 u44 44) u52 52),(R u120 Z2834 120),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3965 u50 50),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1035,(R u6 Z1920 6),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z402 65),(R Z4050 u32 32),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1260 121),(R Z2166 u122 122),Z3333⟩,⟨⟨(R Z601 u5 5),Z4167,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1465,Z2367,Z3620⟩,⟨Z777,Z1619,(R (R Z2592 u113 113) u122 122),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3987,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1074 6),Z1958,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z440,(R Z4085 u53 53),Z440,Z440⟩,(R Z1319 u122 122),(R (R Z2274 u100 100) u107 107),Z3390⟩,⟨(R u6 Z638 6),Z1500,(R u43 Z2389 43),Z3707⟩,⟨Z845,(R Z1687 u113 113),(R (R Z2747 u113 113) u125 125),Z3905⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4009,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1118 7),(R u71 Z1999 71),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z473,(R (R Z4106 u50 50) u100 100),Z473,Z473⟩,(R u27 Z1384 27),Z2320,Z3489⟩,⟨(R u70 Z679 70),Z1523,(R Z2429 u107 107),Z3746⟩,⟨Z896,(R u51 Z1752 51),(R u120 Z2790 120),(R Z3925 u50 50)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4029,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1156 71),(R u121 Z2098 121),Z3257⟩,⟨⟨Z538,Z4138,Z538,Z538⟩,(R Z1422 u91 91),Z2343,Z3566⟩,⟨(R u71 Z721 71),(R u27 Z1553 27),Z2474,Z3817⟩,⟨Z981,Z1880,(R u120 Z2841 120),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3973,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1043,(R u6 Z1925 6),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z409 65),Z4055,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1291 u25 25) u58 58),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3341⟩,⟨Z612,(R Z1476 u125 125),Z2372,Z3653⟩,⟨Z786,Z1627,(R u51 (R u49 Z2610 49) 51),Z3881⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3991 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1089 70),(R u7 Z1968 7),Z3098⟩,⟨⟨Z451,(R (R Z4090 u32 32) u100 100),Z451,Z451⟩,(R u27 Z1330 27),(R (R Z2299 u41 41) u61 61),Z3432⟩,⟨(R u6 Z650 6),Z1509,(R u43 Z2394 43),Z3713⟩,⟨Z873,(R (R Z1718 u33 33) u50 50),(R (R Z2752 u113 113) u125 125),Z3911⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4013,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1126 7),(R u71 Z2004 71),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),(R Z4112 u100 100),(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1391,(R Z2327 u125 125),Z3509⟩,⟨(R u7 Z691 7),Z1529,(R Z2434 u107 107),Z3759⟩,⟨(R u51 (R u27 Z916 27) 51),(R (R (R Z1797 u100 100) u107 107) u115 115),(R u120 Z2794 120),Z3933⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4034,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1191,(R Z2112 u107 107),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z566,Z4144,Z566,Z566⟩,(R Z1426 u91 91),Z2351,Z3572⟩,⟨(R u71 Z729 71),Z1569,Z2483,Z3854⟩,⟨Z993,Z1886,(R u120 Z2886 120),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3956 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R Z1900 u69 69),(R u120 Z2895 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4040,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u120 Z1202 120),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3320⟩,⟨⟨Z577,(R Z4151 u50 50),Z577,Z577⟩,(R (R Z1453 u25 25) u61 61),Z2359,Z3579⟩,⟨(R Z760 u32 32),(R Z1582 u91 91),Z2579,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3978,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1054 u69 69),(R u70 Z1944 70),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨⟨Z424,Z4062,Z424,Z424⟩,Z1298,Z2261,Z3376⟩,⟨Z622,Z1481,Z2379,Z3663⟩,⟨(R u65 Z821 65),(R Z1637 u128 128),Z2688,Z3897⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3998,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),(R u7 Z1977 7),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z460,(R (R Z4097 u32 32) u53 53),Z460,Z460⟩,(R (R u27 Z1347 27) u59 59),Z2306,Z3443⟩,⟨(R u70 Z667 70),Z1514,Z2410,Z3721⟩,⟨Z882,(R Z1741 u100 100),(R u120 Z2782 120),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4019 u32 32),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1142 71),(R Z2034 u56 56),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z4120,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1415,Z2332,Z3521⟩,⟨(R u7 Z701 7),Z1534,(R (R Z2461 u44 44) u64 64),Z3786⟩,⟨Z951,(R Z1822 u52 52),(R u51 Z2823 51),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3962,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1027 u5 5) u17 17) u53 53),(R u6 Z1912 6),(R u120 Z2904 120)⟩,⟨⟨(R u1 Z379 1),Z4046,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1249 121),Z2158,Z3327⟩,⟨⟨Z590,(R Z4161 u53 53),Z590,Z590⟩,Z1459,Z2363,Z3596⟩,⟨Z771,Z1614,(R (R Z2588 u113 113) u122 122),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3982,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1067 6),(R u70 Z1950 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z433,Z4081,Z433,Z433⟩,Z1312,(R (R Z2270 u100 100) u107 107),Z3384⟩,⟨(R Z630 u69 69),Z1490,(R u43 Z2383 43),Z3689⟩,⟨(R u65 Z832 65),(R u65 Z1673 65),Z2730,Z3902⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4002 u50 50),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1105,(R u71 Z1991 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z469,(R Z4102 u100 100),Z469,Z469⟩,(R u27 Z1378 27),Z2313,Z3470⟩,⟨(R u70 Z674 70),Z1519,Z2418,Z3735⟩,⟨Z892,(R Z1745 u100 100),Z2786,Z3922⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4024,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R u120 Z2051 120),Z3254⟩,⟨⟨Z528,(R Z4133 u50 50),Z528,Z528⟩,Z1419,Z2340,Z3550⟩,⟨(R u71 Z714 71),Z1549,Z2468,Z3792⟩,⟨(R Z975 u52 52),Z1852,(R u120 Z2835 120),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3966 u50 50),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1037,(R u6 Z1921 6),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z403 65),(R Z4051 u100 100),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1261 121),(R Z2167 u122 122),Z3335⟩,⟨(R Z602 u5 5),Z1466,Z2368,Z3632⟩,⟨Z778,Z1621,(R Z2593 u122 122),Z3878⟩⟩,⟨⟨⟨Z161,Z3988,Z161,Z161⟩,(R u6 Z1076 6),(R u7 Z1962 7),Z3086⟩,⟨⟨Z442,Z4087,Z442,Z442⟩,(R Z1320 u122 122),Z2276,Z3412⟩,⟨(R u6 Z641 6),(R Z1502 u32 32),Z2390,Z3708⟩,⟨Z856,Z1693,(R (R Z2748 u113 113) u125 125),Z3906⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4010,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1120 7),(R u71 Z2000 71),Z3204⟩,⟨⟨Z474,(R (R Z4108 u53 53) u100 100),Z474,Z474⟩,(R u27 Z1385 27),(R Z2323 u125 125),Z3491⟩,⟨Z682,Z1525,(R Z2430 u107 107),Z3749⟩,⟨Z898,(R u51 (R u43 Z1754 43) 51),(R u120 Z2791 120),(R Z3926 u50 50)⟩⟩,⟨⟨⟨Z315,Z4030,Z315,Z315⟩,Z1158,(R u121 Z2100 121),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z551 u44 44),Z4139,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1423 u91 91),Z2345,Z3568⟩,⟨(R u71 Z723 71),Z1562,Z2476,Z3821⟩,⟨Z986,Z1881,Z2846,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3974,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1045,(R u70 Z1935 70),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z411 65),(R Z4056 u50 50),(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1292 u25 25) u58 58),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3351⟩,⟨Z613,(R Z1477 u125 125),Z2374,Z3654⟩,⟨Z787,Z1630,(R u51 Z2613 51),Z3882⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3992 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1091 70),(R u7 Z1971 7),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z453,(R Z4091 u32 32),Z453,Z453⟩,(R u27 Z1339 27),(R (R Z2301 u41 41) u61 61),Z3434⟩,⟨(R u6 Z651 6),Z1510,(R u43 Z2395 43),Z3715⟩,⟨Z875,Z1724,Z2753,Z3912⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4014,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1127 7),Z2005,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z4114,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1395,(R Z2328 u125 125),Z3512⟩,⟨(R u7 Z694 7),Z1530,Z2435,Z3760⟩,⟨Z925,Z1800,Z2796,Z3934⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4035 u32 32),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u120 Z1193 120),Z2117,(R Z3263 u125 125)⟩,⟨⟨Z567,Z4145,Z567,Z567⟩,Z1428,Z2353,Z3574⟩,⟨(R u71 Z730 71),Z1570,(R Z2484 u128 128),Z3858⟩,⟨Z997,Z1889,(R u120 Z2888 120),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3957,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1002,(R Z1901 u69 69),(R u120 Z2897 120)⟩,⟨⟨Z368,(R Z4041 u50 50),Z368,Z368⟩,(R u120 Z1204 120),(R (R Z2143 u44 44) u58 58),Z3321⟩,⟨⟨Z578,(R Z4152 u50 50),Z578,Z578⟩,Z1455,Z2360,Z3589⟩,⟨Z766,(R Z1583 u91 91),Z2580,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3979,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1056 u69 69),(R u70 Z1946 70),Z3052⟩,⟨⟨Z425,(R Z4077 u32 32),Z425,Z425⟩,Z1303,Z2262,Z3378⟩,⟨Z625,Z1486,Z2380,Z3665⟩,⟨(R u65 Z824 65),(R Z1638 u128 128),(R u120 Z2691 120),Z3899⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3999,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R u7 Z1978 7),Z3158⟩,⟨⟨Z463,(R Z4099 u32 32),Z463,Z463⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2307,Z3445⟩,⟨(R u70 Z668 70),Z1516,Z2411,Z3722⟩,⟨Z884,(R Z1742 u100 100),(R u120 Z2783 120),Z3917⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4020 u100 100),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),(R Z2035 u56 56),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z4121,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1416,Z2335,Z3522⟩,⟨(R u7 Z703 7),(R u27 Z1545 27),Z2462,Z3787⟩,⟨Z954,(R (R Z1823 u44 44) u52 52),(R u51 Z2824 51),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3963,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1032,(R u6 Z1915 6),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u65 Z396 65),Z4047,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1251 121),Z2161,Z3328⟩,⟨⟨Z596,Z4165,Z596,Z596⟩,Z1460,Z2365,Z3602⟩,⟨Z772,Z1615,(R (R Z2589 u113 113) u122 122),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3983,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1071 6),(R u70 Z1951 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z434,Z4082,Z434,Z434⟩,(R Z1317 u122 122),(R (R Z2271 u100 100) u107 107),Z3385⟩,⟨Z633,Z1491,Z2385,Z3690⟩,⟨(R u65 Z835 65),(R u65 Z1675 65),Z2736,Z3903⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4005 u53 53),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1110,(R u71 Z1993 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z471,(R Z4104 u100 100),Z471,Z471⟩,(R u27 Z1379 27),Z2315,Z3472⟩,⟨(R u70 Z676 70),Z1520,Z2422,Z3737⟩,⟨Z894,Z1746,Z2787,Z3923⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4025 u50 50),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),(R Z2059 u100 100),Z3255⟩,⟨⟨Z529,(R Z4135 u53 53),Z529,Z529⟩,Z1420,Z2341,Z3563⟩,⟨(R u71 Z717 71),Z1550,Z2470,Z3810⟩,⟨(R Z976 u52 52),(R (R (R Z1875 u5 5) u33 33) u53 53),(R u120 Z2836 120),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3969 u53 53),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1039,(R u6 Z1923 6),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u65 Z405 65),Z4052,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1263 u91 91),(R Z2168 u122 122),Z3337⟩,⟨Z609,Z1468,Z2369,Z3633⟩,⟨Z781,Z1624,(R u51 (R u49 Z2606 49) 51),Z3879⟩⟩,⟨⟨⟨Z162,(R Z3989 u32 32),Z162,Z162⟩,(R u6 Z1077 6),(R u7 Z1965 7),Z3087⟩,⟨⟨Z443,Z4088,Z443,Z443⟩,(R Z1321 u122 122),Z2280,Z3413⟩,⟨(R u6 Z642 6),(R Z1505 u32 32),Z2392,Z3710⟩,⟨(R (R Z868 u17 17) u50 50),Z1704,(R Z2750 u125 125),Z3907⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4011,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1122 7),(R u71 Z2002 71),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u27 Z477 27),(R Z4110 u100 100),(R u27 Z477 27),(R u27 Z477 27)⟩,Z1389,(R Z2325 u125 125),Z3495⟩,⟨Z686,Z1526,(R Z2431 u107 107),Z3756⟩,⟨(R u51 Z905 51),(R u51 (R u43 Z1763 43) 51),(R u120 Z2792 120),(R Z3929 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4031,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1187 u32 32) u56 56),(R u121 Z2107 121),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z552 u44 44),(R Z4140 u50 50),(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1424 u91 91),Z2346,Z3569⟩,⟨(R u71 Z726 71),Z1563,Z2479,Z3823⟩,⟨Z989,Z1883,Z2847,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3975,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1048,(R u70 Z1938 70),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z412 65),(R Z4058 u53 53),(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1293 u25 25) u58 58),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3372⟩,⟨Z616,(R Z1478 u125 125),Z2376,Z3656⟩,⟨Z789,Z1634,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3883⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3993,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R u7 Z1973 7),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z454,(R Z4093 u32 32),Z454,Z454⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R Z2302 u41 41) u61 61),Z3437⟩,⟨(R u6 Z653 6),Z1511,Z2396,Z3716⟩,⟨Z876,Z1725,(R (R (R Z2776 u50 50) u53 53) u56 56),(R Z3913 u32 32)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4015,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),Z2011,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z4115,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1412,Z2329,Z3514⟩,⟨(R u7 Z695 7),Z1531,(R (R Z2456 u44 44) u64 64),Z3762⟩,⟨(R (R Z948 u91 91) u115 115),Z1803,Z2797,Z3935⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4036 u100 100),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u120 Z1196 120),Z2135,Z3317⟩,⟨⟨Z569,Z4146,Z569,Z569⟩,Z1431,Z2356,Z3575⟩,⟨(R u71 Z732 71),Z1575,(R Z2485 u128 128),Z3859⟩,⟨Z998,Z1890,(R u120 Z2889 120),(R Z3953 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447234 ok2447234)
