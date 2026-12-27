import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2307197 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3211529) (lf 286727) (lf 286727)) (lf 26940786663461) (lf 96114251522628260181950494) (lf 8389353501)) (node (node (lf 663569) (lf 3342661) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 14161633475) (lf 132506789388457)) (node (node (lf 252219172996694036) (lf 16107233392) (lf 252219172996694036) (lf 252219172996694036)) (lf 3422855189) (lf 8560262142083443753096) (lf 139104396091597)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (lf 105016045559987) (lf 132505178579145) (lf 8892402629997261095088))) (node (node (node (lf 73735) (lf 3178773) (lf 73735) (lf 73735)) (lf 128104447385737) (lf 140200551833759) (lf 655392)) (node (node (lf 12013707411) (lf 3342701) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 117111747289283) (lf 4058770143806306730026)) (node (node (lf 7969714099905612644488) (lf 14227767313) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091763) (lf 981897982156300482) (lf 7584211023)) (node (node (lf 4362346525) (lf 116561655005256) (lf 4362346525) (lf 4362346525)) (lf 4362575931) (lf 14295916691) (lf 17047675062))) (node (node (node (lf 7379454313395251101828) (lf 3178789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10994520702001000833058) (lf 106115691389105) (lf 59930162520101)) (node (node (lf 10182981046451145187346) (lf 12885991488) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 91882494649641645491191824) (lf 5302198343) (lf 1941613)) (node (node (lf 120407060603027) (lf 102264782405656) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558569) (lf 14027432133) (lf 140203907735727)) (node (node (lf 6644129827) (lf 138553095848026) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 972894631594852500) (lf 141304358953183))) (node (node (node (lf 647215) (lf 3244337) (lf 647215) (lf 647215)) (lf 3288703013) (lf 1597507) (lf 130307497435301)) (node (node (lf 3691241495) (lf 12214919222) (lf 3691241495) (lf 3691241495)) (lf 450611) (lf 40136872591368) (lf 68726792429613)) (node (node (lf 499741) (lf 125355600674856) (lf 499741) (lf 499741)) (lf 106115288719513) (lf 16040714443) (lf 62129789599792)) (node (lf 125355869642884) (lf 69823350956091) (lf 122610245066955) (lf 141304358904001)))) (node (node (node (node (lf 1161964990027153414) (lf 3178765) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 252224121671548936) (lf 140200686117051) (lf 1024077)) (node (node (lf 1712273) (lf 3293515) (lf 1712273) (lf 1712273)) (lf 4228259887) (lf 55530236715075) (lf 131957033566376)) (node (node (lf 101715094462613) (lf 17046757502) (lf 101715094462613) (lf 101715094462613)) (lf 32989107339284) (lf 12175256455500821782594) (lf 9298240007368016167116)) (node (node (lf 12819095707) (lf 128655343566906) (lf 12819095707) (lf 12819095707)) (lf 103916399648923) (lf 1728595) (lf 811091))) (node (node (node (lf 1122439) (lf 3162391) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 35738356260913) (lf 6778806339)) (node (node (lf 14161207443) (lf 3309935) (lf 14161207443) (lf 14161207443)) (lf 16040452263) (lf 125907840344261) (lf 131407546245323)) (node (node (lf 7969822190145161560200) (lf 15301640209) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642742935) (lf 5167996997) (lf 8523735147)) (node (node (lf 106113677910169) (lf 131954818023496) (lf 106113677910169) (lf 106113677910169)) (lf 4094124077) (lf 1744981) (lf 141304224653501))) (node (node (node (lf 1286289) (lf 3162407) (lf 1286289) (lf 1286289)) (lf 129204361732267) (lf 141300197728441) (lf 59380406698020)) (node (node (lf 117108525703317) (lf 15301910628) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 581699) (lf 62129722712109)) (node (node (lf 120409073901723) (lf 119856968712216) (lf 120409073901723) (lf 120409073901723)) (lf 3825655833) (lf 1695823) (lf 1144046262788374702)) (node (node (lf 55528088969251) (lf 138553766936676) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 671814) (lf 141304358756543))) (node (node (node (lf 1695889) (lf 3244349) (lf 1695889) (lf 1695889)) (lf 7315234853) (lf 6644342851) (lf 1062975421309026468)) (node (node (lf 100615985504407) (lf 12886007872) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 128107668906183) (lf 132507057873125)) (node (node (lf 10805813397) (lf 139649252048936) (lf 10805813397) (lf 10805813397)) (lf 105565532897432) (lf 8781650092566125297862) (lf 141303419363561)) (node (lf 3154452519) (lf 69823350956079) (lf 122060489244826) (lf 141304291786944)))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (lf 92919941079177) (lf 140200686117039) (lf 12839492371139302883356)) (node (node (lf 5570207763) (lf 3342673) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 55531042054213) (lf 1925227)) (node (node (lf 101715094462601) (lf 12214255633) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 129206509478091) (lf 9298226494919463764140)) (node (node (lf 14966841503) (lf 109964048269376) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 5704933395) (lf 2023651))) (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 292768064666533920) (lf 811043)) (node (node (lf 1220629) (lf 1089543) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 8412634141899923931268) (lf 130307900137643)) (node (node (lf 50031738740763) (lf 16107044881) (lf 50031738740763) (lf 50031738740763)) (lf 9076653869361651925142) (lf 663629) (lf 69826438324271)) (node (node (lf 864779649745617040) (lf 125358553464916) (lf 864779649745617040) (lf 864779649745617040)) (lf 4362575917) (lf 5704818709) (lf 140754468831420))) (node (node (node (lf 1417349) (lf 3326247) (lf 1417349) (lf 1417349)) (lf 128654538801323) (lf 141300197695665) (lf 130307766132963)) (node (node (lf 30238247673875) (lf 17046741118) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833321) (lf 113263121064070) (lf 68726792478797)) (node (node (lf 981886983818403986) (lf 138548666662936) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825541145) (lf 5302214727) (lf 1974385)) (node (node (lf 3020234789) (lf 139653681234026) (lf 3020234789) (lf 3020234789)) (lf 1135012671898730668) (lf 119311307448473) (lf 140203773386943))) (node (node (node (lf 1433759) (lf 3211583) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 3615931174303144902723) (lf 6644359207)) (node (node (lf 819738705199775878) (lf 14228185172) (lf 819738705199775878) (lf 819738705199775878)) (lf 3959840787) (lf 119310502109321) (lf 139104127639781)) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 7583965263) (lf 132507057856689)) (node (lf 3691307043) (lf 69823216705591) (lf 745557) (lf 3195139)))) (node (node (node (node (lf 1220741) (lf 3244303) (lf 1220741) (lf 1220741)) (lf 101716705222821) (lf 140200551866551) (lf 122610177917086)) (node (node (lf 5570256915) (lf 3318163) (lf 5570256915) (lf 5570256915)) (lf 11879702699) (lf 11953940565911115702338) (lf 59930565173291)) (node (node (lf 119307817394325) (lf 12885426193) (lf 119307817394325) (lf 119307817394325)) (lf 279253966913945638) (lf 120410416439491) (lf 69826572574827)) (node (node (lf 2214846489) (lf 128655746220096) (lf 2214846489) (lf 2214846489)) (lf 855787295844155546) (lf 6107586627) (lf 1859763))) (node (node (node (lf 9740205152083120300038) (lf 3178785) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 58826892337187) (lf 106115691421881) (lf 15369789635)) (node (node (lf 5704425491) (lf 10201636888) (lf 5704425491) (lf 5704425491)) (lf 62126769446957) (lf 1630279) (lf 1071986469458690218)) (node (node (lf 87421711769747) (lf 17046683665) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 893005) (lf 140203907735787)) (node (node (lf 3422855203) (lf 139652204838996) (lf 3422855203) (lf 3422855203)) (lf 68723839311901) (lf 119311307415701) (lf 8523726910))) (node (node (node (lf 1679533) (lf 3260715) (lf 1679533) (lf 1679533)) (lf 3288703019) (lf 9445602264933595545760) (lf 125909316706469)) (node (node (lf 3691192343) (lf 10201653272) (lf 3691192343) (lf 3691192343)) (lf 8855234388183685070992) (lf 40136939708425) (lf 62129722662957)) (node (node (lf 4093911069) (lf 105564391079976) (lf 4093911069) (lf 4093911069)) (lf 4362543145) (lf 14027448519) (lf 62129722499121)) (node (lf 10773348923201055662114) (lf 1564735) (lf 1794139) (lf 1153061708313116862))) (node (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 15235326147) (lf 60479716769830)) (node (node (lf 18143619768341) (lf 15301927012) (lf 18143619768341) (lf 18143619768341)) (lf 102266796662930) (lf 7969930299079227113608) (lf 139104127639725)) (node (node (lf 2080595991) (lf 131953610063926) (lf 2080595991) (lf 2080595991)) (lf 279256166205636634) (lf 7583965257) (lf 141303419314353)) (node (lf 95668787273862) (lf 69823216672799) (lf 6107603021) (lf 3293443))))) (node (node (node (node (node (lf 286739) (lf 3227913) (lf 286739) (lf 286739)) (lf 26940786663433) (lf 106115691405495) (lf 696397)) (node (node (lf 1187977) (lf 3162443) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 15235375299) (lf 128108474212521)) (node (node (lf 252215324504653832) (lf 16912449543) (lf 252215324504653832) (lf 252215324504653832)) (lf 4094107685) (lf 1663051) (lf 139104396091565)) (node (node (lf 12819112095) (lf 116560715481146) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 941365585509941392) (lf 9445818464107209818288))) (node (node (node (lf 188423) (lf 3195157) (lf 188423) (lf 188423)) (lf 128105521225897) (lf 7084410014100092207262) (lf 1859683)) (node (node (lf 14161191059) (lf 3162479) (lf 14161191059) (lf 14161191059)) (lf 12819226795) (lf 125907840311491) (lf 495455339819909162)) (node (node (lf 7969822190145161576596) (lf 14228267092) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107957927) (lf 1053955576194228418) (lf 7584210991)) (node (node (lf 4362346521) (lf 119860189937736) (lf 4362346521) (lf 4362346521)) (lf 35738222026797) (lf 14698569923) (lf 2072701))) (node (node (node (lf 368669) (lf 3195173) (lf 368669) (lf 368669)) (lf 10994736874783114616866) (lf 141300197744825) (lf 55531981545509)) (node (node (lf 86321931657363) (lf 13422862408) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 598087) (lf 62129722712165)) (node (node (lf 120409073885339) (lf 105563317338136) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558553) (lf 15906513101) (lf 140203773485263)) (node (node (lf 3615787041520735256611) (lf 139652607492186) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557187741) (lf 117112082825364) (lf 141304358953151))) (node (node (node (lf 9961593105864873607174) (lf 3309873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094042157) (lf 4765294659) (lf 1062977070778040516)) (node (node (lf 84022336846697872777953286) (lf 12482723847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 483379) (lf 43985364631560) (lf 110016382146554406048989228)) (node (node (lf 10805813403) (lf 128654135607336) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 14966972615) (lf 62129655382064)) (node (lf 1368103) (lf 35738356211759) (lf 122610245001371) (lf 141304224686273)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (lf 252227970163589128) (lf 106115691372719) (lf 1024029)) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 55530505150531) (lf 128108407095464)) (node (node (lf 119307280507029) (lf 10201735192) (lf 119307280507029) (lf 119307280507029)) (lf 30789681315860) (lf 12175328513094859710530) (lf 9298240007368016167084)) (node (node (lf 14966579355) (lf 131953878499386) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 696403) (lf 811059))) (node (node (node (lf 1237127) (lf 3211543) (lf 1237127) (lf 1237127)) (lf 8560118009301034123428) (lf 35738356260897) (lf 6778806307)) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 125908377215173) (lf 131407546245291)) (node (node (lf 1269787) (lf 15302008932) (lf 1269787) (lf 1269787)) (lf 135801968320663) (lf 630859) (lf 7449960527)) (node (node (lf 106113677893785) (lf 138551887888456) (lf 106113677893785) (lf 106113677893785)) (lf 4094124061) (lf 5704933445) (lf 17181941996))) (node (node (node (lf 1417361) (lf 3211559) (lf 1417361) (lf 1417361)) (lf 129205167038635) (lf 106115557105825) (lf 55531914428452)) (node (node (lf 702645114753925252) (lf 15704563818) (lf 702645114753925252) (lf 702645114753925252)) (lf 132503030849705) (lf 647239) (lf 68726792478821)) (node (node (lf 120409073868947) (lf 125354526933016) (lf 120409073868947) (lf 120409073868947)) (lf 4362543145) (lf 5436465227) (lf 1080995317913600174)) (node (node (lf 3020202019) (lf 139653278580836) (lf 3020202019) (lf 3020202019)) (lf 139101174472877) (lf 671766) (lf 140204310388959))) (node (node (node (lf 1302663) (lf 3277117) (lf 1302663) (lf 1302663)) (lf 7315365933) (lf 5033746499) (lf 1062977070777794724)) (node (node (lf 100615985488019) (lf 13422362631) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 119311039013061) (lf 139104396091627)) (node (node (lf 12684894365) (lf 102266795671606) (lf 12684894365) (lf 12684894365)) (lf 101717040758936) (lf 1712209) (lf 132507192074449)) (node (lf 3691323431) (lf 69823350956063) (lf 122060489179290) (lf 141304157569216)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 140200686117023) (lf 140202699612367)) (node (node (lf 1812127763) (lf 3178845) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 55531042086981) (lf 61030211084387)) (node (node (lf 119307280507017) (lf 12215001142) (lf 119307280507017) (lf 119307280507017)) (lf 34638307680279) (lf 120410282221763) (lf 9298240007367613317292)) (node (node (lf 8191210140627843104918) (lf 116561118134336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 102816351084699) (lf 745555) (lf 2023635))) (node (node (node (lf 40134926082057) (lf 3195163) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 292768064666468384) (lf 7181459523)) (node (node (lf 1677893651) (lf 1106053) (lf 1677893651) (lf 1677893651)) (lf 62126769446959) (lf 8412670170696942895236) (lf 131407411962059)) (node (node (lf 50031738707987) (lf 16107315312) (lf 50031738707987) (lf 50031738707987)) (lf 9076626847213796245654) (lf 7315529805) (lf 8523735119)) (node (node (lf 864779649611399312) (lf 128657088397396) (lf 864779649611399312) (lf 864779649611399312)) (lf 4362575901) (lf 46734747664404) (lf 16980476092))) (node (node (node (lf 1679493) (lf 3162411) (lf 1679493) (lf 1679493)) (lf 128655344107691) (lf 141300197630113) (lf 128108474425541)) (node (node (lf 1677910035) (lf 1187847) (lf 1677910035) (lf 1677910035)) (lf 132504104607917) (lf 113263053914246) (lf 68726792478765)) (node (node (lf 1286173) (lf 139648178307096) (lf 1286173) (lf 1286173)) (lf 466985) (lf 7449731147) (lf 62129856946257)) (node (node (lf 55528357437477) (lf 138554572243056) (lf 55528357437477) (lf 55528357437477)) (lf 1135012671898730652) (lf 14564360392) (lf 1153061708850118878))) (node (node (node (lf 1695903) (lf 3277119) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 13356277955) (lf 7449665575)) (node (node (lf 819742003801809030) (lf 14630469639) (lf 819742003801809030) (lf 819742003801809030)) (lf 12550856883) (lf 128106595131529) (lf 130307900350669)) (node (node (lf 2214846491) (lf 119858981978166) (lf 2214846491) (lf 2214846491)) (lf 33539064487979) (lf 5436448841) (lf 141303419347153)) (node (lf 3691372583) (lf 69823216705583) (lf 745549) (lf 3219847)))) (node (node (node (node (lf 1351813) (lf 3260687) (lf 1351813) (lf 1351813)) (lf 97318121808009) (lf 140200551866543) (lf 139652943790238)) (node (node (lf 3025491222364862709779) (lf 3178861) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702695) (lf 112713432342723) (lf 61030076801099)) (node (node (lf 119307280490633) (lf 12886089792) (lf 119307280490633) (lf 119307280490633)) (lf 279253966913945622) (lf 129206509461699) (lf 62129856929871)) (node (node (lf 4362346527) (lf 131954281152576) (lf 4362346527) (lf 4362346527)) (lf 846779546229620890) (lf 6107586579) (lf 1728691))) (node (node (node (lf 110512261243017) (lf 3211553) (lf 110512261243017) (lf 110512261243017)) (lf 58827831877675) (lf 106115691421873) (lf 15772442819)) (node (node (lf 1946361877) (lf 11275378728) (lf 1946361877) (lf 1946361877)) (lf 62126769446953) (lf 4899528771) (lf 1071986469458493610)) (node (node (lf 102815008792731) (lf 17046839422) (lf 102815008792731) (lf 102815008792731)) (lf 4362543159) (lf 14027432139) (lf 132507192090831)) (node (node (lf 6644080675) (lf 125358956118106) (lf 6644080675) (lf 6644080675)) (lf 8389107757) (lf 118761551708356) (lf 1040446))) (node (node (node (lf 918828892453732484) (lf 3309867) (lf 918828892453732484) (lf 918828892453732484)) (lf 3020251173) (lf 9445602264933595480224) (lf 130307766132933)) (node (node (lf 30238650327059) (lf 11274616839) (lf 30238650327059) (lf 30238650327059)) (lf 8855301943827497320592) (lf 44535120453641) (lf 68727060930637)) (node (node (lf 270365) (lf 109962437656616) (lf 270365) (lf 270365)) (lf 4362543129) (lf 14966989007) (lf 62129789829200)) (node (lf 125905692598437) (lf 35738356244535) (lf 6107586635) (lf 1148553160883421374))) (node (node (node (lf 139273) (lf 3195205) (lf 139273) (lf 139273)) (lf 12684992677) (lf 13624729795) (lf 6577242150)) (node (node (lf 13745439023113) (lf 15704342535) (lf 13745439023113) (lf 13745439023113)) (lf 3825623077) (lf 8560226109437932765320) (lf 139104396091621)) (node (node (lf 4228112411) (lf 138550679928886) (lf 4228112411) (lf 4228112411)) (lf 279256166205571098) (lf 101553901283135817486237712) (lf 141303419117745)) (node (lf 100066833784966) (lf 96111964126363120197550110) (lf 8389353557) (lf 3326211))))) (node (node (node (node (node (lf 548883) (lf 3260681) (lf 548883) (lf 548883)) (lf 26940786647049) (lf 106115691405487) (lf 1024085)) (node (node (lf 1319057) (lf 3195211) (lf 1319057) (lf 1319057)) (lf 3288719403) (lf 8338874188302428700867) (lf 132506789159081)) (node (node (lf 252219172996694024) (lf 16912539772) (lf 252219172996694024) (lf 252219172996694024)) (lf 4093943829) (lf 58829979623499) (lf 139104127590605)) (node (node (lf 14966595743) (lf 119859250413626) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 1080978823360118928) (lf 9445818464106941382832))) (node (node (node (lf 319495) (lf 3227925) (lf 319495) (lf 319495)) (lf 128104984289417) (lf 9371810785588751483038) (lf 827491)) (node (node (lf 10403111059) (lf 3211631) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 125908377182403) (lf 486447590205374506)) (node (node (lf 7969822186296669536392) (lf 14630469649) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642841239) (lf 1679437) (lf 69826572574799)) (node (node (lf 87045020344130017658339344) (lf 125357748158536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738222026781) (lf 14698569875) (lf 8389500989))) (node (node (node (lf 630813) (lf 3227941) (lf 630813) (lf 630813)) (lf 10994736881380318609451) (lf 106115691323553) (lf 59930162274341)) (node (node (lf 117108257235091) (lf 14228168788) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783085) (lf 5302181955) (lf 68727060930667)) (node (node (lf 102815008776339) (lf 109961363914776) (lf 102815008776339) (lf 102815008776339)) (lf 4362543159) (lf 15906480325) (lf 140203773485231)) (node (node (lf 1351717) (lf 128658162139236) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 118761551593620) (lf 141304358887647))) (node (node (node (lf 1302673) (lf 3326257) (lf 1302673) (lf 1302673)) (lf 7315267629) (lf 5033730115) (lf 1062977070778040484)) (node (node (lf 87421443301523) (lf 12483354682) (lf 87421443301523) (lf 87421443301523)) (lf 417827) (lf 43985364615176) (lf 110016824881924623630434348)) (node (node (lf 10537361557) (lf 131952670539816) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 16040714439) (lf 132507192107241)) (node (lf 30239321546787) (lf 35738356211743) (lf 120410684874907) (lf 141304291885296)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (lf 252227970163572744) (lf 106115691372703) (lf 8389304397)) (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 55531042021443) (lf 131957033337000)) (node (node (lf 88520954929289) (lf 11274616849) (lf 88520954929289) (lf 88520954929289)) (lf 32988704571412) (lf 12175328519692063703115) (lf 8855504637150434525356)) (node (node (lf 12819095703) (lf 138550948364346) (lf 12819095703) (lf 12819095703)) (lf 105015911276715) (lf 6107603027) (lf 679987))) (node (node (node (lf 1368199) (lf 3227927) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 35738356162593) (lf 876643)) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (lf 8781505959783715651750) (lf 125908377247941) (lf 130307900334283)) (node (node (lf 32437539397651) (lf 15704342545) (lf 32437539397651) (lf 32437539397651)) (lf 7010591510958326464662) (lf 7315497035) (lf 7449960495)) (node (node (lf 725166411895472272) (lf 139651399532616) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107771) (lf 5704933397) (lf 140754468831420))) (node (node (node (lf 1679505) (lf 3227943) (lf 1679505) (lf 1679505)) (lf 129205167055019) (lf 141300197728433) (lf 486444291670442020)) (node (node (lf 954848892909928580) (lf 16107217008) (lf 954848892909928580) (lf 954848892909928580)) (lf 132504104607919) (lf 113812943986883) (lf 59930565189709)) (node (node (lf 837756402579759250) (lf 128653061865496) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543129) (lf 5436465223) (lf 1144046262788145326)) (node (node (lf 55528357404707) (lf 131957099724906) (lf 55528357404707) (lf 55528357404707)) (lf 139101174472861) (lf 5503500310) (lf 140204310388927))) (node (node (node (lf 1433735) (lf 3309885) (lf 1433735) (lf 1433735)) (lf 11879686315) (lf 5570617411) (lf 7449894983)) (node (node (lf 6715326495144419672198) (lf 13422878792) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405331) (lf 128107132035269) (lf 132507057873101)) (node (node (lf 12684861589) (lf 105565330604086) (lf 12684861589) (lf 12684861589)) (lf 105565532782744) (lf 62127843434573) (lf 132507192074417)) (node (lf 30239724199971) (lf 34638576148527) (lf 120410617757850) (lf 3162371)))) (node (node (node (node (lf 106662426886276) (lf 3162383) (lf 106662426886276) (lf 106662426886276)) (lf 101716705222823) (lf 105015911309487) (lf 140202699612319)) (node (node (lf 3422740499) (lf 3277149) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 11953868503918762827842) (lf 61030211084363)) (node (node (lf 119309428007063) (lf 12482723857) (lf 119309428007063) (lf 119309428007063)) (lf 30239992635415) (lf 129206375243971) (lf 1957999)) (node (node (lf 1318945) (lf 119859653066816) (lf 1318945) (lf 1318945)) (lf 855787295844221098) (lf 680003) (lf 2023603))) (node (node (node (lf 9740061028098951421958) (lf 3244315) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 1400875) (lf 292768064398032928) (lf 7181459491)) (node (node (lf 1946329107) (lf 1089553) (lf 1946329107) (lf 1946329107)) (lf 35737416605737) (lf 8412670172895966150788) (lf 129207851638955)) (node (node (lf 10404224882845128286226) (lf 16912449553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9076653869361651826838) (lf 630853) (lf 8523735087)) (node (node (lf 2617548835) (lf 131955623329876) (lf 2617548835) (lf 2617548835)) (lf 8389140541) (lf 119311307530389) (lf 2089087))) (node (node (node (lf 1417373) (lf 3195179) (lf 1417373) (lf 1417373)) (lf 128655344124075) (lf 7121298999747529801888) (lf 130307497681093)) (node (node (lf 30238650343447) (lf 1105937) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607913) (lf 1646665) (lf 68727060930661)) (node (node (lf 237595) (lf 100066832859176) (lf 237595) (lf 237595)) (lf 466969) (lf 7449731143) (lf 62129856946225)) (node (node (lf 6778331173) (lf 139654083887216) (lf 6778331173) (lf 6778331173)) (lf 1135011022429847708) (lf 14564360344) (lf 1153061708850118846))) (node (node (node (lf 1695919) (lf 3309887) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 13624713411) (lf 7382777926)) (node (node (lf 819742003734659206) (lf 14630838362) (lf 819742003734659206) (lf 819742003734659206)) (lf 12282388627) (lf 128107668971721) (lf 130307900350637)) (node (node (lf 2214846487) (lf 125356540198966) (lf 2214846487) (lf 2214846487)) (lf 2287666513556575436826) (lf 62127843418185) (lf 141303419347121)) (node (lf 88858040197222780681601030) (lf 69823216705567) (lf 1024091) (lf 3227907)))) (node (node (node (node (lf 1613957) (lf 3293455) (lf 1613957) (lf 1613957)) (lf 128104984289445) (lf 140200551866527) (lf 139652943691934)) (node (node (lf 10134659219) (lf 3195245) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 117111478853827) (lf 495455339820105802)) (node (node (lf 119309428007061) (lf 13422362641) (lf 119309428007061) (lf 119309428007061)) (lf 252231819058266134) (lf 129207314800843) (lf 62129856929839)) (node (node (lf 35736342732825) (lf 138551351017536) (lf 35736342732825) (lf 35736342732825)) (lf 855786745484361882) (lf 14698586323) (lf 135255098540210))) (node (node (node (lf 6198790635083801870468) (lf 3244321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 58827831894059) (lf 106115691421857) (lf 128658163130562)) (node (node (lf 5704458261) (lf 12214902838) (lf 5704458261) (lf 5704458261)) (lf 91880723694654925561987088) (lf 4899528771) (lf 1062978719843958954)) (node (node (lf 120407194837147) (lf 92369177608216) (lf 120407194837147) (lf 120407194837147)) (lf 3825655833) (lf 13758980293) (lf 132507192090799)) (node (node (lf 2886000675) (lf 128657491050586) (lf 2886000675) (lf 2886000675)) (lf 8389107741) (lf 972894631594852500) (lf 8523726910))) (node (node (node (lf 385055) (lf 3178801) (lf 385055) (lf 385055)) (lf 4094009387) (lf 9445602264933327044768) (lf 130307766132901)) (node (node (lf 2080563219) (lf 11275395112) (lf 2080563219) (lf 2080563219)) (lf 8855301943827363070096) (lf 44535120437257) (lf 68727060930605)) (node (node (lf 4093878293) (lf 116559507521576) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 16040730831) (lf 62129789829168)) (node (lf 94569275629700) (lf 35738356244527) (lf 6107586587) (lf 141304359002353))) (node (node (node (lf 270353) (lf 3227973) (lf 270353) (lf 270353)) (lf 15906218149) (lf 14161600707) (lf 7382548518)) (node (node (lf 18143619768329) (lf 15704580202) (lf 18143619768329) (lf 18143619768329)) (lf 3825623061) (lf 8560262138234951729288) (lf 132507057823949)) (node (node (lf 4228112407) (lf 139650191573046) (lf 4228112407) (lf 4228112407)) (lf 270248416591036442) (lf 114912858317001) (lf 9445818464107210014928)) (node (lf 100067236438150) (lf 96114251527134608856825886) (lf 6107602973) (lf 3350935))))) (node (node (node (node (node (lf 548899) (lf 3326217) (lf 548899) (lf 548899)) (lf 252227970163589156) (lf 106115691405471) (lf 696349)) (node (node (lf 1450129) (lf 3244363) (lf 1450129) (lf 1450129)) (lf 3288719399) (lf 1613893) (lf 131957033566408)) (node (node (lf 252219172996677640) (lf 17046683655) (lf 252219172996677640) (lf 252219172996677640)) (lf 32989107339300) (lf 58829979607107) (lf 139104127590573)) (node (node (lf 10671579287) (lf 125356808634426) (lf 10671579287) (lf 10671579287)) (lf 103916399648939) (lf 1080978823360086160) (lf 9445818463007429755056))) (node (node (node (lf 581639) (lf 3277077) (lf 581639) (lf 581639)) (lf 128105521160329) (lf 1581121) (lf 7181475939)) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 117111747322053) (lf 495454789460115498)) (node (node (lf 7969822190145161576584) (lf 14630920282) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 100617327796375) (lf 5436448843) (lf 69826572574767)) (node (node (lf 88521357631641) (lf 128656283091016) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311931) (lf 981901281160872082) (lf 8389492796))) (node (node (node (lf 1207006484530167824) (lf 3309861) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 102816082665643) (lf 141300197744817) (lf 59380406698052)) (node (node (lf 117108525670547) (lf 14630821978) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 5302181955) (lf 62129722712141)) (node (node (lf 120407194820755) (lf 116558433779736) (lf 120407194820755) (lf 120407194820755)) (lf 3825655849) (lf 1062963875027697860) (lf 1144046262788374734)) (node (node (lf 2751766563) (lf 131956697071716) (lf 2751766563) (lf 2751766563)) (lf 139100906021037) (lf 5570617367) (lf 141304358887615))) (node (node (node (lf 1433745) (lf 3178813) (lf 1433745) (lf 1433745)) (lf 4094009381) (lf 5570601027) (lf 1044961022799544484)) (node (node (lf 100615582834835) (lf 12885426183) (lf 100615582834835) (lf 100615582834835)) (lf 417811) (lf 128106595147973) (lf 110016824868412175078228012)) (node (node (lf 12684861595) (lf 138549740404776) (lf 12684861595) (lf 12684861595)) (lf 105565532897448) (lf 16040845519) (lf 132507192107185)) (node (lf 2751782947) (lf 69823350956087) (lf 122060489244874) (lf 141304291885248)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (lf 101716168335525) (lf 140200686117047) (lf 8389304349)) (node (node (lf 1812111379) (lf 3211601) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 55530505183301) (lf 1080992018976014504)) (node (node (lf 119307817394327) (lf 11275477032) (lf 119307817394327) (lf 119307817394327)) (lf 32989107224596) (lf 120410416455883) (lf 9298240007368015970476)) (node (node (lf 14966579351) (lf 139650460008506) (lf 14966579351) (lf 14966579351)) (lf 105015911276699) (lf 5704933443) (lf 6577340466))) (node (node (node (lf 1630343) (lf 3277079) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 292768064666533936) (lf 811075)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 7822338331541218279556) (lf 130307900334251)) (node (node (lf 50031738724379) (lf 15704662122) (lf 50031738724379) (lf 50031738724379)) (lf 9076653869361651925158) (lf 5436448837) (lf 69826438324303)) (node (node (lf 864779649745649808) (lf 119860995244116) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723570860077) (lf 46734814781461) (lf 17181941948))) (node (node (node (lf 1286277) (lf 3309863) (lf 1286277) (lf 1286277)) (lf 102266259734699) (lf 141300197728417) (lf 59380406452260)) (node (node (lf 1237015) (lf 16912523388) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 109964519030918) (lf 59930565189677)) (node (node (lf 981871590655615122) (lf 131951596797976) (lf 981871590655615122) (lf 981871590655615122)) (lf 532537) (lf 7449747535) (lf 1144045712696787118)) (node (node (lf 6778298403) (lf 138554169589866) (lf 6778298403) (lf 6778298403)) (lf 864795044787617948) (lf 573462) (lf 140204310257855))) (node (node (node (lf 1695879) (lf 3162431) (lf 1695879) (lf 1695879)) (lf 11611234469) (lf 6644359235) (lf 7449894951)) (node (node (lf 711652314142883974) (lf 14227767303) (lf 711652314142883974) (lf 711652314142883974)) (lf 3959840803) (lf 128107668906181) (lf 132507057873069)) (node (node (lf 846764701413228692) (lf 109963377180726) (lf 846764701413228692) (lf 846764701413228692)) (lf 1531963) (lf 5436465225) (lf 141303419347177)) (node (lf 3154436131) (lf 34638576148511) (lf 999919527894007962) (lf 3187075)))) (node (node (node (node (lf 1122437) (lf 3211535) (lf 1122437) (lf 1122437)) (lf 128105521160359) (lf 105015911309471) (lf 139652943790286)) (node (node (lf 5570224147) (lf 3342685) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 11953940561512800755778) (lf 61030211084331)) (node (node (lf 101715631349909) (lf 12483436602) (lf 101715631349909) (lf 101715631349909)) (lf 34638307581975) (lf 129207314784459) (lf 7584211051)) (node (node (lf 2214846493) (lf 125357211287616) (lf 2214846493) (lf 2214846493)) (lf 855787295844221082) (lf 679955) (lf 1859795))) (node (node (node (lf 9740205143287027277830) (lf 3277083) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 25841543503907) (lf 292766964886405152) (lf 15772459235)) (node (node (lf 46731190509587) (lf 1187973) (lf 46731190509587) (lf 46731190509587)) (lf 62125695672361) (lf 8412670172896167501956) (lf 1071986469458690250)) (node (node (lf 10404368998033204142098) (lf 16912621692) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653868811560468630) (lf 7315497029) (lf 110621361578709332567638062)) (node (node (lf 2885984291) (lf 138552693194836) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 117112149942421) (lf 1040494))) (node (node (node (lf 1679517) (lf 3244331) (lf 1679517) (lf 1679517)) (lf 1417261) (lf 9445602264933595545776) (lf 130307497681061)) (node (node (lf 2080579607) (lf 1187975) (lf 2080579607) (lf 2080579607)) (lf 7084346957107568115856) (lf 44535120453701) (lf 62129722662989)) (node (node (lf 2214830101) (lf 102265856147496) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 14027448523) (lf 62129856716849)) (node (node (lf 6778363941) (lf 139654889193596) (lf 6778363941) (lf 6778363941)) (lf 1135012671898615964) (lf 14564262040) (lf 1153061708849987774))) (node (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 14161584323) (lf 7382777894)) (node (node (lf 1253401) (lf 15301640199) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 8560262142083443769540) (lf 139104127639757)) (node (node (lf 4228128799) (lf 128655075131446) (lf 4228128799) (lf 4228128799)) (lf 279256166205636650) (lf 7583965261) (lf 141303419314385)) (node (lf 100617059377319) (lf 69823216672815) (lf 745501) (lf 3260675)))) (node (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (lf 128105521160357) (lf 140200551833775) (lf 663585)) (node (node (lf 10403094675) (lf 3309933) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 125907571876035) (lf 495455339820105770)) (node (node (lf 6789122479188201341064) (lf 13422960712) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253416822489110) (lf 129207314768067) (lf 8523751535)) (node (node (lf 2214830105) (lf 139650862661696) (lf 2214830105) (lf 2214830105)) (lf 1548349) (lf 14295916739) (lf 17114783927))) (node (node (node (lf 7379382255801213173892) (lf 3277089) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 58827831861283) (lf 141300197744829) (lf 1876069)) (node (node (lf 5704491029) (lf 12483338298) (lf 5704491029) (lf 5704491029)) (lf 91882494582086001678942224) (lf 5302198343) (lf 1071985919098699946)) (node (node (lf 102814874558611) (lf 100065759117336) (lf 102814874558611) (lf 102814874558611)) (lf 466999) (lf 15906480331) (lf 140203907735759)) (node (node (lf 3422871587) (lf 131956025983066) (lf 3422871587) (lf 3422871587)) (lf 95509714830349899919622172) (lf 118761551708308) (lf 141304358953199))) (node (node (node (lf 647199) (lf 3211569) (lf 647199) (lf 647199)) (lf 7315234859) (lf 9445602263833815416992) (lf 128108474179749)) (node (node (lf 3691175955) (lf 12214255623) (lf 3691175955) (lf 3691175955)) (lf 1466419) (lf 43985364631620) (lf 68726792429645)) (node (node (lf 237589) (lf 119858042454056) (lf 237589) (lf 237589)) (lf 106115288719529) (lf 14966972619) (lf 508967238280806448)) (node (lf 125355601207428) (lf 35738356244511) (lf 50033282596890) (lf 141304359002305))) (node (node (node (lf 401425) (lf 3293509) (lf 401425) (lf 401425)) (lf 15906349229) (lf 15235342531) (lf 132506789388489)) (node (node (lf 18143619751945) (lf 16107044871) (lf 18143619751945) (lf 18143619751945)) (lf 4094058533) (lf 8560262142083443769480) (lf 132507057823917)) (node (node (lf 10805829787) (lf 105565599039546) (lf 10805829787) (lf 10805829787)) (lf 279255615845777434) (lf 132505178595529) (lf 9445818464107210014896)) (node (lf 1384489) (lf 96114251527134608588390430) (lf 8389353549) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2307197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e45b84ba387b21c543ea4ba1970e1e725cfc1d5148d2e760ea864a97371e0c5ccc6c10c8d2e5e38f87b6972b02f41854b9383d619da5c8c1d5060d2e3e1d08378971b012c45b81dc9717047408a80ae97130b843c74b87802618f25c2c58b15d92e0e4918b818b16172a5bfc3a1122d2df6032804916f702b40a74b79819e172a051c049116e028c0664b7781b2172a5bac089010e1ce4375878296e70aec3ae4b718e2a19d25b7c7190f6d2db631386c30c912cb65968106963f24bc26b8b69126e189c32486c10d8624cc5ab8b1e96d70e7c3d94b698c4e2d9e365864896cb06643104b63808e1424441880896c30ba457c4b5f89ae24bc5aec6270c912d6e29185ee96b31f743d64b578fba1eaa5aac7290ce92d4e2488aa496a315e43ad4b4f8af21d8a5a6c3c5122d2d2e394867696931c5433b44d789ae07544874b47840210ba5a2c48f0c8d2d0e25d84e0968316543f74b3f81b22cc259ec4870b852cee36087b296731b2c3d34b3783d619ea59ac5b30c0e2cce2c7859114012cc61ed831a965f189c36684930c8d2cb60d1891a9657189c5194b29833a02ec0804b2787b20cda3f8c8af0fe12c960d18436942328440314b21867e0c724fec04713fa21223f9c26704c210da33cc0d90a5f0b8418e44d7925e189c33c89330d861c5c0e286470cee1d740da826103fe234c043808300f219dc33a875b0eba078c231852f09ae1534114833916421fcc3f8880b10f60024023849505ce02dc591c16106112c8614388d300f2205c425885f00c607d415e83e501c22c66170831a8cf324bc33c8b19163f24ec58ec7290f6d2c6e353869f0a5a142258cc7dd0fc224dc48d8b178d9627ba58ac19b07ca10d2589c087010608a411981e30d0a2c2448f4679925e022404386790d821e0c3c387150d0a2c4a575c087010a0d3c19f8aeb12352c4e48f862713f52c3e05d830894df02f45374679838a24bc31380870106191c33c83390452078c33b892f0e2a1ca449d8b0f16230cfc4894b0f8f3e1f542078b05869e246a33cc92f0c4e07142438679123e021c0418b05161b08a40f18b089617068c3104b05925e189c0e284870cf2247c24489fb160a2c26261867a960f0e842184b058e5224ec3968715036a2c1448986730e56234c03c8a310b9d2c160ff88d306221e7c1af81f50faa246c42583d908321fcc48b87f105c60e841bc8009011e0c2233cc089010e020c3428785045a13ec38a81e3097219e2581c22d16031c540f1867695ff0d3c17183a1060d2bf6404804695f70b8c57cc58b0f1d2bde116890e95eb021c0428339067e1154201891295e709441ca4af18812116a503c2e70fdf1fbc5034aef923e2bb626185c895d7244c574c40f08b92b9e38a89fa95cb02f41844ae38922191a441c8ad11050f4e23a853d09690f461e9805507a12b862ce85e88e071f8c3814adf814e03b2535c3cd14d52b762a185410cc52b6e1af832e95b31eac382870715b11c0e3d587030e022b6602d83cd0f5d2b5e1a88033020d2b562b085570f092b4e39f857f0f092b4620787d6959f0b5422b4acd8e2a1ee2565c6c10cc52b2638a87b6958f0fc43dd4ac587ce1ee2561c1e306651d7e360875e95830f9c3dd4abf832a049a55ec06307f621ce40d88a710e52aee1f087ba95731ebc55bc39f061d2ad631689fa956718dc3ce4ab18346041a3fec0630ffa207a557c4350eaf1d5c3104aad875a0de2555c5790c412aa63cc86b8954f1e342d94aa58af21392551c14b07392a861e287ae953f1bf402d4a9d8e661eda54dc6c10f4d2a163808a8495331c7c54bc6250ce92a562618a938c4a19ea548c40314e92a3e1798419072d2a3639a87b895170a9c03b4a898c422a1e2a787b6950b1c0c02d4a83894e16ea540c2e9063120c64568830906722bc4194a7d85e629f253fc2f30f3e0cc4224839694fb0f141cb4a7b87b21eea53cc5c90aaa1eda53bc7250f6d29d6179833094e70ed41874a718c5a19da537c58b0b6529b6383805a94d70f2c02d4a698b121e3a533c71f0f712996260867494c70bd400a484d91562132530c7df0f55297e255850094bb1bc43d64a5b8972172252cc62d0f1d295e26184e094ab1ca43dc4a538b26294626585c890b320dc4538858949f0b8c1d68306949b18bc525c5950f1d2926248864a948f18943244a458db61b740234a43910622b443c4a418cce19942a286ff00b528fe31386cb0d3928f629f827300b528ee29f87aa94731e6c1c485e8946f091c1cc4a358e7e1f743e94a338d86191a518c0e101be27aa517c7170eb528b60e2830694570c1c514c1c50cd1289e058830a944b0e5c0c885e89447052c2f44a21880e0e5a50fc0d9063528760f5831894370e5c3ca87d494331854309807693ff00240eb89fe942f0f244fb4a158d721afc13f853f00b5284e3a2874300ed284640b8a0f808e28363f9880a94171c5c33b4a098fde02e4503c7ed0011281631d851f0d79280e31d8014940300244ffc0470fda27f6456880893f7130c33a49f98ffa22424fbc6f90dee016a4fac51d0c26179a4f9c3f10f7127c636a89ef876a1e9a4f6c4cd0a3212124f5c1f103e627a600480630fe222bc40b49e7902e018a4f2c2e90f1d278e23c84750d6d27861b1812693bf25b44eec35912a9276e19f834f12d927660a6800b00b5) (q (ReplayFast.packedGroup 6 0x61c0c780150c72127c63587db073209443558662844b04344b880f105c21a0c06788f1067e0c740f1823118e600ec22a818101e503c608688f1044a11345f980f5030e03c43ca839681e3089422688f1021a2fcc078803b05aa26d44d88c8b18d508964d88b21137223c40868225192226d462887b6992323c40868c8f0ea21f92647c3c518bb11545f9818101e92c864d88225019e04344b887e10fbe26d44db86d5148e071411581e305c22c82628c71518ba06042278bf301e9089608688f10d0a26d4628844d044a2e5c4dc8c8b17e61e54646c0f5030e0e5a645c10d11e21f7c5f989b701ea1b540c78c6f0e2a1f6a628c6250d0a26d4067810d12e2109c1b781ff11e224844778c8b13721f7c4db86d50c920714170833f063a0c6c0f181f3045200ec079817118fa3142645c68519132e5c4da4c8785420e72642cc6908a9320e0f886310ced320649188c5073e0f141e183c1060e26dc02d81c509521e9c63fc6c10cd531f6390872310e7018c43983fc98f714fc3874c79872e0cac22a4c77873e28b263ac49f0cc531ce1cf844d060e07141154bf385ee2fca637c6250c921d7433b81c518db0abc62bc1e304510cae0bf8163035904361af810d065a078c19589a1098619ec501c7890b910cae19589b106be280c3cf89b90f220bcc49188c50d061edc38a871f0e5226d44d982d50dd2314c3c0824b0ad6315c509c1950c410cae1af810d065a078c312832b16122682195ca030c4a0d7c086832d03c61e7c4dc879105e6248c4628c4d0cee26d438a872905aa1a144d98c530496315c0ca86210ad61e143c0844f0dda0e5c0b1805a821b280c195835f124631bc5098c6d136a0b54340845d08ae08c40c0816b021a06b2509cc6f14060cac067835f118a31b44da82d508ae0f04509868503c208aa638c7b7137131be501832b019e0d7c3cf89b905e6248c63689b505aa1edc40a871513421a141188c5d0076060422781ad02c60e5a630cc610ce931b6501879f18d72e5c4dc4c69873e1e9a632c6d50f4d316e3ea87d70ace063c03b4a0386be2a440678a03142720544d04a0398b626e41af82f3065e07dc0f18a91019e23c449188c51426061c0c780eb151e0e7453e87d7002a0e7c1e183c1136e1f843d3805b04a226d436086d50936280c4d886830cc5284e478892300ee31943ed8715142619dc633c62d1365319630985cb18c7164c4d74c5b86be0bcc19781e31522033c62d89a1098619ec630c7890b99316e462892311e20d7c54887b70e2a1c7c4da872913660b54067868518b6251c2ea83550b9e12e462e8195020a18840188c5f8ad613fa62ec923118a117422a87e3073e0f0c1e089b70f4e016c36085810f01316e34282f306be2a4419781f705aa039c01d8c33002a280c1198077099a314c2bf84fb0496127c0f04c598952198a62bc923118a117422a87e3078626dc02d86ed0d6e17d428b89ae98a70e741ca81671429310615082a90506078c49088ef18a61c84261867b09c61e243c585cd18820c640be8c55806a018c60f87fe98a71d6c33b86c10c4618b435c89b2953f1b043b1470b8dfe2a7a384c70900b21c2a5d0c0ad1741314636a875b0eba291c2b88261189f0af40318c1f10b93136312871f0ced312e4f987b918930f844b64c4780ae015438643358bce09fc0b38a3b00b50cb619a87950659205626185ce9013203c453883f101222b440a87bb0f6e0a5c1fc8063151215540d28c4581b2173a621c3f90f75310606c85cc96f70bcc3ce83950736105c5bd4c3f854a094261ec621187715342e44c39889210fc1974c3780ae01641e74c358af21c5c362875a986710340748330986326241d38998985f00743334c2d8a86160a615c62515c530a61748c2787b60c62545c02d151530963a0841b0fa9308e00c801d0b81308617182e112d512062f485eb0902148a60fc8ad1029307623a8522983700640b68a849833006400e85c2982f1f6c3e984090fd5228e45688a2982b2b2449d4c1380c6038c40d88a7105d08de1728237038530461718306981f1f7c5754c0d88320cda605c2e1143d30260f1867a980f0aec3b14bc78112020c25c84c3178d30161798336980718945ce4bc387b22f0a600c62d0e522e4a5ffc2e1067e0c6a5fec6b5073903b61ec8913010e02141f883e7122e246c1e28455022a03b25fdc0ab0299298e45b88d714c52fe6032804905e60bd40a64bf78d822fd638a86b895bf0f643dc40ed80ca235c0768adf17e702941cb4bf18e2e24ba5f7c1d506152fb6044808311ae01a427f8501093a134a5f5c729125d2fa601984e097cf164c2e44a5f8112020c52f4be589862f8e2bc84de97c3019c03486370e952f7e1f087b897bb0b8c1844bdb838a2bfa5ecc92f0d86135c5ae4bd7862e19f25eac31b14620c6240cc81900c52f4e26185cc97671c545d989fa95d70ce45754bd1819e047a5e7c59315d92f36340890e97971f7c5684bc98b26172a5adc01302962d6a5e3c4f9123d2f1624e86869787033c18d4bc18daa191a5dfc0cf0b9d2ef6360866497771f2c35b4bb98d0a243a5dbc1eb06392ed649787390f052ece39c862d125d2ec603480650c392ebe3c58676975b0e7c22a4bab8806245a574c087010a1f7c5744ba98e2e18b433a4ba785c20c1a5d1cba308692e961ec87d496e3) (ReplayFast.packedGroup 6 0x4344b882e10672109c1b7892111de15e406c831b063a0a4c31085cf033212fc439421d81e2268410e8c6b10e13266170833f18f30ef462e48718ea21f942bc83c50ec21884157887098d7087438f89b898bb057c1844a198f1a0c7210ec21d021a03c44d088f1124623143ef89b70af2325c50c87910f2a130c61a84e309be26cc018848718a609340fe8231055e2d3c36086d50cc626c2408c0471132204210ecc6b0ea204344b880f1134223c449188c50fbe26dc2bc85d3192e28643c887950d0e130c61a84df09c626cc243803118a60b8419f824d03fa3174157821d169e1b043344c5d84520714183830b073e02c462e812518f1325e38a8c418986280e5018674943304344b880f1134215e40ff88f112461f6c31085f5032a26bc50c82c908aa0cfc1cf8c41055a093464ac9b319271b143d34c8d8efe150c3c2487d830a1172355c2e101b20cf418e40f1821a25c421381ff09aa03c419c8365128e32344dc87b701e20d944a3810d12e20b8435581ff084e135419c8c8d10fa26e2648c625136121f638a84d512421ca438f89b3136a0b54342877f0d821ba437589b1136e189443e878e991b0b841b7892111de1ed462880d9063a0c6c1498c8318c2132c2648c8d02ee21ca646c105020200e40598c8190021fc63f8800890ff226443f4c5181b2314418e4aa998a21eda355c0f1067204344b882e106ca251c06c831d1552175462886aa98bf02cc04d46ab85c2036418d831d13621a0c49088ef18c212e426484cb16ee165c4f581770d56317c3104c7188da1e3a554c0f1067204344b882e106ca251c0ff80d9063a0c6c1498aa918e2109c49087e10fbe26d44db86d50eba1d6c3d38577077a0eec639c2bd141b011c506885e955303646284a9b95520e5243ec7a70c8e0ef41dd860908ce08960238495101a086e455887c833f0a24143831881e304344b8819f0436251c19e82e10d0603c411286ab032a320422c42258436251c0cf810d12e20cf406c82e1063a089416a89b5055e17546394225821a25c40cf821b128e0cf434180f108ae11741cf81950d562a6a10dc10d12e2067c170868301e2248c462803b04361e443ca833f044a0b241678c8d00b612a433186670de607141288307191f0e7c1ca4c8d878606ac22c421b918a03c401d810d12e2067c170868311e2248c19f822505aa0b2416789b5043632340d581a900b601dc254857d09f615943ea8c6a991b11646458c77873e316e0588308844b115c63b8232833f03c44d88225021a25c40cf894701b20d2462d82d5136a323416482af084e0dbc3d082e1191d21ee457887a98b704344b8845708ba0e7c0ca86ab05c20c1c62d831c833f03c411289b1033e0b544da8c8d05920abc0868971084e0dbc3d082e1067e323e3ae87b511e2248447789230e2a1f6450c89af0b26172c2e480e10ce631f418c4c8d8d821b54637c9b716430f143d64225936203c459082af05aa0b244da810d044a25c2590c10d12e22c844a380d901e2115c22e839f032a0b8419e8307063a1aac62dc1c518ad2c864d880f1021a25c40cf82af05aa0b244da82258c4a31ac478892111de248c3ea87d70e2a28643b086770cea26bc2b884c90b2628c42e5421b81e223c44918c5b18d5067e01d89b101e204344b8842706de24844778457073e0b8419f8307038a08cc114868503c626d418e8c4d063218940708c7d0ced03c60868971118a03c40cf8795044a114c226839716420b8419f89f91916251c06c831d0d060b544da82af0f2217546378c5104362ef43ae4b21833e089416a89b508a60abc086897101e226c459082e1067e322c4a380d9063a1e843ef89b70daa31443ae4c8b8076047a590c19f0f2a08942268397118a27e604f8165019921c60ca845487fb0f143f2419f844a0b544da8c6b021a25c4078822513f226c4164833f05c20b544da8453055e109c1b7892111de1ed43ef89b71642251c2ea80d9063a0c6c1498c730d56067c0cc83fd10e221d445788991016207452280630eba153c3b14c738d0631be628876118c215ac25c84fe98a319cc2e74b2192e20b8434188f10076047c058830b038a07f41174af38f3218dc57949f9844a0b544da82c9055e31ac47889230fbe26dc36a875d0e2a1f6c50c881f8bea26ba112c10d12e2089434182e113f20e7c40f4a9b85c228b411949f9821a25c411282e10d06248449188c508aa065419f86ab046608c40e281db03c60c1c185831d02ba036406f8947018206ac412805b115614944068047077626dc38287b2844b04344b889b1153608941cf82e1103f0cfc1838c73038a078c119831d007603644a3422593622a6c086897109aa24844778455032a1aac118822513722c844da87e3136e1edc5448c430f760a5c31080630c12207c4fc857a9643078c62642258fc208944da4a9b8d0a26d454d839f078a31944db4a9b821a25c434289b509aa11540ca86ab18d6089622a81950fbe08944db46ab806200ec4a380d906920412112c6d5148e07143128647124208a463781e30eae19ec3b184c90aee1254305887d115620340eb804681e3043447880f1044a1e54355844d17e63232355c791021a1a0c4788923118a323c4db8c5d073e0f0c1e0805b09522a6c3314225821a03c434188f1118a089416a82c9059e11344da8bf301ea))) (q (q (ReplayFast.packedGroup 6 0x2dbc4bb4cf393a22754678c7170d3933be0c5814c99db274467089ca99d72c7c4954ce98c4a339e365864699cb25fc560896a99c722bc4538ce18c4e191a669ccd3139a1b2c4e34c2f803630ba66fc5670e9a186e038861c8c2f186c039861699bb01bc035861c99b71da43b786b699b3167c31d879c99af063c0774cd5831e03d2020c08300810d061a08955068624f21a0c357068224fa669c6c50daa2712668c00b05f1333e2fa89ba999b0a84127804b001d332e4a480d912e533261d687a6998f0b6413c826d0d7133162fa8888998711d42508cb499830be4015802d065932fe02b814c997b189465dc1eb19731e3c33d8cb78b8e0c7265ac6b711f21c4a659c6b9196323c43344caf83aa293a653c59d0a3e145c25885ba94fb0b8c1a58b9092130f6c1a0842e920b25bc17a88ac920318dc2ce84a511fb147c24248f98d6e09cc35f48f583460d5c21b48f184de0772476c2e911d30f6c1a08a1c91c3074c5234015919a005246ec8c511c1236646088dc91af22f446c48cf919e235a46ac8d111a922be46588ae915b230c45648ab917222aa453c8c9114d227645d889c913322fc44c4889918e2222472c40314f901de45b8076910b22dc4424877916a21da014c0170051007e458801e83c3006c0f048b38532329a020c017008100f600b803c807f005c01f403780f600da01ac07b006900e603d8038806f008401b4035804200d201cc021007101de45980768023004403b400f801e01da00ac90100292386478801491bb23a400a48d991c2005246bc905002923564848014915f23f400a48ad91da0052455c8d90029229e47c8014913b237400a489991ca0052444c8f50029221646b801490ef235400a406d80da0052035c06b002900be0178014805b00b400a40298052005200fc01f002901be0378014805700ac00a404790ee011a004c8770011219643b886490a321dc428480790ee201a031c89900c51fe644c87f890df2264444480f914e203a3fdc8a70ff51fde45387f6900b229c40247f591561fd2422c8ab108920b6455882c904b22ac41248039156200a42ac8af1139214e4578884909322bc42a4843915e210a411c8af104520a6456886e903b22b4429481b915a2122409c8ad1051018e40e8062901f206c03140479026011a406c80d008d1fee407804680131fec00447f98ff200223fbc7f700111fd63fa800898fb1c7c63e4a31804628c24f5c02513d52e860558ba096b716945ad410d8c6e0432594c34d165132b638b8ab494ff106453f4c3386c230ca160c07f05810afe03f82be834b01f40d242bd80fe0af2071c02301c507d601281f48af702042bd41e184de0782653c087194d30b60448c2c96eb1f745ba4bcb8f3e2f2a2c3c0890b0d134e01784d2899f00bc26744d1805e1342259c01d0965010601480408b0702242c1458581121612065c0190195033600c80cc85b3021c16c42d7810e0b5a16ec08705b906c604281b0807b00a401e41b3810a06ca01fc029007d06b604281ac81df00ac07740f3805603ca07ac02b01e912be00e84ae85b7021c16d41af810a06ba0fdc02d03f507f601681fc83f300b40fc44b5803a12d2258c01d096112de00e84b69957006c0f041df8036077a0eec01b03b90cae042832a93f300644fc4c1d8a7a30721e9c01d07a532a6312862f0c621fb600481d90fda22b44204ca784da0b6a652c1a3069a10c2651c05907ad327e01d8126993b14742f34c9b8a3a1ada64ac77f0aba1e1a078c0f1081229ec4dc4a138a3a15a2438cc951369205e01d812890170bdc1cb480982c6116210ec60b0e5e018c40b88af1016326c36986d1008d043637986b70a7a198a07fc18b072d03c607887b7101103c610e80f1154226da078ca13136a0b5407889a110e20d944a3810d12e20ce44048c9d073e03fc3d34c9d942626d416a8809043a04344b8845b032a3272630c6ed0dde016a509c0f1134221c41b2810d12e20ce410e81ff18c2284a637c24b072921c6404821d021a25c449088ef1246231465189b505aa115c22e839f078a0f0c1e08195136e016c170833f193a0c1c3d3852504d2310c30587b9151221c260fcc1f00c5318638f880898a309cc128480981e226844dc880906ca251c086897106720b8462880d9148b130c6304a1385c2251c21389210af21d6c3b086c104ca067c15e885f115e202c63788731489202610e80f11342284c1e289b710121b0465189b505aa11740ca8c9f0e2a1ce455a89b2993f327c3c14ca381e226840868971043a284c1e289b710121b04170833f073e0c1c0e283c1124623141e1805b0daa1b144d889b3192e18dc35b853d0cd1284e22b845905aa065455589b4901303c44d0821d101226d416a8c6908ad20262bc8b4f055e284c22e40ff8f6e0b8462189b5193a20242a7855509c61e9407f830890130b84635860b124223bc0318817115e202c651421d821a25c410e89b50fc626dc3f089b9084e2484477860b10120b8419f8c9b194718243d28047194309a41834c9d8c160b8419f8c6b0e2a310c49088ef1512018c40b88af1016326c3608c9d13621a043c08c9f8ad6188224cc4e309ca118c24c4c9d8dbe1b840234c9b8f4e0ef41dd8609008d31ae14b8295063108765cb821c90e702ec1de830890e30fdc508421d81e2268410e8365128e) (ReplayFast.packedGroup 6 0x376c6fd8dd91b0e0c2c05e8e031bea37dc6f6c7bb07ea0fcc691cded034a348a701ce011a66008401282089c0301ec03f820c9bff04ac2f44dfd85160a541034dfb83aa07446fa8df71bf31eec1fa83f3153a37ca6fbc8b111a62b6447b4df5916a01e456c892888d311a43c74ddb9bb61eda6f9cdbb13cd35666f98d589a670b8c0ea8db71a6537ce17187bb07ea0fcc1f0891911ce37646c38d231bda069405e8df1861237be1cf87ae9bdb36ec41d4deb817216ca42cc13710b2090a6f4c8c90de21bec46587191199379e4cc8719133537963ae875b056234626f1c6271bc307543244ddb9176243c38189650e32376a6efc3a11bbb066c2184ddb9a72258a6ecc2e30756358e05f83089a971a6c6a58d6313ad375e008800f0059374e34f852d0d4d358e4b38d63139226dc4b383530f760fcc1fa87b71b72176455d893512060b8c6ea8dd3060e0c240e3815f0e52375c54e89e69baf20cc424824306fa023c09b4dd38f760fcc1fa839f0756374a6eac7150b3a071418580b10e52273c31b88f10d7219842e14dd38f760f643db8a9d133a24d448185d913ce307c50788390e52273c31b8dc30cd21b043748dc513a606542bb845b055e1d8a6e1cdc3136d374631b86f50cd1370e24384ab1b8a26ac0d28dc18ae6368601984e49ac70d4c3db8db9126a240c6e68d63075636826a5c36f1a96234449d8969137216741a987af0f560cd41cf827f1b9a272c56c86f11b820f3a6a5cd4b1b85373e36b8dcb8aee1d6a6d1c1d50c4a2e7c39a8da29acb189c3988d649b87370c4ae4d4b9a960d4c6a587af073e1eac2ce8c1906de1eec1f08dcb1b9a373c56c86f10df624bc5b789329b9f167460c892b1a721c0c4e28b6f138d37360ea8c109b971ebc3d5827f0d82167460c891b079e0cd40b3816d0bda170c2af8487183a1bc44cb8dc983aa193a6dec3cd14d628ec2a285ed1b7a170a6a5c59d1832243c3dd83e112b234e43818d4b12c5371e38f89d29b8b24d43108531112f011c44b8610866b1ebc3d583350bd1370e46289231b8626c456c8abb1325370e462892303aa29f44c98703136a2db469c89b29b83059c0b685ed0b8636fe2af8c1c9b7b027c6774dbb8c0e180c5074db986a6361e1718d869b6f0c2c2d7c7890b5e192a6dac7890c9136ce38f89f29b63071c0e88b329b5f12e454c4dad8b1e16443f74dab9b2a1e3c6d4c59b0fe9369e55d89969b4b07543128b9f153a368e32589e70a6e283a6d0c1d50c4a2e7c38f8d9f8c96367629b8d9b9a82366637280471141358e0ea862706a619246b18c109b2f1c643ad4d958c6616643c74d9383d2079c4f44d91983e21e26c7c19508b536362438d8b8cce198c13e81dc95bb2b742c14d89857610ba6c3c3a91b0b07441834d83857623d26c0c6f10f5535fe01281e704021fd460883ab101935ee4e68579134d1a6e34d8d7b137217c44e14d7d8b1629626bdc2e31af6350e2c98d429af726bc6bcc58b1a8535de33687b69aeb26cc5b789b49ae7164c52c4d718fee20ba6b7c3f1143935b615d834b085d35ae41080c09a572ddc4bc469b8d3634ac4e089d71aaf164c1718d439a861e3a695c2e31a56270c2c9878f0c4617246ab8aff038a18b44e886f1098619a46b4c4ab1359359e15d8b4e9aaf164c171878f0c5a35126a9c1790bbd34ae6a18d2a9a8f1b2457e4d438f6e1e2433685c89a570b8c3c78593118e249c3dd87b707c2265469c872913791a6e1b78d2b1aa627244e589bb0b260b8c49488f71192258449585a90f1e17242e587bb0f6e1554237817d07e60f8440c89971a8e34e40e389c50fea1a6c6a14d5386de34ac2d48d571382259c4eb85931aa5359632489e70d9a283a6abc2e31aae357c4e188f3124a231c4af892703aa29f41a989951a7226f432483071ac71eec3db872f0d9a1b3c1d58d6187ea0fcc5084d5f85c635762c9878e9ab71e641984d578c4e356c6ab88c712be249c4de8d3914fa26526adc96914fa35126abc6271aae243c45d89631a72356655d89589aa707546a94d5783aa1e242d48d529aab0e7c1834d538f7617246a385ca9aa3189c3c74d4f81821fdc4134d4d826628026a5cb6f12c93526412880c9a8f05f46a0802707e61edc2aa880f183e209c17185f70be62bf41d4830d182202341a880c09a8b234449d89d11a72267a6a1c0930bbd3506040807d0c4134ae69589830be2261269fc9270022003c4444d3d892e00244404d3b85c61e3a692cd25026934e63d587af079a27da69bc82d103134d60d287fb107d34ce171878f06163044314862b017e02e41d48d318fde34be3018afc9a5734ac4d889af1a5b164c6964d2b85c617c46954d2d85c6349a695c9bb1a53162c693c6250f1d349641989e69a472a243018a109a430d3c1a989589a3f0d4c19f895494fb0e8453e4d1d84921aea68dc55b0ac613fa68cc5770ae2284268bc989133234561ed83789a2713ac27787809a23229c59c88ae9a1f343c4aa835d127d343e1a48347127934364bb86cb12e9342e1ae8033041934262fa89c2835b06140d64d078e16016c25686689a0b318435b4d0380ea157c35f88f9049d34062b1855f090933fe035806f0c3103ce0c780f299fb156c2c34cfb8ac6134a5a5c62d169533966728cf98f7631265638c4899db33b467bc9d10d96272a67acac712f2)) (q (ReplayFast.packedGroup 6 0x15cc72e84c51a46231c2b98d429c230d4c3dd8e690be63842706c1a5101e20fa6a1c7bb07c239dc1a983f307ea2b1c7348d411c22350c407883f034a359629886209a871edc2aa8a89034a20e44098e388ae71eec1f08b971cee185c1a987bb07c21edc17185730aaa1cbc54485cf01f20c24185839f03aa1ecc6a187e30dd626626a1c9cd1cda271a2b9c3e10b3a35041a98b0f1b7203dc72c8a0f1a8639cc2eb85730b76121c6d04d439cb216741a98b0f1b7203dc1f083f505c639ec25585c30162399c184830b0bda0e7c1b881c70a061ecc7368d430d8235942e589cd0f121a926a1c0d3149a1fc2493c78f08de1722463c7bb07c2348c17184c51c1a231c72e8d43124d39761a98e1d1b72350472e48c78f760f8426288c71aae249e4ca87e3137d231e1a98b0f1b721edc3dd875116de1c943f48e1d1a82396450785f30a6a149429c88c7124e26f46e48a6b1cda26ea706c3530f6e0b8c1b7859d0bce2b847068e6f0e3e1eec1f08e770f760f8407b8e670b8614f423a8d4106a62c3c6dc83f50f6e0b8c2eb84ab1cf615242aa8a890a46173c07c830906160e7c0ea87b30dd6271a73dce7b1b46271a73dc3530fc635944cb87b3073e3732733c165013e032a706cd4106a638747068db91cbb1edc39287bb07c20fcc1fa8e669c1b0d4c3dd83e107e60fd43db82e306de397470e8db91cde17447398e691c22383473d85731072307c29a855509bd39ee50781a51cf315cc3104e67901e39a441f8e669cef23fc3f188e69ceb25b43f189789ce726443f189a89ce307ac5404e6f8b3a30642dd85bf15c2179c0588165013e053423a853d061201cc032839f0a4627dc3d94e6985c639a26b2c7e30df61bac4cb899903aa3592735c6310f1d348e26287bb07c2348c4b389590fc635d65cb89649a471eec1f083f307ea1edc69183511cd626dc49188c5124223bc4c98db90fc626d46ba8725161e279c50785250a7214d45358e6d1b9226c2736c6f10f6539ae3dd83f307ea350454e80209a471eec1f083f307ea1edc1718d23136e2484477899306a61f8c4da8725101e20fc6dc8e671cd30eac62e4e67834a34643104d238c0e1eec1f083f307ea36e46a08e1d1a4539960e3830a9cc71bc43344b0f85c60eac5874021817a0d446dc8df3004600840814e6192b21f8c38f89649cbf0d4c6ec4e5d92a2250c3f1894e9cb70ebc3d3825f06ed39661fa83f313cd395e2b784bf09c5395637088e09ca7031c0b74e518ba2386a727c53b0b0538261d381a3086113162628e091a1238242628e4906a6387e70484c51c3e39262fa895e9c3f382426287bb124b17d449288f31c3d38c638f89b4903f181440f4e099c6225a41a98e091c6226e42ce89690bb213147248e4a9c9b05e404981369c970eb417183090162361c4dc8dcd1396182c49c86090b862034255882506f226b470a808f02f205cc0608033020939267048e31137216744b48c710989391e0be817702093916312864a98e30eb430587a70c120eb44dc8dcd13960b8c49c89071822361c18481c7101a2044058882510b6170c24384ab135a39140608e19006613842378c709c8b023c048837d0f1e0a3c7134e43906604da720c7fb112938c671887ba9c7f35240604e319c12131471885d91c6e0ce41aa83e107e60fd44ae8e3d875a1e9c30487b70d82182c49e895911b622ec487890d0e2a08744b18e0d141e095c36e86e112ca258431b86b70d72145c478805b0cca06ac064867f0082256c5e8cbd1102938ee2aa8e398b9e172404b80e29c6f236c48683e107e60fd417183ad1c6e182c3d38c110612182413480b3141e1fec57e88110f6e279c41b881d113e087439281370dc60df40e782429c6f236c48683ad0c161e9c608860904d238aa71ac08d1c67165c2e54e2b941e38ac4f34e31898a38241a980009c5f20ec4f381a51c5b15bc3104e2b950e38a63048d350c41389e34c82429c4b145c2c14e23895619aa000c00105c60eb44908dcd0b3a24a403d8081061202c42e1848709563886272891c800318241d687a70c160fcc1fa85d905c638840008d871c2a20441be885b0f6e1a5c1214e218bb2387e304860b07e60fd417183ad1822361c70a81c710220df442d8243043a1eda70ec0270046173a70dc4ab0b7538666088d87038e2802708c3e107e60fd47084e178b2e024c2e54e1585c6361c18487fb011e384e41b81369c233834707cd87141d383641d89e7150e06943104e0b90622bf2704c605098937e636f8a009b7b1eac3d7859d1b7a0cd26a5c5550b911a6e31586290fe113166a584c512ce275c34d8df912a1381e2c785910fe1381630f84e49c0718dc3324df986a224d44818d871bf11a6e4b383530d3537b63fa8179106a04da34dc9670d362aec4ce469b926a361c213890301ee37646f644c59a96131434d4df7817e02e457e880d0fde200c6acc1e7006e0822262cd59098a25a26edc3a1194935c64cf83db12f9131649d8939120e234417185d906a634cc6ec8d8713962b644cf83a1061202e46ed84c51bbe04dc1bc44c586a60b8c49d88d11272241c69989cb15b2267c1d08309017a02e457f81c71b0e0f6c1ee83df1be6162c2e585c901c613146b84ddb906e180c3fd4d599ab237dc6ed8d209bf7033c5c04df786a635626fac4910b6535661718d59084e) (ReplayFast.packedGroup 6 0x6060948125030206ba794c6eb0d6d3c9e0f5889c9e4b19ec06b8d929e471b5400a4f2189263c7e2468a009e3b1b0436a866911913c6e2af85ec9e33006400b81a901d2047a78bc019002e0cb408f82a9035201da78ac00b078a0be2789c185035d3c460d7811e9e1f075c5ae4f0d8dea1bcc02d4f0b83d618bc18e80df0fe93c2602b80550e2111f623e855909a53c1e26484cb13d13c161e383c900b615143d54f03828617b2239c47309a53c063ca8397073a09c41eb4eff872e09c41ce428d851a06f41204efd85761d8277dc6230f2e3b543234ef986363b9c1f28c1e9def192477ac78b060d3bce20c83949de314a424a49ff839e27fa777c3bb1ddb1b843d34eeb8c560b943c74ee9875a0c22773c31b05260c72772c0b31dc70b9c1844ee1807613f276fc62d14153b76008802a9db71a641be4ed98b2a1fc26e6c3531b993b5e00c801d0b893b5624385ba9c43020403d8e209da71bec3d54ed1813a032a767c2d30f053b3632589c89d9706dc12d82429d9302f40804ec7837607625dec1c5177904ce099812f01813b16159842e9d8709fc1e74ec1873e304275fc1d516d93af6040807f0ec13aee1f98eb98e4e1ee2536c70514d9380670081d512513ade31b86f1003600743344b558c5a2d5275ac02700461732759c7ff006d3ac61068209050e0b02757c047112128265048afc9d5b0e7c22c4eab972e2aec4cd4ea9972e274a6c4c3a11b113a9e53e89ba9d4b1c7c4cd4ea39d363a7a750c21b10193a7e3058e9d8c122bf274dc3af1cff1b743d34e6189121fc272fc2690f4d397625586629c971b4c3d34e0f86ae068c21a4d698c62079c33b4d4f9cc21ae2638c475004314f42584001800225a401083530c0a26e468485f50b3a31c47254d338986137a56bc6d70db22afe401880c88df068c0604021800225a449c890706a611bc4dc80211a66272a010c00113ae11bc01044c58b1626e21a8c5770a6e1d6a010c00112d2131401089b905c60d4c3f1899f07420c2405c8e5f127236e44838aff038e071437d836f0f6630dc55f835113a12afe31b86690cca1da433f89e3095d1c1e319878e86a3180c2d6880d0f1e18cc3fa40218fd2109c4ea8969137200844a9863f1cbe36e41a9893b1272241c46882e31702033c6dd8603107620341a889d10de218dc736839f14d611241838abf038a26b4254866886a3086c5c0858b05c61e3c31986350fea02e406e85b31cfe125a010c63f1cbe36e41a98939120e0b8c05e835106160e7c1d08e5d133e1f8c4ea85ab0c0639b440689d104361ecc3c786c10c66125c2bc8ad70eb6066438d871d004111be000896913ae131438387e3133e16a44838d691c1e270c1d0835305c6164c3c78aff061217dc2e481c71c6a11bc6a74e9998b6389a707c3a106a60b8c4a985a9120e2bfc18481c7016238d471385d1135a057c06088210fde370e25d8e8c9ad30d4c1d08dcd139624e448382e3034636e41848b0f0c4210c405880b30a620f741ef8d691c32383c2cc8d57987a279a383c00112d20d4c26287e913ae0b8c6e18707139607546e6830b0756355c2d489070b121e3c314862b1c6a353a383c00112d227544a9870706a600044e189691272241c17185930bee1e3c2e4846f0be63a64736839f061238d470c4e998c5a2742383c3531276234417187070b3a0e7c5358309095a39de05885c28e0f24ec4688e6d0f662744382870700b6032471385d1195a26b26e1c00112d20d4c4eb82e31b86272c0ea830b016239dc69689c29aaf0d4c17181d5061602c46ab4e978b26349a73bc59d1aad370e000896906a627544eb82e3098a39dc6e1839f0f520c1c18481c5016219a43cb85c29b8700044b489d506a62c3c6dc89d71b860b8c7368d7313a1370e4eb85a9127239b43d989d10d823a5c0cc8dc29d2f25a449c89070e2e379273bc487095639dc4d64d57967a355a74ac1c5144d3a4e14982890415249e2cc89269ad316a449c89c3112e167429a85310b8636846b44e278b3a16fa0e0c1c11c4d3a462bc895a86a30d445724e8f89561702746c5950b913a2e15b86dd0eb93a260408d189d0f350470686209d0b0eb430587a70c121b8457e4e83824a049c0b481ae9d03162c2e44e7f8af218846ea81a49cfb0bd446c4e0f86a22c3c7074e7b874235b273bc5791b4139ce1cf8308918f231c2f34e498cfe38f63748662924b209406045738fe23962000c57300020d4c4928e378c0a2572492c00106a613142b987a30fce109c724835306aa0ce43dd83f307ea38f2000c573000239242ec8e370f7500062b989250f76207c3028000924b15cc2d487bb00022492737c66911e21af2730c8f10cc92afe26a85790082174c55f86209cbb16cc3018db09c77169417a879c9c2320741214dd58af237160ad86209b8718842bb88968aeb15d4363875a9b4b08d41bb4d5786a637346e48d23873e2cea41fc52b0bbd15ce69185a90ae6240c49a8967107e38441a9893512061eec1f083f307ea1edc5638db91cd237140d28839102638ec60f483f8ae613143f28d23107e355c4e0483f92ce0d4c58785a91b72176449a89030f760f841f983f50f6e0b8c54e87291b4a396440789cf1392283c41f86e90c6e370c6ea86689a87399c2f645738f6e1eec1f084c50ae63982463c18b0bd915ce69184c5118e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c19080150f32007400d88c91bd2199c736875b119615e44568f2716953d9e45b82df11623db21c0cf53062200340058f6711b23c541908015070223445b788af116e0b7c3cd88b51162306446287b31cda1b044648f6b07ee0fe43db872513ce3db634d878f0c92073c7034f6b87023da63dd88d09ecf0e0456088d09ecb1edc46845ab86ca06b21c0c33f1ea600340058321002a1e6400e801b07021b0433488c90d8622bc2d587aa9ec70e1c12745ab8b560c4400587990f8a1ae41c382f89ebf047c45c45ab8f663d4a1c0cf5f0b5630bc7a98051009e0e043d745ab9ebe003400583111ea60c8400a87950faa1c543ae875b0b563d8c46c8f150f5d3d8e006800b05be067c190801505723d922d5c79b001a002c2d54f5f801a002c3cd8f5f0b57181c2d54f5f801a002c19080151ea61f7c4608f5f05721d8c1d8861f086d3d7e006800b0f363d8c60c8889118a162c7af4f65801a002c190801505be22d445885710aee3a2457e80e11df13d8e3cd800d001617c42d54f5f801a002c19080150f3622d445886150c2601dc14185cb0b92038468c875b0aaa279c60c8dbb11893d4e006800b1ea53d7606c8100916f00340058f53001a002c45b8f5d11ae0bcc45f82df0f36007400c8f5f11820e8418480b917ed3d7e006800b1eba235c3ca8f5f0fbe2f2c61787d50ace165c2e580cf01a622e41b08f169ebf002c0068321002a38ce5cb88d093b3296446548b786720d5445c8019002e22dc08f80cf1c6522de7af8339001a002c1a788d91eba235c1aa88b91e320d4c45d879b003a00640878f6100ee2fdc45b804f00a2014c005800d1eba235c1798339069e23641aa88b91e3227643cd85f111123c6c2f44f6183ee102c1964f5f86720d5445c82df0f36007400c80170b82049446280cf0b2202e470b809a9ebb037c7194f27801a002c3418f269eb71e6c60c4f5581be026a78ec01d00363c7243ec1d70ecf0ec41834321801a002c1908767119e1f8c4608f5510fa23427acc8d707c20bcc44c4f5793ce0fdc63587b89eab0c84005800d0fba3d4e3b388ce9e9b093435c47678f3616be006800b0c0a16ae60c88dc864316bc3b387950b5623443ea8321117a0ce41ec82df06320c6c45a88b101be03847a585c903e607c47834f4b8f363cfe00e8019001a002c6fcc58b17ed16ae2d5887d11811d9e2d588c1001a002c3b388d10e2a2f7c44c82f3158a22f23b3c7150b5e0ce43ca82df116a22c43a0873f0e7201dc465862d02e219dc33a87670fae0f6419088bd190607cc18d80df1e0d1d9e006800b0ecd0e061c083ce8b570034005879505be16ac4688df90e821cfc39c8077119618b420987670fad37e63ca8b33985e1f522d5c5af0672003400582df0f361e6400e801b183223146fc88cf1e9a19a446485ab11760d9445588730c1a3d2a2d5c8c906720b7c2d5878f1e7e0ce416f87a50c820c1a2d5c789116a22c4306860f0b56191c32586e103922cca7a8c5ab0f1d3d367a688c90dd23d3e58e88ca9e9b003400588cf06721b043d381610c1a0b7c7a58f3f11393d2e19c88b511620034005836511563bbc05e8afd0616073c7a4cdad0f1e190c2d94f3f85be37240ea85b1061537e6006800b0b5e1eac3d786c10df61bac78a88c911960d7c6f1889c99a3189c57c45af801a002c3cd801d003216bc5fbc5c311b92fd65fa87b890fb00340058abb11320bcc56088bc8ecf18546ae88888b5f1e5479f85af11a22fdc61787d50fae1d0439f876710fa01da617c409081e33425fbc7ab17ee1e6400e801b0cd223242d788d11e7e002c0068051009e233c6178353067e22ec46b82d505e6103c1ea8456985f0b7c45a88b1002e006c183830903aa073c0eb80b9017e22ec16a8f390d0a08a446181e30922189433d8647097a37e25fbc5af11a23cfc005800d0f2a0e7c3d688cf075a22642048c250faa1f5c22c873f030a01da2d7c00d00163cfc3cc8051002e006c2d78353067e22ec46b82d51e721a1417982290d02230c0f181f7119212443128b4b0cee093c3238bf7115d16be005800d1e7e1e640288017003630bc2d7868105aa1a1446482291186078c2488625169619dc32388af0e2a1b0435c82a1049e0bcc0fe45af8016003416f8799003a006c44e85af073e0c1c0ea88c90cd21b047a3c6fb1e871e9c46745af9e7e002c0068c2f113a16bc7a14f458ba604922d7c00d00160b7c3cc88b51162007400d87710cd223240ea830706160e7c05c80bf0b5e1eb44678eef0f1e3bac31487ef1c3f183457e4c2f8016003479f82df0f3230bc4648f39113a0754183839f1e8a0abc103800d001622743da8e1f11320bcc0f588bc9e8b00340058f39113a3d0e3da82df08ae0f6470f889905e6287445e4f39802e006c79c4f3f801a002c4608f3f073e0ed446787ad0dd61bec46588c90c4e0b7c57c4f418322062c1cc4f3f80160034460834f05be3cfc57288aa9e7f230479f88d1069e23040278019002e3d046fd811e9e831e540ca843107b23c4c3eb4f3f801a002c1a782df15ca22e479f88d705e62aec45f4f3f85be006400b83e7063610c479ec0cf1e77065408f4f3985aa08ca79bc6e90cd13cd63a0873f00ed3cce5bb88aa9e6318a431587ee9e5f014400b801b045e08cc14d82da9e5b1c7c3ae4f2b972e0052484c2bb1211) (ReplayFast.packedGroup 6 0x21b440886d7119a1f8c3d640d183aa0cfc170836f084e22d4777830b060e0ef47c38a0f15fa203442f88310436310c79980bd016604d406887891bc2192c36a8467092a342c0cf82c09f0f1b7c29a8dc89e670cfc0ea82e1060e0ef41858eef084e22d445887a51bc2372431586290a6a1fbc0468ee71c5530be006800b185e3cca7c2c3f70f75317e07b85d681a30b84458878f1dd618a43f780d118bd3e0e15082509f030eec73f4f7f87f2035418d4f7d8c6e19a27b8c01d00361a043354f33917a37e4006800b119e3ccc455800b001a0dbc2138f7111ba3dd67ba8b769ef716742e14f758b1230627b8c33f05c222d405e8ae50616099c303860310d70efc3fd886a8c87190c3c74f33801a002c1b28f71002a05444688df9078a22f419f82e1064222d40288019002e006c799811f024a06a47ba84450592114c1ca825100ee29742a488c903fa08bc34386250e3e313433a85d1118a3de62648f7794622e027bacdf9078a22f41908017003608a40f1831907b20e547b9c2a103f93dc66fc83c5002e006c16a8acf045210140fe4acf8fc62b3a799cdf9078a22f419f82e10642002c067831b07b20e5c0c380f49bf322f40a888d1158e22fa5fbc3ad167127662a985a788ca142221ec3ad18c90546005800d02a20e0670a88ce82a322f419f88bd02a2169c0058cd50fbe00341c085890f261f5479987af0032005c21e8439023d0e06005800d117a0e0445580d9003a0064006800b17022fda1c0c00b001a22f417087df0b4e054400e80191ee20f643ea879119aa27641c08077050637e417088b51162172c2e480e101be3d967358f068703002c00682e10fbe22d44588019002e05c40d48381023e172c2e4836501be22743d7839f078a0c1c45f81c71ec927663ef800d0016184c44485930f5e0f1468189d89ee30b8445a88b1002e006c18c831b03c607cc0f581f101c2037c78388bb0b920d9411483810b2a0b2403b854913d5169e0a888bd0032005c005801b05c2169c3ec83d90822104c07a833f03fa0c6418d81eb01b222ec45c83650452111408f4f538f261f4a2d3c00b001a1f7c467833f0b4e1f6c3c985ae9e7f03842e54e15801a002c617c60511ba331445bc59d1831169e006800b0fbe233c17088b5002e006c1ec84090886111c18c831b117e078c1d6860b04520de430485f5113a05e470a4151917a22dc617833f05c23cfc46285a71ea605427b2c3ed1e0d0546006800b082601cc190804f0c0a233c3d587af073e0f1418480bd117206a47b28f6f02a2172c3c780cf0c46064c3e5879c9edf18542f34f65801a014c35485229ea70c843df8f528b4f2314209800d00161e4c2d386150fae1f7c30288ce9e7f1c5400c801716ee172c45c80cf03523cfc0904f538f3a188c3c74f3f96ee22e42e88c4111853c6626188c2985f22f438a88b702e21e2445a85970b2a19d433b84cb13d50e06006800b0c2a0e0245bc8bd185e1d1446588b716653c5e2048f11878a0e52617c0770e86232c45b88bd16670b8452c48b78b123cfa1c0c59311110c9614f82d88643002c0068321002a0c941a788d907022ccc468871f00160034192834f11b20e045998f64870322dc45c83250672002c006838111ae0d3c46c8f1906a622ec3cd8c19118a1c5461785671bf63d8403b4c2f801600341c088d7069e23647a98bcb1ec90c9645b88b90f363064462800b001a0e0446b8f531ede23446fd83250e2a3c441b08bcb185e159c78b4f11801600341c088d705e622fc3cd8c19118a37647a98321002a22c4028804f11820f3c3d986c10eb61d7415982b91d12377e1ef8dde864b002c006838111ae0bcc45f879b183223146ec88b711723d4c028804f16660f3c59d832496673d4c3ca87df16650c96005800d0702235c17988bf0642005445888c1064a0d8c44e82bb1b1236e43b183dd07be3a22192c795009e006400b8325023e3c4c3ed4325801600341c088d7009e006400b8421064a3c427b7c7b7001600341908f6d8e3e005245bc79b18322314006800b0702235c17988bf1ea60b7c1aa80bd161e0c2c184839f04ce0e843d987af11b21f7c46888b71bd30fd43dd48b7801600341c088d705e622fc19080151d761b047a988b11d121d6c39288b71bd13c9e1aa8ae49e2b1c943de4381870200340058f2711b23c547b48f530f2a1f7c61787d682b310d40ac842e9ed70acc63587609e97056c2184f279e4e0b7c006800b067e3c5418d8319064200544588f4b03e63dac0708e889ed73c5419f8f6783423d6e1d984309e973c54006800b067e3d4c19080151e961d8c691842e9e970cfc7ad88c5116a3c9c6dd82df1162067c310819b13ce3d2c5284f279e2a0034005833f0642005415c83b1085d3c56005800d1e2a23447a983810f2a0f643eb87df11820f941f187db0e2a0cfc19080150f32007400d8f5b118a3c9c2b88579116e22b446486670cd21a0c3608b7311393c9e78a88d11ea60e043ca83d90fae1f7c46087db0e2a00340058321002a1d842168620916f22d445889e7183e22da78ac00d00160fdc1f383f91e2a236245bc00d001622dc190801505be22d44588f670d361b6436b878f15fa381c05f81cf06153c567a983111e2a00340058321002a1e6c45a88b118321ecc46286c11e4e3d9c53b89e69e4f3d4c3d986c1001a)) (q (ReplayFast.packedGroup 6 0x34400e801b0e2a149c3348667117a1dbc465872911a21e7c7d245278e2a03443c8863711961ca446884bb8fc23e92081c00d0016040c38b8faa82070344719840f001a002c6e9889d06a63ea419088b51f5e3ec46dc82e31f66188c31b86750cee1e3c46581e308da0cbc19b8361019e22ac08184bb119e335c5e541038eba1a741018527020602446bf4fb39f6238cc006800b1ba622746b480d1081e3ea4190801d003619a4360875d056233244678eb711961e743168fb49f6338cc006800b1ba622741a98d6901a2103c7d4832111323ec43ae82b705623ecc3ce8fb50c5a3eaa7dac58901a20c8445a88b1001619d433b878f03c60b9c197833706c203bc0b88f069f6735a406883211162003400586230c6e19d433b88cb03c6080c34f869d065e0cdc146846b06c2033c42b87f5115602cc0814fb1801a002c36084bb119e1f7c5904faf801a002c6e9889d06a6007400d875b0ec21b0425d8669119e188c3ef86770f5a08047d6c39f078a304445f4fa981a23e8e3cf8e329ba70344006800b1ba623641af8fa9002a3e8c34188c3195a3eae4578eb707013ea6068835f0d023ce27d2c40f0fa93e8e00e8017003619ac33382330d8218dc1578f7191963cde38b875c9ba70d3c006800b1e6e0e7c1da83b107660e844678eb7119618b47b880150e2e374c33b4f718df63dc26e9c00d0016232c316889901a222d4458804f0cea3e947d18007037a1a7c6e986a70d822bf42a88f711106307c00a850902e217640a78b97151e23427d1c1ff01a20c447d18fa7909607d27d2c0d106420144141829304a21ee477988d09f4722d44248a0f051a374a79bc00d001607fc31f80d1062222c400e801b1e6e1b04334866b1ee2188c31b8683002a232c46186c90e2e19d433b84bd1f423d1c0fa884b10861fc40ec82e7060d3d1e1498f469b5722d4458880d15fa2074441828d0d4e14243fa82e71b553e860df81b5060d27f64fe81f49e8f0a1c2174f37801a002c0ff80d1062222d400b801b1e6e00543d388cf1d6e232c38b862d0eb61d7434e869f0cee0abc15982b9037a078c0fa8229109a149c1b18857101a22ac587828c9cc718dc7314f37801a002c7a38f709e670bb478ec5910f1d39e62488ae30f1216ca6fcc4c30af522f600e801b1e6d12ee006800b09751d663ac843689771b1436a8f1d115e18dc46441ed8af21d82068c00b001a07b406881359dae2372068cb810b16002c0068df91132034446088bd067607b425d83d91e663e2409a88b905c20c8445a88b1009e006400b80cf024206540d7817f187a0e5c4f3839f1cf236ea25dc8bd026a22e417080d111820cec0278019002e0c6c06784bb02413cce45e813511720b8406888c10676006400b83e3033e3b9c21a80cf1e6536161d88d8483db22f406888c106760b840f68f9f87c607cc18c4f9d88360e527cdcf070b913e661d883071ecb098421741ed83da034446088bd05c223142c58f89116a22c45c080df1eca172273cc7f3060d342e05c809a83db22f406888c106763e2409a88b905c2174446181ed07c6342c73c859701be2f4a73cc8b5116239e44008f9b13cd39e62d488231cf206842158f3d81820c2273cc8230b5222d462e80c106120ec473c8a0e9a17034446088bd03da0f8c7c48135117222d44588019002e07fc1b38d0b13ce12fc7168f3d0b9d342e06881ff06ce07b41ec85a9117a230419d82e110463e646858c5d876631727ccc8bd01a2230419d82e1176d342e45e80d111820cec005800d1bf2226409a88b905c20c840278019002e033c06f811f018206bc0bf8309073e0e5a0f6c8bd01a2230419d813511720b840278019002e0c6c0678f6703da07fc1b3811f097706540d7818302fe342a0f6c8bd05c20344460833b0636037c18c85a91f1222d4458800d00163e641d888b71112164c2f985c9141e203425f84bb13ce07b43fa4f99917a0b8406888c106760c6c06f8f89026a22d445883091f3a10ba6fcc8bd026a22e417080d111820cec45a88b1001a002c1ed83a11f3223746fc85d1118610c40d0819b18220c24540831b085e02341008f9d833e03044108827183e20147cdc0351cad37e60688051009e0dbc1e788c1074222f41ed813511720cec00c80171bf13e6606888c1117a0cec1d08c1107b63e24170858b116a22c42178261033e29446f94f978e721faa685c0d1118222f419d8321001a002c2188b07073e342a598c33b16613e56126839c957f2afc01a4f93901a3e4642281d89f1f0a8435c4f8d849a106c1ce4f8b84a20e6a7c4c2e106760f947bac0e10635358e1d98d629bf310c46fc8f33832a0482583c33b07b62c1a6fcc8bd05c20344460833b0642003400580cf01ea061c18d818d07b6342e1cb8898985f0b846944135917a3dd409a88c482a30a941ce4135917a036406888c103460cec76440d1917a05444688df9001a002c617889d01a204d446448678e5e307a09ac01d001a002c00d81eb169622bc31b86690dd23caa068c36f001a002c06888cf078a04d443381d5067e0b84213830b060e05741df826b173d154e43c87ff006e02f424a4135801600340ea833f05c222d4458830b060e310c09a8de10f1218ac31487ef011e02e404688dd1dce22dc60f88890f6e154c2ef413582ba002c00688cf084e22d4360826b077e) (ReplayFast.packedGroup 6 0x1ca403b88c903aa391429b8da30dca043e1de80bb061d006e3da8000803303446d7879f11a229ec006800b0032006c08788cd0fc60e02087c0d11f4636ba00dc00d001603446d7879f11a2006409a810f119e0b0445d801b1e550b0603b88c903aa2e7c3608fad0f59043e006800b01a236bc03b88c90f3e23443c88019172e233400d889d173e0b0436080cf11960cb200dc0771192005c00d8f3905aa230c0878228858303446d7879f11a20064213813515522e5c1604aa99b5e03443cf8aa911a1232e0f188bf1696232a79cc6851e7122fe45f81f8858301dc46488b503aa3e1c777860b040e204443182c105160a243dc4f2f94ce00526d7c00b001a006406883211ed20cc40678bc917022224561c8b711b9282612786b8917f0aa47c7477b88b211543bc87e4886707545f7878b1491043e0f18a9480a71224314864a80a322c4173804f85ca1fba00cc00d0016230445f8019002a3cbc44e804f00a210cc46140519182003400588bf00320054797889d009e043c462877b11a2162c561800d0016005415d80771192007400b805309f615ac3b18efd0d821b0c38a88af0b0a034402880750ab6155c3ed86bb0832093a3bdc8c1001a002c45f8019002a3cbc44e877b003a005c27d856b0e3e3bf23bdc00d0016006400a80771b5e2322027c0771192034400e8017001a002c3cf88d10e3e2a642618efd097222b42b584fa803301440278019079e1dea219c8bf021e2314460813500ee232400b801b0922282445d822f04660abc3128ae31492073c0eb8fb5017a0c1445c84331f5d006600c877a958712e403b88c901a20c842e68a93019e2b0a3bdc10f118a0034005858b117e007400b8605119e172457684b9115a1ebc3d9877309f5006645f800d0016043c46280d100a2013c00e8017003600643c8879f11a20f5c2c587b70e2a1ca445786eb0d720e0c12687ab1702172457680cf097222b419684fb03f21dec1194019873e043c4628dfb11820344190804f0032005c19883d9082e32940d78f5e917f04d403b88c9021e231446088bf119a3ecc45d8685118612443128647149209a40e78fb5017202f405f8539116a22c45078afd10021fbc01a8b429f6b22d445885b30f1a36b429c8d6315f93ece03b88c9116a22c40ea8a09173e3914249848d1e760b9c17287ef0fea154c18783b1076620322a9c0771192123424981d5116a22c405e85531bee09941064f3b80ee23240ea88b511620c2c6c280bd1bed282603b88c903aa22d44588491149237243c4878b0c5618a429c85b31ac6361450448bf80ee1d443448751026a043c46280770d0e22fc6fd8f3a917f1d4403b88c9118203440288019002e006c1ec8eb70452078c1948c4d11a2106445f82e307422b9421888b9032a322a7d8c1a31162329421a83b11f4b0acc7444e1588321f52604c6250ced2f461f58a10821f0034005810f1156230409a80d10642007400c801703462f4470a88cf116e22242c985c90c4212e42b585c31dae1e4c2eb833109f60f642188ddb073e22643d987af08321dbc3f44bd1821e060217dc7dd0fad0606067800b001a03bc66b818717922b84444410f809e006400b818100ee232400c80170ba2230c2618a9303c62f44068804f021e06bc0c1832c826b3e94006800b05f6237419c835511720d4c45d80771192005c00d8625026a174460488c305aa2c3209ac00b001a0bec09a4ad18f3e2b42604c0771192189400b801b0ba2230c34384c3181208ba7d7c0d106420cc4067858b17a53eae39d86b685f73e947d582fa9e7701dc46480d106420cb419881e30f3e313446842fb8672002c0068353117601dc46488b511623da479d878b05ce0b9417d8a470c9614e424686050c0e1fd4467880d159e1b6400a4f6981a20f642078f689f5700340058605119e0f1445f82e31e7701dc69488c88867034400c801707b20ca479d84329f53162c2e64fa5869e23027b8c62f0c621fd27a7c5e71e87159c35b4f358e86184c3ed4f1982ee1eea75bc29d05b538ce3ed87690fad374e20c87da9b570d8407748bd854e07e22d7c2a903f1149e0c380ee8207078c19b4077801a002c6e9889d06a60344190801d002e006c08188c100ee005415d85af0d8219a433586230f2218dc34688cb0e2e1d8433a86770ad612e40f184f90a4e0cbc19b811506d916be006800b1ba6227408188c100ee005415d85af0eba1c5c4578eb71e8516be08188c1001a002c6e9889d00ee005415d83b5119e3adc7b8407782062304006800b003a006c03b86690d821bec45e4077801a002c6e9889d06a6188c08188c101a222d44588dab11a216bc1ec8419083e108445f807707422bfc17183790a920ddc218842f038e1e3c04c8173050a16544f44dab8c6e3d3a6bfc2e70f1d16be3cb85af0f22034419087d50fae3cd43a0818f168f07e419b45af801a002c3ee85af119d22f64f788ce8a4f03441ec87b911a2106445f83a1168e2bfa081c00d0016374c44e801d0036040c46685271ad222f431186370cea19dc4658d7f0cd619fc78c4d7f801a002c36086fb119e1e9c1d6869d07760ef42a8846b1afd22f6006800b1ba622742938d690206233400e801b0cd2199c45e86c10df619fc46588cf118618b43d383ad0cea19dc34e83bb077a12f42608d7f8a5636aa293c103119a))) (q (q (ReplayFast.packedGroup 6 0x2c520405b8016016a50ac00b142927de00589f6942f002c50b4d3d8b162e225a1c079164f02f40d1801d020e36ec40080388c87181449b86030c0e162c57584c30b66118c5938aeb0b1616cc301860700f20b9c185830904ce011c4408643092d2c9e6f788d300f20c2418782e5118234f2468c79b0bd9225e4f7891a8e031e3c30584670c121814112445180161e6c0178029110a23443608f8f114e225c2288701002a3a842e184fb18361dcc3d7470180163e3c453802f112e114446886c100522d0c75084fb0a863eb2228c00b0e021ebc4688f8f005a225c45386c100da00a452381c5164e01545cf889d045a08bc3ba845105b52c9e00588ad11a21b044428a8513ee0054457871716a11c06005879b11a23e3c67f85c3115a2214380816d002a27dc7d1489780163ec47c788d10f36221444b87af1f6613bc2e18c1b02da27dc5934fb3912e1ebc7c788d1110a1c043434ed782da032a67fc54509611c063cd8701183612c42e1489780163ec47c788a711a21dbc00a8ed70d821e8c2d4879b10ee33fc66e85d90fbe23643438625148e174427786471156170c0d1835b0fe614d444b815301953ec6468879b0b763e3c24388a71f5f1b0460c4fad8016234403787730b093e3e005806f11a21bc43828523110a29b43cd8f8f1f5a12ac2e181650bda33fa7d6c8ad11a21bec00a86f11f4732b44574f8f80162344382806f0de2148c457879b0bce22242c98f6985be296276bc00b0f362344360806f110a3b5c2c988890bd2179c29f852313ee059479dcea10b853b5e005863f0f3623444428ed71e7627dc37b84b11ec7170c2dd8f5f8192175a79dc2df1e753d6629f85229daf0b7c76b8f3b9aa222ba76bc79b11a21b0476b8f399d4216ea76bc00b110a23444fb81530f361b0416f801f10ee174445583551d42170c05881650702034418585e903ae22245e485c901a6132478387ef0e46373c57e4ea1890e306631286469687002c31f875111a21e6c016806d005222143d7839f04fe2c9c69c89f7142e32ac46c8c1902da22645a185c31b9a13bc116889c964f09fc3cd870d188e129c561c5bb0b8617440654aa98ba20482468c00b00da1ecc6118aa90f562b0c46c88d1002a1e6c3cc806f164e170c2438daf0d7a22bc59588a7095632b44564daf8a7a1482611c2711ec5306613b82da96871e6c59385be9553002c03587b315521eac56188d911a21e6c44287e90f922c9c2e185bf1686002c3cd83c707120f242f6853d00b52d0e00582df073e23641a78307038a00b401482f9186e33045a188ab0bae0db40d184ef086e0abc1164b438f3217441b184b10d1a1992593c39f05be02c41a783089587002c21f8449078a3302468cb5711a12aa63cd85e9147227fe0b3814c91a3002c442870311b223543dd83e71eb1233636a8a46919709bc12748c982d2116a462c33f174d230e56388989183124c24689fe9177167445cc7b318ee170a45bca510992143423848b58c4a0c84160843311690b0652388e1058122d66c989e7040e0994507443383d237f433b438181ae172a190c1d305830724500419d8b1616cc0ea80d1091a0c2c187878b05ce058432487f504d620320c0c00b005a00ac16f82e105c6235c44c81358f3e3032068c1cf05ca0c2a03bc40f00a30d7c1964019817a10ca00bc7dd0fa9003637083b70f4d002e00c813500ee2324068800d00160b04460838103fe0d8c4558017118a02f400e80510616002c00680d100320e0416088c106c622ac00b88c500ee232409a81ff017a00740288d630c4a073c0c08fb50c8d060603b88c9116a124c2488a0f100200e45584051817a01dc46488b50f1a16cc2498491091a01443ff8afd00720674083401d8762075c1874017801a002c45b8889002e2f3c46140178016003445b8889003203441c0836311560b0446081a3026a0c8400e801703022f242c980d70b9218842fb84b90ad613ec10b8685183200543c98b271f61154e0f180cf066d0e062a98589001a002c160801915da22b41c088dd117622e42e88ed6917703dc1b645538702002c00688dd058200642a988b71111154e006800b0b262bb44568c230ba20db21c0c07711920034005889d0582230431281351bc207541c08e451492154a458c2b503a6081a2a9c537091a154c0288f3a870301dc46481d5173e3914187830b04d60ecc1c045af80662d0a1c0c077119222d429b848d00a22bf2160c07711920034005801901a2189409a835f113a37840ea836111560b0446885af070222222d7c0d1081e1e7c03b88c9001a002c2d7861517961f5c46787e11e4516be068840f0f3e0034005889d00ee2324312832101de0cdc0f185af0cee081c3ea87550fc223321c0c0d1081e1e7c03b88c90c4a164c775878f05ce172c06b80d1064222d445885cb0b92033c7838337050607e2160c07711920034005801901a20d8445588b511621eec3db8297058222242c98bc91dd6172406b80d31e0d0b0603b88c9001a002c00c80d1084e0d84455835f113a075431281351bc22a747228537116a0b041c080d71e3220542e78b810202132424a80bb1d410b0603b88c9001a002c312889d1bc207540688311116a22c400d8381058219dc3dc81e915790b0638f82c087030034005826b061e02f456142c1916a22c439a89e710aa) (ReplayFast.packedGroup 6 0xce4777863b110a022c38987970b8602c404f80d115c234fc2ff85930b92234c03c84c920231fbc3058afca01f188c46980790cea19dc261859314a6132448f83810d0a364c4874b039256188c0448087010601342438ff50c8e192c27786c10daa0754499890f16061e02806c7b712752ec63118089010e020c4668649149224cc360891f0d0a13ec5b88780962724ac31d888501161a443cc87970f22188c033804b19562ec436a86df0dc224cc589890f03f20d4c65781d50c9610cc24390072006118c246867b124607ac2e18913013a0cca801c079101a234c801900b83ce1fd2803c3bd200b057c187500391a601e44068afd0fea2074172824503852c4e3118b12976318ec442808b0e261e5c31188d3010e020c03c806700ca01a43248647173e075c0e784870a6a243c11481e30cf6118c3f78afd0c1e18044918d3f0b86027c2f44b679256188c49784d716cd1c4e3898bb099d71e643c8835f06612fae3db863717d52bce0448087009a3fd432986550f011c4e67587a30e262bcc48f900312561b043119006a007022404186390cfe195467d84fa8e27012c026870f0c6e1c4a579caf319d6400c04480870ca2325c3c24af399d61b04033804b0fc21f2448d90030f4e0e7c1d38af3122d400e26a8ceb0d821e8c3cb804b009a24ac3888ff5185618ec49188850b76170c7fdc0c50bad33ae67590031ff624cc3cb8605124616ec2e180b109aa1e643c886230112021c2eb811d0216130c5768c410cf61e3438a81e30f060ccc3f0891312360cfc75c4ceba0063fec49990050f2e0224043891f0cfe1a14495890f0c0a248c2dd85d119d6242c39c835d0f061f8448d81d51e1a3912757ceaf0af54026447857a9ff71e5c7fd85bb200318144914ffb9ff6247c3cb85d30bae170c0628c35200224ba7fdc069009a402449586370c72148c7fd8884a013188c36a90078c8e3a3429a84d500f21814305849511023bbc023500388f2121c311804d200624ac2589007126640143428b9d121d401e24386231781400e23c80690c6e194c60e8885200a24cc7fdc08b0c6e24bc3cb806500d218648018ffaa00b022404387810f8a1e1a801c62311a601e438b86c514063a8c34f84c9047e1fba800c63b11093ffe35985e69ffb11e425a4ffb922e3fe60a585ec976b022404386c10d962ed27fbc739125d3fd623c84b09fe7021c0428af09fe311e467f4fe788ba10241ea4bab85c20b8c5d589129fcb048476ac5bf015203d275cc3b5061139961798cd90f3a16844424c5785ca39925f7c3f71d712f360948127013a03d25cdc35317dd16de04480830b6e2f1c48f8b9b1246162c2e484b909fe19fc5cb8932978f234c044808700f2130c57685cf14061e242cb85950e2a1c7c39487330f7619ec499892f02fa1ba46c98bcd0f012e6e5f6867f095624cc5e3871f140516de49587b500d2019430e8625010a020c03c8fe512163f9c2db8c570b7e02c45cd80cf024e0ce40688ff10992130c2658bc7123e121c5f6864b03aa243c1b18fe11462244a5cdc6250112021c2e787b7178e1c5438f8487173624ca2dbc085010616247828aed0b962f1c48f80cf0b6e2aa262bc6251daa192c0e286250f6a021c04181cf03aa243c7f884c3123e2fb434289330fd231341b28c569fe3234c03c85c90b9e19ec50185970b2a0a5439987bb0fea3fae0be88189fcb03dc49587b500ce0194034861d1fce3f947f88487178e17242c98fea9fe303dc312806700ca01a43258fe91fd73fac69f4fef902a3fb62bd86209fd7399c5704fe98c4a234c03c85930f762f243db878f0b920a5c06b80d303723c1a7f3c06700ca01a402689230b1617245e384b507a611dc2f885e71a7d3f9640385be9fc713fc23985009fc32a4c261891f189a1a144994fdf85aa1dfa7eec3cd13ed3f6e361869c996f1e3465b402193c600827ecc333117a0cc27ebc2f711ad3f5620d824d0e8a3f4e3ed8fd18f221ae27e7c2891d713c9650185c90b9e1ccc3c485950b2e3c927e6c3c3028605ba7e5c2690602011c57e878f114219040dd86e30c661fba7e4c5a50b46235a6d4c5991b513f1e0b1814e9f8b0bbc3c74d258bbe05ec0aa8d249f871ebc3d583c915093f0636f8b449f7f244c007801111ad3ef631c88d69f773ccc17587f49f73011c45086e29f6f190477a4f1b8b3a3c6c5704fb59216004400788aa9f670b8419d83189f631e6c3c9832f06660634077447d8a0211f427e4fad873e0f640438083078a10e42078917122630846088319038a07540f18229121d3e3e15c8a109e1b121c2dd85c3034602c408080d301ee175c26a85a911a614d4746849510f203443f74e8d88c63a32782c5890b91136624385a909b202c42e188078b42167c44244d988c6068c4698101020e034c26c8535092a21e444087ef100e072401c4c2f8d821d543d9839f086d2d0e19c81ff09aa2d0c4858363185e244a005c00b1e093b760058edc94db002c5364def80163c3219ac00b0669375e0058dd69b7b002c6de4d078016341a69cc00b1a7101b6005806c99bb002c66e4d0580163412035c00b00d500ae005802a9983002c660406f801601ba016c00b005900be005802e8e17002c3854c538016314a630c00b18c12a160058a8495b3002c56c4a6b801629aa381c00b0e0528f60058a3c9483)) (q (ReplayFast.packedGroup 6 0x30441088230fde079418c83f707f238ba776c3af1dd94066243864690ff21fc43148b18f6a109c3db87150e5224bc38f8933203a1cd439990190622234c03c85b7205a22c4310902f01ee175c26a857b111a40a460f502fa0320c443db87330e6a1c7c49987b5084e1c54394892f203a16dc81688b10c4240a46fcc8d300f220643fe882d112237e471c48b191a601e40d081a30336206460f882d15fa38e433984c3123e1a144878359116140b646980791aca068c0cd890b103220b471c84c3123e17443018922a05709941358436a0530fac3dd5027941e200401b50258b3a34fa764c1a306b63b22811c6d915f940862d285a31109407e6558232a03b022404387850f021bac3f3501b8dd61eaa80ccac11225405e0da8648a02b07f41144a0d941a0afa809c3b5201f0b841844fff8d8a27ba7f4ce770611330e2528cc29f97234c03c8abc954f093c5534f8f97e603ba78fc7bb1e2f05f42e543b7876e1e9c13284369dd3021404180490252049c04e80cc9cff234c03c8bed85663e3a5f5c6dd05721d725f0c1f9065929d620c8a7497730f645664b23876e39fa511c5a514452a361f48a8c9597121c5654b11874e1e9a582c51f0bcd2bde01c810695df0b8418c4ae5857610da553c74d0d7122f600980ca917718b434f47598f7624ea306c36d0661135e3ac862088ff0d5457280bd154d10e645d89230b162bbc034847f087222ec491858b009a3ff4044808309f62de426b447f88fe134a26bc4391256183449b87990f22135c19c8b1106660cc40f188bd0d0a24cc626893b15d22c1226bcaf71646183449b84390d821ecc1cf892b1176248c2c587990f22188c469807909ae192c60888c5061e124c24689171dd6244c05f80b90fea0f1419b880d12360f645d8c265085d135e21c892b1176248c2c5862311a601e426b864504d2073c34885b30a7202fc05c880d15fa1fd444185f1116d2c8e21c892b1176248c3cc87910c46234c03c8647148e135c31d888501162ec419b891311820b842d88b22976310e449584d70c76221404583d91176248c21c892b11a601e446085b102c23d9c1848bab12352bde3118439125622ec491860d126e1e643c888d300f2019c0f1867703f207f434282171fc224cc198893b17b20f64207863b123622147b3808b15ee2c7e52388c10c8d2bde36087550f660e7c21748bb887224ac30689370f321e5c3c886230112020c02688bb090e11e47fa8af70b7e02c4442809d018a242c1aa86470c961b040ea87b3121e0e7c18482e305c2245c4898b1f09fe16dc49d8419165b0cdc10b8330963f10e449588bb0c46121c32581d5121e012c655804d1fea021c04184b909ce2a4c0f1822c95ef10e445d84871256188c57b84d70c952bde026843911763fd42e8890b09de121c49587970c460224043806700ca01a4323864b0d822bdc49d861d172e3fa44998d3f1ffe1e0257bc60d126e10e449588bb090e188c32386c10f660e7c3d5864b038a01347fa85d1121613bc043808316ea1f7c499891b06b6068c61784370cee0aec0f18af6917710e44958089010601a458f863b11762cb426984fa965b10e43cb85c3125616ec58f863b1ff6221245dc06500ce01a445d8d3f0c1a24dc21c87970b8624ac2dd8b1f0c762214062890b06aa02c4068808b11a601e45d885d70b260e045e484d501b217244898f0709921fbc3ff8b2d16ea403c39a893a965b10e4306893712661a245cb81ff127600e45e58b2c976322ec03280690c3122ee306893708721e5c2e1892b163e18ec44280c512160d5404f87990bda1ab435a88bb0f660b8c1cf8917078a0e7448d8b6787b23292589c089010612ac27d4439809a01a431b86390a4624bc30689370f2e0224041806700ca10e42f38d3f16262ec449984d3195a247c27d84ab0be2248a589c637162624ba21cc637125e10e4589c65116ce24cc5898cad121e1a0c48f44398c7201a42698439009a18dc2918885125e183449b87970112020c032804b00922ec44998cad123e13ec32a87b30c3217b40a583ce8873183449b84390ca21eac5b387df160624ca21cc067009618dc128892f0c1a24dc3cc87910c46021c0418bb112662f8438b8b971276303c3ef8f170f561ebc3ea89170d82195c1cf84390eba304411986770402243a5d8c089010e019c03486fb0f021e1c3ee874e96cf183449b8b5717d624ea589c60d126e19443d9839f0f56188c31b892f0e2e19dc0f186750c72221404587990f22234c03c8b931ad207a44898c3912360aec1ac8437085e05dc7834b03972e24ea579c14b0735183602687970c1a181449185bb15e63fd449584870c46192c32386d512662fb40ea8bb895e71e5c57985ba8e2702140418339023e039c588460d80ca019c03487970e26013430686370c72148c2f38d3f0b2622140258251125e1e8c3cc80490bf6248c52c8af30b86027c17082e31226245c1ce839b08060f5a579c637125e188c255891f098632b433a89330e2a2bca306c04b12562d9c31d888501162c4c19c8cab1606404c491860d176137de1718ee897633bbc78f80bd1dde3c7c05f858b11a601e47e58491091a23045d88df7121d3f2e05f862311a601e4323864b0daa3f2a78fc58b11a601e406885b30c1e183478f501380d2019c032804b16ce32ac581892b1626) (ReplayFast.packedGroup 6 0x2ec49d879f0162067c485804912463ba4066810b01420ccc0f18643152539e60588067010e020c48982e10616071480a4dc9833e242c0428083191604a406785d117052dd63d587af0d820e7c5ba890f190302ec49d8aeb03aa3bda5bac0bb127618fc3d7839f10ca1eac36084d5033e242c043808316ea248c57586870c4a291c32381c5090e08cc1b18913100e2ed61708fe896eb219449987ab0d8212442bc84e516cb12440cf88d315c6372473c862b0c5200d405c8c8090cb02ec49d8b7510c92cd65b284f895ef02ec49d86d5176a24ca244c06700ca01a430285f5204a248a0cfc625017624ec21c848912662bdc49b8b351e1a1f8432486c10d9624bc39c86b712360d6c49b806700ca012c024806907ae0ed44628913149e0c1c3cf819f0bea245c16f87db1a7e178c1cb4f0d926e02ec49d8bb50c913a1660f8e738996311259acaf7126e122449980bb127601e41aa81d503ae182c59a86df176a283c3f0885f1236068c1da8da3886210dc14482be966b2cd44994c2f886210dc507828910be0afa5afc7390fc210243ea4b3599921e9c48b839f076a246c3f08ff295ef122449980bb12762dd43ee88658f561b045af44d9973e243a244c4d9126e189436a8647119a3bbc0e78b350c122bdc2448864966b136449b860b0daa2e7c77786250c8e2cd429a8af69757245c1cf8ff295ef136449b83550c163bbc31286d50c8e01e4023888115ee2eac33a8bad88c6125257bc4d9126e1b545cf83550c1601e47778a0f100200e4023888115fa206c46681cf0c4a191c46987230e42307c57b8199092a041423180d503ea19ea59ac6d50c4a01e47e08579169e283c3ad885f0e460af2432c8d300f20d341da8ee52021136605d893b09b20d6c607891a89b302ec49d886509b21b043d587df1236068c61744d990ca1c5459a8625148e191c2438bad0cf6368c26c891a9b4702ec49d87df0f5e0e7c1e28fad122e1f5417187931fd12eb624380bb127603dc21c80490ce63c142e180b101960284786879d12361e7c3ef89130f5e0b847394865966a16a431288d300f2302433a8dcf175a2e7c52386470eb61d7456d81d708c615e42b88287092a21e4440881b0fde307c432804703ea036c59482bc975b02ec49d86c10f661eac1cf87df12362d360d184d6966b248c59a871517561b045a64bab98121894571875b0eba15c41438af6969b2dac05e847f0c8a0c3a59ac9230c4a234c03c80bd01a22d3448f8ae309221b5c36c8b34969b2eac31280f70112020c5d68647090e2d325d6c63f01ee10e404480830d821b0c49786b707a62d325d5cb6512452bde05e88d300f22e7c52381d71b7637cc400819915ed2d962c58a5a969b175427c4b0d8bea34fa56dc62b202d22c6361875a89bb103c56d419f87b210646ed891681771ed40cf8001122e243c458891b173e1b0405d893703cb0f143d940bb8176067c4878b9f03aa391429b862503ca242c46980790c163bbc5cb8eeb0f1e2bf402382e70fde224423180530cea1ccc6d184db8af62d9205dc19f121e2e7c0ea8e450a6e079448583550c4a10cc3da80010f1a119c183830b073e09ac05d80b320062cec3658936833f22c448d88d300f2067c6f48a9d09b6244c26e89371d0a38bc60f44dd86be021c04287bb0f6e0f6438f845d0fc624ca26dcac7033f079448588b100f2245c0cf89370c163bbc26d805f00c21eec3db86090aaa204443a8c4507f5136e0f2890b06aa067c49b8eef0c1607fc458891b11a601e45a68bad0dbe011c4088a0f1122213c5d58913161a0e7c7db8e2f13ce066431087bb0af6391c26e84db0c9619ec0e781f49c5f1cd43dc829318112eae1aa88d300f22eaa5d6c60b06aa234c03c87a7073e18245868a0f12262eae1708f7f1ead2d361aa89371dde182c458891b0f6a234c043808500f21d4436a87e50f4e18241cf8a0f161a116c4898bab1efe2fbc4f3419f83fe079448583551162246c0438085078a2c3448982e11efe2d345d6845b0fc624cc7e580b1017a02cc4918b3b1c5e3f843ae819f1fd7075c13183069fc30b840f2890b06aa3dfc469807918d6201c4f385c30d3640627e5c2e103ca242c1aa8f7f1162234c03c830b0612075c59d8e2f033e1d743b18c6b02c234620cfc8d300f2067c6274e2f8ae21c943ad4bad9162246c22187ae969b0f14586891305c2021c042845507b2287a586c087010a0d7c201845483cb079449188b10b162e043dd87b714f234a4189817d052e0b8c7e545b78d8237820f2c63f010e020c02585b70ba2247c0f2833906a6243c5d68b4d0c5632ac5864bad8b2e2bb25a6c1e506a60ce42db85d1123e370c07b88b11236234c3f787f10ffe00d472b8bad126e1eec4698087010a01e41ec8e59169a11525d6c0791dde3a7a0f2c5b70ba2247c6e18fe103ca38bc5d689129fc3234c03c878d05ce0b943dd87b714f2172c3fa82971fd52eb6458891b0f6a18fc0438085203a3f84487800103aa245c1838403175940760258caa9fc3021c04182330452078c7f04e2f83ca22c448d8087010a020c1708bc3038a0754487822903c60c6418e83d9019e115463b811e97870b84043808501062314185839f016211545e1811e83cb16dc2e8891f1b8616a407b88b11236234c03c836506c2243c48981d505c22314185815d1c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4e183830f16870b9c06040b381660c2a59ecad71275087e10f80a3125610e43318af5912e22144998cad125d2bbe47886b8843f028c495843915de24cc10f8cad125e19a4442c0a312561b043788884843f2bbc26a868d014624ac109821f15ea2cf45e3893a967b0cfc489834f1236021c042804b0092303c389c40f160e1c4a57acaef126613543468cad125e087c10981c515ae24ec57a8913160e245c57f8a4f12362ba449b4b078f3e0bcc20c832e95eb021c04288c5073e2bd449b8a4f076a245c48d840908a92bd60518e6d12552bbe44b80a312561a0421c8b8d0cd12b5e0518bc71255225e051892b0d821bec442c21d126d2196009814c900f0aec79b420d80f20aec6038b4f041a14c481347598fbe0f147f9421d843a4002389c3d508a913661718a58843b012410e84d90196399c05087a7199227bc1cf891712360e5c1ec84090eb1136610e80a3125601a403380650bea34fc2ce84bf8b8612ac2eb85be843b087425f84d9100e22140628713038a0214041811f01ce244c4f78bc31235201e26c8807018a2212403c21d097e0874051892b010e0214041812904661744340891f091224cc2618579167a137a321c1a31eb91366051892b094a167c2e180b10b76004c10e806700ca012403480cb0ba2047448f84d1098613643408933195a24bc4808b0c89b30874051892b0872021c0418667046207140f1867b0f161e9c66489ef06160e7c48b8af5123512fe1b28896843b243c4698079043a244c0f58347097e19ec3d3878b0c62136430485b58c163c2c40644bf843a244c1a381eb097d13661338263040d12fe25c80a3125602240418cb70986247c25584f90ba22ddc485421d897e122410e44bf814624ac21c879f12762f1c3db891f0e3e1ca425589331c9224ba10ec4390f3a0bcc5ba419f85e62aca05dc7310439028e05d893b100e244c3cf84bf0c8613643ee8933033e242c21c80850106019c03280690146047c0678bd9179234fc2da879d14c62fe428f88d08b6b01940338069033e242c25f80850106028c08f80cf1792408469f40a3817624ec32184d90fbe246c034806700ca0d3c40389130f3e12fc0cf890b0872021404180b110ca1e7405185b50b3a049c69f8a9f819e2f22432c2df05e62dfc18445b58b6a028a403c0bb1276190c26c87df1236201c1ed891707b221944878345062212fc0cf890b010a020c03282e103aa2314185839f0162047c5f980f4900f219448780bb1276190c26c87df12360d1425f819f1216021404182e103aa201a432c0bb1276190c26c87df12360d1443281e315de02ec49d864309b21f7c48d83e507c621940f18345097e1f74499819f1216234c042808300f20b8418e80cf023e02c400e8309073e0ecc2148d19153e1eca432c4bf0c7e021c041804b195608a2403c31b019e289c08f44bf817624ec32184d90fbe246c0cf890b010e02140418339097e245c432891305d20f6c18c831b03c6033c5a1890f15fe0e8458381c50612068411680b102422d4c4038ad7123d2d4e32180bb127613643ee819f121618fc49185d10d0d2d0e0ff836690cb067c485836314fa243a25fc339017624ec32184d90fbe246c3ee8933033e242c033806500d212fc489879f06c60bcc20c890f03aa0aec10381e3066e033c0848115179234fc7138b82897f12fc432892295af190c05d893b09b21f74499819f00f212442bc84e516ca2b5c01a486585c202ec49d864309b21f7c48d83391ac60c441b381ff0fba24cc0cf80791be2399436b86d9141e200401a880716a6247a403c0bb1276190c26c87df1686246a25fc0bb1276190c26c87df06220d9c0ff82e10672246c3ee8933033e242c469807910ca0e7c4628c5b16fa174448f8f890af23dac403864509be139425f8c5496fb021404180651fc9219626c87b30d822194403c19f121604744038f3a90cb012c32180bb127613643ee804d0c7e1ecc386819f121610e443287c30f8e201c2dd85bf0f3a03141c6845108ea1afa432c4d90f6621943cd859d16fa0e5a432c6c11e711366321819f121624dc43287510daa1fac5d5836509b12eae32188650ea21fac49b86d5017624ec0438085175610246424c81867e0c74184808d01812eae43289370daa2dd6664891695d717442df4865926e24cc5758865017624ec32187e112360d3c1da8b7503aa243c342891f0c8a1b7c370819f00f2182c4088a0f10c620046d180351c092dd636f86e1033e01e48038307061e1fec173860515ef209c0604aeb90ca02ec49d8089010e1b043658ff70f0121963d380bb1276190c3f083b51235190e321893715ee225c05d893b15d624dc0cf890b16ea0d94432890e96eb021c042804b00923f9c22f486595ee02ec49d8caf17561e9a321cb75123e190c48787ab0f5e1b041cf8c808c8701940cf890b010a020c321836506c6244c1708dc910ca248c2e88ed51551219605d893b15d6219449982e11236234c03c8d631cf21ec41cf88c50612075c0e78e650dae190457e8dad0f1d39e61708d630d8237c4732c0b911a601e430185b10c9e191c0eb81cf0c5228026f8cd6311a601e4068801d0616180c7a48afc9b9302ec49d8aeb016237c2321c0bb12762bac4328dc91cf2190c05d893b15d21e7c31f84390096012402687ab0f5e1c3473283ce8c87) (q (ReplayFast.packedGroup 6 0x16d63c58fba8ab307fc0004527804e3c1a280c0251b2510e603e8e0c885711e4661434b8c4e3f6a10fc34b1b0908762b38d02841b0d7c7b041c188ca3bc2076c2f31de5028e12f81c081130a8412740878caa3fc2042c4fd0ab21402041c049001e004446c4079814a149a026c0491515012e5c089b680930134051892b043e247c024867f12661a0c48782bb14ba012c48588f5073e0ed43d9893680970134051892b043e247c024867f12661a0c48782bb14ba10e40258079124612ac0344079814624ac10f891f0092013433f89330d06243c15d8a5d0872012c03c84ef00d101e6042808300f202c46fd812080f3162c10f891f0112020c2d98487166901a60ee8668809301341a7820d00f2013410f891f014624ac21c804912462c4c3ac84b9112e2214499892f15fe2dbc782891712760bcc032c79f0f3901261068079010a020c025806500d224cc024830f016202f44858dfb023e0d8c0ee4069843a24dc0448087112e1e1c3c087dd182901263a88049043a24dc026839f00f2109c3cf80678fd21eba024c079009a019c1d0891705e610e410e89370f3a0e7c051892b009601248108b7b1cda0942032c06900ce019403c80a31256087c48f84390cce127c5318665110a24bc44b89330be203b469f43fd82fa2e02106c439014624ac0e2866700d2019c032821f123e12ac4918665112e24cc2f88d3f00f2127c5318885125e03b65b7893b0f3e40843ce4079843a24dc0268427014624ac21c8087010a020c489833b05c20ff44918d6301da03dc2c58f890b6a121c2d980b10c06198433286c1112e24cc03c8305041a187c5c080cf023e0d9c11681e31f6610b43b1420d809a30f473f843680f3013419d8f890b160b846b188d3010e020c03c8307076208346dd890f045a078c7d983e30856355a330c0a312560714330871996d60c1a2dac21f123e0ff4491858b0112020c52d84fa87fb0134489833b05c2087c48f80a3125610e42558b130cce12e40e28f051cee0c2a076c04d084e0da4485891306760b84051892b0872021c04180bd172a07143338233090e2b5c487404d9236087c48f80a3125610e4025804d07fa243c34180ed124612ac52f8b130ba21d6433384b91216225c44281c506aa24cc497870f16de3c1449d85c30fbe02c455c40ed814624ac10f891f07fa243c341891b0c0a24dc2da893301da303c58140ed9236028c495821f123e0ff448786830c0a24dc2da8439010e021404180790c06181c439891305c203b40e28233045a1994333836503c62214243890b063211fc1ec839f04ce116c40887df10da24ec67a83be81db244c17080a31256087c48f86830b6a24cc2d4808506160c1c5ca80b1073e242c3d78e6d06ca3ba43ef892f191624ec38c80ed0f7121ce3028937014624ac10f891f0d0616d4499808701060d7c5748233046224ec0e281e30e3e2d2c33b892f1dea12261cf8e6c87fb0ff42448937043b087436090010eb3087c48f80a3125610e472e448987fa0d4c0ff891b043e247c051892b087216d44998489122e00043ef87590956199c3d781c51d811d661a981ff00022984442892f0fbe248c3d7839f05c60c2405c8dd911a601e42c586030f1e18cc70c45b58112021c44b87e30f0d122648d87590ea224ec1fe81ff014624ac21c806700d21d345b7892f110a353a1fec21f123e028c495867f12662c0c1fe821f123e0d4c0ff891b11a6021c042808300f221cc489836b03d60b8418e8319019e0f640be8489126e1f7c3ac845b122e0e7c1f688c50612071c058808d1552248c2c58f9a8913028c495821f123e19fc499835312360ff4439891305c207ac18e831902fa234c03c821d0dba122436d8c7d1ad216d45c94873814624ac10f891f0cfe24cc033806506a607fc03c840f0f3e0d844858873126e087436e860b09121b6c48b880d05e62d9422481f91f1e0cda5b2c35311a63fcc3ea839f0e2a3b946b487f515bf18bc264867490e71e7c20780a31256087c48f867f00ce01a43ef87ab0faa22143a5448985c6087c48f80a312560eb430283090912248c05887138956170a1fec1ff1236021c0428067009601240fc83fd10e6244c574871290e7246c1fe80a31256087c48f867f12660d4c4698087010a020c03c804b009207ac170831d0632033c1ec817d08aa11741cf87df06120c1c49b83d5016202340e881c7043a0dbc08f86db18fa242c5c988730c5e28021fec0a31256087c48f867f126607fc49d80010e3e245c56f8087010a11541fe845c95af234c03c85b30f1a180c3038db106152976360888517e21d723a7c33b174d087e56b874f14ba225c0448087043e24ec3f38ac90f05087e261821f16fa19ea10fcad7126e1d3c48d80a312562974043889701122d943c08681121e0d6410f84870986137c62084e1006615bc10e85330ea20a540f58203102a37e40cd817d08692df63c48aec96eb21544f34b659766297256bca5d112e2b5c5ab893a967b07ac7d94af5873e231252ecb6512651d3e59e893715ea24ec5ba874f16fa24ca3a7c937014624ac044808700ce01a43f187830f0e1a04000874f122e0f1452e4b7d926e2bd449d871f126e2bd48064b758d82225c4428933125e15e46cb4af595ea298259ec089010e08743608b3d16ca24cc3f08bb30f052d9610f848717c9) (ReplayFast.packedGroup 6 0x1ec461b816710ca12d2829c3d321a6179c86a905321ad43660e28228a1af121c85dc3d9217542a604f90a8a0a710442439052a1ab0a7415590cd090e1e0c1ec87c920f9434e2d185a500d928ce4e489cf1466274a868ccd30f4d433e53e8966a19b13b42a084b6a1970ed44cb50c987b2121c83e50c78f76275a844d08913ad43163dd8aad131d430e82d909fa13e2ab44c550c18322062457050bf8576265a85eccd31392273c36189d2a1771eec85cc9cb13a22cac4ea50b79842348418490b7017a25c450e895ca16f24f450e893ea16b260c7938940a1670aac15186b8a16325a41a98969143a25f2857c191031217aa856c98f21572e5c4c550a982ca0532853c0011319429658489aca14727245ce8966a1430b8c556509f955a26046568988a13b295c4d4509b824a049c0b480cca133162c4da50978f1e1814633509593a6273c4b3897b21271c5c848c62d1725423e4da8a6f129d3eb63cf840f1f59423653587b2a117162c4c1508994ce274a843c6051361421630985eaa10727144d2908189862d5283fc64b19d207544b1507d8f7633b667689d6a0f71ca44e25079a0d2275a83ad07513ad413e309873f209d41de4b48b9d139541d64b489cb19ee3782839c67d0986269a838c4c3135141be312862d138941ae835906d93a6275c5b789cea0d71eec834c605137119863308568a0cf27344b28de3138d41963d987ab078a1fa2831c9d3139e2db44e450618f421e7282fc6270c9541762f583850f65416e4e989ab195a273a82cc99b132232b44cc505792de25e461a8976967b26744bd8b3d12cd41561708a1ca0a74134669905193de18144c9504f8bce167425a84b30a82139c2b4504d93a6273c59589c8a0970f2402d504993d60c62823c8dd1e4e3ed2822c05b0a2e3412821c18d030e0e72820c187014a03d281fc05700b20f5281ec67f1cb92c162d18b04a0770fb41f789e6a0730eb44c7503783d240d63968676a0671b5432450318b3a3c6c60e85eca05f16743d787ab0de229b40b3816d1e3617b460e85c285af1e0c3be829904da1a0416b4acb8eb62b2c26f4abf8342068c55f502d90ea1002589cb13086935361d38b38825f04bc6a6502787a613ea812c0e706d940863058f811bc940760c582f3073a03fc1388250a0330d8419640178e82005a80bc03f045127c60d183b513e2368a80ac1f7066d40460e787eea01b107c2108010a00707dc196410b8b86042c2dd500186c63fde2108ff381d20cb27f8c6c519913f9e1b1804102413f9620183969fc329ac3d84fdd8322159c1558fdb801e004446a4fcb908a20327e1c51f18a93eee362875c874b0e9474447ff8ffe00e216dc231045e09d416d4fb78e861f6a7d8c9a513562ce44d34fad8fd61f4a7a2c0411e893e6e1d383789f1f1cf47b5c2cb0f013d9614d82d890cf093c35d47318e62219a7b0c36115213d5e61287d50e7e296a7a4c7790ede0a0279ccf390bd13cee2ce8ae11e73179c0a1851700b531be1e38c6e9e6f3c3c4a18345127d3c3e1ad834912d93c364a6835b13313c1e0168fb09c1f0aec7074f0586e61a7a6abc3db1aad3bce1d38c929de31e4c00b4ee987860f0402d4edd8f663b561e48ec1878e016a73fc7af0f560f245364e798fba381273bc419160e1f6c19b836319ad2ec61358bb09ccb099c7b24e498faa1f5c1528567001d384639d873d001d3836706863b1139383635b86bd054a1cec6424e09818a2baa024c0491fb938160248fc2801701240054df980923b72536c04914d937be0248dee866b012419a4dbd809236f2683c0491a0d34e60248d389a0b0124682400f8092003a008c04900211c2e024870a98a701246294c618092318260dc04918352a160248a8495b3012456c4a6b809229aa381c0490e0528f60248a3c94830124520403d809200f201fc049007d016e024805a942b012450a49f7809227da50bc049142d37c6183830b0c96057429b880c9baf075c523826b060d372613d8caa9b631fc450782e5043d365e3ea890b066d364e4ea83e71335361659b878b0639355e1a28b8c9a9f18e444e4d1987b62e32681c04913ee1ae2661c0490b46016c28985e6995f01241e483c7070a016c28b85ea990b0124008889c81ff064407f4c5b802612d402c8caa98ab1af435b82a5049d3056024800f00222262607cbd90d75302e3c887cd0d6d2fe61ed8bf3868a2f525f8c7390d761f545ecc2a3049d04b628d8250816f04f42f4409b941e1fc405b812d0135298e0c38a62978f06445d94bc384961ae2487c685121d2ece0c485e8975715c43ad4ba7851a207457e4b8d874e0ba45888e9b15020de41bb853902aa1b1457e8f47037a38425c1c03b0ba92dfe06380ae96f71cfc3e94b658aae393a072c0e500d52cd613682d69627066c7444b0384f60e52574cafd103a090256bc4c3152d2ae64c381d512ad277619d89dc9517262c36a898694c702940a64a5f86860f6c7044a5d89222f8a52dc049001e3b7249dc5570a76161249bc3d30bcd24ce0fb832e925f05b41eb492b846a1afa491c41f0e8a1f5248fc2ab0e95246e0248011001e233a48bc4fd09fe150425a4913807608ca487c03b0461242e15488d38092375a44bc6d5173d22160ff801a90e7109c6724759867a302a3a4c6cf1e1d1d1e024816500b519863a380750e91))) (q (q (ReplayFast.packedGroup 6 0x1e5c1c885ec843b179c2f5879707221af2010c021084a129486081e50ca642cc83e821d07b22f8c896c00f1f352f8e21290c103ca008432990b3090e1294255907d043a003c45687c90fa21ae4866824f098609b43c18be3002941f685983d915c24174095814d1132059c3d990a1119d10960f280210ca642cc83e8191043a004468e84a9225a246c3d5908d084944b60c8912b801e0044889507d83ca008432990b307b22c1468e8683095219fc7fe905d113a005488a8e6d211a0e7c6b688d8a0bb169464e800e9ffb062403585a50bd134768998b33095d295658291128043079468e90c114aa00843d987ab171a10fc212c7c90849008652a81e51a3a43042ce8b8d1ffa004c0078f1b0ace42a482e80209ffb079468e90c11ffa16741ec907d224f12747cd507d98e217b40a6805700aa3fd462a4ffd94aa079468e90c10b3a27d448d81e51a3a430452a859d13ea004400788a70c4a121c5c687d10042303e008800f0c96191c36a80150d0a075444e40218042303c2584b8d8b3a179c2f48c712152417252ac1e51a3a43042ce848700ea0aac8598a5513c60084311851700da13bc27685bf21522b845c6861c97bb2f744c74b8d8b3a382414e82a305560f6420f84110f921eac3c19127038a3cdc3258929130e27244cb8975171a271a68ec3d3215e295465f90e10bce08742b38ffd181f01646074cbf87a632fc00885ed096a1e5c599c05918a929561558d1d181d07960f28a5516661ecc1c283c7079240c402d84a9094641f2599c1e514aa194c1ec8b33094a1674818908902960e3c3ce87cf1f352cce5998a54a113288c88085e696672ccc1ec9088a223003c2af8ff8a1131eec83c507da26640e47fcc5a51ff140e646e8b8511593e6e3dd88d49667444420d912b0832106c8888a232202438c2f38fbf0022162459988ae94ab3e6c52a87ab087e1eca52ac1e5207241f489684ab07b244dc844912f14aa1c7c4e6513793a226b465689d4a25b41f40f2868107b21eec8865125939e42044d54be9934e258c5f4894c90e3181443850c5931e44b44eb506b8f7641aa836c62d1611044e0898228a0d7263c4be82e9216140e683e81e507b240e43c9906d0cfe41aa836d1330bda04ac3dd898f2142275a81cd07d07b2431483691250f7640e2835c3d920d543160f2907d0ca619fc34090c50b12168c2d2913595da22b2862d13307b21e7416f85ed02560004862898ca26714f423a84aea2631c7c4c5512f8f72263c896c9d11fe2275283ecf9b03ca0f64207907d0b3a12ac2569031025644b43e687cf0f86179c60e85572202050402d8ecf1842430a896cf9b081e079432991198f3a02ac17c507d8822103c32983d9223241f43e785e70bd214f423a812b095e1a0c33f90950c0a260c6108aaca0fb444483e912b8c2644a60089123801e44727cdd1111f36109403a861d2245449e06383d10502016a892c7a70f7642ea5f4c4c317d1448e8888f9b084a01d4882cc1d21a6179a85dc9d10d8a27527cdc1e50ca60f6485d84a50b3a40c409591050f921f3c817879d05be02ac46c88cf1f362262882d1050f3e41f2890c9b3223f268465689b4a17742ec3e781e50ca644443098c1d0f921eac88c879d0bda02ac17c841f201a4476889891aa237422c5bb8940a233168c88bc5a5222b233c889c60511b944460398c1d215d2e3e1718b8ea21f0b8c6be510d8002263a885c2e322130e84793510794aa266285dd0bb220a168c2d290d300d6108a882c5e90bce062460e910380ea108a85dc1e50ca610843cf907d0f36168c2d2802d005200ac88083330bd642a40a6805702c612bc277868302420db283ec79d0bd2179c055910083cb079485d9031029644041c287b321820f64243910320f92c260f58b08a207106c871801121b5440660e847500dd42ee0f290c10b3a42ec3d990310f5642a421f8e2709de31c42f387c921aa109287fc00121d143f619f8308a1930cfc4be50bba176432287dc98921f3261c55c905ea1ef33244c550f5814a03ba879c729139d42ee0f284872062062485d86130fa21f2486690dd053a1e0c87750f1995a2602877c48721db43a482690eb99a63322874c989130e2cac4c550cd89da15042c150bb83ca40c40c490a90b3a179c29e84750962417627785be90cb1de434287e103be10ee1e8828083cb10ec1e990bb10ca079482e87ab0f921fa2432c43b07a642ec82e87ab0f921de486684610b4617b41c883850286219424d868500b6077c140486587b2121c25b85250f7626b44328814803300644a650e5939627443139076a19b0f4c87285ed0296337285dd0bb2199439e0078014a19b433486450df915e229c5958014a19b0f4c857848721c6437285dc43b07a642bc03a841b21a618742f34865a0de38843dd8023139626e44e8864b0e92181c0e78afd1b5a1fbc04685b288770f4c85790cd090e219486f90e9084a439c65f90e10bce159c85d87e320a610ec3d850e987a642bc8718cbf0bd61f243d550df87a642bc1ec848721be41f2873c3d30bda17ac2d190e58b4a337286fc3d321c6121c65f90dea1c7184c2f390e18b46169403750dfa10a4376008800f21b7246c86bc8af19d2229a65fc011001e32fc25a50538fc61e0a432c07107a6434c2f690530bce219486ac0750c39219603884110f92) (ReplayFast.packedGroup 6 0x406c1e98cdaa3130e3c34584ef004221945ab848720361c0c3d987692312389c8af8c0f02da0f3c28e82711a06188c3c887990c3a01c40c781f9066e41dc835c00120d646464bf918b87ce25aa8c4c4b507a601642f388c721a921961c7848710ca1e5c2ce84b307a61a1435b873923152196432838f090e4624463851723214626432838f2312451c342805700b214f486d85ed232f33bc70890d4a32b263c8ad89d6a31321941c791890e2a1cf439d91938f6e3f6a8c4c38f0d1613bc4329189096a0f4c02c85e721ab1aec86a824ea323451c8c5518fa31a2b840c78bb8a31b051c0355025866e0cbc812802aa27b1c54000913ca317000459a51898b7e457c28e861d1719461e7ed8c151576020a8c1ca95123545fe02d824f018e01b28afc5e722ea17b254ac00f190a30544538a09875a3732432c38f0e72008454a84ed10ca1f843ea8ecf0f061e441668a08966b261c55c8e4490cb2a5434284ed09de0e3c39c88650f221adc35c83d30b7e303c3e0878305322cd2607c5e9171a027c0354865952a13bc8c1868500420e3c39c87d510ca1e6416f8cdb07a616fc05088e991b2227444c88e911ad2196010838f1c66185439c87d5152a1a148c184ef22c61e74311918710ca121c1e986bb0bda08d40958c2122be45fc607518780ae12d42df80c71a42308446c889d1132235c1ed8a1ca3070e3c54a86850e721e7c25d9187230537e60078df9066d461e17a8e7d119e22744538899074e37328c1c021071e1e7c71986150e721f5425d8a9509de1a144fa879d23064614432c4a70b7e016c85485ed0d6a21928c2c3d3197e1aec2f682a114c60cda8c1c057096a16fc06480c706da339a54ac021071e1ce42438c710962436c35b86bb0bda015c02c87910f3208d4044812b19de298c5f8808b066e1f847108a94a3032bb44d54a95984245fc4b5833f152945fe1be837f075a26741ed897a952b30844718987130226344b58a951bae370c8bec1f122f71fbc74f5179986e1eca7b7cf6f0f75339e0158330871f0e3c6738685090e000487d5177a062389c8bac18b215145ce26485c8871f0e3c25887b30e0630da68ac2e91a2945c665b867aa1e7003c6fc88d3066d0e3e673838f090e12c4676852521e545be3948f6ea1e741bc71087bb0f6e41ec325864704d243cc67488fb13122a748b6c60b1ac145ae4c683f112f534364ba89771a1a33828b4c1fb04a60ab28acc98707c2265a86dcc710bcd428e4c683e113392f7e3948bde9edf26241f0899899cf121c673859d09662d5c342906f22b2428a673cb571ede13b486d8685090e339c3f0916122ca1d048b3c2cd0f054596309861521b945868b08936a1f3003c0a64ce7a2c641bc8b28487206204ac87c8ce6a2cb121c8ac5163931a259c4bd899d068e0f6c56651618bce2e340398c1ca1b700843cf8e330c2a184c31e8f6f0d0a121c86d8017001e32144579155114d436e3cf848721b61e728afc98722bb0b8c8adc3ad06f9436e10e82f500da01ac86d5159a09e33a4843504f8c0a26ca7b7c02120de121c63884b10d16015c02c85410bda413c7b7812b029a003c129874105960ab43c181e303ee1f743f09153a2ae339c6108a95075a454c68b8976952b261c54a8980a2af272454a89aa99cf42844c38ce7131145560ea905ea1f3308487c89771862345a87cd0f922a70eb46648b391a1a45461ed8996a29f1c7c39489cca29b0a8c14e82809f1710541798f8aa297106c3098010a2930cfc4ba4bc1939627545e089d6a28f1a0434284b083cb06440f2514592c641544bb50b192fa0b8485851438f322ee2509c6130e86284a8a0c7390d7144fe4b58957128207ac355513d8f6e263a89dc029045144e63dd898e844f04841138122a25f0d1c50e51278b1626da860c06d225541f64c1801b13713cbe151829d087539c64ae909312e12b663ef8ad8981f2ae43254be3931a26746ed8950977302bc0354acd931a25ec7388966871f1a140008989130e263455c8b68871b2e840a6421d85ea01ba0f2c073031230742f7402187b207940108acd0ca6197c859821d094a43041c6838f22223e6a1c7c38d2166288c79d8ae100de092c1c286b905021db43a6438d8b3a0e3c3e887cf0d720e343ce438f8b3a3cec570824b071e1ae43e68ab2843b07945668653216600841ec8bb9043a06448888be3093e3e6a5f1c21d032200840f28acd0ca642cc5dc83d9226641f210ecbb903ca2b3401083d9160a288c10e88d5226619fc7974bb9959a194c01081e517721f443e784250d7217841c68ab297730084204841903ca2b341ec8b051446087446c88d722661a0c44e834503022872566cc0f159a43040108bb917c644440f283d9224e43041ec8c7120fb10942b38fdd802244b2607cacd218200845dc8be32222079424387c90fa2184c4f1842518e21eac45386251236303c4534be397722b34860802100ea106c30e4bb9959a43042ce802103ca121c5828a231e762b842f3806d114e01bc125838518e21ecc48d8be317721ae43118c0e97732ee446a4be383ca00845118b0500da01bc8608ae1070a1ecc48d84ef1e76092c2ce85e7090e18945f187910d661f4c77d864b0daa07147a4801497c72c1431284870d721ce45e08014959b00840f283d907a6087421287d1159a3f72212c6b70d76)) (q (ReplayFast.packedGroup 6 0x22ba68ac37b01e612ac34080410b3a40c485485bf0b52197c32980211a2a184c2eb90cd1db61e7c3e087cb20821e0c8e58141238e0b348e6cc851f7e22b483688aea397341c16390f8a38f058c1b3811e9db703dc340804121521e745fd80ab02a6059c0b18edb2082047c1b387e108b61db43ea4edb85be0c4448288cf113221dc44e88af102a0eb41a98cc906121b4c368808d1c7d345625586810b3a40c4095865f0ca6121c2f391a3183a42fc3cf80750a921f8488d8d07029a022c12a8f49073e3b6c4c6899d1a2a25ea76dc7a71c423b6c3c4878d0b2a471c68b91c913022c244ab51c986f20df41ed83ed07de08fc47389e8a38f25bc4aa896b12da0de4261867b07be140276dd1c11db647165768980a3832bb44b74edb85d2345c76d878ea1d734cc4b74a5591da3f22079c02101e61e4c2d28a551e6a434c88e4a558b4a3c1c52a50c181c2149a5dbcaed134129563c987db1c66462486990e30e95089e53889ce81e70dec3298021044e27d484b8d1d09de13cc34184a914aa1e543cf8bbb21821f043e585e30d723c1c00791af0532016c8758c21119202bc07981ab179a0ce45db48c982da23225dbc0cf170225c45db895ca183194c4fa8d1d095217a486087bf0d72461402d91a7a35e43e28c2c05502822d36036824e94ab0dec329822713ea347425484f309de425c24385d90f3a0b7c8c287eb234e29543e286b70d723c1c2f182350116028400780a7235e016c8df8b4d14dd46fe0d58120969b054c6a091c102de06ac5a683ad237d47060a9839f02d604845a691bf86fa0ddc3d3817b026e14e441b908f1d361fea52ac6530f3a27d401085e90fb602ac3a28a54a34f0bd488a518593ea00843ea8745225143ae8b18d1993b6181449089b512e2264c68c8982a18327d401087d90e8a003c52aca5512352eee5dd85e6a12f194c33f8d1c844f008411387952346184c60e85ed01563c1e30990c1119d089e010837b1e0e089c329879d0f3e43ac341909510e2308484b83ad2115446e0a09100a1ff33244c150eba26612bc34685e70bda015c30987c121f240fc164832b88ae116c1b2832a844f1fac85f85e70bda184c113879501561f54789c06d0e95089e329879d0f3e089c27784f30d064254789904ea17f30748c486130fb13c4e2f6915f025641041b381251559089e89984af0ba6416c34685e70bda457c02b904f1e2604ac531822715593c1e1bd86530cfe1a0489984af0ba601042f385ed22be015c2a08613025643e45fd8a630e821e743cf87c10f060b340d7812122c6413c556cc21169a2964556858b14c1303e4cd83db12f129868d389709467057c2d944e798421e3a25ac74b0fb50e3e85f896086f70dec2ce84b500b20f4c3cb8c5509ce0dec2ce85a5096a015c25984ef0f561ecc1c7848714c21fa4224844f21fe033440b8f0714652986273837b0b3a12d43d98a61186d0dee273838f06f601cc4638c1d0a2e1ecc53587ab0fd20dec46383d318e213bc7138615181d340e06f8526997f284c5964b4da23625aa1bdd0eb09ce0e3c01086870d1213bc279837b0f66129c71387ab171a0e7c84680b102da1fa41e787c10f8a09c4681879914262cb46108b4d1c123cdc1844b4d91b2235c1a2830894270274015437b890e12d41e9805700b2179c2f6915f17f6298c509812b0c2632fc62a82830e8a1e4435d91850f66298411a839f035e04845a6911b05d20dec1ba91a787b6264a5a6cf3712f225d44b6893f169a30621bdcf3706fa0dec3c682e912ea244446f896d127e306452883df034640ac6f9519b98422be2875c4e722c20e3c243868709de45dc25a83d300ae17b48cd814d0f562cce3e08ba0946743ac85c44e79466139c3cb859d096a0f4c5994efb9516145c35c824922fd2a2e35b82a50d7924de19f8355127d139e519838f0042121c8d38687126e139c50984a7237e01cc038818f030a062c3a68cdd22862a2c3c88799165a3bea545d1b50fca1ae4138826d08b62a2a8a1c07100b6093c06391430d712a2e5e0919d15762a2c4f751bf871e28cc34384ef126e139c509861d0a3a43f68af85be9df73bec5e090d58e3e25e4563898a98b7003c62d4efb8f6e2f064e586251781316e7958fda942712d41e98059118e337c86a44ed8d7601d412744e7871e28cc8d3868709de139c2768a13126e185401084f318b6129c24385bf016246fc02d8021090e46ec3a282c3049246bc156821303ee0a04610839f2382470c77d90fd12f5470e87e89749df71b5477d51c1a1fa25e28ddc00f237546fe06391bd80da46ee48d88a7237300548dbc6d51831316e30a8487096a0f4c02b80590bda04ac6778bfb21f21d1462a86bb0c461e4411a80891c920a6487987eb18b630841148365236e29be4db8a6f12a146de843864715161e941be51b593a646ce5cb89d6a3632aa40928365035d46be3a282490d7146b68c690f8a3570bd403551a99dca32a249bc38f0d0e13bc49b8c0f0b7d469e1c78688a1e743d487951a59992262287ac1f7065e0cdc1b190f4a3471f6c8c485e6a34342f4243904d210e3384827519fa32e33b28cecb971335466e85c9197a29e1eda8c4c561183943ae67a90e894670e3c8774865a1d243ac519438f871e21945ab91992312451c342805700b214f486d85ed118e465a8ccc7970b3a) (ReplayFast.packedGroup 6 0x16744028071231a1d343f28ae10d72061412782cf08b513ce55380a706f6194c5dc84f3100b14747a744f380420dec32980a7169a2a9c34188050fca331c5dc861d09e541f616282809adf0ba41a38d6e89e70dec34184f309de029c32980210bd2410485487a10f3a2fec40491bf06d5331e0398071231a1d34663845b030a2ee42f44db3a1aa1eda5dcc5a511aa226400a8db31f9120161bd84ab014e2012553cb4d014e0dec329802119ce1a3468e8bb906be12b43f2845705920b3c02d88091e362a9a6fbc02b005a01425dccce7014e0dec32980210d1a34742ce8df70b7241f45dc861d1e8714747a14bb9a356063c0c58bb8a0fb34742ce8ae10bce14748c685d706c641f4553805521f141f60fb832d20c302940154df78b3a16fc0588df7131a267455d89d69bef37dc80b87b7069e3a9280bc34f133d37de77d8df71e7b1eec75283e1226137de6fb898e9c2709dc1ea4b4d969a029c1bd8653090e339c68e84ad1e7a0e7c2ec8e2119be1ae411a827100b6054c80b90d5219230847095017a02e30843db8e138612263c4ea89d712fa46540478e12a02f1edc8644f3d8b3a17a48c68d3320c13bee3db8dab988226b2673c0a719ce0dea699c16717f521ce7108d33133a21cc4eb4d3399ca263c4ea899f1aae25f25a6c3d1014e0dec32f86530042339c346835f207e12bc2ce8d33169a14745c5c6b719be179a5a6cb8b169934ce0398071231a1d3457086b9031e09c4044832c99cf12ac341907d0c0a429a5c5c35f001e07dc10682c901ce405a5a6caa504e22d32552c6b900da1d32459c79b0f26339c6d590ea900b41e43dd80f507c218ce666898c81eb264c079c6051339029e1bd8653004203cc56c87ab0f662d5c07a80a717162014484816717f61e743e085e7183a152461089ff011604ac1cf8487116618cc12a8d171c422a94607c981195a262a552c595239118ce610863314b22732319cc211c423b6c52a863321e129564d38d7b1a6518ce3c78d170c664722459c4ef09e612ac34188b2921317a42f68613183922ce1cf8c2102ce42a482081af121120163cf879d05ea44044ff85ec814f03d41bd80f30f660e7c3d58b5715b2197c32984870bb23bec3e087c50f3a1adc35c82df0a7a08d445982711846016c044806d02a605b40b5808b05ea029c84784af0d1a16a40ff8a5501ee20144c58c0f06ed20164ed8f3d1042209c4188805006a2a94861c37d216f0ddc84dc17b026d423e27784f309561a0c4844efb81ea27d41bd80f30f66194c2f485e702ce14f402d91af2359295601f83690451242609090b5216e29846078f27127e24f4484894281eb0dec0798b570f662b64010859d0b4a427452a90c3073e121c27784f30d0616248d380f518420d9c84d908f1df63c9c52c894ca34f16245bc90eb8f361e4c016833694ab16743c9837b15b2194c0108f351a3a1a0c52a86b70bc21f6a52ac5a50f361e4c869890b182a020c642902514a9430e61b84ae84cb1d84132875a9df7251c4ae8d83132503ce0798efb213b1694035424386fa0de41478242a0af18144c183ad0c16260c4a3895d199213241ae8ee50a72386277dc0f30c2a295a73ec9d317ca26aa666c60513052e2e30a807100e630742f387930969295e8c685e891bf003c0a091af00b509564b78979195a25da089c7390fb103ce1bd80f3095612b42ce865f0ca6008412a89f511be295c3ca879f17761a345c58e7d001e1d148d78efb05921ae402d85bf199a05040894e7d86f603cc25588df090e36c600a8be511592e2e2ce89f50fd636c40078745235e3bec35c87d9011216fc45985e30227175c5c58113015d36c60368d15982a246c0418fbf002a21dc6ab4a5791be03cc2ce825513ea0dec25584ad0cbe194c01084870bb21e7416f8d150fd636c43e286b70d72178c11a868d1cfa0be404580a1001e33342df91af0532175c02d836502a606ac114816f00620e7c84e905714ae26aa82bce211db6384c552caa51301384e74d87a706fa0ddc29c83ef0ff6384a76dc96f0af243aa73ec2f506be33026d8c59d13ea2b843ed80ab12161d143468a5b00a20be268ac7d50e2a1d1400788e9988222b246fc0f30b3a09544fa90cd06f6197c32987390d72237c4748ae10f821e0c16b82d3059a093a474c7390d7246148d38d0691bf09541bd86530e721ae411a80f30b3a27d425586810082197c01084870f3a1f5416f87e11cfa23a404580a1014e003c2df8367050646bc2eb9163023e341c0ca81531a42388446f8d1511c626044ab897f1b8618247168f891b62279a68acd21075a1e9c1bb853907b6239c4ac8d151321237e4b7895512d6237c6e18609075a386273ec79d05be0c4417a8e7d120a233c44c8877003e22741a783a7102a0c24305808d0c1234566e18e1884ab0dec07984ab095a16742d48021090e40c409590a90b7e345476d879f0d1a175c07b8c211c42416c82b833f186a0d9412a85e70f82202402d814d04ae0b3c0458457073e1e9c1848539218520260b3880884ab416c2438e210d1a197c60e80752236016c0a68257059e022c0fe825504520a04018839f213a1e9c18486db2187057c71f4c35984230d276dc6530f3a02ac76d4ff18f8a116a61ad0c320b6415c7f88989130230d44c54ff1981e0eb46498d169db7005446788991fe2)))) (q (q (q (ReplayFast.packedGroup 6 0x2a9480580a70042121c62d8db1a37a300a62dc48723b2178c1cb82f718052df6552900b019a029c01084870ca620145be86810d0636c48ff853d18b63c1e8f391fe9b63308c62dd1bd1b61308e66f85e318b60e5a5bec653154a402c053802118463c1c33f8b7d23b2178c1cb82f719b92df639c91bd0d6e227445685e309862a3c46b8b7d166d3c1e8058c231cda03343298805154a029c010868d09563c1c66f85e3072e1e548f64c238ca62a9480580cd014e00848fd8c2323fe14f48ff85e3240a0e74900824b031e01ac02d816d015d481617b838711aa480e56486b8a40347fc2f1839d049a444466e51ff8bda47f61c586bc984703343298805014e1ce48de86b9219a01b4611824b156641143e083c3169947ee3298aa52016033405380210d1a12ac2548ed5100a3c1c66f91e78bc620148f68795073a092c02d816d19ba18740c780ae9e0f185478391bd8c2a0bdc0a58f8d22212a9680580cd014e121c51185e70bd2479c29e851d02922a948fd9147237947ee55280a7090e288c601c8a7180622727e9c7391fa52a9680591e7014e033479c824b14460084329865f0d721c548fd86810d062a941ca828105e60abc16788cf115a235c4ed88d9076a130c33e8a45062e10ba552c1ff0bce147479c824b0d721c5412b8a23073e28e45598aa5003e22b43cf88d709862314522867501be32a28fdd00b014e033479c824b23ce288c46791fb0956444a8fdc6530d721c5434691d78e72475a5bac2970e5223ec4cc86e507d62dd28fcc1a11b4547c683790830f4a191a8b3cced224a1e9c71090830d961b8447d89a7102a370c5768e9f012e1fba86fc7410fc2459a805c0cd014e42246df8ff9115e47c405380cd201642246df8ff921be01b42438b5722c9437e8448dbf1ff2437a8fbd0d520f147d61708f26a3e7050c02d51eb92ee0f9c4cc500b8cbe194c06680a7211236fc7fc85ed118e22bc0a191eb0d0219fc44e88ad201647c658e88d4a01718b443b801f1cf2060446784c31e0e1e3c683860b0b2e165412b867b0c12402c40651eb814e03348448dbf1ff222bc8f5801516de23528f7c02b005a0ce419f832d11ad47b662d879ca3d703340539089121218540a58143002a22bc65688ad095612a478391e9a3ca016a8f3c0cd014e3ce48f2c3c70f65316e17b8c5aa3b33fe48ec86b6a3c3279c76cc5971db1476e82f8ce10d96477a8ccc9c512c625dc0ea88c4a1bf121c86f511792f23afc4aa40cd8b4a167424380cd0966445c8ed91990d0a4556453889d22aa22ba8edc0a7222e1ecc3d5859d019a0f4c2d2879723c21adc35e91ad0f8a476a8f1c2130559478624385a5019a437a8efc1d512cd364e6c98978819b0334277859d0ba5477666d89b4a3b70e2c2f540cd819a445e2d2859d222904868278e7d0c0a447a066c0a70f660f142ce85a5222e12bc02b80cd0b12121c01488dd005601ac2d980bd035e048445551178b3a029c2548edd222d2b964e6899915ca258a8ecc71523af1edc46a51d581b22052892d12513ad474e4568fa39f4600528e8d07b0f6d473e32591cba10e27228e4c06d00de01ac8dd51c79c5e28428e2c715232546fe39c9044a35b01bc66fc6b715161d3230dc0750c3513b62f385ed118e337c677861d09da2e8262dc06d00de01ac62d51a78b3a457c8188c1d231701cc854513d933225dc47689629a2b0bd400a4cdb8c0a274a5efc723183d13ce0d4836a86f701ac68a40a7814e336c1bd84f30f561ecc89e8bdf095a29ac3f48681220142064c4908113012f7e89e8d6f0e0634747b7918b21162f7c2c58992a317462c5ef91c4a3172bb44c84d1d935a13145764cdb86f6029c27987ab0f6644f43298cdb0d023474256906d8f5641b43d9516f9302262c8a1c71f18812fd611a8bf499b71eac3d9913d0cbe194c243868d0ed2336c35c851d226609c42ce8d0702ce17a471080011302255c4c7861d02e22bb46208dc309861e242cb8733227f140433d513d895219fc836ca6b0fd1339e4e88969135a41b44be44f3814e0dec67386810cfe13cc880c00113122604840898e82130cbc0848336a1e326041f089909e9f17ac7a7814ca1ab1edc394904fa09e273a84bc7b722de1eea847c8d314b60cb267accf50ef71dec4c44f4f8b4a179a77dc9ef12fd38464ea89d112d2424c4be4d71843a0cda673c0a709e6339c6b7d197226d34de2d290ea998f006c4c54c0f9ae2263a5dcc9d10c5a4292553cc0f13111dee5b7898a89e7029c1bd865f0ca613cc3408aa70b3a20145dc877b198e1cf47088fbf182a3f6c6b78c848ef72ee41bd8653154e167440284ad014e13cc340802100e205c48668d37084e44f435c918d15c206140c787a10f3a0b7c61180010ef601ac8a188e3122a255c4c6898f227e25ac19c825701ee28741fb860b0c1238aa69bc67f0fce2d3438a8efa97730dec3298aa70b3a201405384f30d02197c5dc8d37198f1ae4663908e9a6f1cf47088c150ab23212663d1851a0e092487c4bb986220dec05384f30d0219fc0b8800111c624544c08957131e130c3db8f250e6a1ccc69b8e38969b0b5c35c4aa786f6425c2794873a3161ee2279c0a7154e2d341bd86530042121c279868d1a3a1674402887317721f9466387a10f3a3d3c847c61d15c13d3e0b18bfa998f1dec111845a9773) (ReplayFast.packedGroup 6 0x2c744574cf380e601d4888806e980318e43cc87970f22288c3d985e920ae353c457802d070a300419b8fbc974f288c0374af38d021784010866903ba09ec3d94a7385ee2bca3a6c1dd04f609d4478839520e60bcc0a491d88bc300845398ba70c6e1d3461188d514463d0c2f090b303223f6a611c5a319e52bd61ec8f9a8e9b2e9c31b8a730e9a3d0c66f851f0bc242cc0c891111e5517867a18cdf0a3e178428b8f0718451d365d3863714e600847be8e8b0b4616948d685e50a3a1e6c3c981c500da00ac00a874d0e3e1ae43dc88f107b22cb41cb8af51f913a2e5398ba70c6e288c0108cf300de01b43a686b904963ce2679c51f090a1adc2b28cde974f29cc8eb89d706de47c2295c96913a2275438b862d217624e46498cf30d3e3a2c33b81610a562e9a8f8c9d113aa1c5c31690bb1272324c7c08cf30d3e0584295881110b60a3476f51ed8b4617a42f381430a26016a8f4c9cf1752274a8f3c5030bcd2b0e2ce8ac2a3b307ec156801093db27b403751d7a32e29ce010868114e6475c31b8fab1e9a3f6c0a491d920e619a28ecc3d9082e42c2839c8f120e607728ebca7319631a0401086371962480a8a9c79b07393f5e1798fd69e9b1cf47a64b03960607727d5c51d1f55406620190189c970eec7254bb9882a003a539c67f0d0200848a991d713ae339c5dc81e305e625a42ce83530b76170c2eb80b1023a042c199832d0f22100c334899f038a29ca8ebc67f0d0244fe58e892d134e258c3dd84c3153a20545768dc302fa1e242cb913e9b8314d46e051cf838e0b940f381c28a33146403751a18a3200428a9c67f22a344948b39068a19b18e40169024a0fb235c44e9055868e4152839c27b0731415e31c802a9fe3168c00881490bdd3bce4d681ed13a9048609081f8989331246074ced92ba07ac4b84c8194e241ca5f4c73913c52f16316867a96fb1c544568ab5115d2ab612581df05a63ba41404a379dd20e62347c981170a260a2d5c98112b625bc4768990864f116c2d5845682430a8483e40f5878e28da066c60512e100664d38963003226ca053cee919da016a010c0a708ea168c2f380a708ea168c0098121004217b446389ff0f65008609080a708f211d40108aa516fa03341938bc5090e127c25291dd01ea413c3198ef31cf90c9e2d18475118e184c00880130bda33bc02a825302c627fc1938aad234212743474aad893e1a32193c65f05923fc2066cb7d0c26433405385a308ea231c0088479154a048400985ed19de0154129816302a61184010848721be0334193849d0d0a41bc8e791cb155a26344818935136e259c0e981c90c062bf43f782f115f12ab6674904e864f1d0409584870d160b2c83782ad03c607dc8a94323a2a2261a066c741090e127c25286810ba6010455680cd0faa1de415681e303f60c9c191812717d229bc71086050c5a19ec4779056955b01042e9812b0f3e41048b18367024e2ab45f4465f8592115410b82ac8243029c23a85a30bda050c090865f118e00846408613002239e434386890936016c1e382c30f621f1486a515783aa2572760c7b309423b02640c0a708ea11e45528c81093612848a38b1d1a39320605384750b4617b40a191e90241197e25191e88243029c23a8479154a168c2f68143118e2df43098011219a048432f8bc5978a468232fc0a70b4611d42f6814308f22a945be88c70c2600448668021024211e4243906f0cbe473c0e28c810936455c8cfc9b70b1646028abd1cb19d2451a640c74100b6091c163878305021f041c4879c8cbf048486f8741090e16a424e84a10d16016c1618257048e4354156839f03c607dc4ed91571a1a388417083090a5e0b843d3853902be203441280d919010486243849f094a128c02d865f024141f614d82808cbf091c32f8741058e1e0c14087c107120332676c24720f92df667680a708ea11e45528487233e029c23a8479154a2df2676c0a708ea11e45528ceca38b265c5608974a37707dc156518f934a402e5c289b099db2df4805868519d9459e58e9147934e2e144d950d5848e478c1404ceda0de121c676912523e2459c8419075839e192a805cb7d20de1a2c83a849d21a9277e4ef8e0d868a0d1c4ac4db18ab6159c3c14c038f6e1ca45cec999158225da5bec4a523ed2a962d188c7100a2a2c00846538d8641c2066c6530f39029e80580cd014e00842438aa516fa2e746018db117fa3fe42f688c700da01bc1c586bb0e9a1f143d591ba9b63121c8ff853d1daa3c1c8de91c898072df45ce8021014e402c552848718062ff43d98ff92391300e5be8b9d014e402c55280cd090e20146018ff919be1adc3e287b12391300e5be8b9d0042029c55284870bc61ecc1cb82f723912e76053900b019a2e7460191470a7a3fe42f6838b0d761c548eb4c03973a0084053900b154a2df4066839f18061e443cc8bfd1ff200b4015889d114e0cdc0ea8c5b918a235a5fec7990bc62ff2601c48723fe14f41e98db123fe178c902839d0496093402d816d1806463c8884b9d96fa402c06680a70042121c5ce91470d0a015c02c853d1ff2231c016802b10ee01b445688a700de316c3c88799066e235c26188151b862a4c26f856f1461316e8df91c520892e765be8aa52016029c010848718b6188c3cc8395072e03fc35a814b1c1a2e744534c5b96fa)) (q (ReplayFast.packedGroup 6 0xee47a551f7804e009433d4e0186a638028f8c5170a8d47660238a0f1122279c2bd8f190c412e662438b990041475e3058a0ea32b2e0457c858b02fa02542e4831300c6149c43a82ef07f52ee63078bd096432ec44704ab789261b7c3234a07832e41bc3a88bb90f462c7449688fb138a258c6f081d506a61b04010864b156e14dc4d9848d1eb626643f180bf1b722c844c440bf86a61b9444d889f102202fc62b8a0706153d6e0ea83530c9612346f0853708661edc399919507d63d6a8cac353183e226c37280431bae0b9c45a4f5b97621b9444d889f183e204478c8f5a956f3dec3d980b1156d45be2dd8e119ef617447334bb99772065c837868b09aa38442d48b1d125a27144b18de10dc21b7c83f860b211b011c7468ef391021252752c74920fe2da459c870185fe1c02708d06f163a24b447d89c512c626cc1a98de103aa1b8436f907f091a2be417282e7200e28025edc961172625d25dccb1d139d28b68f38a3e8bc30d4c514452b8e5226220cbca2d0a56196c5dc81970c6e1bc42f08669221a076c8ec8c54832f28b42958bb90e0627544e88717084e241c49c8bdb221a07fc34189ad0af215d4779826517523b7c2608287057a217442f8c1f141e065c3104bdb945a14ac5dc870313aa274438b85e10d8229b40a188e51c221a0c3ad857913592ee6516852b0cb6267c5dc86370de217843348bdb131d2ee65168bb90d063a9489b4bb9945a267c75289d512d20aec4e887170eba1b045dc4ea5945a14ac34086fb177317848864a2d8cb614ac8ca86f10c6e19a40e28a2d1772475c34181db18aa145c84687b71d4a2bfc8b751d78cb614ac8ca86f10c6e19a451691d711e21af48ecc5172119475e37887e90f5546565169196a18b05e4316869c82f327346bd875a81270ba45c78b3102f2024c4f54dab8a061a725dcc52b0bc228b43789196945b14ac37d85e10d02196c516800115df2c744c44a2d8df618dc3348aef0f5514ae5dc91d70d06275c295898f145a27544838939218a0b8c31b8e9b19921b0436d8dab0e2a1c8c39086b9046a46548a1817b02aa28428ebcbb90a56443270fc60f1c3d42ae0698526a123039c0154bf592ae2624848896a977314ac5168bb90d062f5e5cb8cc6977314ac51691d70d1a2f5c855863717ea0f647548bb90f261e6c2d185a51b8f00ac5964c238d8233225fac2e317e92ee632d852b145a475c3468bd7215618dc1ec8eab06be0b8c1d68cc914521b041aa8c230cd20714109830d17720cb405880e7019e170c5c089469453332452786c114512f5e51691d70c6e14ac6108bd717ea0fc45cb897897eb1ee46e383ad19921b045fa4bd78a5628b44c0898b12d61c7c3dc8a4589862f5c52251d7945a465a658c33f12dd2bd619f8970945b14ac57a8cb113ae263c34086e90c6e196c17183ad0cd225a41a98a2ca28b05042f44bf597ea0dda658caf50dd232c28a1c3ad05c60dda896c6311e154406514830a99cf035c2e7465b8cb6008257ac52b0d0219fc880452b8bc21b04673852b0de637bc0a1912d05e647348a1868315ea0e7c8a287a712ce26744e982bb1e59450e0a191cd05e61b048a190cca39b3ba47f25143a39a26ac8a189d2a39b050c3608c6915eb0e6c3588af4a25b17842958def0dea1bcc673912ca35b3ba457a86b10a3e28dc53983d920f944b60a191ad1dd2473457a86b10a3a147c51b8f4107b210148964af59ff217b43cd85a315ea0e5a8e6cf390bd61e6c358839aa35b1b048668d938f761edc38f8d92a2a31c7c5a84e8b84e60e52295cce70a561a0c6b7452b86de465c29589d699cf178432d86e90d0219fc37f86fd0e161dbc3b881431d163ba48a88ce71fcb0bcc7f24ce79dd2050c7c58191080a339c2ce85ed1e360044291515182862b848a84f8b88ae116c0d5836a9d17050c3608e8b05e646b47c58396a35b1b041cf816d1ef6459c8a2c7a713ad3a2e74590cc99cf459c67350cd93ae42c64f7899e9e873d0c4d54ba789862bb433d858b19d92df631c868116fa3ef43098ba69f7b107420c841b001e33ca5bec6390f2219fc3408e330c2618547de87e1184a1f540078b7c9f7b18e43cc8fbd02963bfc1cb83d700ae41562918ff89f7b18e43cc879100da433462d4f9b9f3633b47becf7d1d013e6e8a38f838c5a19ec7becc0109863d0e30289a09e0f22bc46e81811af9353e8888a2298b700448e6474d804219a434081dd0d0223c40e2867f0bc209d413d8a7301da07ec28c8cf320e62bcc62d818b0f8a1f84156874d06ce020c48d83b5177133ce1ec841b083a33ca28cc51921c533ce7df90551909316e4788a7320e60e54579818b0f2a36c461287d500221c544744b7b8c262dea600c4c313552bce1ca87951c65178601085e115e618dc33487ab15de308c6008e6d0792016c28b8ff92359300613d8e6c95df18dc340876915dd2bce2f08af320c92ee6037806b00da423c62d4af38bc21a0433f870315e6188c3c887990c722ee44d688d50296288c60083d9032242c420a9110980325a44e8903711aa022c4cf890712720e7477f82351e0e473c4be90b103d62cdc1f28a710aaa12f44f44bb995e618e43cc87910bc21c0c3408021180233cc3d587b30eee0f241e3805b0a8e178c6a78e8b1e0e105c5dc4f07873a3e0c8124e8b9a422c748f591449a9f) (ReplayFast.packedGroup 6 0x2dfe2c187bb07b21edc39a8715153a350431291f717a22aec5638e591c422dfc4c84bd1930230545718a49059609a48298bd0875f189458283af1446162489a4bd19a82260c4bf86030c0e2f42776c3a1069e10ba3a3c6eb0042167457085e70f662c147bd85170e8e46341e390a89c4318945248ae304d236ea42ac99310aa25c25bfc96f10ab29ac1af8ace875f1bac46d8f39078e0b44125885514e62372028c1970ea2010c34283af224a01448414b558b2e1e3a028d06f03fe281c54e84c3102a033c0118609077201ec7178b5515261eec6e18a3103c60f640be8977065a014403189e7067226644318a0f076a47e2503cb1d134d0ee6370864904ce1e9a1d7c19700861a142ec8a07125223dc4d289c90c161eec54e86090772261c72c8d6110660ebc3d3825f15da20543c68e4d22b50ee60cb8a071392010c34289a507721eec1ec87b70e6a1c5447b8929153a1674776808115da265c902878d076a0d3c65089ee940f2dfc71080431a821eec1ec8a072412428a503ca9d0c4a47dc3dd860922da3bbc40a817d140d48268b584c3102a2a4c06781e300a12dfe1dc8043241218945cc920f0b3a1edc3dd871507b2233c0a582f714463bfc1cb861b1a9e02040c78b7f07ad483e2ce851f1e062dc2904ce210f6e1eec6a082970c4a47dc54e8eef240902062ce868505aa020455685d706ca3ba422a81191ef5481674f8c1f065705f440a40818dda145c2f685470d760e2c3bb832a80f7020403d84c309c53bb60108c711e063182710c0430d0a26ac3a886091dde182c48e88eb153a1edc39a91d899bb0bcc2018bc79dd2481a556c59d0b750ee60cb80430d0a1d441dc918f0d22189466e8903135626dc556898d178e292266ec69119ba2a7471088ef1242260c17183ad0c123bb43dd8e591ac221240af8155061a073c1214e218c4a1244524860915c638848fb920499bb23ac48e898113421824776860f24250ee6342918f0d221a143a886250772240c49a89ab136e2ab42488a4903ae073c29c86e51136227c6d68cdc8773189434286091c5e47dc54e87bb1a823d0c90480f10772264a904c6090c4a12445248ae3240b09a430781cf15fa36b43c791ad860216ca8b6ceed22d941ae03785229f8733243194bc784d22f1a7c3cae10bce145c3a38f7a99bb28cc4084c2b8c763f0a5b8c63b0a3e12145b88d04940f238c48a8a06978f14e417181cf0dca1e3c6d6889a96872724556c9ab185626da503c60b238d236e31d851f1f563d347f84855850229cc0e28a491159074e0238a0f1122074a26dc733099619d20e9c4db13cd010e0cb868b140e074c5dc804310aa1b043758c61139227bc664899719ba261a42ac043032e1a2c50381d31772215490d921690ab065c021896111ee24a40e985a9140e1a443458751139200041a989870c161edc5568a9d0f761cd44cb83eb13ce27bc1da882310aa182437181d1056a087c18788f51685010e0cb868b140e074c5dc859d00861c0c37580210f6616ec7bd85d11cce05b41b68ed70bd23c6c02d809d0c3a186c1e38bc703f20cb48354043832e1a2c50381d317721d4446d8c61032e1a2c00086c10c4a380466e80429c0337844ab4cdd82860f0c7f291ac91b7065c3a8868b140e074c5dc804311b600044ab8aad8f6e1eec38a83d91559236e0cb868b140e074c3a88bb90086135470087b70f761c541ec8aad214e481431291f711b52ab65dc8ee9240e2ab43cc82f71e761adc28f8cdc944f289c7bd48db9caa182454e920e8087010c46d890d12ce25643db87330e6a1eec30483b987d6003490440438c4a16a426a80011a421edc39987351c0247dc021899d0c163e1c77791d880871eec1ec86250d222b041f589e7104621541dc898d23be25ec6f08e45242a0bcc29b82e7240e1b941cf8043056a0074825c8f501810ee63048e55141e0ee40ea900497731bb428b8581094e151a03fc07d00fe10d20e9c197140e1a2c5dc86eb004248440e9904aa4373b5437587b2a0971eec381904aa42f00044c3504b87b24714825915883a71bac010921109aa1d440e9921712b948660078c84a42f243446d87b7153a1cd4301860723b2000412b895700b60f243d941d38dd600840e952158c4a37841ac8307043e39141d985371b3115362a6867483a748440e992150e06264a90acabb13061eec56083d9209625c20e9d21109aa350431287b70e6a47dc0e952118dd646520e9ca9d0dd61d44301860723b223840e9826b1c8a16c49088fe18fc63f82908cd21061d465628b85810a8d412e1798f5ba40e31bc8254bb9832e472c7ad896712ba18945dc890d11b61edc399873523292ee64ae890d11b61edc3998735001a2ee43dd4f5b9a82065c3458f5b242226da909ca9d1ac21eea908c4d50ea223bc3db87330c12395439a920f8c164762906c90323be2e7c6eb8e45091a02fa905c88d0af53d6e7ad86250f6e1ccc39a91f723293d6e3128a0723ee48146a08f5b136e00343048a9d0f760fac904d1d713cd46568ca87baa40f0e5c1ca814323f53d6e31291f70d221d449038e551eb5481e3a892050c4a47dc3488a9d0f763d6c5dcc609177137f61ec83e107ce260c4b882f318de3ce2149cdfd0f720a24149820691fb18ec47e520583d21cd46045201936e124c8ffc5390c8d47ee125805a9e97))) (q (q (ReplayFast.packedGroup 6 0x272c312804313aa241c49c82050d0e1a240ff84ed0d8227dc0a98b1f1372167478e864903ae39845cc85c31cce2b8478d861d02e23a243ad87630e42313a78ec0c917a12c7e3128b1e9cc31c8c60482870eb9364636b8afd01a20c2c6d686450b6534c609481971396189402189d5120e24e4102868709aa1a240ff899f0fd234c44e886c30e2e405c595864918121d6c0e281cf03ae078c2bb85710eba2ea415782b308c6364424a881b903621e26c8c907127213540ff8df3164e254c01d822906c63e244be4d31933e272c31289071272405c5cc87ab0d8227dc24986491832054c4c783a117ba02c466f8f7b1371337e05c88c0989b22dc3f7481b9036307c7c481f4963f15cc1738f1c953342643c7486fa2be3dea42ac3a904c23042094c197008604a442a486d90de218a2b9c625163d124e50b87ae8757145c8af41298086465c0cb80430d121a1c26a820519be1b040ff89f702a604a438f8625148e306475e875d06a247dc54c8c4d039e075c14380471022118c440884f092a36440fa4129808608140948cdf0d8227dc312893111fe19240e78b9918320eac2ce8f7b1cce05b45708f1b0bda3a3426d861d0d623d044c58d3b0f76165c2b943ab8d82253c32481d706aa23fc49889f702a61e8c4da83ab092623041b78a1710223b943d7886d0fd2109c1df4cdf808613b48cb458f963a26ca276c021040a065c02186870b1e015c02c851723e215f466f87910f2e4194276458f808641b410243ab926223fc4a789b513160d5405e82e30f1e0ebc184858f0b22073c0eb83ab1a6136de1aa894094e7092c5394d91948e230406f8b8082532e5c0944873829601ba094c043032e1a24343820510e604a4636cb1d139904a61b28129078a29ac02485170042151c27a857d19be1e5c3d5915f089e205a094c7b711fe24c431287330e6a04a42e889b50c062e043d986c113ee192460c815303ae230450780dd13cd04a639a873311fe24c43128365007613543d986c113ee054c0d58129019226d432481d71832124c8ec4873808621cc8cb4c4b8b3a2f062e885ba90e708146258bc11b221b0450b887297a316745754873832e010c343868917a21c7c01d875d189a21cc6364d9180861fa43d5820490e71c7c1b1887299cb28c45ff4bc19896081402187e90f56285c5e04c4b840a010c0334bd1838a291a5e0c99b1576262a439cc4b10e625fa5dbd1e7069523362c284f8840b08140cb8043139627544eb86250d0e1b5449c84d5178223340eb870096ff23e479d47018e021e9a590c9d70daa42c2102c043032e081442acb97138d081602181970d0e13545cb893111fe274c31286090c160ee426d8e2f23b1041e180864a817f3ccc4f540439b6e1c0c02180bf0d0a26b46db81070b3a2f441cf88550ede008480b8fe904071e34576410780862edc05fcdb70e06010c0cb8db70d1613544b489cb0c4a241c49c899f06b22e6405f85a90b3a170c5e885bb01620e7c2e889530346329447a8d650c42041c080817d05120814101864b0cee3a342a78d91092902fe021910d0086267c0cb8db70d1625a41ac89b90c0e272c3128b990f46241c49c875120ee07546f08ce50a6e12341798b7f0d22398405f83d916412dfe4e589690c4a378483b853706b224e44e8874916fe2032730d2111eb536de0cb80431396189448389390bb2275c6db8685135a39847f0898f0c160b8c777878f1d3e20c485288151b86165c72687ef037a456a80dc2e3075a293c18481cf1d960244121909b22853f864e5862513ae26b44838939214a2bb440a8dc30b2e078c0678eef1d3e1fbc0f8897d06be100c1964e618086065c4e58db70d0a26b44eb8625133e241c49c9017076a3bbc8528aed1b863e842cb917a9c9f1e0c72786ba9c431cac5184db7832e1a2c26a804312d2275c4e58625127236dc2d481d506a6378436f86e10c963a346fed007044936de02190689b4f068c304860b0c42283c447857b0a9e153268ec7e30f62117c0d58a8499cb272c4b481d50c4a25f417083ae98370d544a94bd18f5e1dbc3d94bb78d0a34725bfc9cb120e25a487281d5091a16c462b830b05ce1fd25bac00305de06dc5b8c37706fa0f7c09b4a0785460e5a433c7af10ab406c3d58a851836059c8188f7a8ed7162c4b8461b838a0c3a1d7cdb70f1d01465c382f70f39010e0cb83af00a2010c8e8861b0e06425a30dd06f0f461a143a891670b3a1c0c702876f00421ecc7bd839f1daa02c42928a071a822c748fb8999069e3fa4068801d05ce1eec3db8a9d07d60fa45ba89e71cc230621d7c0510086065c1d7861b0ed6261c3818da68ed71bac010921b00ae016428b91f11ff21dac453863b2089186e37580210c4a186c2ce87030f661eac7bd87770ed205b45b891f100b60f1c13886b90f221e643dd8ce507b232fa30dc68510aa1bac0108bb70dd6186c4c18abb1fc2264a30dc6eb0f6e1c5430d8b7f0a3a219c35d82710f652dfe3db87350e2a350454e87bb0c4a47dc5bf858302e2279c71090f105aa414a42ac6eb00421edc3dd871507b221547ad8bb78a2e151c3bb87aa90ab1e6435c83870f651d1e76a87b0875f01440218685032e1d1c8c786850e8e1eec1d788550b121c0c5db8b8521e121563dd83d9075e2c1437585e90bce145c28e918d16fe260c6fe8ac710a9) (ReplayFast.packedGroup 6 0x10444fa8a0d982a332448d4129808602043b7812918c2050c5c687390dde1bac5068fe116852e367c6879518492d0e7a98f38941b020463081290286010c37786eb0d82167479d89f50bda18548de851f00da1d1e48d89ef010504a63a3808118c2054c02187390ede1bac3608b4316f61f4c30a8a010d0a2834664812922c52d0e3cf86331992458c3428b428e8f0204630815300861dbc37586c10b3a27d43a3861514021a145068cc922c6246c491c79f124528364c386251c0128066a08783120627244ce898d13564604312864918320d3c1718dd70b2a165c0e7848f14011e0e6648efa8e8f16742f4813d07232e3447e41299246246a040c0430e7200841c881290f061d1c20480808f07010c39c81290fc22f741c887030b3a00846768a9513ea1e0c342918309eb437c27a85ba8f07010c3f087390d16302c16a878291fb1674212c5e92152170a094c39100861ce45068867025210943428a95032e46f445688d910ee2e420cbcf3b0fa6092c7e8412980860e445068129152a18543098ced0e72008460d86852306077c1e88a950b3a01b447e8e25032d23f61e8873911fa45343ea4c1b8d16160c3c182cb123635047e94129808604a4506c3910042010c39c87dd0eee28341e88e4f0d16306c30986150f92350454a91f11a623f4c48d4d3180da34c402d80c71ef534c63bc8d310492478a7e9c00f182a020c456801f114e0d3c5278dc315da3bbc74f8f49839e165c3f74f41918a25aa727c0430fba28341e8839100421a1460d86130c2a077c54a9183177216740368d3100b638960a080c70b7a05bc2e881b09a6309247a44c1b872228342ce8021160a17a48c690a91ef5283602187dd072210940ff8685141a35048de8a95115a23645c8c01f114e233c2618aed069e0ed40c08eef0c4a370c33d8597060e06d48bd4a0d8fba1ce43a88f3b1faa236c12b824b0d721aec7e986230a3a0f6420c841d0106246c4ed8fbf001e3d9c1da88ad10ee229c4fd8fc11f6610bc14a8a0c884b0e442ce80431a423d0479c91bd152a2364453889d119e0ed45c8439180861ce421286850722306c3f082d50f0633b4605cc0b0c26160a676c05700b2065a605c7390fa61f643c88c0b1f56389260dc04316ae010c39c8c1b0722109434281290c26185454a9115001e0b2c3c18e4f0b06092402b819682531ce43e987d90f22302c35c90b30a3e04a260dc391084a1a1402187dd1e8635046e1881500462a5488a808b154a18cc84383ad0f4e1b843028993069e293c8088e9e954b2e144db4a958c76147c552439180862d5c212868500861ce41c88a950faa1f643c886130c2a3d348944a958e72106c54a8c1b0f261f3c79c43918e722a546768391028641dc1268d311fc3184c30a91bd20a534c671987931e7133b620d841d0f92236c6a79114952b1ce41258a050d721aec28e8c4f08361074891442580861a2c21287470e061ce43f08bdd152a30ac67684bb16f61f541ec84111a6133b63f0819718561ce43c887930f2a1e7c35c8bd9049e4614166806d119202bc067804b1842347c0668b8119da0c7254ac7390fc22f74767857f152a12ec3ea83d9177710440088d30952b1e443c98bbb235e147c891474780861ce42048b5f1e821e443ca86b7237e145c1e19206884b010c5ab8a950e8e30ac69080430e723ff47f08b7b0fa61f5430a83d9222a003c20f91630c660334540842519d93f86021868b0e8e2a54010919500b63ff461587390ea21de488a81531a421ed404585a5028227d42f685e90c2a1f2400790390d6a1e7416f82f51fc140e669082831a821a442ec86b9055a188c0f1863323ee19dc33d85550e6e1324452883310921fc41779039139226dc4b39201241940e63199087075a1e9c3c786e120353ff6690879f18423f868b19087019a189457c8cbd12b91d1e345802100863f843ee92110e8d3f8654a80430e720e440a190391fc2184c7fe80431fc246f430a86131a421ce483487c9073e41dc1268011190a229c5c8c181172141de35c8799073941a602187391fc2184c30a91bd0f922a6c12690538022447281cc7910f262eec7d58f4d0bd2147c30a91bd22393ff67de87d49fc3010c7198fbd0a3a43842f74a9580862d5c0218f410e72077c1e88fe111fa2dec3e987d50c2a453489448fd8e721e443c9879f17763eac35c91af22c6147c09488fd15293f860218f4107a2077c7a482491fc23ff430986151236004454a4ffd960a38cc88a8ffd20b93f863c887930f3e1f047d59163160a17a48c68a949e83010c39c824b140a1ae435d851d189e0f6420d8419083a34c6007907c989f1e445fe8e32983710743e98b7b22962fc60079038832f46fc0cb805a97bb104c47ec6150fb113b62d188fc884b18148b141298f261f3c3cf81290bd10e460108739237e016c3c8851723e210943bb87d4840b004400788dc832f1e4428b8bf0825346341c884228087010c09489d5032e272c34481ff0d0e34c421384ed13a2313c4dc859d040a311c5ee8b2b090e170c73380cb1e3617b40098f5897bb16742e885bb090e42e2102c129040a065c021868903fe34c421384ed189e26e42ce868700421ecc8328aad0b860e7c2e880b118362f72627c9d513a21c5c4e586c312722db4730875d04c20af46dd885e89db34c42138129032e)) (q (ReplayFast.packedGroup 6 0xa4620c8e4e82431de44e48d210ef2476c4818935136e259c9008fe08213010c3a386150c260a4434284d50212219c2d48093010204844e4891b197a1e7c61241218102042443382910d0a16a426a8dfd0b3a41bc3a881211252265c4f786c10da600846d38bc112951d1e148868500860424433859d01260dbc040906f21621c5439f8fbd1c661e7c8528ae917b50a4634580430212219c049808120de0a4430986151a8241dc59e874721f610643cf8e768e8f35048fb8747134a265c6e184c315da0ed41a789ef0cf6165c3698fa122f51d1e6a086150c2617643658747083630943ca89d8967b269c40a80cf1e0e1064470c79f05e6365a148c0430212219c049808120de23841488935139226ac56b87151ba643ea148c0430b3a024c040906f052226944cb89fb076a27bc1a787150d82374c0108bb512e90a460218ce9145a14d438a82911ba6276a470c9c5134e2b5c38a8dd31e0d1b3e36788e093b333a459c86cb16d214d41cf816104ce0e5457e823511061a7c4ec86a48213010c3ee808120de04246a087770d0a34848278779120627244db920112ce3f848ed4779a19e421a3bbd1471e86402c8678aa48213010c59e87c10f92185430987dd0ede00843bc87690eee024c040906f0ea216a476c84d50d0a34846fe8109197632f66fe8d21197a04868378b691d4a075448641099a4213542ce85a905e6048449488f712c227244cb83b513de182c36986d1101a369c4a585d10b7a02c40848c570612078c173867b09921fd2090cd21024224d44ce896723be1d246f08ecd0d9a3a3424a8881008e0ecc802412185e618543098b3916d20e7c0e2839701da178c0a1854700b604841238df89bfb348483789c5139e24b44cc896320fe39544f781d51d1a1b7c6fe4ed98b3a41bc021868b1a8239dc7838ed9134a25d44fd84c31b8620543958a310cf53b666a090fb13b600841b78ed90a06151c2f690d523e543ee4ce89ab12f6460462084c31f12370c2cb872b21cb27ac33d50d58d162ce4365839f21aa1d1a783cd4120de27144e788fb134e25dc2618eef1b862bb433d859722f939de2ce82f321e62cb477f8397073a296c1eb82a10bda015c73b8af38026148a148cb3916d2099c0b0839f0d960dbc51685e70a061a9411a81b705220904579885b07b2204403f8918967b3c1c342804301261da43ee80812162472c021808101261f743b48f070d0a42c46e990a506de2ba43c98e3307b22cf4867c6cb20a142c66e990a51a420dbc837859d15d232ee4b0897505c232ea574cd21197a179c281906f15d132f64bd896705c232f2852c9cf13320ed48cc50a38cf60c543c74f078086024c3b48dd30fba0dbc040906f13b6428c8278f070a063b648e54f078086288c2f385a31e0d428e02187dd01261da46e989db06de0204837859d0bce140c8518ed9125223dc4d289c9132e25d44fd8f8913de182c396872b183e18243698afc9db32ba44818935133a26ac4bd8ad709860b847c48c6b0e5619ec3c789e703e23b62574c74919d22ce43658a3f16d214d41de83b50d4a1cb40e7891915d1374e3cf8dd2a1471a2c0ff87dd20de1d443da89c5139e24b44cc89a7076a0d3c7e08eef0c162b5c2618afd141e19ec451885f052a368c39b8abf1cad40e63968c1e9c4b265c4ba8643129537b64ce897b0c862542500c5950b2e27aa049ca011c4a0204049868510ce41bc6f68d211a82261c47189891306255c87d8b2f1fc316c40ce4ded85c637b2720ca7d12b937b657c89b112ba29f44c947b1946a1e7c81c4093808628047128867010241bc2ec8fe10c2618546a0914720ee1a3c6f6900b1b8620543d8879f18421e3c57c85c71326298483489710cf61cac04947b18faa1a3c3d88ded95f626823d8cd410f46370c40a87b10d822a143238ae302a614d430887491c811ec601183d90f620e7c171837706f21e3c11f809902aa37b283bc7150e82003c00888ad15ae229a7f0c04314023f84712506995ae268281cc07300ea1cfc21187d89fc33f847fec79306693f863e9876516ad3f4e3cf8b7b1fa53ec620f87d49c4b38944e4899d131a3ec434290ce9fa71e7c3e98e330e823f46210891a9f6302048378e25139e26344ce8935120626ac26189fb0cf61cac3968f8b85c60d3c1d08ddf0f1e3e848f04f498b2e1fc2712c0811c49393e3cf8e329403010c04087dd20de393c4e7898d133a272449a890305c60d3c1d08a7d15fe1d243c7830912ce073c2ca859702be1a143fa8a010d9a2032727c04301021f74712d06f1c4a13543428d211c9e24a447b8961132e261c6dc83a115fe182c30482e31df70c240e38afd0f1e38d45a04e4fa0fe393c66483ad0c8a3042727c9151d4a2622712c7830f4a14e46a08fb11c4a23dc4cb8987138a0d3c6ef860b18821b4c507872b0e5a279a712c6cb0dc223ec4cc898915da2bfc74f8dc31e9138064b0899711da25d2698c999129a190c4bb4b43933a26343b8c3a1069e04a61718fe88103010c39c80810ede1dc43758c610dda04a45a1840916be3ba43ca92069687010c5ee81530d822d0c3098a0d08221f5460d87930f3e3504698839f0f4e240c4e489b712f62e0406f85729a63115c22d8f8b02c6085c2f686b10559306e2ce88c91ef616fc27785d70d1606ac5c8c36508b92d0e5ee8f530fb2) (ReplayFast.packedGroup 6 0x1d945e08f9a824319fc090801117e1042602186150c261db433f86810cb61674513876502121d3438587698b763d7c7bd4109808619fc34087910f3230940848b8c8ecb010c3b68b4c85230204279876900860a4433f868111b62dec5be8ba70e9a1bf43b28b5b19e61f625d3cb7d00860a4433f86810f2218e46128aa5171b003c62d4b7b8086020433f84f30ed2236c39f8b7d16f63d4c3c8874d0e16050c2f44b7d80862d363b78b4c91b71ba47ea88db0d262fc4552ca2300d51da60218aa516ae010c5528769169b2df43a64aa58e16050c57047698c6e1ce437486b904963cea349c6371f5513ce04080430eda010c27980810cfe185430986810cb61da4552919f169a1a4c8a38b8d09762e9c7a14b4d8c6e1ce43748ced18161ae45a68ae99d9e437c1274aa58c2a184c5138aa5139e259c4d5891b0c5a130c3a08cbb09762f6a552c6150c262a942ce8ae91ef616ec2eb811d0232032422e845905a60f525c6c7150e8223a6007801111d12ba61ec840f17752a9630986150b3a34843c18b8d0f4a1e7c552841f02523052513c6370e721ba46594769808613cc040867f0c2a184c340865b0ede1f843b48a2719762ba43494ba78c5a2e9a349cf43102a008c347807b228e1e0c62786931f062e14396872b1f16264a65dc903126a26344e789ab1236267431682830986280c33d872b1f152ba6040859d0086196c34087e115d22e36690878318421e947f44ae9808613cc040867f0cb61a043f087c90f822a962ce8d210f061e947bd85bb0bae042c08e833105be3fa2513c637196513ce040804309e61db637d8b5689e7020433f86810cb6010c5528e330f221e7c57487d90eca1db439c8669144e2e343ec873f0e721d0438a879f09e516ae0bf816321f113ce0e285ab1842347c183839f09e632e22d5c5ab189f2ad48274b8d931a273c5c68966944f289c33444f388b613cc22b4a27838a289a574c0430fc202043408aa51c662ba43cf91630f22196c68f8a290c652ba60218aa51c66010c3cf80810cb61e443b78669038a1a04513cc211a3e289a552c0810d02196c0218aa5189e2ba44c689cf12ce3f4c5c6c62d0e8e25ea5bfc62d0e8d2ba65748043154a0204340865b07b22e345688d1f16fd32e61d68c14989f1ce4374868a97b72cdc4bd4aa5810219fc5748f4317b62a9260dc3591b72377c6f94bdb87b22ba404080430fc21a0432d8b8d9a422dfe3198a2921421e5c6ff4ae98102229632d86cf95c23dec0c490a88d1718dc85985b78d72232c334412182421dbc630814317190486126874108363d3462786ba822f14745bf40938dd62d5a040c043010241bc0498117138a1c0c0904433936626245b08976822f024c3818093008610cc2048117010241bc2ec904f0b6e1a2c30986151a82229448189b712ce246c2c58b810d9e40dc3a08a51097625ec0708df2914b27645b48ce905be3d448ab468b8fc238cc3c988a5167a259a2dbc6851efa03c2219c0930e06045c040906f209e10cc4c68afb136d10ce59c83ad0c65045e02180930fc2020483788670866045c090c9c912521f842db898708121a2c4d2868512c22ba43098615024225d45e0c2f30211048681b834703d60482574cad10fb21c545ed468b92522ad426187150e5619ec25d8ae912e916de47b89290c1616dc4d286850d1625823a3c34703d60ba465c468b86a633241d682e31b72293c3688efa8b6f24a455a84c30e2a1cac33d84f512ea12ee3cf84ba89eb0ba43c7859514622052193c73f20ed045e04980430e8e1024193868b08661f84433859d010241bc5cc811712ce2cf43098615123616dc27a4b3d95a21f644bd8a0d8e2a2e4a08bc043081216743f08b6916720e7c45286130c2a045c88881d51909229651687150fb11d1e040804301261f8443383270d16135421985a920de1d1c4c689670d9e259c49a91db23be0d4c6f082e31be21b343c7821b0b2a12523a3c04301261f84433808120de2e6421986cb16721d1c1cf86130c2a283408bc0430fc210441668c1b08ae116c0d681171ef50c9e219804301261f84433859d010241bc34282d5173201ec1938409114a26ac55a84c30e2a1cac33d87d50f3e25ec574c8151b8628c2452cb39073e115c2dd83650bad0c9e040804301261f84433868500f610cc8378327131a26ac55a84c305c61c54395867b0f1e2f742ca88a50c26205448d80cf146208344bd48a595a21f644bd83d919c90c9e02180930fc2219c040906f17320b5421986cb16720e7c3a386130c2a28342088c1b064d1d1e2ce8a2d0e2a2f7447e44338102010c04987e110ce273c4e285a920de1d443da87470d16135421947798bc6151a219c9631caa24b483f835303aa378480384330dbe283c02388a511021254233846314a21cdc33a47478086024c3f08867010241bc4e289cf0ea21a144d384c315ae3f0433d87150e8e10243ea879f1e0d1d1e4e788fb125a2624305829509861ed42ec82e31dde1e3c50787fb10222bf42ca85971056229441b885b0fde1cdc80d81f100be0d5471c407b80f62472090c67b196e29642e582eb05da4302084c4190f3e3d5c6cb40938086024c040906f02121d1c34281208eef004445341218eee39e409047779a4235044e288fb1366258c0ea8e450c063f823a3c0430212024c0408e790eed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c41274acd816e2df45668c21167a2fd42f4812b06f20e7c3d986c113ee054c5c78c31932e239c48c8b1f13252fd659e8a6117ea34a41914bf59a5225d25adc08307b63efa59ec9871a52260a566c0430f3e1f6c1ec841f084217a44fa812b01062e3c60a4a1d8742266a502ca050f3a19a45fd805503b928163cc8639204922ce31686c50ec91d365b9897e8bc301cc038874a8b6f46342f742ab8e86326a05bc5e1016e0204021874d0556247c3a58a05167a01c42db87930b4616943eb87eb11662fd22dbd1dd209e179c36285b6940b02dc04085e1143a0aae04085e1016e0aac0398a05159a2cf64c689b7221e273a566c5610e2a179c2c491dd0c66413c649862d14b21b14782474d8bc20aac04086830cba02dc04085e10e9a28763a5807114391d3615586830bc202043a6865c943b0aac502c65b11f917861558c310d0602dc02187450e861c542f08903126a263448d896702e235a4502879f0f7e1f344bd9163167a0ba41a381eb143a3c2c33e83ed09962062502c0b70e2a17841558c310d06259c6b480430e861d1448d8171131a24d4566897b05d20d1c0f58a1d063a19f41f68d028bc3178415580b700861d143a186370cb644ac65e8669119628146724acd959a168c84e4acd8c6e1e7458291aa8bc30aac6188683016e010c3a287430c6e1c542ce8b050bc224d44c6891b12ce05c4566879f12f60ba40f5834717260c74540878901be0fb45fc4acd82e2259c4c689350f3a0b7c8d58d1f12f62b340f58b9307da19f418e86311a05178602182ab0cb602dc61886830e861d145ad85e0990b051c57045e18c6e305400785e1190930c6155865b01021a3465d80b7233e196c02187430e8a02043468cbb09a213b46188ce580d616940a385e8997b37bc354813d0bd532ee2ce8f8709d3076c6e840b78556020402184f3016e13a465d8683212932ee04080b709d2416a2dbc503189d13a6155865b010216dc34684e9016e010c04084f312f616dc4b3834703d626341748935136e28741f783ed0b160c7406f878f17f318c4452c5270b9113a627488fc8b6f02dc155865b0d0632ec268919f15c22fe447e40b78086020427982ab114a02dc34185b717eb477482786051ce1197e5fa898b0e2e26222dbc0430556020427988a50cbe18dc32d8cbd19ca1f6c3c986330bce17a458285170b6e01c4611868a8b6f308c2db4ce5882610448954cbd914a020465e80428cbf18dc28e86bf046a197c1ec87db199b1e4c4fa465f8c6603342f582e902560dfa05bc8a5010202dc32ed1dd1e8632b482740b78556196c02180811976134427688a5197a02dc2098411186102de02182ab0cb602043468cbb09a213b44528cbd0cba1e4c32f80710b6e02dc6f745b78c6e16da32fc65b01021a340218cbb09a213b432e87930c6e30c42f385e90a2e1a2c6f786b102c6059c32f468b91be01b232ec7d30fb6104c208844708861a2c026800f0cba44ea65ec4f31a3132ee31b80750a3a32d65dd824f0d7d229602180810556196c45287eb0d9e1f62452c2ab114a167432d8e1b1c222b82627c62d19e12dfe4e6897916fe2592274c59d1c362b842748bf8914b010c3a6842705560204279865b09a222943ed879100f62b8447e8c21025605c45fc8255213e0cfc51488e31316260463e8a4497f324048c648a5914a0aaa3a6c2ab0cb61d325ddc51d11f121466f7868a89e71e7c7d687da855713cc040868903fe010c62789d3126a27243128bbb136e2fe438a8dcf181219d442882ab12f6132c7bc48519392189438a8c0913a617642a48743217a273c82688db1cc22b6c34e831103ea21442d34bf98c4a1f647d688da85571e7c3eb82ab1fa12fc62648a30976f15842f34b4d9a7626320c6c2e917f1060e0c1818d024d28b660a808318162c42279cbbb01021a240ff85d90fd6109c5f8906f217a13cc4e989c9131a273c4db87171cc24134597869d0d3e1d6c3ae854b0b4e08ec436c86d057913ce0408bf120de1fac5dd84f3008628b45a6891f0e9601c438a8bb70b12168c2d288b30866308452c4bb7a3ba421c5db904e945b41bc3c9879f08664774843871714592fc604087eb177613cc344804317e21c543a287c70f7e313c4e98903126a27244c689b7123618946048dcf02e219d45cc81e3097213b45d3897b05d2320c0f9858b099613244f38a31013632ce36c864904c21d7262dc62511b5313e0408bbb0c66477421e90869863003c8894c0b801e3c8c4534bf181021fac5dd84f300862fc44e48b8d0c4a1f6c3cf88da97e302045dd84f300862d343cf8bf10c4a421a5f8cccd13ca10f44ba8b611361279684c89e512f12d363448b4d00852eee0408b7d0e1200842ce8bbb0d0d2d365a687da97b716745ddd16f15c12e9e1af91ab065d2e36208841312352df61c88b5b960a46345704b4d8fd6104420984470886004400788d3114e00a400a862521b240ca428c85111151d963d38c310d3a1c5c4c58b11133513ce3b2808109e642f4837804316b62d343cf87db16f715848714b5ba0de42f43e38fad169b3f0c46dc98d136e2d844bd4765810213cc38480210e9b01cc47e44f380e6020402187430a3a13cc1488cb489e7015c7a742918f2e27d2090c59d13e904263a084110fb1020604086810cfe010c279876d0522184c30a81090242) (q (ReplayFast.packedGroup 6 0x26e703809a9bcb3af46f24c7b8c7231ea7c3c5d12361233601488cc91bf0aac46f4d978f3e365a7c1c07121e93de68bb8aac9ebf01c480e4d8583d63612767c6311d9d302e0088c0a843b0bcc10e47b18fba1ec25d3c40d174d27b687089ec9a6f168c69b4f558c5a40da7a8cfe702453d3e1a78f669a1716446854f4da37a288a7a1c631239d3c8e0a191849e2706448a54e098b42382226ec79f09b9315e2ce85ec98930d4c62b45a786de3122084c7e1021104b603a812c8a5314a42d34f0b82fe3f1a6d7c4751b5d3c1e5078afd13ce3b3c3f7491386ca244a782cafd22e61fba24bc351092d37761ef8ddc9df719ac3338a6d0f2e18e48a288ae9db31bc47014cf3869e0e8447789211366319c5d48edf099633ca767c72303de19da766c7231e8e19da66fc72113cd313605c858b0c06375c0e78cdf008e2bf44458c4c9d93180c6eb8a5115fa307c752c72d03e629c273bc59715fe0e84171834f1b9a375c0e78b41104221748fc80c08d271ba43494d999bae36642b94e71811e090a708c6370de2198c70886648e9f0e843a74d2ba13234ac4a74e559c9e1ecc0b383ce9c9f14fc38647878f0e32542c14c7b8cc631ec2424e338a7e198a5a0c597168138468998e0b9516232c35e4b3f85ea23721a1c2e906862cfa6fecdfd131537fe5c089b29b8f331c4ea42a7854e07f26d2c9d30e3e275a699c9c70e3e272a694c2a917c12336017806f119930c68a7871713a12fee4d584911cf91dde007877697ab269c39489ac966341ec4e54a5793661ca44dc4a0585d2349a32fc59d066913a62108082886717845ee4305960a295a05bc08109d2197c61880430cbe1e4c3ed83d90b3a020405b84e90b121e5c1828ad90cb610cc6908a050d822cc469484d91a652cc64c589890e2e1d32502cd210f6619a41cf81c51822371a219c65f0086020405b84e90f261f6c1ec8797060a2b6432d8683086637e4095805721c2120232fc08109d22cc42f080430bce15844858503016e0c1419a87bf0f8e17a45fd865b11fa1c5456c865f140a1b043a68d2916fe2dcc627899896ff426426c89cc8e9b262c3a689568cbf197c6908c21227a2dfc3168d3b15f216545308bd49b132bfc4cc4d33939a36244cc4d2992c618b457d895c97f7010c05b808109d20c1459885e10e2a2b6434183350bd2179c3e387bf0256140c2b08da521e634cc3d986c121892cc605b8043010213a41828d2916622fea6fec99b12f223b44b24bfb8bce17a419a8ad90cb62fec3c887c31bf2015c02a813d02820b746fe85190a4537f68b491a09bf329b43d986691ba309ec1e74bfb8bd204ac56c87db07b2374488c4b319a5202dc2f4812b0086020427483050bce2b643cf8b31197a1f6c8d083d9043a37443ce421d97f608746f8c0570a45374632887b3073e371c17183789b8f262c4ab8d6d12fd34a602180b70bd204ac04084e9060a2b643418d291b49369e0d1894c9b4b4164553825507b610ca694c12b15b21e7c68cc7db07b210ce5538b8f20b10c16040868909d20c142ce8589086530c62d285a321c23c4a219d06f09ce07fc1888c3120de34ea182c08109d20c142f08d190bce140c1c884329a33020427483050bc21a2405b80430f3e17a42f38561123e1d2c87a8d3319da2fea679cf471f15326e4da899b1d92253a618c987131624544c189890d861d245b68edf1b7639840e78fa6964f26641a28976886730c4837843313ca326c57c82e9164e25d2618c987131626246188b2a99e325fc4b586431281326e59389b097ab326c5ea4c31930e262c48a8983131225ac845848d1dbe29445faca310b950c1604084e920de1a1c05b804322c20cd42f487df02562df46788c2113b62fd41cf87b30d820c141d08af913250c16610906f130e25ac8458c310c920c147aa4bf593b630845fa898321d216c41844bf598422fd2618c98711c6262c48a8983131225fc3618c3099e31e7c5988ba113fe0534676cc470f652f56477892117aa25c2672c073220532f63cf8cbb883e1f6a219d06f0865326e2658ba89863358c2b94b318f3e10843ed4b278e2e0d2a274c0b7010213a434486f10c6e196c3348e6d04f60772354ce6d0bd209ec0b3805a8bcb020c57f8c1489d302dc02185e50cb61bc431b84e915b219a461581c51cda0f3c0b385e90b4a236457f88988bcb02dc0218acd008602dc2f287430e8a30c42ce85a50b461e6c3c985890e2a020434384d50bb22c9c3548c2113b601ac0418b5b1f7e326c43b8015114e23746b18dcf1f322cc47058e4c8d531d0c65d89f70d5217ac09e816721e61f1c3d74cbb8f561f1c6e34b278e2a07fc4c38915130618944bf8c1518120d3c3c781e3164e308480089409937020c5ad8b8e9863010c2f280810d0e02dc19a85e9160a179c3df812b0d661aa43ce80210f660b7c055839f13fe46ac5be8b3d17eb2fd41bc4b7d9c222ab242cc42f08620a140b988588bcb02dc02185e5159b1f7c69c45e5808602dc5be8acd0f263d4c2f287da9257145c35b45e587b21e5c4958c2113b62cf464d86c113ee1ea40a985e51861326e3d986b9073e369258fc53523fd24ae1ec8797083e326c36089f70f52054c4958c31069e179617185e49257261c4718915163e260a2f2c797074210c41848195016205bc09585e512560dd264dc7b30d72) (ReplayFast.packedGroup 6 0x440c88a845100da178c84f400b8016185438484872062359c0538ced0f821eac3d78c471d85359e837924299db2e844ff8ced19dd1c2600587090ef342f45538cc920b51c26005859d014e0e4e553877120b1029e3ef8dbc80173c4c83780a70f821e7c1c984870016490a1c9c59d1ef616ec05885d7023204741c9825520b60b8419f8eb91fd23ab482c439395421ebc1cf817984aa276c80740a782f2029c23c863c814f05e46b387991e2633f430a86130b3a17647bd85bb0162175c085811d0192046c19883930e12095482d82e1067e0c2c75c8fe9038a41641cf80a70ef20e5a1c9c5bb0bae042c3cc83310d0e0e4c3ea8aa10f561c5487d86c11d210e4e3ef83929acf485c31e43938f461a1c12a89db05c20c24185839f038a1ecc360829b1acd05e6789906f07261c543e29239090e002c85e864702f2271c65689a48017002c3d752399e260e4c309874b09a2167491c90bd20b627bc91d90589e2718543098f13083648fa1c9d06f0faa48f42438393248742f432389c7134a32b44e243938faa48f481881431b7e3fe4243859d0f3a11447608393242e1284360870d04f20ab40f19241a0de191c4e38edf138948f630a8613247a485c91fc00f1f473e8c7e1523da4721fac2ce861309a248ee3b4805100d91da62ce84850bc6144c51b82470ed2016a91cc61309a216743ce8f7b155a01442eb84510192485c24285e30a2603d402d5237939237844b35067859e115410782809d233a4483352358b3a179c03a8071183a23f2919c7a52142261c59c8988a4631f4c20887eaa45f274c4e7834b139148b685e81790d3a189c4e38b511349219e3ee8866a4571e0c914c98d171e2672913c01305f148961e082c508a9488e5a08e9ea42b182c90a510394da1ecc88191149ff73fec2dd4a3f8eee28fc48d4e0d8b061e026f1ce0d132e26646f189589c1b276c70691c39392432c8e14e0d9d72477c1854d1192360ed46884d67a0ce359c4cb89991d7e25626b3d2231ace189c7064d67934e359c4b15223934a359c4b04e0d8b5237844aa890d12c638347f48b2b076614d4308889507621fea326c987157219325f1cbe3133948860d1894a94bf274c52f899a9d2305e43ad875d071e3afc748447388e644aa90fc079066d487630986150f92423c0fb832d065e0bd466b52178c261854008521596822bf2439c59d10e5445e88b897490e7184c3a1851d022e17bc31d8872a427003c0088028a4232bf4907c1cf168144965ad8c14a1f7449448590faa1fb167487e520d84920b0c1564be3931a25ec1ed8be294bf253c4bc8a5f1315482663886bb18e2021c35f4df18b3a170c8af80cb090637c2902ced7073148062ce89091ef547fe46480caa0ab328c82a51fd85422a8a8fcc07100d60bdc84f51f3933a0f9c4bd51f18bc6121284fd09f0739479e4ba87591295478e4be875912a5478612586ef0d7112062408ca380ae328a8edc0cd12f5476603a80730b4646842f3434185c225d200cc999068200628e7c93b09f528e651c879b1eb61bdc28b87b323fa17aa51cc79d1e7228e437c87b29c6738cc0a18a6d0cc61ecc2548ed49c6717ac240853d1c6546fe87c8394a37b22ec4e651b18a26151a8cfc63900d9466631c806ea32b42cc87c49ed93da127c0374aa385ee2a8a8c6cd8b093e01b28c2c2350559460e4d289751612258200cc019138945f63ca8791049a314a8bbc079073945be13e8caaa2a745a48a985e8a2db1e4c2f451699446091c8f6806ca2cf4584331853f00b5458e78c8430a2c3199c13e8662954b2a947f8c07100e63fc27e3c7af0796393c7e3515b91f624b4508514d91ee24a4508514b92f60b844bd8951067b0cf45ca5145859607dc1184a07940e0e6a89dc63911b944d6655829aa25713fc27e85410b0944a642081d8a24b234c16d511996962662499c2f3082a24ca88bd11712ed44563d985471da92c6619d8b18a22325d44bb86c312f1440e2898ed4a1f70a7c11850f984fe0f5a25bc545096d124e24987aaa1eb3b5428b8ff8a1c300ac01683328947128c33150d9939634cc3db50d581e226c44da89b7112e2572867c51d21c217b25d7cbaf06314316528850895cb26646d38ae4a1831bf462c50b380ae015438748d59ff22352858c669214b0084332475f885e10d41cf861f0ebe1eca606c8d30022296c7df8fd71819427e77f8250a13b1b0430f87b3073e135a6e5c6db1b9542560cd862094bb130c52e507f834600c4082504d85c20f9c19d8d90970f2e1c71d504985661d7280dd01d0eee3e3680d82f702963e3281bc41b083a1dda80ec0710c2a2a947f8c51f1fe1406e3a2824d00da18ec28f86be9037189433a8677175a132c40d4bad8c4a27ec33a8dcf1759402e0708d02991332244dc50058f2617b214dc233045e0a6c0fe4e3d8c6e38f2800c959212625b27f3ca311dbd3f861a58b2f0a113f567c48fb30b9207c42934fd386c6400a7e8c6f11db2232c35c4c2d8f0a30b43bf4fc78bda2e844ff4fc3801e00444564fad8a5e19c42e64fa7859e076c4894f9b87be2e3a7c5cdbb1f0f1b640eb8a4697f31e245fc4abf80763e1a46fc14711bd01f603e8abe9ebf06447af421da3560872685c2e71a1530c63a88c309b230c6c07080df209100960128f8a93e31b646c841d39a82074a1a6c34d13e1))) (q (q (ReplayFast.packedGroup 6 0x197c08d859d0bd2179c51181430292468422882c509ea1f0c1c2879d0f6629b431e44f5a3420e5476a850f1f450b161c58a3d0f65046e005859d0bce01d460e8071023623f214fc7152459046e005811b021216742f38075183a17a451184111ef616ec733811d023248948f691d282f31f7c32f411b82360204433859d0016179c03a8c1d00e217a447e874100ea106c0a191690fb61e541ca90f907ae328c1638e0c8237046c3f5859d0016179c03a8c1d00e223f420d87d70f3e3ab412a411b80ea161c2ce800b0bce307403885e91ef62ab447e80b102ca027c8b480cb023a046c0bc910300d905e620d807100ea41bc34381790e2a242c87d8675160e445c74891830ca60b120bcc7db1ba61e5464781788017002c040829f0c2a184c34b84b1242e003c7e18c15098622bc43b862d140619ec38a872b09ea12ec7df46978016020414f88670b3a1a5c3b491a72062129425685bf0bae03dc30a861314aa003c7e18a5b182a484c48d80830b56205426188af003e21dc08f83a70c5a0ce46ee8a030cf62bb4395872d09ea165c6094a558c26160c52a86c105061e0c4094a558e821e04163805b149705040364813926a26ac4e7898d133a130c31686559406195433d47698b3a3dec2dd915f0bae032406291670c721bf644c877111b11a5e14f800b10ce1d4430a86130d2e0a0c90b800f182a246c04187771a9a22ba34bc59d0ed2121c818812b20de1bf434b892d134e26244e2899909862a4c50180250a9e137a34bca4b134a261c2618cc914061a5c8ae4769a0de16a437e87690622295405885bd0bae03dc40988fb131227144cc8e771a75204e5258929134a265c4c390cb102a0d3c0468cc91bba038c36988131d3d295653a8a4b131229544cc4a75932e261c52ac2e3069e3ae2525c6cb0f051da683785a918421e0c3c78d410a721e9438480b102be02442de85d701ee030441387fb0dc21b4c4e2470993b60c2237ed06f126a26ac4e789c9131a26742618a9314061956395802489631d043f082cd18590a7e005808110ce185430985d909621e543e087cf0f9630b432a906f053e0b3490b800f12361ddc43b89d9115d19563e587c10f2a1e4400586130b3a2b743be86fd0e16050c21dca0b24010a7e0058613010212c43e087cb185a1f3c3cf879510ce176414f84870e120b2c8b2429f89621e7c005808110ce1854309859d0bb23dec2dd80b10bae047408580c9023610ec14f44b18016185430984b10fc2102461287d5192e3f0a258c00b10ce185430986551b7e40c47fc814309621294256887700b601b445788ad003e233c12b8c0d098620540708a031d3e1cac81c470980f641bc8c1870913b20b1468644b18286002c04088670c2a184c258831108320bcc5e090f3181a1f1452585830ed2016a525c48709424552258c4870016020443386150c2641dc6a087091496160c02d84b1242e0b1c3c086c1183227bc4cb4a4b890e128486b46558016020443386150c26167432a8f7b0b7602c42eb80c9023a031438586630f3218e48cf88cf11b2438460689db20251da616387689417184c0a1816d0bda281c90b85228ed330b43c087c921f23a2a384d06f1356273c4e4897b098620544fd8dc31c422a4a32ac59d0016020443386150c2617647bd85bb0162175c08580c9023a046c14f8a75087710ec4b68977162e25d221dc65500b619542c18d4120de41dc21d82d1046609f43c046559a8241bc02c913508773ef48c182c513b21b2c16f8de2858b269c5848962853f24d44d589cf1392246c26188150836280c549872b03c6370c1968a3112f5002e38487691ace121c818812b00161e7c052caa704aa0ba4052893111fe26a44e689d31d862054316823b047e037c525917a814b0ba421d8d7b0e2e2952005c00b0b3a1c246b391a70b7e175c818812b095a129424387690c2a184c8e980ab02820294007879d00b6188c32c8655053e10441628aa71c920a041cf8a0b0faa365c38a8c2104aa35ec8388a029af739f46498379148a269a505c4110f8a0ab4227844903c6047c0188dbd1416269c6bd84e49c932a9c11a82a1066e30847244ec3a2ba274a724c37d08770eb473e429f8b3a002c38487691ace129481891d3095a185430987eb01560504007879d00b6196432a8f2f001e1f54724829f0875359e3b487090b3a3dec2dd85d7023204740648d670f821e7c3e782551d5a384e22c8e1308b9359e0058f7b0b3a16ec2eb80c50192042c384915f23a6359c31c879d22ce489c346841f1fa51da6005870915b23de42eb8769094a474c005870915b23de42eb8769206212b4243902f0f821f143e486150c2616740558141001e1e74536805b0c461ecc1388277055a078c6de8ced14a936f6838867a99db078c76f47698b3a3dec8af80c9018a37e453686390f6630dc8354709801633b4384859d1b7a1e7c12a87cf00163dec2dd85d7018a184c2688ead0ed2359a756c9db20b6416417083b51fd136f60058f7b0b3a16ec2eb80c50e12359c2ce8f7b0b76175c062811b0192047430984d10c2a106c036919f0ed2121428991670fd6016c34687d503b60b0c48582289acf185430992171f451da67bd859d0b76175c062806d233e1da2384c00b19fa40bc3e4870919db36fc2528ff923a51c262ce8f7b0b76175c06480c514da) (ReplayFast.packedGroup 6 0x2c3a284111f1a01c41c288fc8727002c08d874500e23e3405b837f0fd601d41c984f309ea121c47e437f8b3a23f486d84ad0d523b6208dc00b02361854309837f0e7202043f084bb096230b47df9217001e3f0c16a88770986486422081eb090e2a4c513877686ff046c30a8613001615bc053837f242e003c7e1891b0c12182c43b801f002a20545768dc30c3e31021bfc00b0e8a0a0c08d856f014e109c2ec807b0b560dfc4d489811d46182c1d682e3199220c436086d5152a2694456863701161ae432fc2352185194e84d837c86ff046c213800b0ade029c14184110e8a0dfc1c2c5ab090e10ac03d8653098620545018aed0882137c0678789070a19ec3cf81e319920cdc3a98d1486ff002c30984d109da0dfa329c8e313161824261881514062bb46e18dd50c3f15e439087890b2e18847c081751e0d16ae48189ab13a6310426188151baa15e439084e30c4205d407e84388adf109c30a86131f1a485c0078fc306f6007c00a84c3102a03642bc80e114061c843918dd51d0d0dee606879f1f7d046e2d584870016184c08d808110ce1d44268861506f6194c2b7865f182a003c7e18083197221dc00f84c3102a0d3c17187a7061202343058aff09be370c30482690c3e3864617465f8d221764141865f123a26444c0834f07420b8c3c18ddd0c162bfc184860904d238d440887fb10b620dc765813722b9197e39c807b00da197c261881515da1104067878912da19ec3cf841f05ea040a32fc7830d82130c26f856b0f023e3c3d2861f055e348421b456f926a240c4d5899d1236263422084c3102a0a0c1a783a105c60c246ee808d09be13842b780fb1825194e54a89010d821e0c60c89c886f718543098f8d242e0dea2d5c00b0c26046c43384d10c2a13b41bd84d109da16ac1bf8fc28b5702043b4807b09a213b42ce8b4306fe003c3bb85e50c16182400f8aed1dde48421bfc06d0b3a3fec7bd437b9f1a003c7e180831236060443b801f09860d3c1da830715da1e243d3867b04d206d4911411b86f60dfc00586130c2a1fac08d8393090e13d473e89230f06485c2f28a2d0d82071431b90a486f716741bd85878bae16ea1c9c9a9135624744c889811f86355c491896e86f7002c30984d109da18541bf87eb023616741c985170b0e16ac3ea87910f3e3dec5a180c501921e0c02d86c1235e0dea2d5c4d109da16747bd8b43018a0324428806d1459161e3a2850f982a1dc404143938b3a21ba08dc6150c263e3490b800f1f86020c48d8877003e00542618815069e060475c8579011a057c3048a030b92370c39086210f12066c08d437f801616741bf902f0f561ebc4fb816702da17b46388f7a86ff002c16287c10f8a1f2430a861306fe145c28785d7155a389c65386371cda196c0b683928a1f002c30986150f921f143e082c506fe147c2ce850f090e31c431b8e6d0de2196c332879d073e071422882f509ea23144b7450f8b3a3dec06286fc86ff43f42eb85a901ee0dfc4d488eb123a26444c08fc3069e0e8417182831bba0c240af8e350182208460f87210996280a1bfc59d22be3dec24384d100f613d42ce831101ee457c7bd84870bda04ac261881515da137c50180cf00461e243c685970a9e19ec0f18295066e0cb46098799015611441b1817d0d6e1afc48086c1046a0dfc32644f580f60e14220c4c3102a370c57684df1406025c07087890a9e43921c2cedb12f10b163e087c50f9218542ce8f8d1a9e485c228879d1eb62ff437b86bb0bda0e2c3d9421d8f3e1f6a0f2c3e513d5046e5918f06814b07c45a0408788320c443cf82f31ba63bfc3a0873f02923032005c0a50102046c2ce800b0bd2179c0f280870fc22b44820821d234e307485f8ad50b7e110416a84450bae010408f421d8b3a002c2f4821d031223f210ec7e110ce16742f487d90e7e16ac47e8f7b0b7604f4733811d1c25021e0f282c50b3a002c2f38c71183a155c2a4853d08ea46240528867010217a4095838523460f64672821d0f3a146404381410f02016c15782d11a4248a491590a10f4a10bc4bf43858f221e7c19389db184213d448a838489eb33245de8a4e870b26044c4897f12d63e24261862d14b2280433d4327933a25ec4c683db24510b16052886703ca02042ce800b0bd204ac3b482c507b248a4919922a858b0294433859d010207943b4800b0bd223f47bd85bb0162399c08e8b43064e30841624327a0de1e7c7fb8b010fb50b163c187a50e11079605280810b3a002c2f485e70286052414f81e50fc210243ec87d7064e1e448b3429f8b3a42220f2c59d0016179c08d85e9029246840a18a23014a020443381e51ef616ec8b380b11cce04743c8879920ae466401683330106246c0c089db1d71079605288670b3a002c2f3811b0bd205248d08a230a32344404140a58236167400585e90256179c0f28179070a0a7c243918909e6029214fc00b0b3a179c2f4811b03ca05e41c280b70ef223f42f0813d22ce1e4436787da83cb046c2ce800b0bce0b143f584f5053e462485f81e509e6108a14fc00b09ea02dc162859d0bd204ac2f385030ed230d414f84f289eb046c2ce800b0bce17a41c2ca23029246848e942c58b3a002c2f4812b0bce0b1405b83850ed2462468c853d0f22446c1c9ca6d00b61ecc13d8664870b31c41c942c58016)) (q (ReplayFast.packedGroup 6 0x19e234bc9d3075a262a33ccc210e2e313c35386c512a225ec4c6893706e30dc450f45bd8b3a12ac70d85d1158637c402a90b31cba15be334868303b90be65a1856f116616f2123c0a70b3a002c2558f7b1c36174473385ed0b56088c27a80b10c2a184c20d82f9048e0bdc04e8a07073e1a5c1b5c36b0cf225da34bca7f1b2d0dae1b589790cf324dc5da436b992624dc807897a848f12ac13e8299048e3dec2ce8e1b0ba2399c56183851dae01b40b491cd08aa31ec341836a85f31fac17c45ab8c2a184c0059217001e0e1429142f9801612ac7bd859d1c361744733841b04fa0a943ea8a1b02da3c02111c59d014e002c2558f7b1c36174473385ed0c262b6481787c90f8a1f042d582f90a4618e43ce856f0b7a485c67682228b7b26243b889988adf266c3b8898a85f31c142b742238b3a12ac7bd8e1b0ba21e640508df919ae015417c8253065a0ab41b682198446086433345ab814e40bc3e4800b09563dec2ce8e1b0ba2399c30a86130b56485c0078451213d16ae00580a7205e1f24255827d0f822b647bd80b10b3a386c2e882a10cf216ac4cc8f0d129a369c08085bd1a6119e64a7899b06aa068c7ae810112f216f60678c048b57002c053902f0f9212ac13e82350b3a3dec70d85d11cce17b43e085030b560bdc3ce86230e2e1a9a2d5c59d014e002c70d85d109563dec73385ed0a0640bc3e4827d046a3b5c3d986c10e2e1a8a168c9db0d0608ac0e2830a84fb2a8c16840a78c2a184c00584d50b52176405387150f8a09f42d59217001e1ddc00a88af116228fc8b285710382290c29445ab814e0a9400587c504fa1f4438a84d50b5217642d58aa30b7916ae00585ab0c3f127403645ab814e002c3e2827d0e2a13542d485d90b5616f683788650a6a19d4231849510f2220c2de85ef8aa214a22ded0bd0d3a469491745ab814e0a9400587d105a316742dd8f7b0ba2399c902427d8f561ebc168827f0e19029e30a8613001613542d4827d014e485c0078c150eee0054457801f0d86189c5b686471d1a14d424a88790b07189c9078d3a89eb11ec67d40ab8672348468f84110661029e13e800b0b3a13d47048583090e129c8d390310b7e02ac0a084ef09e2016c8768079014e16ac3cf841f06623e0c1b645ab9e6e0da4874832318321b0488887b30f560e7c13b827b04e21f246e682ad0466078c33c893c864725d419191e68b07002c04580130c2613542ce8f7b22be028429185250a7e15bc837863d00ca16a461088650f1e119c6a0849510f2086c2c190d10c160eec4064583a0c6240c80889c88adf029c8bc44f584fa185427a8487206233bc4ff8c470f6643b227ac61300160e142c2827d0b3a16ec7bd8ac30ba2457c0b68c471be2335c281852308f61ecc85e906f07fe13d43ce87c10f9e15bc16491fe8adf1d945a144f58f2a0be420f820d09631fac3ea43ff8d1200f427d438580ae129c561427d8c2a184c13e9217001e1ddc00a88af0d862db467184870c2a184c0079217115e189c43b800b09aa16743a48701123611447bd8ac300ae282a13ec27d08360ffc1c287c10f3e12c477484f50296286a258c00b00ae129c5618f7b029638240588a1b073e12c21c2c3ff0b3a0e1402884f580163ba4036849d20de09f485e841b09aa16747bd8ac3016205a40a18a0b0bda28dc16f8503046a0a6422a8d4106721a944e289cf18323fa418582670e010e161c2800a896324dc18482e121a225ea21dc0c50ba216f21c2c4a700ae16741c243ff84fa42f420d800b0b3a1fac3ea879507fe12c421d8f008963052c0a1805b048e0e5413b82ad03c62b0c243924087ff015c2538f0102962b0a13ec27d001616743d587b30f823b541e484a7070b0144561427d988e09f21bfc93f156225b213ec613001609f416885231ff201b2168c59d094e14fc5be85ec84fb004c24e8ac2832f37bc8d7411ba3c23cea08bc91b182a302c664400b8016045c39c8081032e0b4408d859d060a09f2168c6370dd21a4c56e86650d721e0446582cb11e109f608b81970236167486d88fc832f0204005811b0e723cec43980590dde47842c187810f220b447de87da828f03641a48ee71d0904860a385ee822f09f42138117032e046c05b8385001616743da812106fe1c54258817100f613d464b89a913023a8c1d68cc910521b0436a89a50bd218dc332812b038a42848ae88c5051e0ffa27ac9ab13a6130c4fd8ad70af2188c56589c889631c5405b859d1f86003c008891b0bce005426186b30af21d6c5658c0a86ff045c0908197023602dc1c2800b0b3a13cc1828c1512363efc65c8cc9118a1b0460581c51c050486090800a84fb046c08b8197001609f438a86910b3a176403d837f135226ac4c889811d462fac1d08aff0c160b8c418881d0bd22dd4095824286ff325c13ec117032e1fac1c2811b0b3a13cc3ec8bb30845065e08d80b700161674182837e822f0e1408d800b1e7601641c9811708120f04552920710e61e547e18c97182d045e0058385022e1c543a1901d11d1045e005811b1e760e4c3f58055182e065c3ec87911bde09e413e841d022e1a1c90988d3045a3ef21c9c6f923c90e1608d800b0e8a0e4c20887db0f2205e427984271f1a02dc14185ab070a26a44c08cb11992293c36086d5038a19944d243858726109c141811b02f2) (ReplayFast.packedGroup 6 0x33c20cbc02d0596399c058800b0b3a106c5478a0b07320da416f82a105a105e61b1803b2289048e55f8367024503be34b860c814f057c3fd81d315ed01e6016861310ce002c2ce85bb15860e147bd85d100aa02c476b81650bda148c2418cab00f2094c05387e1059a104446440a78e822d0c162879f083e1e7416f80a11a421e0c3d2830881430b2c8dd40798b3a17b42818f7b0162002c2dd85d1005a1d04433841b140e09f45478a1b05be08d414c82a10fc241bc1b48081045634848e18ded1a621b2c352402d814201e401680a720ba01e4642802c81430284243800b095603bc03c80a7005a05e4253874509ea13cc3c88c2103f60d0c12386c1183224a40cb424791be2b820fdc00b014212ac0538745094e03bc03c84f50f2213cc03a8585005a05e405b85d11e3a3f8c02d803b049246bc0fd8279055a091c2088e01130d05e67c6867881df01e4016800b0142129c2558487014e16742f48179060a3d347048391013e050482e8e2713ee1d1427888df01de1e4465d4247890e18945cc8247029b00ec7f14079814e184c0168615001e3e34045800b014212ac24380791a820d0c0a682f50d560b0c31191f7048e271c4e489610c160b8c1a98cc9075a1b6c5268e18848f306432581d5071d05360508487001612ac0538613005a18540078f8d00f2091c1a18d410e8a308414d8411029a065e4e388f7129627244ba91e7032e3a8a0a6c48709560a6c2ce8625173224dc24384ab183218943258269038a47dc1a1828309aa07541c782c9029a078c2de86770cf614e473486d50aaa074c4a7414d894e127490682ad045a45fc0a6438f92ce1b544b24343931626348db89868537297c37783230daa2f8a123c00b1c1200b203cc0a70c2600b430a800f1f1a02840058acd1c1201e461084ab090e276c37786c10f6600841cf80ef09e23a6203cc02d0d56188c3098615001e107c17a879f014e028400584ab1c122b347c68283093a121c34884d50b3a0a6c690836d204a0cc40f180cf00f217b435687b3073e47dc33b8247071e192c1a181d5161e24f21c7c9c7129625841c788f5132d0d0e6908d411832192c0ea82e3127a0d0c4b24247931619343aa82468537002c05084ab014e00b43098615001e1d1470486ab0c46248c20f82f50f3e0c445668f8d0506022c25384870d2213542ce85a903fe1a5c879921d03ee033c2f68339241a1ad4356805b055a1ecc0a982af073e091c14d894b164a265a14dd1f71a82306432581cf053630240fa884b15be1fc214dc26905c60c2414d8343164a266a1a1c2690dae1c8457e880d103a307c4018ecb00720414723817306e90a6e4a780c10dae3522123c941164a25fa077c36913b61bbc36087b3073e372414d80ee829b13c42df4117845a08bc1678368805b00b400580a10956127424391c8805b002c050849d00d600b2077cb3518220c8c0ea8955127a0d0c4ac402d8b3a045c0bc85e90142002c253849d0956121c053814d02863c740b387b30d8203bc01686ee829b016c1c9814c822f029c0508487001612ac24e824708e601b408b44738c2a184c7c6901b2372246a123c00b014e028424e86150c262b34123847319ae00b424e86f8805b2b343cf8899005a22ac22888d9066e0e845b346f99842276c0368fb5224a287c7df46ef98320c8a239c00b014e127430985d11e3a27dc010802908e51b3e54b89c88d571e7c71d467990e6407400745bd92a21aac4bd44f5a4621f6a22dc3690455028605083ff97b6002a08bc6150c26045a161c1f7124613743f5419787de051a094c51f00d9028633c85bd0c2a184c005859d0b761744050891b182a3ed465c82e30251028633c859d1ef6457c05385170a3e02843c882c300da031c0cb805a858702843e7879f0f821e4405386790b3a3dec8af84f51276145c28f80b1001616ec2e883ff00da0b1406382c9035a016c22d827f235d028605386790b3a3dec8af851f058618dc3ce80a100d91aa6664896a8587029c3a286790b3a3dec8af84f51276145c28f80b1001616ec2e883ff00da031c050809d035a016c3ce82490d5a0b0c34bc41f20290b0e1618c21058a10441569067073e24dc7f446798c2a184c0538f8d242e003c43b80a71f1a0dec0ccc00b067e16742dd8f7b0ba202c47da8b77188a3d742cb846d196e132c0cc89ea8b7b185430980a7001616745568f7b0ba2091c8af851f159a16f431b8df902da39b22dec4f5127602c456683ff058a1e7c56685bd0f3a1acc35687b30f5605b476b83cf0f92003c0fb920c8b7b028422842c59a82276c7128cf10c4a47dc3b880d112da250c62284cb0eb22ddc2648f492075091e1628492814f091c053800b0b7a12ac87740a7801616f42558247234e121c053859d0bd205e471385e7246a2f4427884ef183a39540398055029a2e843cf836903fa43a419182db1bfa2cac89e464383b608aa2dec00b014e2f6a0c4c5e103121f6a2d5c365193d0dae8b48f9c86931e443eb42f98e2e398412086a2848f167405385e90286288c00590891585088e5f9871715bd02ae1a48642814f029c00584ab1ef602c42ce8e1b0ba2184c73385ed0a06088c2d5824705f216f4050809d0156273c4c4894d05c60eb4094c3551fd102ae208836b0f3e083419b80ab03c63b7c4c5869702510dae1b586970c5a)))) (q (q (q (ReplayFast.packedGroup 6 0x350404389b311f62714303858b1d022e047c384cb0c06132457e915b01ba3bac3f740879a8201e40288e8117023b7c26584c9019e28c40f1897500f71e7c602405196da073c3618b2f0e922cac1b7858b1d6a3a045c0860711822bf406e881d110637cc120871b00a101e6477899313621b0c5cf8b6d16561c5c0e7881a805b07540ce85b120bd00860058021154e41648a3834f07420b8c88f83090b5a1362010c6150c26002c20d80210f96242c890802d05e637ec19b40518d4617bc6704021801600843cf802da2420954170858b14b2451a010c41b21a6002c3098021005a004c0a582f715463fe42918909140e14fc1cf80510cd601e4478402d88361f5401090d3005a106c3ea87eb19fa002c2ec8623233e01ec8a3918f223e181c0438ed50f5202748d8806c813b11e425940878e922cbc57e8883103a47dc1b787b30d8201b43248ae30ae611840e789a90b22431417c402d8fd600b42f689090f3a106c07a800b05060b7c179806d0a263b5402d8edd0e1a054c3339059038a276c12a91471a820c1c18583b1016205bc88f8f89032a162c6b28c3d1d6a2842016c61309a21fac00585e302861e741c4806d0f66121453684b68043002c32e80210f8239fc343402199fa002c869802d00423b742a391b10bc601b417b8a07073e1a3403cd059228e0d3c88f8dfb015e1a5c058900f04a900b620d87d50f5200b40a5880a805b106c3ea87a921a601b401684610d82106c0058283028617b41cb8a8f0732140c16f823520b209544ed807b228e1a8c7c4911f0b162e046a58eb513ce037c6dd87f1076218d40e58fa1038500b653686868017167403c89f5014202740168739060a219c48d808120ba2c1400587e109761f641ec840920fa30546118fde8017167403c89f5014202740168739060a219c48d85e90256002c60a90a107b20874892400b8b3a01e44fa80a1013a00b439c830510ce246c041834f076a4174582818114b60c240588307038a00a4469800b010217a479d811b010e050c3c881230fb6045c7de40a1801603bc016859d013a17a403c8b050e723e3403890a9177216742df8a4b014103be03c8f8d00e21674212809d805a020403c86130c2a02740779217001e21dc016808101de1ce401684bb1f7e002c04087e10332121c25587770c4a306432586c103aa3f7c90c40ef805a1f840058bb90e721674166841102ca1e144648f7b09d616fa050cc6100b60b1c689409d813a002c050849d0956121c01688670c2a184c007891b0eee060400f88770c4a306432586df0dc2073c90a878e813b00b4005808100f22ee439c809d02ca3c7401680790e72002c5dc8081013a0594433812907a2028424e861501dd0596630805b058e1dfa077c1b101dd027630a800b005a01e4050849d03be06c4433812907a205943e0809d01df0a7c036409d801600b403c80a1093a077c433812907a212ac2438bb90e721674630805b1a2609248d7806d0b7e0a043118799013a0714077864b0645077e704806c82cb2ee4163805b00da3c740d8829e8253002c050849d0956121c30a8613005a01e434888670bb23e3433c901b06f6246c041801f10ee18940c0833f076a306418488c50dbe1b840af8e35039e2bf444187ef168222da050c1650c2a184c2ce850f014200b40b2808100f2167414d89231c7a0b142e140a182ca1854309859d0a1e1f24016886702ca0f44005807917721ce42ce81fb053604a4630805b049246bc140863703be170c05082c581620b1214fc1411ca504a603c81650b3a170c8af80c702510a6e625800a83f716743ba82c7152a016c03680c70b85059630a8613001600b404080791f1a19e490b8083242600bc27d84fd0ad617445858fb480f301e4005802d0102219c2ce81fb0956129c0b285e70fc2462460e857f15a61df4169871084fb00ec554416583f609f4005849d00f216742f385e9183a01cc14d81650f3e0a7c0a0806e853f12ac1c64165801601e42ce81fb0bd204ac13e84ab090e00b443381648537002c0fd827d234e2f4213ec079053e07ea13cc25101d9048e0d785d10245091e2e88ee083f701e41ff4197807608b203cc02d0c26185403c800f0016065c25390310282016c16381fb095636fc3a090fd09d613bc5998784832f01e40cb86130c2a003c016800b0cfe1d04009859d03f63dec063915f0e16148c33580590b023dac0ee4197805a184c30a8079001e1d04009859d03f6065c3f082cd01023234291886e832f184c03c8615001e07ec0cb40ef883e03ba0cbc59d001601e421d802d10ce3dec058915f0a06065c3cf8b8683f7004c01688670016052c7fc82f708360e5c29185810a7e437c651419786463cdc6988ded19e21b2c3138b3916221a944b6894306e60dc203cc6150c2600b4433800b00f2121c25590dd0016187c03c416598420c9c1918c1919d234343d28d1680f31854309802d10ce002c2ce8079242e246c457802f2426065c3bb867f09f6160429185ed158605947bd4197a42600bc31386cb1bc2227434284fb0ad61e9c1cf8cb9076a188404181950fc20b545784079805a002c2ce80790cfe467c70d8e5d0cce43048b085d10d821c2c7bd8ed703ba0b2c0cb87e1082247fa0cbc59d1ef602c40168867032e094c12381fb1685091e3a0841f014107ee4ed87a7075a) (ReplayFast.packedGroup 6 0x2c1418f8d1306264c01284c3134224841a783a105c62bfc1848ddf038a38d429381cf038e26c44ae86831db100964908a030b921c843c480250cf50b764c988ef124225c4530834505d22a0418d81f101be03842938a030b921c842ca818c85a73a044c989b71622260a156c77f0f0a1b042b582d28033002c00c841105060ab438187410fc20b3404084bb0efe1e14360856b064e0b7219dc45708ba3ba413f816b07a90c9e2c5842717023ad474082d30b1625ec265862116ee0384303843885bb26dc169c7a70c420e7c6c742ad801600642088283053e0b4c8ee904f04332e047408d4100f618b42c582ac80f7033c2c586051dbe08640f1807a843308644bd42d385060064005829f15b241bc5c080cf05a20b74169832393ca262a169c01905060a7c56c8b81019e0b746a08e810b163ad483782d3138a25dc17cca510c06181c0e642d38032033c16e82d115b241bc16942dd85a22b643ef84110c2a1e7c69b8fc70f550b4e69d84c903f50b463ef8aa0853f109c00585d9124226cc63389b50e2e280c26584c9047e2b644db86c50c16324c34e8fbb0c12098c5b1423f8e2e26c43618b6d16561d7476f8bad04c2080443f82bc80830e9c3058b110da61b4457e80210f1e172417882ef053d0086418878d0b2e2d0411f8b708033002c00c804100421d4414d82c98b160b24165c605139d0b2631682ad8c0a2d3200cc00b008200843a082830fba048c2c582ad003224b44cc898912ee0b1e5c083db01be3f52156c79f1f610066005802100821f74091858b003213543a88d410c5a0b1476982ac858b34ec4bf42ad9d02132c2c58eb50506181c3168d3b055a261a091c75111de26cc633899313060b8c3c781231da626c2091c2e3069e0e841848aff14fa1d242c18e7710ba048a140cd4113b2421a0d8c9211366319c4db89d91361010600580210ea239e414d8605004239e4005875105363a042c58eb51a822e0406784b90032135414189cf133a18b430384cb09920ab44e482c5008225ec06f80e1146206c2020c6130502106c869879f05e6010419b806d0542127c8f8839c858b132426582e705ca149c3f7819b111a180c7f642ad965e1d240238a0f1122279c2bd90948537248447789b318ce264c4db83b5069e1e9c36986d10c161fec4088afd104e218c14d878f0b920b9c172829f89921fba14dc78d0b2e2d041838309038e0304091c1a31b450066005828302460a6c00c860510250066091802101021d0430987dd185a0b2c14e8ef1002e1e7c7698018853724844d98c671326260c4d084c30ca90a063c88041233d048e00580211cf2106c7be89211366319c4c989a1102a130c0678a030cf62bb46e1872b03c607940914255936626c459c89b684a7422c2e440418026106c0a582f7002e41545034019801609241298c2106ce010400c8cd1132e44244a540418082002c2e986150c262f340d7816302d2015c7a285ed15e63352129c989130e260455c8627149109264c989831c8226c211cc9b3132626c458b89b6843b162c74085cb04aa08665288bf11dbd07962cb878d068a07946c841cd8992038406f8f070a4e1b640e6864883f725ac5288fe683bf350482c918f228e447c2c58e811702181c5978a5120e2132436187171dbe2dcc3ae8adb14620ae44fe40f58992132c2c5833b1df207c47c488790a4e125c6f540218042135400585d901de03d44da9099139a18b469d8b811316033c86981fb03bd06c60d8852713ce08e46dd41fb88360b844bc879f0251077e316800b153104a617981290f3906c62658f8901be149c4f381c3033b072c6dd40f581ea002c0cc858b0bb2008426a80ef1d023ad46a08b81050606744cc8989069e0e8426584c905c6442c6ee8309031a02e4609419d9702033c2c5800b0c5a1c5c76f84cb099234ec0f18a3112fe25ac7ff879f083e0cb419b8b4d0f320b7c17a8899093e37e402a8253033a0ab43e287af0f560e7c36090b51fa61d320cec21905b906664c98cf3130503d60058d4121a6176401084d501de0a0c07a89b313322e048278e7f03321f04311879d05e625dc7c480df17f10666067800b1366106c8698e7f0f822be416f82e10f3a25dc094d19f23fa0cda07ac00b0bb2008426a80ef0252350420d8e811702059431680f482cb033c76f84cb0992078c518807b12d903d609486071702033c74084b90b163ad46a0841b0c2a184c1a78fff0e2e3b7c26584c903c628c40cc8e7f0f8a03d43e0816481eb0b9c17280f50fde1b1c6a341998fd623844bd4165a1a605943ce919f0296281c63b80ae82cb434c3cc8fd7093e121428185e30a263b5476e83990d8208d435041298016350420d85d911de264c7ff87171dbe2ea426589b715be078c08b85cb019e28c4091c07b12e1045e38b8adf069e1e3462e8717069e045c3ae875b189e0ae42bb8b62822f1b0436386c90f662bf41cf8fa1168103d63ae869f055e4612077c283005a01e4050cb7f131501e66a0906f00f226cc47d8999138a26246c48607069e0e84171809d989a0c2203ccd4120de01e404e8afb130d02765b68b2b1d7e1d240e7858b1d6a2e043038dbb1182212c06f81f51dbd00b66a082830836021c4da88ff213227344cd89c70c0e180c2e58a51069e1d240e980cf15fa00b44a78c1f12ca3f4c7c48978810f)) (q (ReplayFast.packedGroup 6 0x36220fdc0750032441477d4129822e162c00c80b7122a2a9c4c487171dbe2ea456f81e30972172c06781fb083e32f43cf800b066e34dc3cc82f50bce463449d91891fa6175427b40ef8506002c08b802d003203bc3a28cbd025108762c5898712d6189459e8f3305d622920efc2c313cd04a62c58eb5084e35041b485c881df002c01680a10016045c21385d90252271452e80ee8253002c2ec8427195a03ba016c1170b1600b420d801903be39fc3df87151f1a0a0c2e585c91a82033c09482a514e208741698978854b25dc7c48c831a05087608b858b1f1a106c2e585c91a820064016842703be1c5403a8e7f0f7e0a94551919f019e04a44ed8a71043a0b4c14f895516e6427477e41299a6e04a20efc41b03bd00b67c684270016176401641df8fb61e54511836b07920f1c661806c805b0a0c0ef84d500590c9e3ee8f530669063656f818c86431f6c3c985e6859b24ec813429f8d0638ca091c9b3136a1c5c477892113622db43618ebf039e206c60c411780160a0c08b8993159a1c0c14f4117822e002c1418019084e048c4da804f197a1d140cc412380161f740498122822f002c14180191f1a106c1668117053e264a08bc00b0032106c16689b51f1a26cc38b8a030bb2132c20d82cd136a23bc4908edf03c60b4c4b8879f05e60cdc06781170b950b4e26484cb03ca2fd2166c7410fba1f62161cf67058509661d1842f04b20dd2161c07f17da283c1d1842e803318543098019242e003c005911d0032184c30a9217001e21dc00f800b040a0b0c188837b182a0b3400a80e30e06020a071c2e3069e0e846ee8f2706122e0474080b90996304c07183dd10563e646dd42cd8032184c30a82c3242e003c017802914b6234c00582050ea22e147e182cd01062b642078077211e1a241b085d522550b3600586130c2a0814161831106f630540079217084e0b343bb910f115e18dc37885e5038a0dca166c00b0c26185410282c306220dec60a9217001e21dc00f86251d02132c171834f07423b341b342c38f46002c3098615040a485c0078877003e162c7df82c3067e0b843038b811d02037c07084cb09920b340418ad90eee180c7648d98859b002c1028fbf067e0b846c880e101be0f8c5fc8af88587002c3098615040a485c0078877003e2e0474082c301062b643bb860703990b0e90b86150c26003c005820510ee2e0406f8e810996132407089eb1dbe22bc00f8607031a30540e687770c6e1bc473f87b31daa1f1449541cd81be132c26480e113d6189430181cd0e463022053c62315f100960118c128033029c3028019004a2b347c680a70586162c49a8903131a3a045c084b9019e08341c2896705c636e43c7858b0c0e18c43018f048587029c00c8f8d004a2b34156c2830c0a071e49a898d12f60ba4079c58b0f1e18c4740900b1701029e00c8f8d0016009456684270506176449088ef136e260c05389b5014a25c43058ea3106203cc2658c1f038e172c5a0800b136a3e344c189b70e8a332436086d513622a5431b88dd0d720bd411a82c31e8625720e3ce4d02fa4282079c8ef0b92173c3c48b41019e19ec10681e712b9029e0058019004a2b344db84110e8a1f84166808105590296174860b1d363a8c05384cb183e03841f785cb014a0c7a053c5cf188a03847448e28804b002c00c8f8d004a071c05380f3001600647c68025038e176419080a70c663a0401384b909962e046a0841f070a033c1888283071a442c6ef8c12814f176400580191f1a0c843a88283124223bc4c989b713060b4c26584c3162218243608a9511ba022c1d382e3069e0c245278269014d0b4e00580191f1a107c3cf82d30d8217243c48a95167e0c9a190c691033b067417cc993136e260c4b883a714c20d141748f4b1cb60ddc1bc8a81037a385c42c41c785061fac491804f033b3a0401384cb099203cc6a08633031a476a027c9b505ba260a012c019012600647c68025009e188c3c887990c6e18ec036808b1a82067420f82f912fe265c7408b810996132406783310d2e0ce44ac860311ce181c0e388b485f30064012804f0c6e18ec0368f8d0c461e640ce841f1d02350404587911702033c1988697066e0ce40f186070712009c4c5898712ae132430182bb0642081a0cecd4105060dc4473899b12da265c2c58e8105f22e02027c02500320a0c6a083430622107c027838f11ce3a045c084cb05c612e4067838d070a071c4f38c130a4e06745ca41c79702033c3038b850b16239c0ba80d71aca250c7e989591b72283c7828801038e35621c7c01906863a041c4c4b9004e107c1888d4105062e0406784cb070a0e341c48a1d05c6377c7938c12871b0ce48018d208713181c18882831bbe279c60981a30c0636ec5f683a3086d0e162c5808b1c6a01b42d9848709d90d9e1b38b8086e73b6432d8668809f0064005802506863e346a0908b11c6262c12985cb0c0e13241b989870c4a3e1c3018af915fa025402743738de22a5435588988687002c00c8f8d1a820a0c1a18e8106e225b42c58b8105d2037c0708e6b0a4d0dc6740802700160a0c00c8f8d1a820da61a184cb099206345c08c2113b60d9e1d08f270612377c71a8c128687422c4b585c90b96037c07085270c620bac57c40258032002c01289b4807b175401e8916864f173c2a9867a804b) (ReplayFast.packedGroup 6 0xb400c8dd308320bcc3eb87eb0e7e0dec0a48481029210741cb4087801600848ed802101ea04443028087139d0446005829a81eb002c01087510bb20284030800b209d028608b89b680c3181407a897a8043002c00c802115b22f2c16880610e0641bc1914061801600b400c802117962b643ef8751086601842a48427014204441ec8ffd179625dc168898905d224b43ef87d30e2a2b7c19f8d9082231f5c3ec8793176d02863a887171dbe028407a911112ea398409440a192e23a9411f40619f7e0814007801101ea22ba010c021005a006403080a1022104563cf899b05f628d427441118f3e273417d8a3508424034071c00f115d02860108061001600643cf80e3146a028403080210f3e00640718a351ba61c542b2855d05e610643cf800b156a29c44d481e3160e0cdc0678c9b06c6044408a84ff09f2196c34440e38c5a002c00c802d01c6162c3cf815903320bec2108d3b182906663cf82c7096905663cf8dd308320bec3a540e38f3e26d417d8a350842081203cc1591625018600c80610042002c01685d9047215240cc858b004601e44cc891912fe18b438b8cad15be1e3c17882ef0fea00243f7888711023f8458d8497047628cc6974079801600840308311003200b411c819900f22624496802301c501e62ec800b0a923b7c0f187171d7a008c2c587510f3e00641a784d90c0e2a9c03c82d3053e0f64111875105862e0484e80cf01ae1d34199836312810a7e76f81e3053d0b4e3cc82f513d90a7e5c080cf23b235c203cc9870d86398403c4199801601840cc42398ea21e7c3a587db0842403460a8205001e443c45741b188c616ca030c021005a1d4400c8dd316f61d2a013c26f04a10086013802112ee2734170800b13661db48378af88043009c03080210c5a466a030c02700c239e44bc4061804e00847528e790b163cfc31689311afa0bb417581b08043002c2ec88ef18ce264c4da8971068a0b8473c898307b62a044768d3b07423d3c7cc8eed03e60afc010885c804f002c01389b312ee2c9c03081cd89963a02030c00b136626640308adf039a07cc1f18bae839b162c79f892d11f620642da80f280c3002c4d9892d0e460b8407940278016009c03080f5221e25aa07ac7171d7a162c0e64061924223bc4c1899312e21c5c0c6806105b9014615c86c90eb9009e00c802700a2162c07a891912da1c5c0e6cadf1dbe29447bb40f58032009c02880230c7e00b40e680f48447048c3638bed0ebd0736511851882473af43ae875b0a622fb207ac58b0ea21d2c18a8fbf001e004443b8181195a1c5c5d48adf1dbe29440f980f4810f18b469e40518ea2002c490899312e21c5c5d48adf21263b7c7c4911f099625744f5808b227627b414f4027801600640918027039a25b41698996804f002c4ed80230bb200b400c80270a9201441ec87171d7a021c4ba8341195a2ea456f8edf07c603d651880f4810f1b0c3ae82b3010d014603f805112ea0d04111405180fe08e402e8050804f1d443a58027062b052420e916d0fb5009e2c58fbf0eee3cfc3a487170c0e009a091c751132625c44d8812305a71c5c165c1f318110b1e210900d21cd0b0e5c081750c410ab636482b70eb90a0e3f780df0b950a0617483db0b1631ac6a581de84732db47328b2f00fe162c7b38027141e1c746a589e6804f1b0c4588fa50eb9008e01380231f510426302898c80f70f4c49d82cd170613da016c00b005a00642ec807b050208e43a08109197a18142c58283126a26344bd82c7133909667268258847317640058019005a01ec140823900160064016807b0bb20a0403a82ad123e181410cc9cf0432274a156ccbd054b18144e7862d11b50a0649088ef136e260c1408741021232f44c982f90c5a0102140c8ef12420a0c4da81170e8a32f44b88d57014908e63a28cbd055903be62d89c8810310f44da407b805a00647c6841b01de01ec3a080810fb61e443c9823900ea454c2f38143183a459a11ccf8d0016413c7c6906f083600643a087db0f2a002c2ec82810b1629448fb80190e8232f4141893512f6272479f89e7165e1d243038a0e82cb058457e826b04ce192203dc02d1f1a106c07782cb19b61c5c5d4858b1d7a01ec2e540ef805a006420d8a231f1a002c2ec89b701de467c08b87410102042465e8165132507ee52081db00b505960b289708363149c2e683150cf505961da89ef177a231208bc9b3124226d4362871710e2313c3ae875b15be182430582630a962d8a077c1b10f2a1f5c11c87e121a900b600c81170b1603bc0168165016e0a9456c81fb133218b416242a582ca0064077802d0586266c4c58acd05490b0e08b858b02ca00640778eb5005a0a0c1618745159a32f44bf899714a225b4174891913b63e2c4f3903b1ee90b0e83780190b160b145e584e682cb0064077802d022e3e3420d82c31232266c4cc8ba902ca2e02161c41b0fbe0f143eb879506d507362c58eb514a20b0c49689c513322f2c30385cb0b9207344bb42c38b161c5c76f8adf1d7a04a44cb85cb17960d048a48975062e3642094cebd16da1b0c597875d040209843038c7281df1d04193402d803200b405b80ef03f604a44c582a580162dfa0fdc07100ea1d1431b86f1021a46bc615868b21a617a2094c117005a03bc00c80b7084e04a488781fb038a))) (q (q (ReplayFast.packedGroup 6 0x64016802100f600f600580210082013c01e80a5003200b43028080817f3a6c70f40a5803200b4005808112f62e3403f833f017e07344c6897b05d224d456f80a51b2102fe4e98723038d02964bd898d07da071a040c92111de26dc4c18971040a05c4209807f136a3a8c040872117bd02066418adf16820a0a01ec0210016013c02086910bb20672011c04f00820084005802d0032008c3cf80a5081e01fc3ed8715010202dc302891b13921b3c5fd8c090972078c5828ba7235630cc01e4081936e260c04089b0814b00640168021004601ee3cf800b009e01ec5828421224501ee3ed8f970fad008e005804f004217643488041004601ec302800b0082013c077409b8e460b2a03fc7e1022501ee213802d0016248447789b7130625c410289b105d205c4312878f0c1601ec33d86770b8e1c5418f8bdd07da1f8405289b480f7165c2ca81f303e227ac5a08527188a20e433a81a50a9e1882011c2f90b16008c4b68997140a25fa011c2f90212008c1a291da8047162c8ed8023039a3cfc17483db184e01fc7b3831b03e6279c41982591be5013e010804f00f618dc37882aa80f700640108041009e1d0c566851d0642339400580b700f6002c0118019005a1d0c566851d06423394049809b017e246408a89971f16181c148851d0a920aac36090851cc215cc09589e701ba342a05fc019159a024c34885d9017e24c44e38a1d0c4a0d3c171809d8c0e027457f40bf8a921d0c28e832107b20d3c1718ddf1dda3e6403f82b31be5026e2c58023122a262c4c386031f0e181c59e8eeb05ce3c1203dc99313060f64124807b01360d3c17183a11dda07141b1830908620abc115823301620654194803b0ba63d4204dc9931bb6251a030c1c50e9d013e0108019008200b4027806100162f2c31b80b71db207143788e110cc6127c09085e480f7260c57f899280c30084020804f00c21c5400c802d1796024c03d802301360f6416384211d7a305404181cd0c060d3c6ef86070431026e01080190126013c03d804100c202dc58284d3017e026c090c6ab00d502fe3cf8311005a00640058a5b001e234c3bb8d37066e484c00a8a5d0bce0b34482409b8f2e1acc2db407b8016008400c802d009e01040308715016e2f2c3cf82051362264c2108c090c4a41a40f1867509722c148d58337065e033c07483390baa251c83f891680c3006401680b70f3e024c00587db160a0b1c21084d300c2077c00782052426229c1668a5d1f8501862f387970d7e23e45ec404f8042006402080b7009e2b6476c8c2113b607146aa8e6c809f008456680210032024c027802d001601040308023016e1c5404d896d12d63efc4ba81cd15ae3024312896f0cea12e403d83dd050e3bb203dc01900422c144ba860302e225e4488802313ce307c0b2807b06b202fa03dc00b12aa01ec0358fc9024102fe15d8b73086e1b640d08a0e8137162c79f80bf05d2056448c899b132e07346418adf181207cc51886250c06279c659809a82b302fc2c58f3f068a066205fc58b1e7e24544bf8987039a2b7c60480bf13d60bb45f9406180161c5449088ef130625c44d886250cea132c0c68acd1325013e0208021005a00640308b05009e02dc269815903bf18dc7e841598082006405b8021159a00b421190af02e20f64049800b004605644b6891112f225ac4ba81cd14ba180c4b7807b059a27744aa803103be0aec0f4820a82b3002c01080190126010405b8acd005a108c85783d902b2266c4cb897f14ba0ba44c8912f00f625620acc00b0082008400c8acd012600b42118023016e42bc0b883d9068a3d9c03f81591316261c0e68a5d0c062fb44c0807b059a255c01881eb041508665f68eec809f008456680410126002c02740618042006456680930082002c01687db06421e4c28f830500c106660ac83db00fd05661a281cd017e2a040c686731d0102fe1ed83e30439013e4c9898312e20d141ed8a8103e6013a030cfbf182a081400780830b16005400f8877068a073479f818d0c060a02020c0210082018400c8a2300422a94005802d20a50186010802d003201840cc831108320bcc79a8f5b06f6145c0a485ea80c30064010819902b2018473f86370f8e28e2030c02102b21d0c38a8061003200b405f8ff100d6169410c40bf95be162c7df800f00221ddc0e68f3f10ee189405f8c0884333ce487a8a7282b30064010819902b21f6c6578e6c83331e4c3ca84931e721f0c637415980320c5401080610fb601042c5802d206e3efc050c625171101860168019001601843a18aa50409018600c802d00160c5410280418a3a438a010c04100420184005801915a21f842ec80a10c0a1764005801915a21f84050840f0431018603080210082002c2ec8159054a006405b800b136e26cc6338983033226c4005897105d21f8457a8cc90e8e1b043c7895d1fbe293c2c481c50bce4624335419980162fdc4c14159854a0282030c00b004201042ec801902b21814204802d0032273c03089d30fc21f5c3ec873f123605248b641598812319c4b880f1014225743f08a0d0fb104a619f8978822f0a0c57e41118fde1fd457e883504760ea407ac13706f9021e184830b07523e4a020c0210082021c16440418042021c00585d9124223bc4db89b31326260c6338040810f021c3cf83110042) (ReplayFast.packedGroup 6 0x3f6c008800f03023e640058d3f03fe007c2c981f306f622642f283a1171e1e3c184808f195107ce0ba801501063ecc0f881f317fe046c7ed8011001e002c69f88771f12037c2938be681970054065417582363f6c008800f002a020c0ba889906f60f8c1f2811b1fb60dec008800f03020054041834f001634fc2c98877003e1e3c317863114a6279c3f8822d81be3eb20bac11b1fb600440078181002a020c0ba88cf07b2296c4698b5b07421e7c196833706c61144823417582363f6c0058d3f0b260f6400a808303fe0044007801f14b6234c0ba8899224a0e9c588832d06720d8c2f281811f6a09a48d4878e82eb0054041811b1fb60dec1f183e5002a020c08d8fdb06f60d140058d3f0022003c43b801f14a6307c43b8181076a27bc30085ff060e09a457e411b8f6a005404191870f6e046c008800f10ee007c52d88d315821eec46b8fd707b20fac1f4832d21d60d8c0908fb5163a2a7438f81a3005a307c6b2862118de22342bd8f390549046e48d871501061ed4008800f10ee007c52d88d3230e2b043dd8fd711ae0f641f583370f22048405d871f04b2444a00ac011001e005419f811b11ad005600a81750566464a0bac2b31fb6046c7df82e118d6004400782c711123dfc43b8029003e234c0ba808705aa1c0c021891b0e6608b43058c1f038a0c1c1dd8e9c82eb0acc38f8fda802b046c7df82e1001e00440148a5b11a63ed400a8365073e0c1c18481c5016208a4225811e82370acc7ed8011001e29ec6fb40158022003c08d88cf002a3ed41b282c711120acc7ed802911a60b2c16189f311320e5416482511cda044c0ba42c385663f6c00780111f6a0d9416582c282370acc7ed8a7b05663f6c008800f1bee3efc46180151f6a0d94008800f0052234c1ca811b04a20b26167826f0451046e008800f002a0b1c444839504960044007911302423cea00acfb506ca003c00882c711120acc7ed8877003e1e641658df719820b247df8143002a310c09087b70c0a1c5438f80bb11ba021c08d802c802b004400788cf0e0600541668b6f00590b364fb87b285970acc53d8fda85931e6c0078011058e222409085e8858f0acc7ed8011001e1eec3db83d91bee3efc563889901de3ed41b285f5119e0f14161cacf1ed90ace16182ab1f86296c46980771f7e002c69f82c714b6002c69f8011001e16ac2e882b28587296c46980771f7e002c69f81ff0022003c43b8029003e0b247da836503020cfc16180b106160c240e28267024208a45f38bc914a6111422984c901be28c43ec8ca916910b0e15582c31f850b267df800b01de34fa163c0ef1f690b0e52d800b1a7e004400781ab157e0ace2f888dc8557002c152cbcf1a7d06760c0878e82cb103c19640cb869e020a02bc4ab005e00a402b867f033a1bec27e87970ba2032c2e1405782ca1e5c255802f00de00a470d85c30ba2015c2c284fb0ca2032e76b87b280af015c065416589560a9402b80590e0a15bc0b242a580de01ac03684ab002a00bc43b80290b0a233427d85d10d063ed408992191a7e14845f38bc914a6132406980d70a023b7c01686f10cd24454705429f80de01ac0368f2b095619fc71e8b1d00590a6e0088fd7001e235c31b8a5b11a61eec3db83d90e2a0cdc141871f010e1ba435b8daf1c7a19a434081dc852334fc2c98fdb06de1a44007801110ee007c3db85f314f21eec5e48be7052e05f44f388530c4a13243c7850b012a3492141c7910dea2f0a140c5950e0d0966043802d02363312124ca9511a908fe0058973132a26fc4de8739097508ee68489d684731314102c00b040908ae60785a72321088e67b89d6843b26ec4e086cb137908664d584911391082e4b983e7132908162c58c6283fb07dc26e41df9dfe24bc1cb41c78dae408a0cec6fb2079066640f89c10be226da0c6c18f024105d6118822f059e32aa0b2c05b14da3162084c49b00221334084415986ca00ec0fe823082431864005861c822b06ac40b41138016010a084c57d09f502ce1aa82e7016503be2c98b7681c7189c5c440b782ee05d418d40a583361d5c58a409d869e2672043c01121cd02063a28cbc80f7216c120404f8da21b4c40640418f3e10643eb403d96ea0762016c01101c5008e61d875a8043162c19f8dd70c0e180c0e68f3f142100660d48b90801701040108691001600b400c85d9009e008c3a1807b1e6a1f4c01e840f0fd61a4c64e879705561b04040860521fd02064db8935120626744c689c90c4a0d3c17183a1013900f6010804100461d0c016807b1e6a147401e863717762f6435f403d804201040278023003200f4016874300f63cd43e98443088e1f8404086050016260c4b889b105d218943c7858913e9020600c80b7005a1d0c03d8f3507b2147400589b7131a25ec174912f12ce02044e4863717761afc4658089045502064bd89d30136071a03dc51d0f2232d201ecce5199a3cd2011c00b009e0104010802d0032008c01e879f00f6103c03f87db0e2a020405b8605131a246c4e980870c6235a433b896703c62c145d340878c0e0b8c0b88903126a18fc3018b05235630cc4a88a6f06aa02f47938b95090e021c1d481c518fe3792040c921136e260c10289b50c163a8c56f883102e223bc2ec82e3075a2c148d58c33128e0d547728a4f0fde04dc0db837c80f7)) (q (ReplayFast.packedGroup 6 0x2c4199406d82860bcc14f800f082e0e74358813d1ff201b21b4c34f07ce0b845f78f1508623e640cd8df286bb162c53c43438f6619ac1cf861a867b0b7c171898b05c225e455087df13aa239409584031e220f1417382e50f1a23fc3d9833d0d221bdc4fb8cdd049a04ec09f89bf00d6003c23085490fea221c2ef883f0a150cf63608235229e46f20b2c32f0ba226d41a1816512f20cbc2e889b51d02426479f833f09aa109c07b81cd0992275449888ff05c2181c6c883f7183e10e44468d651fd9059619785d1136a2e04067833d21320d840b2835d13aa3a0458e89cd06d2262c1e288e513f2322c0d582cc86d335dc69d435d936a0d0e005835c82cb0d8419785d1136a2e04067833d06860da43ef840f0f3e059469487d486d30d9c4ea8b1d14f6273419689f7117d0d9e3c887991fb10d0e19e832f0ba226d41a1835d8be226fa1a1c00b1b8e050c472433d865e17448ee4335868e046c6c28b3701c21e243c5912d1a9631ac40c433383563f32197c9a920e203dc49888ff179e26fc00589d515da370c2e787890b2e2a7433d87bb005a28c40be8c128653002477943278662049c0928183019206ba192c5f113690c8e44085f7008d0c860d08620863f05b46e843158736281c12842f98e861d1400742f7917626ca13bc59312e503ae2c989c2815f02bc03540e785c6263a015c0eb005502b633f90c0802f348468f8339015a039c4af827712ae00043cf840f0bea259c5e5801705ed09de073895f1a42347c179840304ee3c4417c42778672347c690840301ce257c13b8d211a3e100c0738339062909de1508276862b257c16cc1f904ef2a7c19640e786aa24f46908d1f0672002c0008957080609dc0738aa305b20cb213bc00b1a3e348400089570806176405683151fca050c18f827712c6002c58e8968863f100c179890d150a3184385896712c6258431389d8862b002c690800112ae0e7c77483c512ce38dc3d383150a2601aa18dc1130cc50c56360859d0016179c2f688c70c3a156c2b3838b0a8e1aec25689630d96258213bca9523dd02b619c8d1f1a420d5449e80ad001635d44b440ad92be02b43ca82f312ae000413b82f98bea259a13bc2f90fbe2f2c3ea8567024206a413b40ad92be0be42fa8967062a00044ab83c501590c563ef879f179630cc182c2cf0fa902b64af896511ca0a640ca8f0b155602b404f85f112b62bac4ae42d9854207e214cc2f308aa0a64136839485330bcc16c8299072909de22e8459055e0be413b82d9064a3d9418289690f3e1f52182c2f912ca006c4ab82f3078a0cbc4b3917d0e3e3eec4b142f9881e100c4b4801b12ad0bde25d873f031a2f82175c3dd07be0e8c1d242dd83220482169c5e1059f159c090429d88b2117c14e82d885970bdc03542c98ac6063c00742c786c63fca161c2f7094a01aa159c73b0e7a003a0c0c0bd06aa1b6415985b308fe1e340c042b3817a0d54068864501660c3c0b08f2085571c842a6875a854b1fc42458a0e810f1a1404342a386be2a4214fc4151f29031e063806a85370b8419e4291960a288c035426b8e6a0fcc3dc42598b42167c03541f38a22003a0e4cbd9054606c6203800e80df1694036c5a300d701ac037806d001d067629d86b6827b04f42f6419793de275a0b7cc6902dd06060b089f0810f065c22d40839a4e265a02bc1cf00060344183815d1c7d010e4cf800b132900be3f88e07036100b63db82970f7500a63418e5c803f10840074015932a3a9c4af401186160c1c0ae826b10d5003e00780572325003e008800f003e00a400a808300ae3f6c1f088990e5200b4017829b0522229a017c8d30022003c00f88d700520f6452d80150106015c7ed83e111323f5c19b87910e5200b438a871f010e478462990451e4604848b6402980ae3f7200fc0150106015c5608fda802b015c7ed802900ae3f6c3dd8011001e007c46e80152432015c7ed887714b6234c3db8735005e235c80c8fb5017a31245c0858b070242ac740402f80ae3f6c3db87350022003c00f88dd10ee2e0418980f28053005490c8011001e067200fc02f05c2005490c80571fb600bc1a380290022003c43b801f0f1e44bc1fb8c43225a2a7440c402f8052005490c80571fb600440078877003e296c46988d7005e06043c88a9d039240647da838103e61e3c3128777053e3f0c5e784c30066222427080431b1907ce3c582e505ce1fd428088190e6a19da0e4c011001e226400a921900ae22147ed41818022003c46b80152432015c7ed8a5b11a606040cec885113106062018fd7066d00be8b9802980ae003c0088593111216542cb8fdb002a486454e8181005a1e2443b8b970f76021c0ce8fc3177200a46f48c431132337446b40298022003c02b85931112010c7ed8877002a48643c48a9d0b2e16543dd819d1f861edc39a8589084e007c03188190a0221d43fa80290ba23ed41ae917100020fea014c02f005213f470d8487114e0724722419d8986205433d817d0a01060602b8b1d1fb5015e0058d3f0b2600440078057114e18940ce40578022003c02b88dd001617c469f41758de218dc737405780ae246c0058b0c823707ac1a386770f160c7418c817d0c5e19f46b48a4501b2037c29387ef1d663a4a02bc011001e015c1558fc2819718b46af401582ea032c00a80830236) (ReplayFast.packedGroup 6 0x25f208cc0eb006a07fc88688c519ba25f204fc9cb0c6e1b0418d823a80db272c0e4823b20f23dec089826302de01b408c84830e1e1e6431c827f04e611fc04f839a82df16747bd86630c4618e431b809f13a236ac2f64119a0f2272c0e4823b0b3a16ec08c89ad0ba205ba131d0791396072411d859d0b7604644d685d1022627541378e5d00da120c0b7c53f0b3a350c7bd4119939641e40e4823b0b3a16ec7bd89d70c12182c30287e501d6109c4ea89390af22d3c229828b0e2a09bc0b780590f4e0e7c1318c73101a07fc10d84990066254c08e8119053905be4ea89cb092e01b454a816e892f272c08984838cc6458438741c98fca03ac4ea823b20f2129425684ab135a114c0e4826f8c6e30c20e4c715186205be4eb8b4f055e167403690b10d72201413781c900b623240528aab032a05ba075c99f01d6065c24180eb13ae275485d89d70daa272c31b89ad20f2275c36a89cb09171b0472e81130475120e07589d7133e275424189cb09161b0436d86dd217618dc26a89d712720d3c1da823b092e07141878307200e02c4173880d20f21814412859d0937030462f85be892f42c411d448b81d64332241c0eb16422752240c62b1f8911962b882418e3622c2075c241131e267c3f4910d202e039c1d0846513722bfc18480eb01621ebc6c08c37139612047bd906d090e3eba240ce97138503ae4e882410fd2443480b80e708ca26e44c7899f0742275424089cb1656189c18484870f1e02c47bd80ea890307fc31f902f138627441d08907186213642cd859900a229c47d087ec88cb07fc4c7899f074227544838aff061202e423289cb090236044e88c3109b201446d691288903272c0da8edf1b022742232c99f131e377c6ec8aff0742275449c8907071a073c3018dbb15fa1fbc7988ecd081619d42638df284831fa4120434b8f320b7c515424186de267c4ea8939120e39fc4e584930f561ebc4e886c104fe0e7c76a86271c9e14942a290170c922cac0eb81cf090226e424182e7048217dc0d089c31ef62ab462b8e670ba22aac4d642418c4e2044406885b0fea11941a586a50e3a0902241ca691fd1120630385b11dc6230209ec06f02da04f428f80ae88ff09648af809f1e36148a13dc27b02da016a23cc9bd0bf626ca239c8cb00ea36ba237c6371db21bc470586631b5e12a424f80751196116a22fc2cb0f390d5e2438e62820b068c1ab810488b71ae435e85610a41114e5a889d481af035c06989e888a3271438b89c6889726542fa899c888f1c5c4d3444593a61c5c4e7443d891a192a21dc43b140e17a42f6855f001d10ee0a48a2488670eec72f8ef4884b1e6c2dd4423a0521cc43db44219cce077a130c75b0ec609841458c72882b002c4cf44118182000c738440d894a19a2034c0590e0a01a218ac6670cd618e438586ff078601ac18a440b8e46337a1ffc2f322ee365a05ec949017a26ba1f6cc4301750e062c98380852b19ec14a867487c70fac8b143a788160ffc3d183e320de088c1d387a30c16088c8e8906f23ee0fb41ff83e3080f0cac3dd4125818a04921ffc40b0f46088c26a906f080e334c3a8860b09b600b43db8d4107fe41ec78c86e11d5e1882205c7a3001617d410e44078dbe1b444e243ff87fe2714370915a87ff1b4c365914c87db1b2c370892d071d0f8e4d386cb13490f56205840d001d004e830818700250f4e3c88d5a87a32bf40e381d70c9d0ebe048846e875312443c4864b15c6075c0e78dad0a722bf21d3c73314c90e961708d5c874705f43dd4393979e2602152c1cf054a3baa011cd4b00450e46207835f08ad0e3e30491c6871b1b641d881d71ded0e260d18a88854b1e243c683ae82731a6c3248647039e0a92015c02b027202ba1c2d1f71e0d07962ca81e485eb1e2c89642ab8c4a0aaa124c00b0491062e0058b8a8313062c0c4429f828a47e209fc2f3053d01ae09f806a827304e40354145828a01aa061c0c300d50316062806a8297052c035409f813e01aa0a7c2f500d502a6054806a8117022c03540138026053a03bc6f1070a254403689c10b261ba44e98935120637bc0a986c100ee1fac4ce814106b617cc8da8a5317922ddc06b897b17da1e7c5d1875c80ef1bc403686e9070a25444e0859313a637bc0a986c10c6e46d45f38bc923022ddc25c80cf01ae25ec3cf840f01020d542f889b700ee259c5a3890305be0bcc4c68d870f1e19b46f240778956103c3cf835f04b21a0c03b82a30662199c17a8cc10422473c24243858de201b44e08593230206641bdc5d106eb12ac12c85ba810301d4038812101010dce01d89e086e303845c0436b938626fc8a889a286d30b2c5594333937e2e5c4e142dd9e7a1eda148d1f313ad05064ce81a312a101b637886e900da1b040a08291001646ca148c00b19922e5c4c74141a1ee274a052c14100d501b603682911bde1b043d38143001602940c890cf0c3902961cf8399072e1ac4468406d8de21ba41488def0286274c03689b70b3a17b478d851f0d620b2c16e839c80db24d4481800b13ae0da4036897b067e2fbc301833307ce0ec45628f151b7602944f34333926a0dbc0a9899d0666099c435433392f60cfc170914b06660c2a036c14300d90da60a1836912f601b6867806c86d324d4481800b13ae0b8419f83691e4e26744a883090667))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ee20e839702760b3212fc24b028a04ec28a805a84930cdc1988363117d08ee16a8365121d05ee035805a82df053c24e842482ab12742dd41199f9e0af207ad091015d028e001898e81330264124863b02961e6435a85171dd20e6a04cc0990232092428b851d1dd205bc00740998596147c124405d8a3e0b2a001c1c90002182c0ff80a31a820eb417185f5199209a429c87fb04de20dc3c7809900ba000c0db86528133028c8a190a1036e177402ec0a3199209a41d685391a82204442d880d108a1fec41b82e303b22ce41218099026e01740bd8468817f1fec406826f106e1fd43c78599026d028e17183ad061a304405f8d41199214e40af80a30c7e03d411d87fb1f7220dc41383550f1e1a641bb837d02f6023c0aa81368477181417183ad061a332412f837d011e396c0bd815f18220d540608821106217d409b40f585c60eb4186815f199230446a085ad012203d412f8e5b06fa05ec2ee8137106a209411d40f5812216b40af85390ff6209c11d40a385c60eb4186815f1822028c2d6809101ea08ee1aa80c081eb0eb46648539039235041718821104e20c43fd8eef04be396c4e5837d07ea177409b40a3875a30441aa82e30f1e33241d38691075a0c340af8539017e07246a080f511ee272c7dc825f1cb60df404786310c5e1fdc3fc8837104e216c05181558bf6030207ac3ad02be332429c8d4105c63bbc77587fb102220dc413885b0822090c2fd8260817f35041d682e31992324c7c08539017e16a407a860102aa304418687fb1022209c42d845282ab03d41d681c919263e0466485391a821804408885b06f2177442382e30f1e156411d40f58392156407a8cc90daa0eb47c08c9302a902fe13981c919921b547c083ad192603d405f89b9110a05561f9815522ba0de40db8f9110ad0fce66486d5075a14e47c08c931a820b8c3fd881104de20dc423885b0f1e07641bc809907e502fe07a8cc90daa0eb429c8f8119263504171860f017e2044418881d108e0de4130830906a6076400183f3836e42da130c60f19920b8c2d680b90f1e04dc0bd826081eb0eb40e48cc90a723e046498d4105c63044186835502be1fec408880d106e209c42d84110b5a02e43c782610146241c7b840a387e60fd405180f484c3450c8508261014509ce1d681c9199214e47c08c931a820b8c2fd8601137223bc3fd8811101a209c42d888504e63044186845386aa1042139c601199214e46a082e304e6114a234cecb2285119e4df85fb13690de61d682e306f245741478eca88a709bc3c743298c6e450214ec6811fbd0a2e2af8daf0cd1098e34082d506be08ca0e4c263001635041d687a305c633243608199199e07242fa860b05161b1402789bf104a0a741848a59063702c42d485891fd20244255849a853b002c1a9833f069e0d5400b89730896252434082d5081e3f7c64a80190e8234fa145c00b0bea182c0e48263199e1e8c0cc8cc90d8226f431b828b053a0d4c19f834f002e25cc2258029081e1e7c4d18c970fa90a7631b83ad199214e43608d4105c6293c1848a2904d2024425684a515fa116c418865e8517098c00583ad199e17d44de86370c161e8c0cc85a9199214e43608d4105c61e3c1458a4f061228a4219826f090e12ac408880d1f72268c42d88250af23684208428b801626f431b87a303320d4c00b802904ff2bb44d142738bba36a40db915c839317d43d1800b075a06642d48263199e332429c86c11a82182c0e48353069e0d5400b844b0fc226fc64986dd137a283c40686371002086c0148035134615e424c41c98016182c3d183ad0332098c66785a9199214e43608d4105c6293c18482691022203457e885b104a20c40e487e1137e324c4de84110c6e3b9451484ad094a197c22d41c98c160eb466485391a82293c1348afd106220344128811108e0b8c18488f30f46066466785a908961fac5ba875103b23ee452c858901223fa406084ab0392268a131c00b1a820eb43d182e304e628243058cc91dde2ce429c8605141e2044406885f10b6209413187e108960d3c184834d0821098e00582730c7e17d466483a70e720eb440f86c105c609fc14583d9228608d435c879104c50a2e00587d50fb21e4c3cf855f12e636bc19f8fe884ff1aec35b82350f222e941bb427399921b542fa89be84df09a47e5823a84c71f4c3ea83d90322450c09082350abe1aea130c05d026d08ee3208ec6844b119c23441c994b207243fa84670b5d07266e0880c82df0524510409f8bee034c1c240458c92191c04f8dc513aa15e44d68153008a121c48385f70c0e270c4dc8f7b155a174445e81cf1d1a022c194409f8c8e14d44ea86470c9203ac2138939120e07540e781d704c22bf404f89b9118236b46bf409f8af205ba036d07913aa03ac03689d70daa109c49c809f135a15e43058625206637847e08260813f01b44eb89d50c1624e436a85a909aa027c0eb86250c8e14d426a816f8b5224e4846409f8c92193c3d386290c1618241dd822480db275c4e5806d2176027c83c8637091504662028a8b0a2e2f1a04fc06d13ae1e9403689d72176272c31b86c1047642c483c81c513ae01b485d89d5135a08ec4e580eb013e15e424384e50dba1b6c49c84a5095a05bc08c91d7100105be0e2803312d2076c02d8355149e2314052898f239a) (ReplayFast.packedGroup 6 0x308207ec0fd0ba218d207ec5d7127e03f44aa82c3001625cc31b863b12ea022c5f3838114a617dc264864d159a25b478781a31aca062a161c00b127e25cc5e48be70702294c2fb80d309921934566896d1e1e068c6b282c312ea062e1a587b316ae0e7c0c589788697189436086eb148e25e43f983848587194c01442b785860d2a104c62515260a542de40fd8ca225d407e86370dd240f431a40fd801625cc328897512f218d431b81ff0ba212ac49f8d0f07022f245f385f701a6194c33481c514a613241f9820704120ac415b80fd0cab134431046538de21932328c1ff001625cc32889790ca62b344b689df0c6a174449f8d830346383c1c085f7073e18843d986c116e60a5c1c684d08ca7002c32689728ca3002c4b9864d0e061f74249896d14fa25aa326c5f512f518d6005827723810c163cf830515a118ce6d887b08707107420d800f0e7e1bac3198a350abe0e0c35d46338dd61e4435c838387061eb205bc3e5016e10c230fc8c5060e3bd41728ecd03ea19da30ec755081618662178177086d184e1a282e106123e645ff8ca508d2023449243438b8602c41a1460d810a05e4007445988aa1dd422c44e7976239945234475884216fa209c1db1c450f362cb830c875712dc443436b898e209a1b3c8bd19fd05a60b481b2868f05141cb432fa05200b42594105950e1264905403380660412109c63908ea198a0c5c527086d03765b286ba8033104c00c40999832398429a849501ba21e202ec70301320f1402e8acd20ca1b041b5861302332f3c4d4405d8b3a0b340a18f0300ba0d1a04cc703065e026408c8613129e262c4df87bb153a0d542fb85f305c6139c6eb8213138d046604c832f007e1c0c213818b1cda0b343d981530d8204644c091511315046617181191352253c4e38de9153a0d541358c191bae126424783f4823304641aa9151128904664428ebb1bd229dc24c885d1e5a215408c418b9a7201245358449079a0e7c56687030b3a044c28b8c570c1a0eac0c58a6300022ae41b38f408c272e5c04c43ab87961134224901e81330cbc01f8613159a34e438181130c1a011436087b301320f2c2268449203e4432197cacd0e060cbc5cb89ad17ca2f3c24389c31ef6167406489f701320eac836461582fa1532109cd390e0618dc378860d1cda1a341cf83cd087e112453584ad1cc6071470582130a2a09642e180b1018a3b441968937061d184e56689ad179e270a08ac0c90229183631b86f10cc617be2568a6b1cd917ae3c582e505ce192c0048ef2822b0d9408a45e58c7634022e2c82d093505fe0bf8187024d0c8e1da830f1dea02c432584870b89070638b8c4f1b9e0c8c0e0437380760d8c042800f03ee09d4541805a824b03a41b9408580760d8c042849d2122049213ac22f04ea08c22f1cd1b031a04840c281268bc3102c77e45d58e4a12ca2e3c8f11605170603a8071024116f624d884d03e911f6255847d1c3501e65d880788b6f220c1fa45b588fe227c37345af850e14ea2d6c419243e2a3a2d5c0e5015d107e12c85c0803f107c00f45a78cfe388a2d2c4ab0c6e00a40ba45a38c6e1ada175c38106b6068c293843505d610da2d0c19b0a4d037624c80dd0969164612c87128b0b0bcc2c2800e83a307441dd88c48b0b105c84f42918522431a2c1c33f12ed04f60a480711dfe0e5c84f813d07ad15ce0a483971dfe145c09e805a853f0da414f456f8e4641222b2c6d30da20fd22b0c5df087713e42fb8468868f167421d42f58f160d1c08d82f518d6126a2aed0a30b9907ce3ca879118a6092c8be839708b220240d48d0503e6016a2acc4b507e9155624c83f4817f38746a080be84df350413745539a823ee204fcd41013d153e6a08d34875338746a083a881af38746a080d687a335041e844239c3a3504211440b9c3a350420543ed9c3a35041f643239a820c8a09ccd411c3a04e22a6ce1d1a822af21c7cd411c3a0e3a017ce1d005d0bae70e82ea830338746a08180838f35040e340579a82015a08dce1d1a82046a2a5ce1d1a823c82008cd41002104466a08e1d0221051e6a08e1d028d03ce6a080f28a8b38742c141e59a82079208bce1d1a82045a03cce1d00f1008670e8d410041048e70e8122809f350402744419a821102012cd41004914fe70e8b40870b35041c2453b9a8231ca298cd412099149e70e8d4117d9148e6a08e1d0ae514866a087008a3335045fc45139c3a350460d450f9c3a35045f941d39c3a074a097ce1d1a8204ba285ce1d1e61140670e8d41204113f670e8d411a4913e670e8da889ef350470e8f2489eb350470e88b48583350470e82c085eb387417a44f39a82149a278ce1d1c0d13be70e8dac89db35046dd44eb9c3a35046f944e99c3a350472c44e79a8238746b044dd9c3a350471544399c3a10e2268ce1d1d11133670e87f88013387400444c79c3a1fda262ce1d0fe112de70e87f4896b38743f744b39c3a35044f3449b9c3a350440c44999a82387460f44979c3a35043fe448b9c3a350440740639c3a350403144839a821fea23fcd411021011e6a0804688d3350440644539a82283a1facd4115f90fce6a08500875b387465443799c3a350463e40bb9a82387405d43359a8228c2186cd4113d50af66a08e1d09860cd2139cbcf135501164e586250089098603780a5015d)) (q (ReplayFast.packedGroup 6 0x26fc2b286c1076a2ce44dd862d103e0d3c0e2817305ca0b9c0ec84b51eaa169c4d184bd0cea2f1439582010c3212ca0b9c9bb103e01044ca83b5069e1e3c18d8308828b26ec40f8041132a0ed41a782e120260c6c3c740bb81761eda05fc4d10a9e188204dc2cb072e0e540a2824d1a7d01ee04d8020808302fc4de804113822b3403d40bf817e26ec31280411382109c38189bf0e2e072205fc04113822b6403dc27d1385010605f807b0082270c3058a9d02e626ec3048eef071e114c78c888f0f7605f47f7418f8d6e2d943c0417380f626fc30289af008205cc4d189c3153a0dbc21387bb0f6e2054261829704fe05f42a68789062e19ea0b9c9c30cfe12ac71e8087963a26f2020c18f0f12162403d8041010e18144d7817303e626f411e89bd0f46268c2e88e1b137608745b481b5183105ce2cb8595062225240b987591ce647540f581f1047f0c3429f87ff1c8d07ce03d89bf0e722d7c3c891e10c0a26bc0c7858900820b8420487e1010e023c4d18441090e3fa42dd85c3073e04740f9418f80f601041708311137e18144d78a59137a2d7c39c879104fe172c8f08ccb011f17440aa4041937e1f842138973047e12ec0208691086901ee40f807b050e1c7c4e1808f0f1a0b844b9879f16f20a8a047c08700f607fc143860b1f02023c18487a7060e182436a826f08d226ec3c788250635023e30587230f4a021c7c081ff031e109c0478609137614ec31b8b4f13461a0c25585911d2a199a143c07b03fe063c213828f1b963e04305808708d214ec1438ecf051219dc3dc878b0c5e270c18c84b712e6022c179879f19b10a3e3ae81ed0d821b544d189bb0c6e00a20c7c427137a3b7c38b86091f763e0430585ae80f70dbc4af830303ce07a40c789bd0e2e182436282ad1176182c23f807a831f0c0c0f1836f12be0a3c4b982e905e6100c3db89c30f3e0b3c19b818f15a10c0e1b7895f051e25cc1798edf137a09641748c0913762acc3cf87b713850ba64b984030e2a1c7c4e1879f0faa0b3e3cf82f3010207e45838c3906c216b2147c087084e0b8484981eb112e074418c831d137a26ec0be863706f2320c5c9862f1932140436086db08d212dc045808d094a4402047c08f18310a1604684c484fb1c0c5cb89be83cb07943c7418f831e0c1212fc4ef0f1e041e173854b020e16ca081c1031811055612c8155051d090650982411fb1090e3418412848303141b6423d902a130c3168dc3156a19ec395833483fb00544ca41c99f0e3afc3618b2b0d3a1d741558e6110da14a20bdd1fb08b504b6126824b04be003c288812d02f506c62db8508833b150c0ce4185880a06c20b9c9731292332c50c8b76824b189426d838e810f0ce41a78353067e0d544af8949103e25cc4ca817309aa17440928185137e021434189bb010e1b5460c9033036b075c29040858ba20454092818500760dcc042859f09a644aa0c2c5d10d0a1832092c1a9024905ce4d18973132a000c4c28173137e06144e187bb153a20540168614830b0bcc201879f0fc22a446198f5682e70bcc20189a30ea22f946568333090e26f43cf81fd152230cc0078259212217947db41578c920c0c3d341378e3e26fa05fc0031309023e1da86250c9218941dd83bd1cc2023c5a78520811f378429d8fc10a41021e3128375137500f61ca839d0792004a00ac2e30742005404783dd07be0d3c184803d085a0ae409b403d817e023c1ee83df15fe0d3c17183a10612005421b8157034600f44af821f09a21d8460382e3043e0d3c1d083090e2e187439088231092144c208403d886e055c31f81ff007a09a412d875d06fa021c205403d89a21d843b1861d1066210c01e40bf811e0f741ef834f05c60e841848aff002a26ec6e681cf03ae04dc0ab842d09a21d8c0e386d70c8220743c786c30486024405f413782be1952047c3a1069e10c4171830902ae005473d842f1f322bfc1bb8b8f036e05cc047828510b204dc41a8837108a120c24581d90ada090200ac9bf06de0052043c08f1c8500564c280870006270455d80151385021e1d0897307b60ba41a284270ea22bfc6148f99085e07140f181b504023d1c157895f057e021c42e853f04fd005621389850fba1d443cf823d0a8a1f5439c873f059e26f40c681850c5a0b8c1a783a115f207244d7878f0986132c57f83090b12268c058815f0c6625242e8827d1d1e0052319c1a31bb61fcc6b283dd03a51516213801f07b21f744c282e3069e0e847a78aff1f3210bc15786330d821bec37589bb137a151467084658a6a0fd211ec79f05f61ec400f41c98f3e0c441a782e307420c246ef81c91c6a173c23287d507b2007c65283770a9208f401244658e2a280a0e4c7dd0392270221acf5f059d0d2e4dd86291d1a192a175c3650186047a147c2590b7616fc25380c700b509de360870b0bea1aa406481ab1f9a25ca07ec0fd0c6a17440c5c9770316002c13b89730c9a25e449f800b12e60e044bb87b506961f7c4b68f0f034617dc2f98c3d0c42149c1758435086e0e7c3d986c108c61c7414788ba88c7018c816434b92f2002c4b98be7179213544bb85a906961e3c328897522222db423281b91656118c04c46519cfe30821a5c62d12ed062e0058277069625ec3ee818b0f1e189c76989748697002c2fa897285870994229418b9cf2) (ReplayFast.packedGroup 6 0x374a147c79f05e6106419b81e3139e1c54538428981d20922143c2cb068d040e38a879f02050a0e35c812d0d6d08de198833703f20a8c59682150f021faa0f7c79f1c2905063a88951133a0d6c005800d0b2605042fb85f30702172c61e8be70c42034c57684c9008215ec3f9888d093212d431881ef046d09fe3a0800e84fb174423e427980160032137d221132d09160d085a0844b17cc2b0421d87da1eda071c9c70b26038a10dc0ef1285082e2f8899283931e640e4420193c616ea0fed09f002601540b3827883e715a400741e5849a07e20e4c63b0d5e01ac1cd41c3953a0cba0dec5070a0a15620dac75103ae073c0ea8d270b1a13e42cc859b10c213142638827036a263c4cf83a11b460c240d181a1018106d63dd87b70e660cbc274897e836307147314173869e21f209dcd9b0dca3d9c0d0889f07d60fa47168062826f359462e83f481770c8458f83f4810f0aec76684370c32068426885e08083114c804403d8e422eaa00ac4991ad500360208995007a270405d89bd010e26ec00a860b0c121eec006902907d20fd454e8498817700f44e08041132a0054048d0290175021e00a87b7007a270440f80150f6a01043f38715026e01a637486370d7240f435b8b6505ad00f60208995069e00f400a9029153a2a34259884900d218940438691012204ec17281cf0386375c122413b802a01044ca809120522a340348625152602d627982e716a90246043869100d201044ca801520522a3454e849b105a1e8c56087b7172e19cc04885bd012f13dc71c40918c4a0d3c17280d1039e2b6c6eb815f1b3d021e043801480d301a44dd400783ea06f40038b1a80d300f44c2801500821eec3db8b1d172e0f641058715137a26fc17986eb0c6e1ae4794812d072e3b5429e805f821a1a04034404f8af60c84308403d808207f2019c19b07fa10c2011c5350929005601989c10082265400a8985069e270c01186910c5a013c02f89bf0e2e1b2436186c713762ea476f81e3016a29642c4846d007a25cc75290931906036c04b809116320c241f283b3085213443b041018c72103206dc34f096a133442083f5109e07641d9861e807b10643cf82f3066e1e7401e863920c23bfc84f8c3f017b170465e40b58082265400a898505be0b9417382e112e610643cf8337007a08d4353855108d60eac284405f8082265400a8e791309013e3488041132a00544c2805f05ce0b840278973137e026e20c879f0fba0bec21a87d480bf01044ca8015130a0d3c73c89bf14b21c5c517804f0aee15c400280910612313c02883b30361013e3168717145e15dc2b88c4f0d3e2ea476f846b0a1206f41d54023806627040208995002a26141a789c3137a013c05389bf0ade008c1ec841b083a10647b38d3f12e615241708b191f663e640f8805f03ca18bc33784b50eb615dc1fa405f812e036c3c784d10cde1d6a011c9c30082265401989c1137a013c011805f07620ecc5b586f113761894323864905fe1e3c11285970c4a19240e78647096a119202fc041132a00544c280a7137e0d3c2b7805f0f1a0b9417385c90b9613cc0cd817d0861017e04d8041132a0d3c18480b5017a26bc05c852313761bc402f40bd808226541a782591cda3fa475089ba816b054c166409b8082265400a8985014e26fc1a7856f0e2a1d0c17c875b0eba026c0b8813b0aee15c4293846109660b7c17983b3061225cc05a8c830989008e4e18041132a00544c28033138226f405389bf009e0d3c2b7839f1daa1494011871505f22dcc5a8875b0eba05c42b882b90a4e12cc24d8f67108621ec42684630c3e0b8464181d91ac6189432382250929008e0208995002a26141e48ed5142e0e7c4e180a7137e0d3c2b780230c461e5c31b863b1376022c32386490556121c05e89af1fd2170c1708301018a25240d18ca5020205f423140bd8c0e148a011c041132a00544c28525073e26fc1a7856f142a1adc11a824d070e0e2c28885150a7a003c0458171017a1e742c48259004617244d784f30992181c17286311f42070c0e58384817b01044ca834f0f261e7c4b982e106123fa405885ab0179029e39c87dd0dd6029a027c9bd006627040208995002a26144e186c1009e26fc39c87dd014f2d641c187d51daa0f243c88a3b1a09013e4e0804f1676029c0278041132a0d3c1838269061200544c289c11daa14945268e3502be11a42da81cf096d029e0208995069e1e2c3c682e505ce3b3402089950b92135c0cd84f280bf01044ca8015130a2a6c02f80a70d6d017e0208995002a26141a7812d151e25cc7cf80f2809f0e7c36087b3138100ce4e180330082265402783b50f4e182430584d5008226541a7827f1b86130c3c4878d0b2e19ec1838fa104d21562027c81f137a09640208995076a00544c2834f134627bc360804f0082265440f89a30c1618244dd8eef008e222c23f886308d2086c1fa834f13de189402f834d1292174419181cf0c8a14fc45b878f028b0b9c25b405f937616a40ea8e4506961252027c63709560adc0148669156607742e387cd050500ce02089950c12182c4f786d308fe218c02788250aca20a440f83b516723ffc31685a9069e00540a28173060e0c3c17380c1034632946d18f550802017c0be803303a505ce02089950c1627bc0278845104a182436984531ffe))) (q (q (ReplayFast.packedGroup 6 0xd544a18d2113b60ce401d801f02261a14006899b0b262e5c4cf85cb0f3e033c10585d102de0c9a00fcd2113b60d3c1aa8943067201d40fb801f019e03a452d807f233a2f24021401f869e34841aa894300760ce400f80731d061744038919d133e002c105800c80e3007c690857f069e0d544a1803b067201cc74185d11326162c74084b909f6121c2d9820b01620bf4006811f0f1e06bc0b1862d219e266200fc0751a42276c0fb88d303c60d3c19c807113363b7c4cc8093003e46744cf800b0f3e0034198859305be0bcc2378082803f276c1ec801f082e045c80b4093869e276c0498b97003e267a038c9db069e01c404e80030126105c4bf4093813a276c001897f05e604f42254075869e34844ed835512860ce403a817901260cb4061800f00e2105c04e800312fd030e19c89db1a420d3c1aa8943012601d401d827500e615fc74185d10186264c2c585c9097213ec243849f095216cc0a7805b041602c4130800c81870d3c1aa89430672348401d822f04ea32aa049c07502f2033c0748a5b00ff15fc5c0807f0ba2264a03ac03b04ea08c416d8eb700ea3f4c0678b810b9e264c25c85d1225501c64ed834f06aa250c0748073067201c4005879f001a024c00f859313323da4198407193b60d3c1aa894301d205c40388d2106220ce480b817b132205342e889930b16030c4cb86250be2003469d897f163a105c4cc83d3028105ee2618a031c721ccc39a85c4818716a43408b1d1332030c564810c81871a0471e86370df603a40fd81a701863b7470840c3893e030c645414d8d0a05e401d85e300fe15ac2bf8621001e0654074818302fe064a03fc03b0d0a01fc27f807309722efc741414185e61bac7d5800f082e05242b990050661045e75591310f7903fe814802d09310166049823701fe024c0a680590e72002c0068691022e18ec5f486b708f617d40058427001a1d44139817b02821a1412341178126053402c8751022e002c006869114a606240bd41178016003402c8093029a109c3a881170282294c0c441178016003402c8093029a109c3a8859314a606241398bc9022e00ec2e880cf0f3e053c1b183268313002c00685930f6a1a4430085ff199e3bbc3128eeb08d20fd404584b71146040e264810315bd05ee52985931392259c2fb85f317ce2f24312835909921e3c04a84f5058205f45d88d9a82a3002c2fa800c81ff002c0068059012603fc2fa898d1a5a272207fcc6102a61b04049814d00b2002c00680ff0bea27244bd8c190b260d14312855d148e1e3c26481b905da12d45e485350626139c1fa40ff801600345f385f50126053421386c10e72374c04080ff03de1dcc3b78059139230643128c01090e48dc27d803b028103fe20c82f30f3e0b242b183370662003c0fc836301fe31a40a0414d8126002c22580590e7212ec005800d0b26045e08b8ccf1391045e312878f05c21932081c2950e6d029e314862b022d01fe342814c80b3040c03f80a700b2093439c86e90c6e1adc0058151083a003c28d855705ae1f0c22f82590331054608180590e721ba431b86b7025a054471e86690d0241ca0a8c10300fe054402c87390dd218dc35b812d001600345f48daf0a7a0b2c0bd855f1f6e030c3c98a9f015d01fe02c87390dd218dc35b812d001610243f0829d00fe41cc14541518206029c005819902a21e543c987390dd2040c31b80a7207a01a42eb87c308e9054639c86e9020618dc0a8903d04b2175c100836882a3040c0538236820718dc39c86e90d6e016400581030cfe19942398e3c820718dc39c86e90d6e2d9402c81030fc22ba2081c7390c6e1ba435b8b6500b20b5c3ee800b001a164c2fa918080b31ba4194401383fa040c009879f05e6106419b81e303f20a8c02c84b10e2a0a3c8688c092195040e3cf82f30832054419b405985e61064009879f06620a8c19b8103042a2cb402c8f5f086a090c09041039e1231448df405985e61064009800b001a374c2fa81031391004e20c82f30f3e07f419b818901da0a840fc81fd05e610643cf8337031203b41508c5104a2016402a826d053e009c11a81e300262cb4151866b09621c5415584ab19010a7e17984190f3e0cdc0fc8b2d03f61e5c31c829f001e1cfc6e982438ab61e020c4c2f308321e7c0fe833703120a841c5909e8313090c15c82f308320e743cf81fd06620cdc0c49195054611247b082cf07fd090e15c82f308320e740b3839f0f3e07f419b81e300260ba415183d709621c5417b824319010bde0058467192611e2174c2b905e610641ce879f03fa0cdc1678189121604846e942cf80ea07e215cc2f308320e740fe801305721e7c1798419066e07e40a8c2a902a10ae60b3870b0f3e0bcc20c833106c60a8c1eb82b904b2090c2eb84748573002c40f42ad8c7211dc33442ab801611e4005800d0bf6119c36282f683fb033c0058bc90019061e54f833680271064179879f03fa0cdc0098c87213d004e0098dd30b82061a11bc00b0331061e3cf82f3083207f4198801303de374c0c3800f0ab60aac1ca8167089212c438582368557004c6e98187001e156c3cf82f3083207f40f78c51046d07f620c82f3001607f400981518b82374a009c41905e60a3c0098151213d004e005801300aa059c61f80ec830f01cc03882ab030e1612155c28f1ebe) (ReplayFast.packedGroup 6 0xba4033839f01620bac07b810b18e20b2402181490b82003c2a482fb06220476005802d06121e341738f1f05d9042e17580f70b76042c08e82fd06221eec1ec832d03c644643db902902f62f5217ec0f701620bee00582f7973a1eec3db802d0e5e0c243c682e105ce25b41f582ed804a172a175c5d71cce0b242dd42e982860b247b1416d82da0b74075416d8fd2124c6b7416782da059c2e18c7100190b6e3d983c91daa399c2dc8ed1027e4454288800f082e064a0aacc711fea1af202ac055078e055202ac2cd00aa055216bcc4706cd0b3e08b816d02ce0b242e142c1963a26620fbc11703ee0b042df421b843625b20fbc11703ee16fa055c0ab12990b260068dbf0299019e0338a850f650b163dd80ea83ef045c0fd81f70b750b0e077897c85432f3c4d240ed9576379c3db409d813a03b41508c508583047c0fd42b9823e0032154c7bb133d0a9e3618044832f088c0cb429f8c4a1c84532413b934e26643da87e90ea204ea14ec61b0cd109fe53581ef0f361e4c1b08331087e0f5469c8a3b0afa198213bc61109062252119c11f0d7906ae0a58177827a18ec35b415b8e4e175201ac33f006904a635b91e1023e016a066c117042a090205fc3f707f21372026c70b03560f0c22c403593b6347c49b80bf006a25e416a8681009a25f413c87e10032033437d864c819b1f8416a8fdf192a09fa026c04d019a347c05f803512f21a044ed82d50f6e1c543c08b650e52168c2c140cd819a02fc01a8979126e276c4bd827723b5033668f80bf006a25e434089db05aa109c73a86fb15921dfa01ac035053e09e432680bf15b2276a01ac04d19620d5468f81ff13b6109c555815b02ee00d205fc23302520a7486480cd009a32c48a4835513b60ce415383d9017d0a9e14e829f8f76432205fc579084e2aac0ca815b02ee115415787630ec21b6436b8727017d0a7606689db02a225ec3ef87ae846703348a489371a3e276c19c82d5046625f402c87e10b06115c204896b1a3a2fdc4bd4233a29201346588937067203344ed8d1f05aa34744bd80030c16109c3048eef07ea20a43dd802d06560fea0acc11f008503368a4815912f2033438189da82b3056402687510d0d05661cf9149046604a40ac89db078a3084312878f009a32c44ed876b00ba32b42c14233a29218940268cb113b6109c68f875105aa033473a8a6b15ce3232066c97b073e276c59c858300061e9c4b580cd0bea1b047748117023e00340a4838b05661aea0f0c4b5038d0566632897a809b0564094804d172e43220acc9371a3e07841bd89db02b21bec8ed415986f6056414e87e323b507864ed8d1f126e056419c868500760b5411991491b9207848b7829e82b308ec34282d50552056214fc29f047600ec16a868504660714153897b148e0e9c54d82b1800625aa14fc23b054e2b3a026c9371a3e00ec4ed8339053e0b54342823b0fc200645698233121632340268fdf06761bec8b7429f84f219344ed812909aa2b648a4828b159a160c8888279052b2db460c81d703810a2e2f8827884bb050c00640c38562035a00bc353002d00e614f828b0b220a540148a6d018e118425586830cce0714058827d04b207fc12e84d506160b7c17082e505ce1314400803901860194155d19701d5097614f828b0b220a540148a6d018e11840a984ab0d06199c0e286c101621e8c2138ad9061e0c2c3c582e305ca0b9c25b8869077e09748cb89d104e61a7a14fc27d0516002c56c829986aa254c5cb894e852b0a2c2c8827d0f221e6431c80c7142629b43d587b3052a0ce449b800b087e0cc214ac28b0b2218e40638a6d0f660e7c34184ab0cd60a3e0e280b1061d0a2e145919700d90a2e0a8828a84fb1a0c01d827c851709e44e7859314b20b84171827592f6004c4c6427398622752136ced5072d080625a820084c3077c0574241829605320a7c14f0481091e3d9831f0b8509168bc84ae848706ac175423782961ecc31c84a31da9084e340814d0296084c02142158c72129433140bd8f3e106405e82590f3902f63cf863921220cc419b836303f20aa405e42018d921b1c1fa41fd822e399c25f41fb808645d400641f79b7e30748c5814c83df174454141b9a13e17040a641af8342066c2aa40bb8e461c84205849910f6008c60c86d90ea602ea0d3c78f0b2609e20d2c62d1e8e40d20ccc62d0e5629920c4c6630cd21a0c478407d8af21d8403e84c1031101f62bc82651dfa138c26f835100fa2aaa0c4c5790c4217cc12240e581ca003a070c0e105e9060e1aa8db7000625420bfc75d0a661d82053c789014d0086170802080af0b9402b41799e6e38920b7cf0d15c9044e2018112813b1e7c04e41638bb2185a006c5ed001905362f4800c8297052c00640a5814a00320a1c143001905260a4800c82831474006413d8a3e003208fc517001901be037800c822f1674006411185c6044208ace3d0629044e1b0829881873cdc1bf409d85e616b2049c34f0719020e34081fa8057053c015407f8ba2045203ac7e115a101ce3418fa680e31a140bc401f8b260b12005c34f003e26445e78c4100160034399841480170d3c00f899106aa276c18884c3102a2f3c576800d0f12165c0058295202e0e8c01240438bce003201ac579034a20ec41e8803006a395c27284390a6a1c8c161401f869e)) (q (ReplayFast.packedGroup 6 0x2aec1c940d781ca008c04786fb001618fc08b87b3073e30dc06b89ad131e44340738aff1bbe07fc34088b9038a3b6416782c913a2016c09581a50332095c1be849b036e3e4206bc0e50046023c37d87b3073e002c1f18abb13022a3440a84c315da31046e187890b2e1ccc298867b004a3e8406b40e58046023c37d800b01ca12ac81e867f0f2e0d0a072c0e5011e002c011811902d218dc37d87bb0f6e1ecc1ec8715073e0f1c76a83c9056e341c08686810b8d046608c8b1d02d104665e789a681ff0b940a240e58046023c37d800b022e057c3d9839f1daa12b42e180b1061e0a740e286390b4e0314175408f804603ac3f48d811cfe1dec1f082c4809f04c47cd403d87ba3b12011c023009e09e42d4800b01ca265c4c382e30742023c02c89c706122bfc6ef8d5f01fe39943f9826904b60f740d1803d06fa122c413813281ff2bfc07f8278801306ec1d68009098a0aec450840b0eba05fc37340ff83762f9c71a83ad09e60f7473d4087898a12d40439128811f013c0728023001609e42d4808e81cb008c027827901fe013c0728625025d039602782790046002c08c80e51d2d0196312806481cb01644c582790b520b9417380e480cb01f4391806481cb2f9c5e485f7179e039208cd06f023204be17181a6823341bc13c8d5d13121d2413c85a90f1a0b9417381190fba1ebc1cf8be7179217dc0d281bd1aa602d208cc989131643a4361871716a20702032c57902ce0a7c03240df83420eba05dc5df1b0e17cc097408f932e261c4e285f70b260b8c57f83a11a760a0418481bb1c6a12d441080c103461fcc09b402384b2008a033c11904f101960d7862080ab172426480bb1e2e066c557402382da013c033800b04f22f2406785930b9239e4011899714a6132402a80df05e61e7c20c8065066e31bc31181e3011e1e3c33b894b05ca1c8c06b40df8b2625d41a08f9f1f12037c28c878e80ab41bc228878f0cee0b7c1a081e30269008e027816d00ce09e45e485930b9213542d48eeb00460154179879f19b2022c52984c9013212d40c9405584f2164c69382e101fa0152011c04f04f2164c7758e790b5241bc3c782df05c20b9c0bc80650c7a118425a88790046191c0c9c5f7038d05e64bb9111052905b6027827900ce17dc73c89c704f2164c2e484d50b523bac31284c90f1e0b9c25a85f307ea075c2f541678dae2d12085cbcf1321019e027806701922692033c04f1cf2019c17980650c4609e42d4859317ce2f242fb8eeb0f1e41c417380c901cb294c26481e1013103265e7827880cf09e42c980a12381013e0728067009e267c80b80e7131e272c0758aff019206d408b40c981ce405c4c7899f07420c24058817315fe03ac0da85a90f4616fc2e8895303462c3c085404f84b2019c02787bb0f6e456406480ff9a5a25fa064c29720522f9c2c98178809f002c03380e5212e1e8c3dd87b722b21c5416e86250dd605dc3d9839f009e2a744bf82e309d234ec6088a4d0b2e073c262404f8f6e1c7c26a85a909b6013c2e880c50b7d013e55d80ff1282223444981a31aca013a033c25902da272c07280c90b262f9c52984c90c4a03ac3a8899f09aa3bac3c782e700ce13144a9888f034617cc7f640c9933e16a43d1806712a6068c0c9897d05e6059c1ec8f4f019232920c9c1a305c203640b98b29021505b60b680e502c61eec3db81930356124c3f4806700aa1bac3d98ed50792129c2c081b305b6170a0d5c2970b262f9c78b866d20f63bac05a4005800a11ac27e41938f761edc14b91c50b262f9c78b81799dd6189405a416d81ca057c60182f314f6059a064c3b10215019e2e881ef0b7e3b54064806682cf057c0b38ed5094e07bc2e18e670371059e0338143072d057e24987e90dd61ecc09d8ed482ab052c2e0909e81cb0964072411198e207ea085cd6504ed03960b680e50222042c4cf901701ce263c4e583a1036a3042085c16d02161bac08880e500161eec8789159040606d438c411181ca0554085899f202e039c4c789d113960e843138ddd1fd21e3c1848281090e165c57f8647039e1b340af811082ab03940b686eb0f6630dc0b383cf04e205542e185bb03f6175c09e80c48217425c072c16d02161bac3d98ed5079204ec0b180e502d32f3c4d640e58f761edc1ec871502f20b2c0b485bf0b86175c6388541241209341c584cf015e15a40724169818a05a20bcc63b0a2a1ada0b4c5d702d2399c45e8ed10b76064c63885412412093426781f28277047c006811d83560524159410b8016042c4cf89d1139626b43138749027617cc5e485931aba370c04a8eeb096e11a41d9815f023904ee08589d10016272c4d687490b520ba4033839f1daa149408e80b10b7e175c07b80571b86057c71a8558823b080c184410b821604ec2df85c30bae121c07b821b06220bb43d9839f054241bc54e811d02f2192a176c4870d820a8483786468437002c5ce91c50c4e192c67086c10f660e7c17b81798602357209dc00b016204ec07b80c900ce0e7c17b8311153a047209dc0b10016042c3dd83d90f6e0a5c0b68e0506de1e8c2eb8e670b76121c0bc82f3072e0e7c76a85250942022c150906f153a192c32381d702760c2434a878d09f905e6005817904362e7400e84230be617dc1fa410b82da0ba4542810b0b860b24760814a8217) (ReplayFast.packedGroup 6 0x7200dc007000a002c4c989b5136209e404980651362024c648827917ce17dc02a84c91b9e11a407f801a8043001400382790be225c464883a4803b34ec4c1401b99221e3a002c021000e02ac0038033004201e400d86eb000a18dc3dd87b707b21c5400e80610be20252030c2f3050609b200ec637015a043434080bc800b002c10585f1136217dc2f980050f1a17742ed8173044a114c02b8389065d00162f985f7157617c44d89029005a1eec1888c91153a070c3c7882308a60b9c00e83b1000a0ad482540338042001c0558021000e17c40434021803601e4003802100c202940008032814b032431b86eb0d02384476c866300de02b4705849f0106050405287b3029a09ec01581208067001c03c801b00420184064800b0dd6263c4bf898300662a344c1860704a61a3c30181cd099219fc259849b01fe3b6422981c50ecd018606f80e500c2267c563896c80c301e400d802101be0394000868119f201844be40e5845644e206fc07900361bac06f801b243601e2010c02101ca265c03c899f000e189426d899306221d4401782a881cb01e400d802101921a443a880070f4603944dc89cb131e002c07381731ac60e8418480b90a46180c6cd40e580f2006c01080c9000e1eec1f0915907d20fac4c1800b0197189426d80d70936032c27540c98dd6047406480df80de04ea064c13f05e63b541cb839b00de105c125800f00b6050412e4021800e03244cf89b9139625f41a282e11f3e0082064c007001603244c9899712da0b843dd83f707f2035e3128a9d054a1e3c27884b28193001c005902901921eec1f483e7153a126c25989750c4a0a9427884eb0f1e032e0eb843d01fd02564c98abb1305006e04a801b000e02ae2f889b8812b006c2f8800714ae1eda043c0c91325006e00d89d11ede021c00d8007136626644e88079012a1bec0058e810996132426189a7151a00cc055849b12c603fc10f84ea810f006c5ce89d0803718b458e80cb010e2c74065801b133e01e404a86fb001607347408b85099226b405589691eaa00cc259849b01fe087c276403396d600ca055c67f0df6035c0378f5f046e04842af800c8037032c04a80791806267c4be82e10df61e840e680ab1d022e1426489ad0a1e19fc1ec806f01be1e7431c814b213e170400d40df8f3231d416540d78df601bc10940cb800e2c744dc40c9958225c204ac007012a26e44e589d1001602ee30380bb0e92189c15284ef0f1e0b9c2a585b30602417a04ac2c1000e01e43a8906f0b1e300c58e8a8d062237fc2c581cd170a180c02fd0290f1e041404a862103460092017c02d0b163c7c5c08e810f1e180c259854d05e20bbc02f8025005e041407c862081772cbc05d40798fd20aac6c080eb233a03ac3db80eb0e3e03ac0038e3105561a444e387330e6a17c48148078817b1bc435c86b711e244cc731400589363bac0b98209000a03fa05dc74907e902ae5b0898e813b26cc31389b080c3263c0308ed8811f0b8469e89270c6208b425b408781ce2be203cc4b310a6126c312858b1dd61e3c05a80ff091a11c4323852d0a19019e0df81f480c71e3c8d68a4880bf162c6e18b811bea120414240238286016a00fc4b30172131200dc06f0481001e011800b000e09e400d805f0956007c3788d810c6e169401481890a06256435c87150f7e0be43a287c71ad207e408d896d00c625fc2c98adf0175007e00d800704f22664316801f0036008c003805f0eda266c4cc80391dbe078c80082f3160e02f41b6405f8036001c08582788037001c3da800b0046006c02f84ab0eda019c37886371cc600a40c481c50d721c5417c817115fe262c4ab82bb16e63bf4103857103d207ac231807880cf008c005800704f2006c02f876d00ce00e4255863f011e0b8c1d08aff061202c420f85d102de365438b8edf0c5a29640288fa10b36021a047c98912ae35cc38b85f7100e0b941738adf0401019e4e680cb1315017e00d80070016017c047827900ce0e4a047c27905c60e4a033c3a1009e00f4184859317ce38d43c7863109e5017e00380230eda019a00dc00b0046017c00d406385e6410c19b401b84b2018c01180071cf2006c01c80230956001c00587b31172386c2e183c905c2174407e88bd0f3e053a031c023000e006c73f87a904b212ac13c8e1b0b861744058809d03160b846b980aa8037008c005801b00bf096402f401b84b2008c0058007003639e43d9839f1daa0adc25685c30b7622e41a180b105c21a3414e80fd0f2218e420c8cbe803739e41b780c90d8226a44d384470c5a28bc2bb805100363b7a02fc6370de21ecc1cf8ed5095a170c058829c80371b04536869f02a60a3440e83f4800f002c0118063133e017c4bf82e3000e264412c84ab1fd20e7c7369096800f2f3c031805f12fe267c0058de9003607fc1718023011e1bec34087b3073e09ac54e8307093612cc0e2884d10a63b643328999220e188c3948b4b07e2001a047c0230fd23604076405f80c6008c73f87e90df6267c3db8b1d0e2a26643d986371daa12b402f40638046023c37d80e500c612ac81e85a70f2e091a031c0e50046023c37d8751001616a406b8119135a263c88680e7074207fc3408309042a022c4938aff009e071476c89d114b206940cc849b00c6209425b886301be072c15f84368233)))) (q (q (q (ReplayFast.packedGroup 6 0xc405a898f047202e426c89d0806302dc0189136807300440048bcf135a02ac018c0490071005600889d512fa00544e880450062004400a89d112fa00244ea8005084e07fc1b28051137209cc7528edf03c601744d68683007608bc11881c5055e2314691875c80bb15e40f6857504ca181c29d4051802a00240088039226d00c6008801513a225f44ea8031008b424c4b440318022254c00a897d001218fc0ff8031137247d414d826704e6320c30181d9108e181c23f403183fe00444a9801513a200d44be800913aa00142138039135a15e41398ea5145e07b413285750d8214ec8328b0f131d005600480110de20054832910c80431c5408d4015802a0024008897d05c200d4002804906ca26e42f88021014e39b2010c6f10f56019c00880490c6e27544d680311c210056004801112fa254c04d89b901de02da004c01113aa272c030801100a226e40048015221a17c403e4015802227544e580511372002401085f100fa039c00a89ad00760114360807d000a0d843d587b3087e029431d909119d50056303801480a300444ea89cb00c200840048011000a017408b807d00a101760088005004200240b18be7179212e4067805d221a0bcc04a81e520310176002805d00fe09fc16640218022254c01089b913aa272c0c08044804300444ea89cb0042018615389d0804300444a983550012272c4ea80050042039c03d811700c2011436087b31172129c53540218042001203dc95306aa17cc2c9838117ce2f243128dd714a2132404f4009802227544e5897d006a00244e890b900f6022c4e589d104b2121c75f86c305c2001421385bb1fd217444d6848f02c2024a03dc011139600244e8803500f6022e05d89b880f700444e5800913a227543618b5d039e00d485c84870e9225f4170825900f622e42e18c471cce22f40a6800d0abe3d6203dc5f308763542004c011139602f400489b913aa25f4170807a802b0ea43c78603002900260048011000a019c08b8051a21a014403f81ef0115002600880ab002225f4170800912d22e6c01a81d5060e057407b85a90b2638d43c78eeb018218a41b54009802227544be8035019226e42c68008819300141b286910022109c6a28bc9019e05a403f85d10076049c22782cc817b00444ea89cb006a254c05e8067131e2c3c4be82e123c60fbc0228147038d01862eb8060817b00441618952812715e41708b510ec631ac7f5853a802300440498b9718da02e600286f100ce18dc7368a6b0796047c62a40a7800a0e7c5358307095206c2018c579014e00c4110835709c902de00280491cda29ac256811f02e9024e5cb8093064902d600288e5028629b483240a9800a0f14472814314da1eca053ce6d014b001453583cb089a08cc08f80891c1608a2049c093232d028600285ef1cc5026e24491f48127004400286f10c6e017425581892405012631b86f1000a00a402e401b8886190a008c005172e006c024833d138e0c4421387a3012625946638001002e07541e28113032a00b43dd8d65151215340088db51e3d024e8cb8b97000a006c024833d138e0594312878f2132164c02e807f00fa024a024d197000a2e5c19e894f138e18943c790990b122e5c4e3862509b60d546eb801b000a01743dd809b14d6012425388b88137165c2c9807d13161ecc58784e90d8204e204ac00508063c42049c1f7011729ac166407d800a100c47282f318de3c44126812d00f9021e1aa894c80fb05240a1814b00de003c4fb805b0c761adc2b3815880f30d544a3402191ca399c00288e5078a096416685c300ba1274035401b9b662e5c4e3801b139a189c4bc8005078a00841708a99139a271c07187b30d8201e42438ce080f3045c00281650b75006e5cb89c700ce164c00d402180422e5c695406780de00141e287b3059a097409e81410d620b2c0c28f10804336cc01a802120ca31b43608b6f138a25dc4a68c4301b214bc6228b770f6e056c56d846d0b2e1312010c035000a0f1401084d50f6e1eec14b87b304b20b34360815303921e843ce82df0e3e34cc3128c1909b6375c4a7853503a50086028802080c3045c2dd81110b7d014602e8004804309642eb8cf520ca16ec16b85be803702844bc4015892237d41e880b90a1500262fe85f905c21e3c05381d70db20c2c2d8864e800f27ec4d64005800e006c3b68004800f001413c80070416001413c85f1000e00140058061003618fc13c87a3136a005401086910de2014418381c51cc63b6403389831bbe249c03c8245040a1a0c69d895d043e022c004407993c6127c38a807d1341019e00d8ed90c6e1bc4002879f05e610643ce82ad01520cdc59688be80a3122400d4021800e00143da8020802b001c002800b00c209e44b88f9f00a20c2405b85f714a603bc71a801480a3006c003800504f218fc0308051091226ca028c9b514b2365438b90930b36014464185f301b5018600282790be2001417182e105be006c13c8007136a25c44c1879f083201844d986f10c6e2f240678249066e0cc41b6820f042e3b62030c00505c2001c4b882e3130610643cf82df04f23b7c0f1818680670b94171878b14a602d424d84630cf621346b68066804326cc11c8a58803b14e42da83b11941006e00d828b0009006e00380050f6a08e40038c910042001400d80590136) (ReplayFast.packedGroup 6 0x1361b28681007e17d43dd811707b2013410a80c50b8502c60a182c880370b2c77482d50d021e1c2fa814b0736281c1cb8f7300360942056c039004e1a040ff84d509560dec71e80ad12a627444be91e30c5a036473982e1063a1e3c14081f10b2e08fa056c039004e00fc3d0868109560b542fa80ad0f3218e408a814b0cae1eec3db83d90e2a0e5c3c085811dd102b612c84ab0d02199c3ce81c505be0c2c0588590807f1a0401f800312d626040568e3d090e1102056caef131d01ae72583f4807f1a042558e3d0006263c4b5821d1311009e01c868106be038c20182f301ca009c2fa803f0f2218e4499814b213d00fe72e80ad0e16050c8e6402781ce0394201835f0d0200fc2eb914504c6009c12c85bb0cb212b42528ee9010601ac1cc40e785e6100c1af8681009a085412c9091018a33ac057866300d612b404140e58d0218dc3748e3d042a12b4041806b2399038e16a86810006263c58e89890c6e1ba471e8215095a397412c8083018e00ac159818e81bf025468040db822e0102002c0050305004e002801281af001425840d1800a1082065c005052103260028c0080db001403640c1800a369205ec005088902ee00281de8173001489340b7800a41e205ac005044502ae00291e88153001411340a7800a0cea052c00523b9028600290a6813f00148c0409d800a45aa04dc00514dd0266002903e809700140254095800a10aa049c005139d022e00287e680fb00144bd407b800a2672033c00512a1019600289b680c300144e9405d800a275a02bc0051355015600289c880a300144b34047800a263201cc005007227240a8803921b200e4023805920de01440d3404985ea1e3a023c005007227242fa80050072272402a90cb132e272c3a88015022e02443d3860b0f6e011c3048abb15821b042a982690e2a261c4ba902b061e05dc02482cb04de02c407a4055800a00e44e489cb002a1edc83d8003130e1eec1ec805384b217d404580491dd20e5c165813d0019011e4e58b310f6d01060458049239900e6002803904f200542d486250082014c4e98f8700ae267403285f717ce164c264878f00aa0b9c6e7804680af0014020805313a6189401c8279002a16a45e48be7179e164c52980cf09921e3c775809905c60b8436b898d12f617ac3cf82a323bd014e0a880388083001401c827900b217d431280528073001401c806d002a16a4754800500da18943048eef0c16049402e840700c100e60028039002a16a402089d7133e000c3058609032e263c2fa8049022e00340a6813d02820b2c02b800f031a06441304057800a275c001898f076a04fc126897d073a0f643094041800a38bc31284db0ea201044ce9029096601f458e85950b2e01ec2624039800a005403386250772000c020898f0c1618241fa8057044619243d381cf0071015e23f88a907ea11a431287510b521a4404985890b26018429f80490116015c8e691d512f9024e3c78a51020603fa020c6250772182426d860b024a3c643dd817d0081022e376813a80831d4431088150081019e00289d71c5e189426d8751163a1eec4e7807d0b12164c2ca859700ce2634024807f12f6310c1868cb7152501fe15c91cc80cf38bc31284db1bd213a426281cf148e192c29b806680fb18943c78eeb05ce00144eb85c91e3e13ca03dc62505ca073c0688173060e291c325815d1b39019e24b849b114203fc6eb86e480c700143c78d3b05c209d2029c12f131a004c1d2897a806f00dc3be4045800a267455d898c80730bfc29f878e806f2d9435b4031850e003a00ac005002a00c44db8151191100c630280150be209e4017c005236900560028031136e000c4c1801500c6002a00ac005006226dc4d8802f1342182c777801500b226e43048453008a00144db8eef0c1618242348003130603c44ae915700a603fc18387a5173d00c60338039005f0014017800b006e26dc00b80f1006100de01b8067800a18144e44037800a00bc0058035002e0d5434282d5006e01643f08391073e372448989511672253201bc02f001600d430280050622109c4eb8625224e0d743dd8d3b1c5e3c7c2a6402f800a00bc4db89b109aa1d4400a805913723bbc304860b08a600dc022c1c3132500de00289b70c161824777845310be11a440180031306109c078895d22ae0a4c7588037153a074a017c00523960a2c0178045000a275c4ce8a8d2052032a017c7510516011400289d70c4a0a94717802f01ae1e3c6eb8f1909de359430383f4805f109c00282e10f1a1e2c03389d70f760d740174067854a1e3c777860f020d018e078801680c316542cb8047808e0fd444084b5092a41d202ece2f09b63bbc3c78eeb1e3e0b8417384f3071e1734104802503aa0d4c0874051800a0d041718013130d01260a18c61023900e602486250072162c7754049800a449c4d582190c4a018a022c2a50c4a00e6777860f156e097c1fa40318006260a00ac005136e0e9c4d8809d1bc2257412a8cc9076a260c07889928023077433540098be203c2002c0050e0600140048ad9001200440028bcb0f3e1f7c20787d505a62b3400240118012001456682d1184241bc0d340098022002400a8031221a02a400880ab00620054008910d05e602544788235000a0f1400480a113a209cc59d88ba8063005400480110072)) (q (ReplayFast.packedGroup 6 0x6c13c4005800201b4002842701ee00340078007001a000403687a1006a17d401c827d022e2e5c4d4816512f2465c2208ab3090e1092007c00100da003c04e8a6700c1003e610800100da00d4158800313161c7c5338c791b963e0405f400d86ca000400682790f3e103c00d801305e624cc7b08c3321220be4007863b0fb6146c35b8021002a03c42fd8076804318ec12c80de803717d402382e30b261e3c5e7862500ae01542f8827d00c90036008800d0036000403685f50f6e1c548a78019000d003600d800100da0c4407b802104fa0032010c0030089006e000806d002a004400185f5215a045c3db91970e2a01fc0a4814b0c7604f404a84850086158c09040198c6e100c1798c530496006437984ad023e06742a3401980464732008c001005d001606087b68003000400580190002001400b8001006a0ce43f0840f00b2004c16a839108ba02640b580a7010600440d68348803300040058005000200d420787e100b2004c19c8355002e0b541c8839f0132029c0088067129a2ce44a5401185aa1f8403a80191b620482002c001006a0c441aa80050022254c00d80411289006e000801b163a021a00dc00106aa019c31b86e9207a181403c4011800a000400b8355001600d40158021003602dc00b835506220044078860500ae02e4576401b800200d40058355002e001401580210ba60ce4018801b00020ce401a800b002e001401083550056174c0188311005a0132018c6e90c6e1a0416a8403031e0acc07481a9058e049c1088664805b0014000803500160d5400b802b00190086000803500160d5400b8005005602dc000803500160014010803f0002005c01a807100160014039802104a200ec1aa802b0d020034179840301e217ec1ca909f1dd20524084814a80431ba431b80170d020b54489803b047601cc1aa802b0062019401685f1004100b603280890be200b2018c355002e00ac00b8681001a03c42fd8021804238f2016c2331c16016c09e909104850036001800c80570c44073837b0056006c008c011009900ae1bd80e70d020b5431b86e91c7a085433284ad212203140ed825901060834127802b0566037401640058002005c1aa800b006a0054025803112a6019c4a586250f76055c1ec800500a60e9a025c04b139601744d6862500062f3c0ab898f01b602d2025c355062201340259083074e41bc0ab404d8082015a025c003062201142fa80da808b2604020c40702f500c63428084805b1ba41598780804f00b413c40018002016413c8027005b024c2c9862d00c5009e0a88000804312a424f814b2399006e051805c8023000c84040078c0a03c2000c007016e1d4401c863f000e00b400380b7000e00440008027007201040508051007e18dc37480310be201f4170912f07b2008400d4041800e00440008605004f00e4032898312ba182c58e8a9d1366009c4b88f851886074401bc4990c120fd2013c5f5004d004600380b70ea200e400380110c7e00b6016860500f62a3454e80b900962b047408b850f6e180c336805e805b01944c990510c162a741da8091151a40a430484990aa620841db826903462d4a013c6370dd2100c0134011800e004407880370c0a012c03e87bb005a0c4c0794037800e004407880390062181401f4031880618dc37485f1004f2b2400dc6b90d6e04a40bb824d02820f0c0184011800e003417180031af20192006c9830c0a011a003c039001a006c008805d133e25a41da860b0bea182408b89ef0d82001c4e88565004e26b42618bc503ce14fc5764027895619fc711828f0b85001e02e899f13de1b04045863f0ea21a4431b80690aa640f438a8433000d004600d800d0072009c160803f2052013454e8a8d091620bc00887bb07ce2c744d384c3012d00463a884ab0cfe2a74546849911362c7431f89ef0c121b0437182570021009e0458ac900d1006e0068039003601744b4910d0c16009c4e886091eaa17d401b89ad01c6130c0cc8bc503c6010424c806a8083130c673881512a6033c80c40278c6e1ba481e89ad179e0af408b804112f9006e213800d000200e40138045003600fa022c00d0002011401c8427004e006c89f404d963a258a022c039001a000421380270bea00de33f84ab1b161e6431c8115029623c40ee83c10735009e4ab87b70f7600b454e852b0c6e1ba481e8981080e0af42a6401b8dd218dc3dd87b707b21c548f0828303ba040468382cb07860e5a006c01b00721a04013805d133e000c1da89ef131e17d436080cd022e085415b814b001a157c090818d032202ec05740278036022c01c8027009a00fc065803700890136013801b011600e402680ad0f4202c43dd82c1012247aa058c6810dd2039410a82ca815b022c34082f3006e1eec16083d913de17d436080cd042a055201bc2f30d0218dc3748e3d01ca199401b8215095a1e4c0ed82b300b6031c015404d8f6e425c38a8068804f006c01c8681095638f40138c02807f2c7404940278d0212ac71e909705e60dec3dd83d901a2164200dc2d500721a0400d805d163a1edc04987150c6e1ba471e8781207a121c2b580570192137a00dc039004e00fc05687a1009a12b425282cb01ca006c2fa870b022e02c2072c2591565013601380ad00721a0471e80e30bea013408b858681c727444d6823d12f9) (ReplayFast.packedGroup 4 0xe400087bb07b20b74179825901a212fa007c311000201b4008801701ee0054002800b001e00e200bc0010f6e18147184015800201b45cb8001008226a2007c5f5022e3942006c1eb02361e3c39080e10639002629b85b4800f0b840044005800e0014033835500720004030800f00a2003413c85f100ca009c5e48be714a60e042c9863700ee027c06984c9095606241f986690d72071438a82071ad2030a009c79f033e004a007c007000a019c1aa8039001a09e42f88065004e164c31b80770052027a006c0070021002623f846908a6211c00481d9016612da004c1f119060c7406a840a800f0544000806d000a001c49b8b97000225e44a78a9d05c203646218b77149a0f3418e400782a200040028299000201b45cb8039000a000400185f51316465c3db860500de01fc0fe8e30800b00140038051002e002403e82e103d644bc18e817d002209e42c98a5300910026002800706c2003413c840f0012009a006c001005e001e002800702a200040368b971a3e00044bc896505c244bc0e88c7907f20fdc54e8036800f0544003400981020b62003c005002e0004036800700122e5c00080a4801317d40008039232e1edc38a8018800f00040368bd7000b003401a8039000a09e40078007001209e413e8bcf00ad003e0a88004800f))) (q (q (ReplayFast.packedGroup 3 0x1c5417c828902e2026c0048122802f000400980610006003c13c801100ca17f4529858d002a001400580390d2218fc3cf83110f6a005c023841901ae1c5417c8171024600743c58ecd0065005e00782790b1a001400582e31a76013c01e8927061218c400f4015801e000405e80ab015219c4031401180060014007800b00720c4413c80010022004c030804707420b8c2c98309004e1e3c31b80771dea013c01e81c50cd2121c255805701922f4c2708a53011a03ec012401382a2003a001c005001e002c01c827900f6000c4bf820b00230964009400f800201b40028d93000201b40088017000201b400780050016) (ReplayFast.packedGroup 2 0x15c0148050800f0014007827900f6001c2fd8992800f003c002807b0002266c00189db1f0225b41708c7904f2249c2ff80390c7e164c5e7800d13222564003827d1285000e007879f04f20004002800b007218fc001801100260184032858d002a1a4431b807714a617f400b83a10762011c20c82f301ae)) (q (ReplayFast.packedGroup 1 0x3c13c80070002004c032807d0b1a0b847cf8a5306e2023c24d4001800a000c4ed8039001e09e4000801300c201f417080270b262f3c03b8637001a) (ReplayFast.packedGroup 0 0x1800513b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307197 : (runProg 6 (evenMask 217) (s2307197,get4 s2307197 0) p2307197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h26 h43 h46 h47 h48 h51 h52 h58 h59 h60 h61 h64 h81 h90 h107 h112 h122 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u60 (R u48 (R u43 Z2229 43) 48) 60)
  have u110 := (R u46 Z2329 46)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2307197 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3352,(R u1 Z10 1),(R u1 Z10 1)⟩,Z952,Z1560,(R u46 Z2339 46)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3641,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,(R u65 Z1684 65),Z2686⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3972,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u26 Z1277 26),Z1851,Z2793⟩,⟨⟨(R u71 Z717 71),Z4078,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1455,Z2049,Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3412,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z993,Z1579,(R (R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64) u176 176)⟩,⟨⟨(R u65 Z402 65),Z3817,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1148 71),Z1724,(R Z2723 u181 181)⟩,⟨⟨Z575,Z3993,Z575,Z575⟩,Z1349,(R Z1900 u69 69),(R u51 Z2812 51)⟩,⟨⟨(R u48 Z755 48),Z4102,(R u48 Z755 48),(R u48 Z755 48)⟩,(R u26 Z1482 26),(R u121 Z2100 121),(R (R (R Z3050 u107 107) u115 115) u124 124)⟩⟩,⟨⟨⟨Z190,Z3488,Z190,Z190⟩,(R Z1025 u5 5),Z1618,Z2548⟩,⟨⟨(R Z443 u2 2),Z3914,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1187,(R u51 Z1752 51),Z2753⟩,⟨⟨Z613,Z4018,Z613,Z613⟩,Z1380,(R u70 Z1944 70),Z2841⟩,⟨⟨(R u1 Z811 1),Z4138,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,(R Z2167 u122 122),Z3243⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3547,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1069 6),Z1640,Z2586⟩,⟨⟨(R u43 Z493 43),Z3950,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 (R u26 Z1220 26) 57),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2771⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4041,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1407,(R u71 Z2000 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R (R Z896 u81 81) u90 90),Z1538,Z2313,Z3299⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3372,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z975 u52 52) u148 148),Z1564,(R u48 (R u46 Z2343 46) 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3668,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1118 7),Z1696,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z556,Z3978,Z556,Z556⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R Z1874 u5 5),Z2800⟩,⟨⟨(R u71 Z726 71),Z4085,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1460,Z2064,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3422,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z998,Z1589,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z409 65),Z3824,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1155 71),Z1731,Z2729⟩,⟨⟨Z579,Z4001,Z579,Z579⟩,Z1365,(R u6 Z1912 6),(R u51 Z2817 51)⟩,⟨⟨Z771,Z4109,Z771,Z771⟩,(R u26 Z1486 26),Z2117,Z3199⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3498,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1034,Z1626,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z460,Z3926,Z460,Z460⟩,Z1194,(R u51 (R u43 Z1760 43) 51),Z2757⟩,⟨⟨Z622,Z4023,Z622,Z622⟩,(R u60 Z1385 60),Z1958,(R Z2854 u115 115)⟩,⟨⟨Z849,Z4151,Z849,Z849⟩,Z1517,(R (R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59) u171 171),Z3247⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3601,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1076 6),(R u1 Z1650 1),(R Z2592 u122 122)⟩,⟨⟨Z506,Z3954,Z506,Z506⟩,(R u57 Z1229 57),Z1833,Z2780⟩,⟨⟨(R u70 Z670 70),Z4047,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1424 u90 90) u124 124),Z2005,Z2890⟩,⟨(R u51 Z905 51),Z1543,(R (R Z2325 u110 110) u125 125),(R (R Z3315 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,Z1569,(R u46 Z2354 46)⟩,⟨⟨(R u1 Z377 1),Z3696,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),Z1707,Z2700⟩,⟨⟨Z561,Z3985,Z561,Z561⟩,Z1322,Z1881,Z2804⟩,⟨⟨(R u71 Z732 71),Z4090,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,(R u57 Z2074 57),(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z141,Z3441,Z141,Z141⟩,Z1002,(R (R Z1610 u64 64) u160 160),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z421,Z3897,Z421,Z421⟩,Z1170,Z1742,Z2736⟩,⟨⟨Z596,Z4007,Z596,Z596⟩,Z1371,(R u46 (R u6 Z1920 6) 46),Z2821⟩,⟨⟨(R Z790 u112 112),Z4116,(R Z790 u112 112),(R Z790 u112 112)⟩,(R u26 Z1492 26),(R u46 Z2135 46),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3506,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1053 u69 69) u81 81),Z1631,Z2568⟩,⟨⟨Z477,Z3938,Z477,Z477⟩,Z1202,(R (R Z1797 u107 107) u115 115),Z2761⟩,⟨⟨(R Z631 u69 69),Z4030,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u26 Z1389 26),(R u7 Z1971 7),Z2859⟩,⟨⟨(R u26 Z856 26),Z4161,(R u26 Z856 26),(R u26 Z856 26)⟩,(R Z1529 u90 90),Z2264,Z3257⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3608,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),(R Z1661 u161 161),(R u51 Z2610 51)⟩,⟨⟨(R Z524 u107 107),Z3958,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u57 Z1235 57),Z1840,Z2784⟩,⟨⟨Z686,Z4066,Z686,Z686⟩,Z1430,(R u48 Z2019 48),Z2898⟩,⟨(R u51 Z913 51),Z1547,(R u48 (R u46 Z2330 46) 48),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3385,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z988,Z1573,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u1 Z386 1),Z3756,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1139 71),(R Z1718 u2 2),Z2707⟩,⟨⟨Z566,Z3989,Z566,Z566⟩,(R (R Z1344 u59 59) u155 155),Z1889,Z2808⟩,⟨⟨(R u48 Z746 48),Z4097,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1478 u125 125),(R u57 Z2081 57),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3469,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1011,Z1614,(R u121 Z2522 121)⟩,⟨⟨(R u26 Z431 26),Z3904,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1178,Z1746,(R Z2748 u125 125)⟩,⟨⟨Z607,Z4013,Z607,Z607⟩,Z1375,(R u46 (R u6 Z1925 6) 46),Z2834⟩,⟨⟨(R u1 Z800 1),Z4122,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1497,Z2158,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3522,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1060 6),Z1636,Z2577⟩,⟨⟨(R u43 Z484 43),Z3944,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1212,Z1803,Z2766⟩,⟨⟨(R u6 Z647 6),Z4035,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u60 Z1393 60),(R u71 Z1991 71),Z2875⟩,⟨(R Z868 u2 2),Z1534,Z2276,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z315,Z3632,Z315,Z315⟩,(R u70 Z1099 70),(R u65 Z1676 65),(R (R (R u51 Z2617 51) u52 52) u179 179)⟩,⟨⟨Z528,Z3966,Z528,Z528⟩,(R (R Z1263 u81 81) u90 90),Z1847,Z2788⟩,⟨⟨(R u7 Z697 7),Z4073,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1451 u61 61) u157 157),(R u48 Z2028 48),Z2903⟩,⟨(R (R Z947 u81 81) u115 115),Z1553,(R u46 Z2334 46),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R u1 Z15 1),(R u1 Z15 1)⟩,Z957,Z1561,(R u48 (R u46 Z2340 46) 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3661,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,(R u65 Z1685 65),Z2689⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3975,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u26 Z1280 26),Z1852,Z2794⟩,⟨⟨(R u71 Z720 71),Z4079,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,(R Z2059 u112 112),Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3413,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z995,Z1581,Z2488⟩,⟨⟨(R u65 Z403 65),Z3818,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1150 71),Z1725,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z576,Z3994,Z576,Z576⟩,Z1350,(R Z1901 u69 69),(R u51 Z2813 51)⟩,⟨⟨(R u48 Z758 48),Z4104,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1483,(R u121 Z2107 121),Z3158⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3489,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1027 u5 5),Z1620,Z2551⟩,⟨⟨Z448,Z3916,Z448,Z448⟩,Z1190,(R u51 (R u43 Z1754 43) 51),Z2754⟩,⟨⟨Z616,Z4019,Z616,Z616⟩,Z1381,(R u70 Z1947 70),Z2846⟩,⟨⟨(R Z814 u145 145),Z4139,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1510,(R (R Z2168 u110 110) u122 122),Z3244⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3550,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1071 6),(R u1 Z1644 1),(R Z2588 u122 122)⟩,⟨⟨Z495,Z3951,Z495,Z495⟩,(R u57 (R u26 Z1223 26) 57),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2776⟩,⟨⟨(R u70 Z661 70),Z4043,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,(R u71 Z2002 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z898,Z1539,Z2317,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z976 u52 52) u148 148),Z1565,(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨Z368,Z3670,Z368,Z368⟩,(R u7 Z1120 7),Z1699,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z557,Z3980,Z557,Z557⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R Z1875 u5 5),Z2801⟩,⟨⟨(R u71 Z727 71),Z4086,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,(R u57 (R u43 Z2067 43) 57),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3424,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z999,Z1590,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z411 65),Z3854,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1156 71),Z1733,Z2730⟩,⟨⟨Z580,Z4002,Z580,Z580⟩,Z1368,(R u46 (R u6 Z1914 6) 46),(R u51 Z2818 51)⟩,⟨⟨Z777,Z4111,Z777,Z777⟩,(R u26 Z1487 26),(R u46 Z2122 46),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3500,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1039,Z1627,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z468 u90 90),Z3930,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1196,(R u51 (R u43 Z1763 43) 51),Z2758⟩,⟨⟨Z625,Z4025,Z625,Z625⟩,(R u26 Z1386 26),(R u7 Z1962 7),(R Z2855 u115 115)⟩,⟨⟨(R u26 Z850 26),Z4152,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1522,(R (R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59) u171 171),Z3254⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3602,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1077 6),(R u1 Z1653 1),(R Z2593 u122 122)⟩,⟨⟨Z512,Z3955,Z512,Z512⟩,(R u57 Z1231 57),Z1836,Z2781⟩,⟨⟨(R u70 Z673 70),Z4063,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1425 u90 90) u124 124),Z2011,Z2891⟩,⟨(R u51 Z907 51),Z1544,(R (R Z2326 u110 110) u125 125),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,Z1570,Z2422⟩,⟨⟨(R u1 Z379 1),Z3742,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),Z1710,Z2701⟩,⟨⟨Z562,Z3986,Z562,Z562⟩,Z1334,Z1883,Z2805⟩,⟨⟨Z735,Z4091,Z735,Z735⟩,Z1471,(R u57 (R u43 Z2076 43) 57),(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z161,Z3443,Z161,Z161⟩,Z1003,(R (R Z1611 u64 64) u160 160),(R u57 Z2505 57)⟩,⟨⟨(R u26 Z424 26),Z3898,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1172,Z1743,Z2738⟩,⟨⟨Z599,Z4008,Z599,Z599⟩,Z1372,(R u6 Z1921 6),(R u51 Z2823 51)⟩,⟨⟨(R Z791 u112 112),Z4118,(R Z791 u112 112),(R Z791 u112 112)⟩,(R u26 Z1493 26),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3517,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1055 u69 69) u81 81),Z1633,Z2570⟩,⟨⟨(R u43 Z478 43),Z3940,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1204,(R (R Z1798 u107 107) u115 115),Z2762⟩,⟨⟨Z633,Z4031,Z633,Z633⟩,(R u60 (R u26 Z1390 26) 60),(R u7 Z1974 7),Z2862⟩,⟨⟨Z858,Z4163,Z858,Z858⟩,(R Z1530 u90 90),(R (R (R Z2270 u107 107) u112 112) u124 124),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3610,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),(R u65 Z1670 65),(R u51 Z2613 51)⟩,⟨⟨(R Z525 u107 107),Z3961,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u121 Z1255 121),Z1841,Z2785⟩,⟨⟨(R u7 Z688 7),Z4068,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1433,(R u48 Z2022 48),Z2899⟩,⟨(R u51 Z916 51),Z1549,(R u48 (R u46 Z2331 46) 48),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3386,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z989,Z1575,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R Z391 u137 137),Z3810,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1142 71),Z1720,Z2712⟩,⟨⟨Z568,Z3990,Z568,Z568⟩,(R (R Z1345 u59 59) u155 155),Z1890,Z2809⟩,⟨⟨(R u48 Z749 48),Z4098,(R u48 Z749 48),(R u48 Z749 48)⟩,(R Z1479 u125 125),(R u57 Z2083 57),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z187,Z3470,Z187,Z187⟩,Z1013,Z1615,(R u121 Z2531 121)⟩,⟨⟨(R u26 Z433 26),Z3906,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1181,(R u43 Z1748 43),(R Z2750 u125 125)⟩,⟨⟨Z609,Z4014,Z609,Z609⟩,(R u26 Z1376 26),(R u70 Z1935 70),Z2835⟩,⟨⟨(R u1 Z802 1),Z4133,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1499 26),(R (R Z2164 u110 110) u122 122),(R (R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3524,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1063 6),Z1637,Z2579⟩,⟨⟨Z486,Z3945,Z486,Z486⟩,Z1213,Z1806,Z2767⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4036,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R u60 Z1394 60),(R u71 Z1993 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z884,Z1535,(R u46 Z2281 46),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3633,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),(R u65 Z1679 65),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z529,Z3969,Z529,Z529⟩,(R u26 Z1271 26),Z1848,Z2790⟩,⟨⟨(R u7 Z700 7),Z4075,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1452 u61 61) u157 157),Z2034,Z2905⟩,⟨(R (R Z948 u81 81) u115 115),Z1555,(R u46 Z2335 46),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3355,(R u1 Z16 1),(R u1 Z16 1)⟩,Z963,Z1562,(R u48 (R u46 Z2341 46) 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3663,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1113 7),Z1687,Z2692⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3976,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u26 Z1286 26),Z1860,Z2796⟩,⟨⟨(R u71 Z721 71),Z4081,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R Z2061 u112 112),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z996,Z1584,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u65 Z405 65),Z3820,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1152 71),Z1727,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z577,Z3997,Z577,Z577⟩,Z1360,Z1905,Z2814⟩,⟨⟨Z760,Z4106,Z760,Z760⟩,Z1484,(R u121 Z2109 121),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3491,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1028 u5 5),Z1621,Z2560⟩,⟨⟨Z451,Z3918,Z451,Z451⟩,Z1191,(R u43 Z1757 43),Z2755⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,(R u60 Z1382 60),(R u70 Z1950 70),Z2847⟩,⟨⟨Z845,Z4148,Z845,Z845⟩,Z1511,(R (R Z2169 u110 110) u122 122),Z3245⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3551,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1073 6),(R u1 Z1647 1),(R Z2589 u122 122)⟩,⟨⟨Z501,Z3952,Z501,Z501⟩,(R u57 (R u26 Z1225 26) 57),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2777⟩,⟨⟨(R u70 Z664 70),Z4044,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,(R u71 Z2003 71),Z2886⟩,⟨Z900,Z1540,Z2320,(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z977 u52 52) u148 148),Z1566,(R u46 Z2346 46)⟩,⟨⟨(R u1 Z370 1),Z3689,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),Z1701,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z558,Z3981,Z558,Z558⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R Z1876 u5 5),Z2802⟩,⟨⟨(R u71 Z729 71),Z4088,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1465,(R u57 Z2070 57),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3425,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1000,Z1595,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u65 Z412 65),Z3866,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1158,Z1736,Z2732⟩,⟨⟨Z586,Z4005,Z586,Z586⟩,Z1369,(R u6 Z1915 6),(R u51 Z2819 51)⟩,⟨⟨(R Z787 u112 112),Z4112,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u26 Z1488 26),(R u46 Z2124 46),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3501,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1045,Z1628,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z472 u90 90),Z3932,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1198,Z1773,Z2759⟩,⟨⟨(R Z627 u69 69),Z4027,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1387 26),(R u7 Z1965 7),(R Z2857 u115 115)⟩,⟨⟨Z852,Z4158,Z852,Z852⟩,Z1523,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3255⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3603,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1086 70),(R u1 Z1655 1),(R u51 Z2606 51)⟩,⟨⟨Z521,Z3956,Z521,Z521⟩,(R u57 Z1232 57),Z1837,Z2782⟩,⟨⟨(R u70 Z676 70),Z4064,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1427 u90 90) u124 124),Z2014,Z2892⟩,⟨Z909,Z1545,(R (R Z2327 u110 110) u125 125),Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3382,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z982,Z1571,Z2424⟩,⟨⟨(R u1 Z382 1),Z3746,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1129 7),(R Z1715 u2 2),Z2703⟩,⟨⟨Z563,Z3987,Z563,Z563⟩,Z1336,Z1884,Z2806⟩,⟨⟨Z739,Z4093,Z739,Z739⟩,(R Z1476 u125 125),(R u57 (R u43 Z2078 43) 57),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3445,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1004,(R (R Z1612 u64 64) u160 160),(R u57 Z2506 57)⟩,⟨⟨(R u26 Z427 26),Z3901,(R u26 Z427 26),(R u26 Z427 26)⟩,Z1174,Z1744,Z2745⟩,⟨⟨(R Z601 u5 5),Z4011,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1373,(R u46 (R u6 Z1923 6) 46),(R u51 Z2824 51)⟩,⟨⟨(R u1 Z795 1),Z4119,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1494 26),Z2147,Z3211⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3519,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1056 u69 69) u81 81),Z1634,Z2573⟩,⟨⟨Z480,Z3941,Z480,Z480⟩,Z1207,Z1799,Z2764⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4033,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u60 (R u26 Z1391 26) 60),(R u7 Z1977 7),Z2863⟩,⟨⟨(R u26 Z860 26),Z4164,(R u26 Z860 26),(R u26 Z860 26)⟩,(R Z1532 u90 90),(R (R (R Z2272 u107 107) u112 112) u124 124),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3611,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),(R u65 Z1673 65),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R Z526 u107 107),Z3962,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u121 Z1258 121),Z1842,Z2786⟩,⟨⟨(R u7 Z691 7),Z4070,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1449 u157 157),Z2023,Z2900⟩,⟨Z919,Z1550,(R u48 (R u46 Z2332 46) 48),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3388,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z990,Z1576,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R u65 Z396 65),Z3811,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),Z1721,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z569,Z3991,Z569,Z569⟩,(R (R Z1346 u59 59) u155 155),Z1892,Z2810⟩,⟨⟨Z751,Z4100,Z751,Z751⟩,(R Z1480 u125 125),(R u121 Z2096 121),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z188,Z3471,Z188,Z188⟩,Z1019,Z1616,(R (R Z2537 u81 81) u115 115)⟩,⟨⟨(R u26 Z437 26),Z3910,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1184,(R u51 Z1749 51),(R Z2751 u125 125)⟩,⟨⟨Z610,Z4015,Z610,Z610⟩,(R u26 Z1378 26),(R u70 Z1938 70),Z2836⟩,⟨⟨(R u1 Z804 1),Z4135,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1500 26),(R Z2165 u110 110),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3545,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1065 6),Z1638,Z2580⟩,⟨⟨(R u43 Z487 43),Z3946,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1215,Z1812,Z2768⟩,⟨⟨(R u6 Z650 6),Z4037,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u60 Z1395 60),(R u71 Z1994 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R (R Z892 u81 81) u90 90),Z1536,(R u46 Z2283 46),Z3292⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3635,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),(R u65 Z1681 65),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z532,Z3970,Z532,Z532⟩,(R u26 Z1272 26),Z1849,Z2791⟩,⟨⟨(R u7 Z703 7),Z4076,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1453 u61 61) u157 157),Z2038,Z2906⟩,⟨(R (R Z950 u81 81) u115 115),Z1558,(R u46 Z2336 46),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3359,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z973 u52 52) u148 148),Z1563,(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3665,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1116 7),Z1693,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3977,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1869,Z2797⟩,⟨⟨(R u71 Z723 71),Z4083,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1459,(R Z2062 u112 112),Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3417,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z997,Z1587,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z408 65),Z3823,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1153 71),Z1730,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z578,Z3998,Z578,Z578⟩,Z1362,(R u6 Z1909 6),Z2815⟩,⟨⟨Z766,Z4108,Z766,Z766⟩,Z1485,(R Z2112 u107 107),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3495,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,Z1032,Z1622,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z454,Z3922,Z454,Z454⟩,Z1193,(R u51 Z1758 51),Z2756⟩,⟨⟨Z619,Z4021,Z619,Z619⟩,(R u60 Z1384 60),(R Z1952 u110 110),(R Z2853 u115 115)⟩,⟨⟨(R u26 Z847 26),Z4149,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1516,(R u43 Z2185 43),Z3246⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3598,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1074 6),(R u1 Z1649 1),(R Z2591 u122 122)⟩,⟨⟨Z503,Z3953,Z503,Z503⟩,(R u57 (R u26 Z1226 26) 57),Z1828,Z2778⟩,⟨⟨(R u70 Z667 70),Z4046,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1423 u90 90) u124 124),(R u71 Z2004 71),Z2889⟩,⟨(R u51 Z902 51),Z1541,(R (R Z2323 u110 110) u125 125),(R (R Z3313 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,Z979,Z1567,(R u46 Z2348 46)⟩,⟨⟨(R u1 Z373 1),Z3690,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),Z1705,(R Z2699 u124 124)⟩,⟨⟨Z560,Z3982,Z560,Z560⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1880,Z2803⟩,⟨⟨(R u71 Z730 71),Z4089,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1466,(R u57 Z2072 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3427,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1001,(R (R Z1609 u64 64) u160 160),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z417,Z3868,Z417,Z417⟩,Z1163,Z1741,Z2733⟩,⟨⟨Z590,Z4006,Z590,Z590⟩,Z1370,(R u6 Z1918 6),Z2820⟩,⟨⟨(R Z789 u112 112),Z4114,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1490,Z2126,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3505,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1051 u69 69) u81 81),Z1629,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z474,Z3936,Z474,Z474⟩,Z1200,(R (R Z1796 u107 107) u115 115),Z2760⟩,⟨⟨(R Z628 u69 69),Z4028,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 (R u26 Z1388 26) 60),(R u7 Z1968 7),(R Z2858 u115 115)⟩,⟨⟨(R u26 Z854 26),Z4160,(R u26 Z854 26),(R u26 Z854 26)⟩,(R Z1528 u90 90),(R (R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59) u171 171),Z3256⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3606,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1089 70),(R u1 Z1656 1),(R u51 Z2607 51)⟩,⟨⟨(R Z522 u107 107),Z3957,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u57 Z1234 57),Z1839,Z2783⟩,⟨⟨(R Z682 u110 110),Z4065,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1428,(R u48 Z2016 48),Z2896⟩,⟨(R u51 Z911 51),Z1546,(R Z2328 u125 125),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3384,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z986,Z1572,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R u1 Z383 1),Z3749,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1130 7),(R Z1716 u2 2),Z2704⟩,⟨⟨Z565,Z3988,Z565,Z565⟩,Z1339,Z1886,(R u51 Z2807 51)⟩,⟨⟨(R u48 Z743 48),Z4095,(R u48 Z743 48),(R u48 Z743 48)⟩,(R Z1477 u125 125),(R u57 (R u43 Z2080 43) 57),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3446,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1005,(R (R Z1613 u64 64) u160 160),(R u121 Z2519 121)⟩,⟨⟨Z428,Z3902,Z428,Z428⟩,Z1176,Z1745,(R Z2747 u125 125)⟩,⟨⟨(R Z602 u5 5),Z4012,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1374,(R u6 Z1924 6),Z2830⟩,⟨⟨(R u1 Z798 1),Z4121,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,Z2152,(R (R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3521,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1057,Z1635,Z2574⟩,⟨⟨(R u43 Z481 43),Z3942,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1210,Z1800,Z2765⟩,⟨⟨(R u6 Z644 6),Z4034,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,(R u71 Z1988 71),Z2869⟩,⟨⟨(R u26 Z863 26),Z4167,(R u26 Z863 26),(R u26 Z863 26)⟩,(R Z1533 u90 90),(R (R (R Z2274 u107 107) u112 112) u124 124),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3613,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),(R u65 Z1675 65),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z527,Z3965,Z527,Z527⟩,(R u121 Z1261 121),Z1846,Z2787⟩,⟨⟨(R u7 Z694 7),Z4072,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1450 u61 61) u157 157),(R u48 Z2025 48),Z2902⟩,⟨Z929,Z1552,(R u48 (R u46 Z2333 46) 48),Z3323⟩⟩⟩,⟨⟨⟨⟨Z88,Z3390,Z88,Z88⟩,Z992,Z1578,(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨(R u65 Z399 65),Z3816,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),Z1722,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z574,Z3992,Z574,Z574⟩,(R (R Z1348 u59 59) u155 155),Z1895,(R u51 Z2811 51)⟩,⟨⟨(R u48 Z752 48),Z4101,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1481,(R u121 Z2098 121),(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z189,Z3472,Z189,Z189⟩,Z1022,Z1617,Z2541⟩,⟨⟨(R u26 Z440 26),Z3912,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1186,(R u43 Z1751 43),(R Z2752 u125 125)⟩,⟨⟨Z612,Z4017,Z612,Z612⟩,(R u60 (R u26 Z1379 26) 60),(R u70 Z1941 70),Z2840⟩,⟨⟨(R u1 Z806 1),Z4136,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1505,(R (R Z2166 u110 110) u122 122),Z3242⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3546,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1067 6),Z1639,Z2583⟩,⟨⟨(R u43 Z490 43),Z3949,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1216,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2770⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4039,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1406,(R u71 Z1999 71),(R (R Z2883 u64 64) u184 184)⟩,⟨(R (R Z895 u81 81) u90 90),Z1537,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3294⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3639,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),(R u65 Z1682 65),Z2685⟩,⟨⟨Z538,Z3971,Z538,Z538⟩,(R u26 Z1274 26),Z1850,Z2792⟩,⟨⟨(R u71 Z714 71),Z4077,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1454 u61 61) u157 157),Z2043,Z2907⟩,⟨Z951,Z1559,(R u46 Z2337 46),Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307197 ok2307197)
