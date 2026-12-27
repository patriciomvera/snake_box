import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2115874 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140754603065566) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 17046741118) (lf 55528357437477) (lf 55528357437477)) (lf 175926021586976) (lf 140202699612319)) (node (node (lf 1433759) (lf 3244315) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 92369177608216) (lf 58827831861283) (lf 58827831861283)) (lf 7896134315035445444742) (lf 130307766132933)) (node (node (lf 84023517438318590189256710) (lf 3211591) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 126458065109076) (lf 97318524526761) (lf 97318524526761)) (lf 5302214727) (lf 13355938164705535475754)) (node (node (lf 12684861589) (lf 3309935) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051482) (lf 122060287959190) (lf 9372026984762366017710))) (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 14362001415) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1017924579749298371) (lf 1585320401457250336)) (node (node (lf 3422724115) (lf 3211559) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (lf 110514274869385) (lf 1612349146650951718)) (node (node (lf 119307280507029) (lf 3293521) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550840499) (lf 15705260138) (lf 12550840499) (lf 12550840499)) (lf 53331750412361) (lf 1071985919098699946)) (node (node (lf 14966595743) (lf 3539321) (lf 14966595743) (lf 14966595743)) (lf 855786745484361882) (lf 123709622493337) (lf 141303419314353))) (node (node (node (lf 1630343) (lf 3227913) (lf 1630343) (lf 1630343)) (node (lf 1035920284480454790) (lf 17046683655) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125907840311491) (lf 6913040483)) (node (node (lf 46730922074131) (lf 3309873) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 123157382692916) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443753096) (lf 132506789404901)) (node (node (lf 32437673631771) (lf 3342685) (lf 32437673631771) (lf 32437673631771)) (node (lf 101716973740197) (lf 16108011622) (lf 101716973740197) (lf 101716973740197)) (lf 12470386349580669698066) (lf 132507057823917)) (node (node (lf 87046200935750735069642768) (lf 1187845) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12685058205) (lf 14899962010) (lf 3080313))) (node (node (node (lf 1679505) (lf 3178773) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 1785873) (lf 128105521160359) (lf 128105521160359)) (lf 56630687899719) (lf 15504007331)) (node (node (lf 117108525703317) (lf 3473723) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (lf 6241787981) (lf 136905372803273)) (node (node (lf 1286173) (lf 3359079) (lf 1286173) (lf 1286173)) (lf 170428463464470) (lf 14295793812) (lf 140203907735787)) (node (node (lf 11208532131) (lf 14362386518) (lf 11208532131) (lf 11208532131)) (lf 8523341871) (lf 12913153249393488019486) (lf 2097340)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203706269886) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 10200743943) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033730115) (lf 8265145767599913156766)) (node (node (lf 1187857) (lf 3178785) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 116558433779736) (lf 129204361732267) (lf 129204361732267)) (lf 1646665) (lf 1062977070778040516)) (node (node (lf 711652314142883974) (lf 3375433) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1080961229026328720) (lf 139652204838996) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7449862223) (lf 131407546245291)) (node (node (lf 2214846487) (lf 3391859) (lf 2214846487) (lf 2214846487)) (lf 105016045559987) (lf 123709622509781) (lf 9372022478413690945710))) (node (node (node (lf 1122437) (lf 3260675) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 15033171975) (lf 56627600613411) (lf 56627600613411)) (lf 46734412128323) (lf 123710025179297)) (node (node (lf 5570224147) (lf 3457321) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 123156577386536) (lf 7315234859) (lf 7315234859)) (lf 119311039013061) (lf 131407277777095)) (node (node (lf 119309428007063) (lf 3391829) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824083) (lf 125359358771296) (lf 12550824083) (lf 12550824083)) (lf 123709085556937) (lf 1639370194860736556)) (node (node (lf 12819095703) (lf 3359103) (lf 12819095703) (lf 12819095703)) (lf 4094124061) (lf 136904298930377) (lf 9445818464107209818288))) (node (node (node (lf 79791760533807327459983364) (lf 3195149) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 11274616849) (lf 26940786663461) (lf 26940786663461)) (lf 125908377215173) (lf 7181492323)) (node (node (lf 46731190542357) (lf 3473717) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 16107601972) (lf 15906218149) (lf 15906218149)) (lf 120410416455883) (lf 136905372803303)) (node (node (lf 87421711769747) (lf 3342687) (lf 87421711769747) (lf 87421711769747)) (node (lf 99517816152213) (lf 136355146301546) (lf 99517816152213) (lf 99517816152213)) (lf 46734814781461) (lf 15906676909)) (node (node (lf 8264866511433774596240) (lf 10201636888) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4228341807) (lf 53332555767885) (lf 141303956185273))) (node (node (node (lf 1417373) (lf 3162391) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 15301640209) (lf 128104447385737) (lf 128104447385737)) (lf 56630687948871) (lf 1876069)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 14631370824) (lf 16040468655) (lf 16040468655)) (lf 7315628109) (lf 9150666052579048063176)) (node (node (lf 2214830101) (lf 3539303) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 52232641470487) (lf 132507192058063)) (node (node (lf 11476983971) (lf 15033475168) (lf 11476983971) (lf 11476983971)) (lf 105015844126878) (lf 123710025195727) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 141304358969585) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 12080021511) (lf 99517413499043) (lf 99517413499043)) (lf 6644359235) (lf 1843297)) (node (node (lf 663569) (lf 3359011) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 125354526933016) (lf 102816082649251) (lf 102816082649251)) (lf 1477224663142154308) (lf 1062977070777794724)) (node (node (lf 18143619768341) (lf 3162443) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 126458199326806) (lf 3959857203) (lf 3959857203)) (lf 16040730831) (lf 131407411962059)) (node (node (lf 4228112411) (lf 3539315) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 123709622509769) (lf 132507192107185))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 6912532515) (lf 15435874311) (lf 6912532515) (lf 6912532515)) (lf 55531042054213) (lf 141302345441441)) (node (node (lf 10403094675) (lf 3244331) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 16107503656) (lf 4094009381) (lf 4094009381)) (lf 128106595131529) (lf 127008828350631)) (node (node (lf 119309428007061) (lf 3539285) (lf 119309428007061) (lf 119309428007061)) (node (lf 29140480991253) (lf 136354475212896) (lf 29140480991253) (lf 29140480991253)) (lf 8855378520966094717072) (lf 132507057873069)) (node (node (lf 1318945) (lf 3473791) (lf 1318945) (lf 1318945)) (lf 4094074909) (lf 9150593986187843240136) (lf 811059))) (node (node (node (lf 7379382255801213173892) (lf 3326221) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333091880732508196) (lf 12482723857) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 8412670170696942895236) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 3408183) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 116560715481146) (lf 3288719403) (lf 3288719403)) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 120409073885339) (lf 3490145) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571348) (lf 139654620758136) (lf 846777897163571348) (lf 846777897163571348)) (lf 1531270608053633044) (lf 61030076833871)) (node (node (lf 2617548835) (lf 12080685108) (lf 2617548835) (lf 2617548835)) (lf 516127) (lf 1826911) (lf 140754200363192))) (node (node (node (lf 647215) (lf 3375385) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 15704342545) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118210990497987) (lf 1603336999258325028)) (node (node (lf 1237015) (lf 3506497) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 9150666052579047833768)) (node (node (lf 6241361941) (lf 3457387) (lf 6241361941) (lf 6241361941)) (lf 101716906541208) (lf 1540282755446358038) (lf 140203773485287)) (node (node (lf 15235113123) (lf 15436128358) (lf 15235113123) (lf 15235113123)) (lf 139650795946142) (lf 140202833862871) (lf 210015244501054)))) (node (node (node (node (lf 1597587) (lf 17248952545) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 13422362631) (lf 125905692598437) (lf 125905692598437)) (lf 15235326147) (lf 53332555735073)) (node (node (lf 1712273) (lf 3178789) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 136349643374616) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142137864) (lf 1612349146651181126)) (node (node (lf 1261021641035644936) (lf 3342667) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 417827) (lf 139652339056726) (lf 417827) (lf 417827)) (lf 14966972615) (lf 1071986469458690250)) (node (node (lf 6375858207) (lf 3424633) (lf 6375858207) (lf 6375858207)) (lf 855787295844221098) (lf 119311441666201) (lf 132507057856721))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 1966087) (lf 127004935774371) (lf 127004935774371)) (lf 112713432342723) (lf 1153045214564843680)) (node (node (lf 12013756563) (lf 3178801) (lf 12013756563) (lf 12013756563)) (node (lf 11879686315) (lf 109963242962996) (lf 11879686315) (lf 11879686315)) (lf 7969930299079227113608) (lf 8781695141208057757862)) (node (node (lf 7969822186296669536392) (lf 3473751) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387137825643986964) (lf 16107995236) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 5704933443) (lf 15906726093)) (node (node (lf 2214830105) (lf 1105925) (lf 2214830105) (lf 2214830105)) (lf 12685107381) (lf 9150593986187843141784) (lf 1851570))) (node (node (node (lf 630829) (lf 3260687) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 14227767313) (lf 97318121824421) (lf 97318121824421)) (lf 47833655337027) (lf 15369789635)) (node (node (lf 99516339626131) (lf 3522871) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 125356808634426) (lf 3154468903) (lf 3154468903)) (lf 1679437) (lf 132506789388457)) (node (node (lf 120409073868947) (lf 3391845) (lf 120409073868947) (lf 120409073868947)) (lf 4228276247) (lf 14497259716) (lf 69826438291535)) (node (node (lf 2886000675) (lf 13422862408) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 69825498701903) (lf 1153058409375531192))) (node (node (node (lf 1695889) (lf 3490073) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 16643981329) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 128108474425541)) (node (node (lf 47830836387863) (lf 3490115) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 117661971955796) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 61030211084331)) (node (node (lf 10537361557) (lf 3244397) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 122610110881943) (lf 140203773485231)) (node (node (lf 55528088969251) (lf 1966213) (lf 55528088969251) (lf 55528088969251)) (lf 1441185969645944864) (lf 122610245099727) (lf 141304358887647))))) (node (node (node (node (node (lf 286739) (lf 140754603065534) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 1187847) (lf 55528894308389) (lf 55528894308389)) (lf 175925887369248) (lf 140202699579599)) (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 98966247473176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486430125394151096454) (lf 130307766132901)) (node (node (lf 118207768879251) (lf 3227975) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 128657088397396) (lf 132503030849705) (lf 132503030849705)) (lf 6375989323) (lf 13355938164155175485482)) (node (node (lf 846764701413228692) (lf 3342703) (lf 846764701413228692) (lf 846764701413228692)) (lf 11584834534455803985946) (lf 118761685827734) (lf 8855513644349823500462))) (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 14362402902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1613893) (lf 1585320401323032608)) (node (node (lf 5570207763) (lf 3227943) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 116559507521576) (lf 3288703019) (lf 3288703019)) (lf 119311039013063) (lf 131407277777123)) (node (node (lf 101715631349911) (lf 3342673) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 1966298) (lf 12148170915) (lf 12148170915)) (lf 53331750395977) (lf 1941613)) (node (node (lf 10671579287) (lf 3187075) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 136903762026697) (lf 9445818464107210014928))) (node (node (node (lf 1122313) (lf 3260681) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 17046757502) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125908377182403) (lf 7181475939)) (node (node (lf 46731190509587) (lf 3375413) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685025453) (lf 125356405981236) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 136904835916005)) (node (node (lf 1270031589472165906) (lf 3211615) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 101716973740181) (lf 136354877866086) (lf 101716973740181) (lf 101716973740181)) (lf 1744981) (lf 16175177933)) (node (node (lf 123705863954585) (lf 1089553) (lf 123705863954585) (lf 123705863954585)) (lf 851282596235411612) (lf 122060489179290) (lf 3080313))) (node (node (node (lf 1286277) (lf 3195157) (lf 1286277) (lf 1286277)) (node (lf 128104447402121) (lf 1786001) (lf 128104447402121) (lf 128104447402121)) (lf 47834057990211) (lf 15772442819)) (node (node (lf 117110136316053) (lf 3522875) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 139650460008506) (lf 11879702699) (lf 11879702699)) (lf 7315529805) (lf 136905372803241)) (node (node (lf 2214830107) (lf 3408231) (lf 2214830107) (lf 2214830107)) (lf 170427658059798) (lf 118761551593620) (lf 132507192090831)) (node (node (lf 11476967587) (lf 1785861) (lf 11476967587) (lf 11476967587)) (lf 8523341855) (lf 12913288357932668928030) (lf 17181802684)))) (node (node (node (node (lf 1204357) (lf 17249067257) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 10201653272) (lf 95119098552483) (lf 95119098552483)) (lf 6644342851) (lf 9371954918371161194654)) (node (node (lf 139273) (lf 3211553) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 117657945423896) (lf 102815948431523) (lf 102815948431523)) (lf 40136939708425) (lf 1062977070778040484)) (node (node (lf 963857191877664902) (lf 3408201) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1080961228892078224) (lf 14631485526) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 100949364644900102929465414) (lf 130307900334283)) (node (node (lf 4228128799) (lf 3424627) (lf 4228128799) (lf 4228128799)) (lf 105016045559963) (lf 119311441764553) (lf 132507192107241))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 3154452519) (lf 15033491552) (lf 3154452519) (lf 3154452519)) (lf 55531042021443) (lf 141302345490641)) (node (node (lf 5570256915) (lf 3522857) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 125355600674856) (lf 3288703013) (lf 3288703013)) (lf 128107132035269) (lf 131407277777063)) (node (node (lf 101715631349909) (lf 3424597) (lf 101715631349909) (lf 101715631349909)) (node (lf 837768498751226002) (lf 126458870415456) (lf 837768498751226002) (lf 837768498751226002)) (lf 132505178579145) (lf 1639370194458083372)) (node (node (lf 14966579351) (lf 3383707) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 123709622395033) (lf 9445818464106941382832))) (node (node (node (lf 79791760605864921497911300) (lf 3244301) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 11275477032) (lf 22542605918217) (lf 22542605918217)) (lf 125908377247941) (lf 6913024067)) (node (node (lf 46732801155093) (lf 3506485) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 136351522422836) (lf 15906349229) (lf 15906349229)) (lf 120410282221763) (lf 132506789404873)) (node (node (lf 120407194837147) (lf 3375457) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447573) (lf 139653681234026) (lf 103916265447573) (lf 103916265447573)) (lf 51132995510293) (lf 8855504637150434525356)) (node (node (lf 1008894837821505680) (lf 11274616837) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228341791) (lf 53332555767837) (lf 141303956054201))) (node (node (node (lf 1679517) (lf 3211543) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 15302008932) (lf 128105521225897) (lf 128105521225897)) (lf 98530627489893313900199942) (lf 59930162274341)) (node (node (lf 7822230218758660702340) (lf 3375425) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (lf 14027432139) (lf 9150666052579048063144)) (node (node (lf 4093911069) (lf 3359083) (lf 4093911069) (lf 4093911069)) (lf 136901614280873) (lf 47834326425623) (lf 132507192058031)) (node (node (lf 12013854883) (lf 15301640197) (lf 12013854883) (lf 12013854883)) (lf 139650796044462) (lf 140202833862875) (lf 69826438225983)))) (node (node (node (node (lf 1335431) (lf 141304358969569) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 12080701492) (lf 125905692565667) (lf 125905692565667)) (lf 97322144410151951708749891) (lf 53332690051153)) (node (node (lf 1187977) (lf 3391779) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 126454038577176) (lf 129204361715875) (lf 129204361715875)) (lf 12101424440460528091144) (lf 1892455)) (node (node (lf 18143619768329) (lf 3195211) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187619) (lf 128657222615126) (lf 3557187619) (lf 3557187619)) (lf 13893198023) (lf 131407411962027)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (lf 105015911276699) (lf 136904298930391) (lf 141303419363561))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 6912598055) (lf 15436144742) (lf 6912598055) (lf 6912598055)) (lf 55531042086981) (lf 1153045214564909264)) (node (node (lf 12013707411) (lf 3260715) (lf 12013707411) (lf 12013707411)) (node (lf 7315234853) (lf 136350717116456) (lf 7315234853) (lf 7315234853)) (lf 128107668971721) (lf 131407143297191)) (node (node (lf 6789122479188201341064) (lf 3359063) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661720085) (lf 139653010145376) (lf 33538661720085) (lf 33538661720085)) (lf 8855446076609906966672) (lf 15906726117)) (node (node (lf 2214846489) (lf 3506559) (lf 2214846489) (lf 2214846489)) (lf 11658617006051033448476) (lf 8265118743802991411352) (lf 679987))) (node (node (node (lf 7379454313395251101828) (lf 3162383) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1333088032240467976) (lf 12483436602) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 8412670172895966150788) (lf 106993846205060452603936802)) (node (node (lf 83418980840616371454885892) (lf 3424567) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719399) (lf 117660227125306) (lf 3288719399) (lf 3288719399)) (lf 129207314768067) (lf 128108608430249)) (node (node (lf 102815008776339) (lf 3514795) (lf 102815008776339) (lf 102815008776339)) (lf 828761849185206420) (lf 12544200348022960848916) (lf 61030076833839)) (node (node (lf 2885984291) (lf 12482723845) (lf 2885984291) (lf 2885984291)) (lf 1040447) (lf 53332690001999) (lf 140754200232120))) (node (node (node (lf 9961593105864873607174) (lf 3408153) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 15704662122) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520195) (lf 13134568224772871192612)) (node (node (lf 1677910035) (lf 3522881) (lf 1677910035) (lf 1677910035)) (node (lf 16040452263) (lf 16107765832) (lf 16040452263) (lf 16040452263)) (lf 15906513101) (lf 9150666052578913616040)) (node (node (lf 6241624093) (lf 3539307) (lf 6241624093) (lf 6241624093)) (lf 136351858458792) (lf 1540278906820018198) (lf 131407411994831)) (node (node (lf 8338730055520019054755) (lf 15704342533) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228358193) (lf 123710025162911) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 141303956250849) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 13422878792) (lf 125906229469349) (lf 125906229469349)) (lf 13624729795) (lf 1585320401457348688)) (node (node (lf 1204243) (lf 3195173) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 139648178307096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912455614661) (lf 1612349146651181094)) (node (node (lf 1261025489527685128) (lf 3490127) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 417811) (lf 15034171488) (lf 417811) (lf 417811)) (lf 16040714439) (lf 1071986469458690218)) (node (node (lf 10805829787) (lf 3449251) (lf 10805829787) (lf 10805829787)) (lf 855787295844221082) (lf 136903762043033) (lf 141303419347153))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 1966215) (lf 127005338443943) (lf 127005338443943)) (lf 117111478853827) (lf 9445746397715736690848)) (node (node (lf 801725406134829203) (lf 3211569) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11611234469) (lf 116560312827956) (lf 11611234469) (lf 11611234469)) (lf 8560226109437932765320) (lf 1044962122311188646)) (node (node (lf 7969822190145161576584) (lf 3490135) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464594523139899412) (lf 136354743648356) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5704933395) (lf 15906726061)) (node (node (lf 53328528777241) (lf 1089543) (lf 53328528777241) (lf 53328528777241)) (lf 12685107373) (lf 9150593986187708924056) (lf 2039929))) (node (node (node (lf 9887797121271134814212) (lf 3293455) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 14228267092) (lf 101716168335525) (lf 101716168335525)) (lf 56629748359235) (lf 15369789603)) (node (node (lf 117108525670547) (lf 3359035) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 126456320278586) (lf 7449468971) (lf 7449468971)) (lf 5167996997) (lf 136904835899593)) (node (node (lf 837756402579759250) (lf 3424613) (lf 837756402579759250) (lf 837756402579759250)) (lf 3422871575) (lf 118761551593620) (lf 69826438291503)) (node (node (lf 3422871587) (lf 14227767301) (lf 3422871587) (lf 3422871587)) (lf 8523341883) (lf 69825498701855) (lf 17248919741))) (node (node (node (lf 1302663) (lf 3522841) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 16644186232) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 130307497681093)) (node (node (lf 5838675991) (lf 3178821) (lf 5838675991) (lf 5838675991)) (node (lf 3288719401) (lf 14631469140) (lf 3288719401) (lf 3288719401)) (lf 5436465223) (lf 59930564976683)) (node (node (lf 12684861595) (lf 3309933) (lf 12684861595) (lf 12684861595)) (lf 34638576050203) (lf 122609976533143) (lf 140203773452495)) (node (node (lf 29140078338083) (lf 16643981317) (lf 29140078338083) (lf 29140078338083)) (lf 175926021685296) (lf 140202699612375) (lf 141304358887615))))) (node (node (node (node (node (lf 548883) (lf 140754602934462) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1105937) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 140202699579551)) (node (node (lf 1695919) (lf 3391773) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 102264782405656) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486466157489772093574) (lf 128108474179749)) (node (node (lf 118208171548823) (lf 3260743) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 16107864148) (lf 132503030833321) (lf 132503030833321)) (lf 6375989319) (lf 131407546245347)) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (lf 11584825526706189451290) (lf 999917878962077846) (lf 9372026984762365821102))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 1785863) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 123710025179345)) (node (node (lf 1812127763) (lf 3309863) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 117659019165736) (lf 3020251173) (lf 3020251173)) (lf 128107668906183) (lf 128108608643271)) (node (node (lf 101715094462601) (lf 3195219) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170899) (lf 16644784248) (lf 12148170899) (lf 12148170899)) (lf 12396576851988690042896) (lf 59930565189709)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (lf 4094124085) (lf 119311307448473) (lf 9445818464107210014896))) (node (node (node (lf 40134926082057) (lf 3293449) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 10200743953) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 117111747322053) (lf 6778806339)) (node (node (lf 46732801122323) (lf 3391797) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 126455917625396) (lf 15906250925) (lf 15906250925)) (lf 1486230763086635074) (lf 128108608659657)) (node (node (lf 1270046982769180699) (lf 3277151) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 103915996995749) (lf 139653412798566) (lf 103915996995749) (lf 103915996995749)) (lf 51132995625029) (lf 16175177901)) (node (node (lf 123705863938201) (lf 1187973) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 14698496154) (lf 3080313))) (node (node (node (lf 1417349) (lf 3227925) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 15033171985) (lf 128104984289445) (lf 128104984289445)) (lf 56630151012419) (lf 15772442787)) (node (node (lf 117110136348821) (lf 3178813) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 116561655005256) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 132506789159081)) (node (node (lf 1946378261) (lf 3424615) (lf 1946378261) (lf 1946378261)) (lf 170428463366166) (lf 1761367) (lf 132507192090799)) (node (node (lf 12013838499) (lf 1785989) (lf 12013838499) (lf 12013838499)) (lf 140200551866543) (lf 12913288357382309134366) (lf 1933500)))) (node (node (node (node (lf 1335429) (lf 17249067249) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 11274616839) (lf 99517145063587) (lf 99517145063587)) (lf 5033746499) (lf 9371954918371161129118)) (node (node (lf 270353) (lf 3244321) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 14630977560) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453641) (lf 1044961022799544484)) (node (node (lf 963857191810515078) (lf 3457353) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (lf 14027448523) (lf 130307900334251)) (node (node (lf 6375612447) (lf 3473779) (lf 6375612447) (lf 6375612447)) (lf 103916399648939) (lf 136903762043093) (lf 141303419363565))) (node (node (node (lf 1351813) (lf 3326211) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 15301640199) (lf 56628003282983) (lf 56628003282983)) (lf 46734412161093) (lf 123710025113761)) (node (node (lf 82814444134824463330082835) (lf 3162411) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 126455112319016) (lf 4094042157) (lf 4094042157)) (lf 128107668906181) (lf 128108608413863)) (node (node (lf 101715094446217) (lf 3473749) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482805) (lf 128657893703776) (lf 1482805) (lf 1482805)) (lf 132506252353737) (lf 16175177963)) (node (node (lf 14966841503) (lf 3408255) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 136904298930329) (lf 9445818463007429755056))) (node (node (node (lf 110512261243017) (lf 3260685) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 12080021521) (lf 26940786663433) (lf 26940786663433)) (lf 7822338331541218279556) (lf 6913024035)) (node (node (lf 46732801187861) (lf 3522869) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314784459) (lf 132506789404841)) (node (node (lf 102814874558611) (lf 3408225) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 16644964472) (lf 103915996881045) (lf 103915996881045)) (lf 1531274456545771588) (lf 1957999)) (node (node (lf 1008894837821472912) (lf 11275378728) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8523341883) (lf 1567305453124812828) (lf 136904835801273))) (node (node (node (lf 1679533) (lf 3227927) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 15435874321) (lf 128104984289417) (lf 128104984289417)) (lf 98531217785703672605851654) (lf 1603340847750594628)) (node (node (lf 7822230220957683957892) (lf 3408193) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (lf 13758980293) (lf 8855486620552901755048)) (node (node (lf 6241394717) (lf 3391851) (lf 6241394717) (lf 6241394717)) (lf 136901614280857) (lf 52232641372183) (lf 140203907735759)) (node (node (lf 15235080355) (lf 15301910628) (lf 15235080355) (lf 15235080355)) (lf 139650796044446) (lf 123710025195679) (lf 210015244632158)))) (node (node (node (node (lf 1597575) (lf 17249018097) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 12482723847) (lf 125906229436579) (lf 125906229436579)) (lf 13356277955) (lf 53332690051105)) (node (node (lf 1319057) (lf 3457315) (lf 1319057) (lf 1319057)) (node (lf 129205167055019) (lf 128653061865496) (lf 129205167055019) (lf 129205167055019)) (lf 1477220814650114056) (lf 61029808365607)) (node (node (lf 18143619751945) (lf 3244363) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 16107880534) (lf 3557187603) (lf 3557187603)) (lf 14966972619) (lf 131407411765419)) (node (node (lf 4228112407) (lf 3375481) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 123709622509721) (lf 141303419363505))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 15704342535) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97926090784102505085681668) (lf 1013431976446263456)) (node (node (lf 10403111059) (lf 3309867) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 139649252048936) (lf 7315365933) (lf 7315365933)) (lf 128107668906121) (lf 1071984270166999238)) (node (node (lf 7969714099905612644488) (lf 3408215) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1387141674136125476) (lf 126459138850916) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 8855446076609906933904) (lf 130307900350669)) (node (node (lf 53328528793625) (lf 3539327) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 9150593986187843240088) (lf 203416228479026))) (node (node (node (lf 368669) (lf 3211535) (lf 368669) (lf 368669)) (node (lf 1333091880732508168) (lf 13422362641) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 8412670172896167501956) (lf 15504023779)) (node (node (lf 99516071190675) (lf 3473719) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 14631256122) (lf 4228259887) (lf 4228259887)) (lf 981897982156300482) (lf 136905372803301)) (node (node (lf 120407194820755) (lf 3309923) (lf 120407194820755) (lf 120407194820755)) (lf 846776247694688404) (lf 1531274456545656852) (lf 69826438324303)) (node (node (lf 3422855203) (lf 12483338298) (lf 3422855203) (lf 3422855203)) (lf 8523341871) (lf 69825498701911) (lf 136904768684216))) (node (node (node (lf 1302673) (lf 3424537) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 1966097) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 1603340847750348836)) (node (node (lf 47830433718291) (lf 3547567) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 136352864600136) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 1925227)) (node (node (lf 85837127663781805736280084) (lf 3178861) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136351858458776) (lf 1540282755446259734) (lf 131407411994799)) (node (node (lf 1351717) (lf 15704563818) (lf 1351717) (lf 1351717)) (lf 4228259873) (lf 140202833862863) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 1157564758855909600) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 14227767303) (lf 125906229502117) (lf 125906229502117)) (lf 15235342531) (lf 1585320401457348640)) (node (node (lf 1543675923) (lf 3227941) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 98967321215016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119310502125765) (lf 13208364209366475784230)) (node (node (lf 1261025489527668744) (lf 3178833) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3959840803) (lf 15302606948) (lf 3959840803) (lf 3959840803)) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 10805829783) (lf 3473785) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 123709622493385) (lf 141303419347121))) (node (node (node (lf 1237127) (lf 3178761) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 16643981319) (lf 127005338427555) (lf 127005338427555)) (lf 125907571876035) (lf 1153045214162190496)) (node (node (lf 1220629) (lf 3244337) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 117659824472116) (lf 12684992683) (lf 12684992683)) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 7969822190145161560200) (lf 3539287) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387141674136010772) (lf 139653278580836) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5839151171) (lf 16175177957)) (node (node (lf 6509830173) (lf 1106053) (lf 6509830173) (lf 6509830173)) (lf 12685107357) (lf 122610245001371) (lf 3080313))) (node (node (node (lf 1286289) (lf 3326223) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 14362001425) (lf 92919941079177) (lf 92919941079177)) (lf 47834058006599) (lf 15772475619)) (node (node (lf 117110136283283) (lf 3391803) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 128655343566906) (lf 4228243495) (lf 4228243495)) (lf 7315497035) (lf 136904835899561)) (node (node (lf 981871590655615122) (lf 3457381) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228177943) (lf 14497259668) (lf 13503516619794991923246)) (node (node (lf 6644129827) (lf 14228168788) (lf 6644129827) (lf 6644129827)) (lf 69823216705583) (lf 69825364418639) (lf 2097388))) (node (node (node (lf 1433735) (lf 3162395) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 17046683665) (lf 58827831877675) (lf 58827831877675)) (lf 127008023044291) (lf 130307497681061)) (node (node (lf 5838659603) (lf 3195205) (lf 5838659603) (lf 5838659603)) (node (lf 3288703017) (lf 123159530176596) (lf 3288703017) (lf 3288703017)) (lf 6376005711) (lf 61030076801067)) (node (node (lf 10805813397) (lf 3342701) (lf 10805813397) (lf 10805813397)) (lf 94902964506261946789871642) (lf 122060287959238) (lf 140203773452463)) (node (node (lf 55528894275619) (lf 16644087928) (lf 55528894275619) (lf 55528894275619)) (lf 175926021685280) (lf 122610245099679) (lf 141304358756543))))) (node (node (node (node (node (lf 548899) (lf 1153061708313116862) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 1187975) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4765294659) (lf 9371954918371161194702)) (node (node (lf 927837191354318982) (lf 3440925) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 109961363914776) (lf 102816082665643) (lf 102816082665643)) (lf 8486466157489704943750) (lf 130307497435301)) (node (node (lf 118208171532435) (lf 3342663) (lf 118208171532435) (lf 118208171532435)) (node (lf 797232803100295312) (lf 136353669906516) (lf 797232803100295312) (lf 797232803100295312)) (lf 7449731143) (lf 131407546245323)) (node (node (lf 2214846491) (lf 3359091) (lf 2214846491) (lf 2214846491)) (lf 11584834533905444192282) (lf 122060220711062) (lf 9372026984762097385646))) (node (node (node (lf 565253) (lf 3227907) (lf 565253) (lf 565253)) (node (lf 2751782947) (lf 1785991) (lf 2751782947) (lf 2751782947)) (lf 55530236715075) (lf 141302345490649)) (node (node (lf 3422740499) (lf 3408169) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 14631108648) (lf 4094009387) (lf 4094009387)) (lf 119310502125705) (lf 128108608643239)) (node (node (lf 119307280507017) (lf 3375445) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824099) (lf 17047437438) (lf 12550824099) (lf 12550824099)) (lf 12396644407632502292496) (lf 59930565189677)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (lf 4094124077) (lf 136903762026649) (lf 8892402629997261095088))) (node (node (node (lf 79790579942186610048679940) (lf 3178765) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 10201735192) (lf 1384489) (lf 1384489)) (lf 125907840344261) (lf 6778806307)) (node (node (lf 29139004497941) (lf 3424565) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 128654940913716) (lf 12684992677) (lf 12684992677)) (lf 1486246156383649867) (lf 128108608659625)) (node (node (lf 1270046982769172498) (lf 3318163) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 103915996995733) (lf 16108044394) (lf 103915996995733) (lf 103915996995733)) (lf 51132995624981) (lf 15906676941)) (node (node (lf 725166411895472272) (lf 10200743941) (lf 725166411895472272) (lf 725166411895472272)) (lf 516155) (lf 122060489179290) (lf 141303956185305))) (node (node (node (lf 1679493) (lf 3277077) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 15033573472) (lf 128105521160357) (lf 128105521160357)) (lf 56630687883331) (lf 8634112179769926238370)) (node (node (lf 6641530511650192507012) (lf 3277117) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 117661166649416) (lf 12819243183) (lf 12819243183)) (lf 7315497029) (lf 136904835670185)) (node (node (lf 4093878299) (lf 3457383) (lf 4093878299) (lf 4093878299)) (lf 1396149972701069334) (lf 52232641470535) (lf 140203907735783)) (node (node (lf 15235063971) (lf 15033171973) (lf 15235063971) (lf 15235063971)) (lf 140200551866527) (lf 123710025195735) (lf 17181802684)))) (node (node (node (node (lf 1597573) (lf 17249067233) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 11275395112) (lf 125905424130211) (lf 125905424130211)) (lf 5570617411) (lf 9371954918370892693662)) (node (node (lf 401425) (lf 3277089) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 123155503644696) (lf 129205167038635) (lf 129205167038635)) (lf 44535120437257) (lf 1062975421309026468)) (node (node (lf 1253401) (lf 3490121) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 125358687682646) (lf 434227) (lf 434227)) (lf 14966989007) (lf 130307900137643)) (node (node (lf 2080595991) (lf 3506547) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 119311441764505) (lf 132507192107217))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 6912548903) (lf 15301927012) (lf 6912548903) (lf 6912548903)) (lf 55530505183301) (lf 141302345490593)) (node (node (lf 10134659219) (lf 3195179) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 128654135607336) (lf 7315267629) (lf 7315267629)) (lf 119310502109321) (lf 131407143526599)) (node (node (lf 119307280490633) (lf 3490133) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661834773) (lf 16107962464) (lf 33538661834773) (lf 33538661834773)) (lf 8265082710607389065360) (lf 132507057873101)) (node (node (lf 8191210140627843104918) (lf 3441023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074925) (lf 136903761928345) (lf 811091))) (node (node (node (lf 6198790635083801870468) (lf 3293453) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 12080783412) (lf 26940786647049) (lf 26940786647049)) (lf 8412634141899923931268) (lf 7181459523)) (node (node (lf 83417800140907063963435012) (lf 3359031) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 109963645616186) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 136904835915977)) (node (node (lf 120407060603027) (lf 3440993) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571364) (lf 17047617662) (lf 846777897163571364) (lf 846777897163571364)) (lf 1531274456545771540) (lf 69826438324327)) (node (node (lf 1335331) (lf 12080021509) (lf 1335331) (lf 1335331)) (lf 516143) (lf 1567303803253391388) (lf 140754200363224))) (node (node (node (lf 918828892453732484) (lf 3277079) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 15436226662) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98531217821735768159698950) (lf 1603340847750594596)) (node (node (lf 7822230220957885309060) (lf 3440961) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (lf 15906480331) (lf 9150634525732254580904)) (node (node (lf 4093878293) (lf 3441003) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 1540282755446358086) (lf 140203907735727)) (node (node (lf 12013887651) (lf 15435874309) (lf 12013887651) (lf 12013887651)) (lf 1144019321196232862) (lf 123710025162959) (lf 210015244632126)))) (node (node (node (node (lf 1335443) (lf 17249018081) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 12483354682) (lf 99517413531813) (lf 99517413531813)) (lf 13624713411) (lf 53332689952801)) (node (node (lf 1450129) (lf 3522851) (lf 1450129) (lf 1450129)) (node (lf 129205167022243) (lf 16107372568) (lf 129205167022243) (lf 129205167022243)) (lf 1477224663142154248) (lf 61029808136231)) (node (node (lf 1261025489527685140) (lf 3293515) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 483379) (lf 136353804124246) (lf 483379) (lf 483379)) (lf 16040714443) (lf 129207851638955)) (node (node (lf 6375596055) (lf 3408249) (lf 6375596055) (lf 6375596055)) (lf 102816351084699) (lf 136903762043081) (lf 141303419347177))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 15704580202) (lf 96218610196643) (lf 96218610196643)) (lf 97926681079912863791333380) (lf 1153045214564909216)) (node (node (lf 12013723795) (lf 3457325) (lf 12013723795) (lf 12013723795)) (node (lf 90673421238059478307651620) (lf 102266661453876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8560262142083443769540) (lf 1071984270166999206)) (node (node (lf 7969822190145161576596) (lf 3424599) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1387141674136125460) (lf 128658162139236) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 5839167571) (lf 130307900350637)) (node (node (lf 6509830175) (lf 57349) (lf 6509830175) (lf 6509830175)) (lf 103916399665309) (lf 9150562459341049888920) (lf 1859763))) (node (node (node (lf 630813) (lf 3244303) (lf 630813) (lf 630813)) (node (lf 1333091880732491784) (lf 13422960712) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1630279) (lf 15772459235)) (node (node (lf 117108257235091) (lf 3506487) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 123157785346106) (lf 7449485359) (lf 7449485359)) (lf 1053955576194228418) (lf 132506789388489)) (node (node (lf 120409073901723) (lf 3375461) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 119311307415701) (lf 69826438324271)) (node (node (lf 6644080675) (lf 13422362629) (lf 6644080675) (lf 6644080675)) (lf 8523341855) (lf 53332690001951) (lf 1153058409375531192))) (node (node (node (lf 1433745) (lf 3473689) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 1966225) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 130307766132963)) (node (node (lf 2080579607) (lf 3391811) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715651750) (lf 139651399532616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1062963875027697860) (lf 61030211084387)) (node (node (lf 10805813403) (lf 3195245) (lf 10805813403) (lf 10805813403)) (lf 136351858360472) (lf 122610110881991) (lf 140203773485263)) (node (node (lf 29139809902627) (lf 1966085) (lf 29139809902627) (lf 29139809902627)) (lf 4094042145) (lf 140202833862815) (lf 1720444884026638398)))) (node (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 14228185172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15235375299) (lf 12986944728738600452128)) (node (node (lf 1812111379) (lf 3309861) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 102265856147496) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128106595147973) (lf 1612345298024710182)) (node (node (lf 101715094462613) (lf 3211601) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 15436824678) (lf 3959840787) (lf 3959840787)) (lf 1712209) (lf 1062978719843958954)) (node (node (lf 12819112095) (lf 3506553) (lf 12819112095) (lf 12819112095)) (lf 846779546229620890) (lf 136904298930389) (lf 141303419314385))) (node (node (node (lf 1368199) (lf 3211529) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 16644104312) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111747289283) (lf 1859683)) (node (node (lf 29138736029715) (lf 3260721) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 14631206964) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769480) (lf 1071983720075411622)) (node (node (lf 1269787) (lf 3277149) (lf 1269787) (lf 1269787)) (node (lf 103916265447603) (lf 128658296356966) (lf 103916265447603) (lf 103916265447603)) (lf 5839151123) (lf 132507057823949)) (node (node (lf 6509830169) (lf 139269) (lf 6509830169) (lf 6509830169)) (lf 12685058221) (lf 14899962058) (lf 3080313))) (node (node (node (lf 1417361) (lf 3522835) (lf 1417361) (lf 1417361)) (node (lf 101716168335497) (lf 14362484822) (lf 101716168335497) (lf 101716168335497)) (lf 56630151028807) (lf 15504007363)) (node (node (lf 99516339658901) (lf 3440955) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 16107651130) (lf 7449468967) (lf 7449468967)) (lf 5436448837) (lf 128108474212521)) (node (node (lf 981886983818403986) (lf 3539301) (lf 981886983818403986) (lf 981886983818403986)) (lf 170428463464486) (lf 118761551593620) (lf 132507192090855)) (node (node (lf 87650737709102135901454371) (lf 14362001413) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705567) (lf 69825364418591) (lf 17181802684))) (node (node (node (lf 1695879) (lf 3195163) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 17046839422) (lf 58827831894059) (lf 58827831894059)) (lf 127008023109831) (lf 125909316706469)) (node (node (lf 5838725143) (lf 3162439) (lf 5838725143) (lf 5838725143)) (node (lf 11215841098488869093392) (lf 125358553464916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7449747535) (lf 13355938164705535475786)) (node (node (lf 12684894365) (lf 3285391) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 999917878962077846) (lf 9372026984762366017742)) (node (node (lf 29140078370853) (lf 17046683653) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969645944864) (lf 140202699612367) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p2115874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb42cd8cff0fa5344e5f88956994f1b2436a8ca690bb03ec42e4d118ce627aa687c21b0db21a2a686c9c1003e1f843ee8c3787820efc61b4d0b8c92324e230869898c3195c3dc4c4f804a008c1878c4e936f115c249485d81e2324c4fd80f7136e217261bc74300dd21764ef8027004600843e0899d133e20d441b890d10f204740d881bf13ce21744ff85f1186e16444eb85870c72115c28f849290bb008401187c1133e20dc43c811d037e279c4ca883b1352233c4ef83d318c21ecc42e49bf845e31924dbcc9313f6008c01087c1133e20dc43c811d037e279c40c89f690bb26fc4db83d30fde1fc41af85090bc20b7c4a4882f80e620bc42e482b90b220ac4a285e0992703ec6494cfb82b2171a653c9ef19d627aa4a6c929134e2532649c9df19fe33ec65383c507a6324a684c8c512520ce4682c7b30aa1329e2c98d04991b229c0128021194e094c64689ca9a0f186424c4cfb99fe277c0788cfb078a341c649cc9313fd341e07889df19fe0f4c67d4d059a0a279a67dccfb1a0b008c01081bf023a21d441988ef1935340e20a84829a031ac43dc4cff902a27da67ec80b13fd33ee61b89e699f30ee43f24cf782b20e8267ac73f00dd22ae41c88aa99e71d643f64cf18fe233be618895699db31245f74ceb804e00946104ce9844a094a673c4490d111d163a1874499cb190434c4ce38c821a7a670cc8113b5337e2ea87f099bb180c66dc77b1001336623c86b4929730c44a54cd7999221ca62cc80318b2201266ac2f1010d334e419894e972b2e544d44cd18d921f3a667ccc911d9333643c8837133e1f02665c5d90c4213fc3f64cc9934e2312663c5d1198b307c3f64ca7994e27da661c5e70b0133064858cbf934e25623a2c74500dd32f64a98878981330243f74cbb8be2201265cc6e10f9d32de23c8584996b11142ac4cb3919e32c64d588ea995f20cc4cc4cad87e20bb41cf4cab934621f2654c999133623ba653c6c90dc627bc11789ca994b23bc651c83313321efa650c6e71879327e0d683f0993b1fc428487ee99370ff464cc3a30fc1325e190839a90ff269443f4c95845e27bc36489f699272014648c5fb13c5323e64288c2991b1b8c4fb4c8b89a61712644c7c118661fc2643c56f0a0e1fb2642c83b13521fc2641c3b907353206013802318ff14dc2a84c7d906a22a263dc7b5118626ac4c34c798bf213442e34c778e9201ba63ac5d10fd931ce3b3880298e330c44614c6f8b1a1f52636c5d10fe131ae5bc88c298d320c44b14c678ba21602632c0250042306e60d825298c717f42c34c61804e008c4ca8997107620c44d489290aa2276c2c485810ba217c43f889fe98bf2dc44674c5d97fa0cd262dc3a506fd233641c88cc98b318143b7808698af314c4944c5593521fba629c83118a3265c3e04c4f8f86265c4d388c50671313641b892e9897115c2c14c498aa2311e4ae89851259311619c8c43925e31064a988ca987f269c4944c3d86d61f5261dc3390ce230e65d188c8986f16042f389e2986b1f143f78c33932a30c64d589a8985f1f14616c69918572fc44ca4c298ce2309e5e087c2984b17ec2c34c2388be1a62610c6410ce1307e5b889a89147264c4514c1d9076236a60dcc11115130661888c17804a008c19c4c1588f2300a42ac073181a2152609c6c30f9d243e41b890e982320d44ce87c49803208443e814297f7009c012802317f611e44cb8c031062276c49489590aa21ebc3388c00981f11a42b785090d313036412887f0285302e49b8c09933626ba603c4790d75240e4c9890297f72fdc5fd4c0588c21252601c58b0b0530064f586550d8a1aea5ffc7670f552ff63e18bbf977e23125fdc7c513f52fe640d87ce97ef11e42cb858297eb220c459c97f11652fce187822f06721a7c4618bf1935625825f7c4310ce12fb6320866e97d7204c2d687d297d316342c04be7861e26a44d7883b1066230c47588d3066e0ff4088836097cb1a3434584f50e8201ba5f1c68d0d1613d42264bdb8a362f6a5f0c77d0a36021a5efc2970e412f7611c86d10d7525ae4d5896a97b70bd40434bd9902220025ebc66100392f56321870297a713bc15f806e97a30a441d04bcf89de1f725e6c38f0b812f2e143839c97930f9c1f28086978f19843dc4bc58cb61ee25e1c76d101a20025e0c959177f269c4cb4bbd8f7e2cc25ddc0ff01fa2eca5dcc35f0d362ede46a8bb5930a259a5d9c23104662d7e5af800897630cd40fa868e975f02dc3dc4bad87ce18144044bab817a0ce25d4c39b174f06b42e04ba582b217025d1c83512b92e8607d8360973f08bc1af4b9d8c0217fc0434b9b9062231419b4b998cba1ee25cbc82300112e5641d892697271a3c34486dd043d2dfe004820516fd2e461de8b6a971f1c6c39082cb09de01ba5c6c80b10092e2e42a884980b620944244b8984760bda5c3c81f00112e1633184d30e3d2e0e0668b8180122dfe02d881f1346211a5bec7c306be2dee4ca8b799356233a5bbc80b10012db65b6885296eb202c4014b7392662dc641d8b6f932a1ef25b6c9a312392dae39d873900dd2da62688b678bfe16fa5b2c3db0fdd2d8e23c857c96c3133c2104b5f80e6208c4d2885496bb21540394b5b930e26ac4ca4b598832105c38c4b5781c6157a5aac15b001601ba5a9c02b016205e40ad807500dd) (q (ReplayFast.packedGroup 6 0x11846bd8a7e9ae329cc32181f5084635d452b843114b61a7453d87c3133e20dc43c89951076258446784271af21d343a787530ea229fc6b8869f08c235ee52f858f148e200c1e28d7a9aff0e941fe4d7b94062704044835f06ca075418d80f716bd35c63a88d7b0e9e35c453f4d7b80ee01d41e283e91af6293c6bec3b90fc135ee50189c101120cb4187837506c2163c5dd8a5e9af31a6434d84610916117c52f85890b1e299c52389671aef06fc08d49679406270404480f301ee2eca34ec099012e024c2c685a70dc6297c52387ab04e609e4230874d044a0dac34e8a4f12ce0c3c07d883511aa0d8a6bac6930132025c049807900ee281c37287ab04e612ec3a6822508ae1a744b0883b132a1f0c53d8597048a006c2434d7386220e9419a4d718e9a200c6b7c80d14ed2ffe04c8097101a2ffa6b6c5fb14c535ae423805a9ad3174431c4d679ac2295a6aec5d11ab9359629b8d638196153a6b0c4310cd9357e613866c9abb16fc5314d5b8ade154422b842309752e1e4108b869ab3179c5314d5788c215ba6a9cd53133d35563d68a769aa731342a74d5181960cda623c4310cda311c2a648db80e61d7442d8947130102ae4c388db07021ed405581429a9f30e433747f3879a1fca488c9a31221353620b84ed08a5352e320864316861d7c5a44d3f89e613c43444d3d847a1aea69dc76b1a6b08f435b4d2b88fe34f2694c01b08fa1ad435d876b047d34965948593161d346e68d8aeb0b262b9a68dc5970b522c32688c76b0f55342601e80410b0e288a632c6550d193046022811c937f2c642c68b08936f11dc35a48a990ba271c00f89b9138230444df805301e22e544e589d71a12277c69589db136e31944e780e31a2204cc0d8802500421f0c4ce8835115227dc013890d092a115c60289ef04a608944cc883311de265441d89a906ba346c1fe86bf07461edc1a84d11972a26dc60889cb137e275c68489df18ca273c01280210f86267441a88a904ae27dc013890d092a115c24c851f180a27bc17c8253044a265c4188959132a20ec4d4885d138e346c35e87a91a6a352a684cb95137e275c078802700421f144ca899d107620d44d4890d092a115c4f18d250b0d33a62c78582937f2e544db89bf139e3196013802500461f044cb89f7106223144ac833d06720e8c3d887df0e461cf46884bfb8d961ada4dfcb951822272c42e89c7004a00844df89df1a56276c2d280e30f8626544cb899d107620c441a89a912b222a4129822f13de27dc3658d1b18c926fe5ca8c11139603c401280210f8626fc4ce89ef106a2fec4548ce8937f2e5460889bf139530465ca8d3b10ba271c1b48d0913be34a44eb89b7172a34ac4ed80e31a56276c013802500421f046088995132e26744f7883b106220d44d48959121a27dc3668d3f13d619d424c87230a3e346c3d14d3f9372007c32a821b06a61a34192832308860072686c3c707f9342642e89c71a7e163c4ed8b951a1a34244e74d0d936e34344fb4d498ba2346269fcd29172a03c469f4d3986061eaa694cd291a72273a694cb9510ba271c69489df1a9216946a34d4b8e4619d44f54d49972a34a44ef885d138e0da402680f10272038c6a3cd2b13b534a642e89c701e216642c1885d138e03c402683690b3204e45ca80d518a611e44f789591a5233ac04089eb0dbe27044dc801f08ea11c4043801d041a351611b82749a7f34fc2c14d4398ae154269fc9d708ae009c0108d3e9a8326144864c119822301269fc495182330444864d0998a6342269ec7690d6926de5ca89b71a77313c4e74d39989e2e5269bc74d198934d6012802106d2272c129822f13ee1b044f74d2f8c7e324611286be936f32445ca885d138e26dc3e08995132e20ec41889a9125232044ed85a113ce34bc4fb4d33844a0d7a698c3db19bd34be68f880d13fd30160138021180926de42e89c713be16642ca858f13ae279c4db89da9a5b0b5c20049b7972a03c4013802300421f044ca8997133a20ec4188835135224a4486855513ee20344ff8d190ba2184c4db85869a571f046408c3f132d34a64e089b913c6160c2c085fd0a32021a648cb9510ba271c3e08995132e20ec41889a91252324464089db1a4f038c2ae4c9181e232444ef4d258bf6174468c89fe9a371d343b389ff19c30f4c3f74c65804e009467089eb0ce2319467ec63f044a1ada670c4490abd32561b687d2991b20ec499856e972b27ec67e885d138e2e544e78d1b13be3234012802306de272c1878339118a232c4188837114e24bc64a87cf0b4e3382691c76117b1346e42e89c70b361f4c42e89c70b362e544e7802500460dbc4e5830f0672231441888a70f9e32560128021192933f64fd8d1b19fa205c4f34d21907626a466f4cfd972a273c0128023061e0ce4461883b135233f468fc5d51a31346e4fd8d1b13bd342601380250046342268ec9ab12ad346e42e89c70b362e544e780f1004a008c1878339118620ec4d48c918b02174468c8c9113fd34661e987f09a2f175466f8d15981615ba67fc99b126d329e4d58932972b33fc42e89c706da2e54646c7d10fa6169c4ed8c81125220c46464b9599fa33fc5ca83d3102e279c66f89a91076255c65389f6972b33f442e89c706da0f4c3ea85a70b5a276c4f38c81172a337a64acc9504a533fe4ef885d138e) (ReplayFast.packedGroup 6 0x28a34ec4610d3d02ae3a7869a814729cc4c4869d149636cc53d882501460ddc3e18999106623bc4ca883b119e080c5278643067e0e8c0fa80ab07721ecc52983c7103f0d7c12483fa814736cc53d80a30d3a292c3e1899d106a24344ca883b119e208c1018a4f131207d45398643103e291c07185a506aa295c18683211b4e294c1e3836106be15ac1258dd10929207e6d98a7b01461a7452587c3133e20dc43c89951076233c41185430406293c0fc898903ea29cc3218a031382375c1aa830d1b4e14f429f80fb06c600246e0824b1b12207a6ebcdb314f6028c34e8a4b0f86267c41b8879104602f407d8dc09bab14f45c34dc38ba216fa6e0c119022e011452b859d18ab06fc5334825904636cc53d80a30aca1a745258203149e07d44128a470f8626544cf883b106e233c43c8c55069e0d5c18680bd01f60d8c125811898ab208c0518db314f61a7452581f50406293c2b28825148e1f0c4cf883710f2266441988ef132a20ec46783b914a63154533859d14ae01146dc8353017a36f607d81189b730c346d6c0fb1a1b0f1c1b04c558772294c1d181bf1a19209604a809300ea281c071835302660c9408648239b6629ec051869d1496080c52781f9040226244ac892903ea29cc321805d138a296c29b8dc51b4e208c5338c551b720d4c1a78431017a0e8c52b854f0b56291c074809b0f8626644cf8833106e23bc43c882498ab29cc49489890d3a292c10081f90406293c051895914b6190c29b8da703ea01e4030805d138a02ac5238dad18aa0d546dbc0e9003202c426b85c514c536b66e28dbd0a9e10ac6da4c5594e607d449489590d3a292c10081f90406293c6d98a7b0146190c4c48a5b0a6e369c6e288230772294c3da831f074602ac52387c3133e20dc43c8999106623bc53388250cda250e53b872310fb20643ee482583f2080450189c1011210ac2a58009103e2084423805b0372370a411c64314b614dc6d3856503ea18442da88230a9e02f405583529047190c29b8da71406270404485cb00b6211c410881f015636e42158db6815704c46d6835481471a745258db314f6080c52781f9040225644948a730c8627040448a5f18aa16642c785951b82295c52d8a670e461c9433587c314ee26544cc883b106626a4477894f0146172c02d88470fca1f7441083a30772203443e8a5314fe0c5c1e38d190bb602aa051ca03138202242aa854d014614e4004881f1046208441288471286016c0de816f0c4618741fe852107a60f442f24dd390321f9a62acdb30d3a297c1bb8c549ba3108c2b04dcf8e461f926e6c22f0d3d37062cc858f14ae358452d4c558d3a292c6d98a7b0406293c0fc820112b224a40fa8a73140627040448c55148e16642c7859514ae296c53384311b8a370405e85550aa2372e2e58dc98a7214ec5c04dc1812a024c099835706a603c41dc830d14a60f1c6acc7c316f60d8262ac69d149636cc53d8203149e25640fa866914e635642c48a6718aa0e8c1dc8a53037e1f144cc8833078e23bc1fe4c5594e601dc503806100be0d3c3db83230fc208fc3f2874b0f8a1e343cb880d132a1adc53f883b14de1d3c1e98c549ab3043c1018a4f03f208040fa8a5b1b820e8c6e28dc91ab229da6e4ca07138a02f46da8353080a371e1918325003937163218725086619b26acc099012a371453388191ab218e26e2c1bf0f8a26644cf8833106e23bc43c8dc38806093c08e4dc180ba27141a78357064a03a26dec6430cda15542a687251b8136ce4ac8a730c8636cc6de4dc18a7236d26dfc8cf135621c26dec66d1b771c8c6d78a769b73190c29b8da70aa202f41a94d558132025c3918d549b671a7452581f9040226244948a730c86280c4e080891b52297c6d98a570b4616a42d78a5b14ce291c219842b0a6e36d42a785cb00b6211c410881f1b6f002418d87b49b6b280c4e08089018203245c04db388461a745258203149e10c452d8a7700f201d4030805d14c620543f0856107720d1c06e815b0b8a135c20f87b89b631b245ff4daf902a1f726d6c3b914a636ae18b87b49b4f0c343da4d9f90161f7234ec1f5012e024c34e8a6f1b3e29ec368827304f208943e5836b149e0c3c6d38a769b53165c2c68a570862296a6d3c099012e2ffc3d58a7f0e9a0f4c6d2c35f1b4730244694d9f8d3a29bc0fa8097012601dc02f8d9f04e6089411c829b1b3e29dc5ff8a7f0132025c03b80750f82265441d88cf13520fc41e9835f0fde0c3418b874d14a61e9c3d587db073136861e983649b3f1b3453b4d9d8ae6122c08c4d9b8372031c08b4d99801222846cbc9a5104536560df8402972f20942158b9697172e2c0394d9387461f92158c2b11b230aac1fd4d8f88ae15ca6c6c0fb0ae5362e15882ab0805362608d8821037221840694d8781f60d8a34ec69d14ed36161e880ff1af70c3c1b0469d83ea35ec34e4d818e061c0426e84c49af729cc6c087cb14f61ef44ca883b135235ec6c1c74f19c136063218097012609bc13c82250f8e29ec3de89951076258434d874f1af7203453f469d8d3a35e639187dc9aeb031c19b4c7f819631fa34ec95914e6190c34e866c9ae31a6c5b8cb7112c11a76539864303ea108c6ba8a570862296c34e8a7b084e025c04987c3132a20ec46789611ae209bc112869b0d3e1d343a787530ea2))) (q (q (ReplayFast.packedGroup 6 0x1c62719c0e30279312e0788c4a92c30c3c19a48cf919e25841af869b078a1d344014e3181ba0d52717c37706a538b61b980e306ed38ae1018bec9a3b34744674e298b363252713c3d30fe9389604c8097102a1b243d54e238e4619b2669ccd30f79388604c80931c3f11e43678597097d38762cb87d49c371efc53d4e1981960ce2634cc691311385e1e98d191c2b0d7c709c9af11a7266c4694e11935e383e4cd89649c1b080c19a8c3917dd354e6a987c29c17197438c4e098f82265441dc83b13523462703c3a50701381649d895311ad380e6d5835f1312269c46849879076261c3da4e01802e00643334dff926a269c4c44db39b661a7a6fec099012601e45038061138a121c22984ba97af281c4e2865f17ad37ee0df87c10c3a334e66989989bf306fc30e4df394be2dce29b8b730ae137066538994926f24dc19b4da787720fa26b6c099012e1d846aac72d0f5120d65398643014620d4462866f12ae20ec4c389611aaa19a404c8097012601844e2881117fe1eac537874d0d32115c2308a570b4612ec52d84530a6e10646d387b8918b231453b4d55814629cc3218099012a355453385ad0b52167c5238a5714b614dc5f78957107624cc67685d1102e18e26aaca7f14e620d405186430132025c53b88c50cde255c41d89a9102a1eac3a6882292530e8c19a4835814629cc321883514fe29dc370892914ae19bc6898d6c921717ac31c4835814629cc321883514ee1b8452b8bef1aa920d64ab883b106a1b843648a5714de242c29b8d5594b637cc53148478a6e153241ac7c700be19a40308dc0906719a4030805f108e20cc3e386e11b8120ce419880b1066211c2d18a5b0a6e028c53986430cd2026404b809300c2017c6aa866f12ae257441d883512c224b42a884230976115c3ee874b17fe1eac537874d0d31356e6358360926f329c461483394ee211c2d18a5b14fe16a453385d51066026404b8df8906714dc04c8093135226bc41d8833124e24dc6ad4df588ae12ea423ca5714e6028c4238a5b0b3e299c3218099012e37d453f85d514ee24a43378957107625844d48d6d1bf31fb43a68df7902a1eaa6faca5714c629cc051884714b629dc6f9c8210cd201d4030805d138a20442b087e1089e105c20c80190b8a1ee41c7815a9be3255c6f7c83b126633b607d85709253026404b807900ee1c8c46287c70d921e243d4490b88c220445398643126625842b786990ba21d3440048c5902a3552423c643108d20860518a730c8602f44858a47118a296c410859b0b5e24a2410ca730146242c52388c514b602f4321882114ce16542d5892994be295c423c537086233b2410ca7b14e6028c4858a47118a296c321882114be166452b8831984e2fba410c61114f629cc051890b148e23142b285b1091229cc051890b148e231405e8a5b0a6e190c50189c101121ef44ca8997107620c449989a9125225646f485510cde37142e5842b0e461c9c02d8a77108e37844108a7f11fe17543f6856f0eaa1d3c23648c5817a190c2d380e314f6293c3de8997106223144ac866f0e4637b66c9833c9bd70dac3e84de98a6e153a0dac1b50c41379e29b8b5b8f6a2d6c3e14ddf90161f826b6c6c91ada29ba485c90b0fc2242c334806100be377c53d88150e961f926efcc271bbe028c5398de38c8619ba6efc90b1b9d376e40687de92170e8c4858a7b1bb61c8c53b8ddf0772294c3e18995133220ec41989a911de378c6f2cde114fd378e04c8097079a1fbc1fe874d037e1ea440c8a669bc320343ee4ddf921629ec1d180bd0146377a6edc90b14f6028c6ed4ddf949e37765fe833c9bb729cc6ecc6431b77309c3374db79ac210c4624490b821e01e4030805d138a242c52f858d1b6d242e6dd890a9baf005c00c86670f7123ce4da83fd107320e44794dd189ae1712485c825121536e64d4883b12ae19ba6c4c7890f55242e0518a730c8619a4030805f121619bc4ab883b12c2362452b8db914de1b246e0c74b0fb936e6230869f14ee1b8c6d9c22f149536263708a769217028c53986430cde257441a88c912161f426b6c461121b1d3c34c490b874602f41a5833d149d209640a8a76904717543f640a394e607d4051883110e62344476882314f6242c4128a4b0406293c486832107720d3a486c64303ea20945258203149e294c48680bd1ada297c6c48a470b4e16bc52d8a570a6e10c42a889271076261c6d54d899496294c48680bd1ada297c07d8db29adb164c2cb859b14ce295c52381bf182124360fa809501260d4c1ab830d07460f1c1b0835f01e2092409983f9148e06fc6dc8a670b26297a485c82314f6028c418890b11da234443981f50f9a2434527836b06da292c5238d6d14a60f1c18b836106be03ec1128249049608bc52f8a6f0b26165c6d48a6714ae12540df845707f2047435d83a3017a1edc1aa4d6d904629ec051883111a22434527836d148e0dac525887303ea0c846c48a5f01f635b46d9c119022e01140df8a570b52299a6c4c0a3106223444118a7b121a293c190836d148e0dac525887303ea164c2cb8a6714ae06fc022811d1adb02f4629c3b906a924363e687cb03ea025c049820314960dbc1398a47044a0c3c1b1835f01f60f141e98a5f14fe35b44024879862e0d8241bc22f0d35209604b809304f21b8c53b482398a6) (ReplayFast.packedGroup 6 0x3b1e03580690e953ac63f08cb18b8216fc165817b179e01ba1f6c1a9035a2fa21f5c3ed01020faa499c1bf19da0ff465889329cdf11843de8dc10ae930261f185df0fe1259660489649bb7174c31084fb0add3426035806d078533563df8c2b0d3d31661a9834f030203a25f1cbe3188f00bc3464bc989e614ba5aac641188d1e466848a270f21256618b88cf878e0d7a453c6e31bd51e4676888a71022316476888111972229c5aa876f05ce20042f88ec70dc6342466a8b1f1022229c65c8ed10f222f245aa876f05ce20042f88ec712b21ea446789d5156e1d14691c3c10fc1233e40888a719723b446848b550ede0b9c40085f11d8e348c18b88cf154d26264c487b4919f08bc66a8b5505ce1dbc40888a7100217c47688cb91d8e25643d4872d1d861c8c68487910f76159446789ab12ae3ac4767866c9a471b5458e4b55914e3b445aa80869983083c3454b5590221814400874d03522fa469188a71da22f241e28d0919aa32e473785810b0e166c22b8d03090610743dc830d1982376c1a2833f16aa1f443718edd1d862c7c76d8aa699831d34391873d0f161f441b58edd1d862a9c76d8b0115de2a4c21880450cda330424a4edd966a2cdc55586491db708bc75686989a133b4445388110aca17ec40288011a121dbc0438ed9834a17023c8ccd51da2204465c88a70aca0cb43c885fb100a20046848bc90ede021c0d48e6e9daf1cf43ee4cd59da2229c40887671ce6334436488030c0a15dc35e8b9d807e33523c8ced11022229c3c88b9d1dab1dbc769c3e510052e765138b9c9da3180c5e14ecf88622ba2766c3030ede1eaa3c8c81119721e443f04e61805600bc2af4cb98b2e32e26ffca27010d2d5636a86908f2320444538e61061e3784165873d0e861e2c3e7859b0f2217ec40285c1034a05ec5aa47918f7637fc58e87670f222c7a764c2c30785398645388111002200c2f886030c0a39843e7859707d20b9c763c7a50f561d0c2974e619022229c40188010c0a17ec36486d50dc21b8c4ac83a307d20b9c3d487230e5a3ae44ae830f163a3b0c5538ebf160236a67068aee92bb16342ae49598f321f72453c8111ca635b46f087e114d60e8c7638a53114e200c03b807507d1229e3918a730c8620443b3878b14de1f443e7859b0b2e36a40518a4714ae19cc4ac895d134e261445388c91d5e293c1b58e6114953b1e40887e1074637843918e5314d635b453986430772293c763878b0f9e16342cd8da90146296c523867301960c3c4af88cd066d3b1e7298a6b0132025c4088e250f5629bc3718a4b1d830c3c75f4b9d810e2f2430288048f2320346f0878b0f221c8c3b387611d860e8c5ce84311c1a19b44ab895d135626144648337066a032c0fa8a0b13922a040288273044a233a5cecde10ede276450d874502f62e745744ebf84063afc7154dff9bfe20347638de11d721d0c3b3876f0eda15742b0802f0e8a0ef4760858d1d923b2e51f80869d8300bc1968ec1162d3b2603d858b0c0a340c40281a90b0d3b1e3b3832d0ede1db457c8b07143e27740438de10c0a1e2c3a288050f9e0ef40d485971cdf39bc2c34ec580323ad600d8e6c9bff3ad43b78dff143e27746f0874502f62e7457d4dff8ece1d846ff8ec38c82190c59f4ebb82f617126ffc74d0ece1d843b68ebb1bc136ae6d58dff19d931a623087b518d21a62429c9a310a53b062d1844f0032006c20c8e6c9d7f30e419a4ebb9d721d0c3918561084600bc3a28ebd0aba05ec2e28ebb163e11846894ebd882e135a75dcb250b462ba2689c6991a2619b275cc02b03021d1275ac76f145e27b46f0874502f62c745cecb9d0b813ace3da8dff0add30de4f68c3715853ac66f087e11d623acc75a87451d6f00ac01785609d6b06041e0855d0b1a2b2a759c9e1186e2af2758cabb13ba30da757c31106693ab65db835e9d5706fc1fe4ea990221f3a4d4c9ab1352347a753c3e910113a9619087b89b8f27145038dc69257266c495495b9336256a751c43d1cf93a8618687b890eb266c43a4e8f9d1e26c274fc20317e53a761fe8cb306c13a6e38b85c69d33162c5b14e978e9a338271fc3c51c7d3a56324874f106d3a4e62f836491b323d446c4c2d985a1ef2748c74d1cf530b63208c2c9d1f2ed434c4e8d8e2e0e82745c3c714a53a261e98a7e9d0f01d402e8e858172056a741c3a51c193a0600c847d0212161a73fc74d0e3539f64e28a071b8e1ee273dc7bd133326644cd8e79935e338273bc3c50fdd39d60df86229ce720343b388009ce315bc34c8bb5127139be241801900361074736c32b0f7139ae04c80970e9a1d3c3d4872d14e539a604c80970e9a1ea4712872d1ccf29bc3a78a729ccb38443f64e6384721ada730c22f008a094a72fc3d31af539763a687ee9cb70c846304e598d861ada72bc8170c75395619287b89ca71cf404c8097102a1b543d64c418caa086c363868c925f24bc62083369ca310c462bcc570a99393e2308ce49c9b03ec67683d31c0a0d82725c3a30fbd39261b08bbb06bd215e42b80729c8f1b043444e458e9a1ea24a5c94b0c39390e709836092a3254c4a84e4180ea281c07180dd021138fe07883608e2b1c5426b4e33812a024c1b685a71c6538f63b3876114de19245394e3b8ba2382271cc6411b9938de03a8a07023e02bc0844e358f0e)) (q (ReplayFast.packedGroup 6 0x56a79fc82114d53cf64bf893b1e77190c3364c47805a311a79cc3db0fe13cde56d83171e6b0f6c1bf4e39967a2ad471c8b448c0f181c28e860d010206ac3c386a90b053cce28e87871e6302043074efd8cca182e19187b88c0f182c04186069a5301fc03d860e94871e4c3cb8718947f198c3dc4a3b8356043251bc65f0d6928ce19187b903ce0d3a517c35106ae0c8c1104051812601420efc3170c86089c0fc828106c6077c46a4a2b8aba15640728ebd144f056c2e24a238cae110c26985610e32268c2e2873516a5287e005800d0655286e07d8a8c942f198c332801c940b005c1928a04942701ac0ad4a0f805a00ac1ab4a0b808200fc35f4a0791ba1a7c2b583629337078c4cd4a0581ba27961a98351058e08824dec4d3099a113c2ac49b98d9e1f524d5c31104060cd24d3c4d30841269636d87d493471c6415f872093370aec10f499384022fb24c8c65f1a5100764fc801c931f27844c7498d93ba26324c5c9e9131526264fe8988930b28044c2497f93ea25fa4bbc9d912ed25564e8895492a727244a9494793e2251a49dc9ed127524964e6892492432754490491b93ca246a043c9c5010d245e4e289169227270c489403b805200ea018c9bb006123a600f88e8857300b477e405385c60ae2028c02900a5013e014804e809700a40284033811600ca023c08b008d0126045804a806700cc02440478066011a025c0330095021e4de8086802b005404340138026021a008c011010d007651d801c931f288c00e498d943e00724c5ca2b0039262651f801c930b290c00e497f946e00724bbca1b00392556509801c92a7282c00e49479466007249dca2f00392496507801c9243285c00e491b944e007248bca070039244e502801c80fb01f400e407b80f60072020c041003900fe01f801c807700ec00e403180620072474c9b9003901fe03f801c807b00f400e405b91d2016a004c8e9001101ce4a38072920b251c49048f9928e245a422c947108921364bf884c905b25fc416482992fe20a247bc97f120922fe4bf88be908725fc42148279326209a44ec993113921b64c9886c90cb264c4324841932621022a0c9a50a8123d64d2897691c7269448948af934a22ba44dc9a51135218e4d28862915b268c4564869934621a2448c99b112123764d389888827269c209485f934e217a0bac9a702e922de4d388dc90b326ac42c485b91ea216a056c8f50159225e47a88e290f723d443d450b92a6142a442c953110922564a9893a856f261415b41df930a077a3dac9910f69224e4c787b49123262c3da4887931a1ed2329c9550ca5150649285408a17246c285441391ee104a442c8f908250ade45b82b683bf22540ef485f9126077a42dc89703bd216644881de82eb22140ba4851910e05d2056c85f015901ce42d8072909b2164039405b90a2016a425c84b00b520b6426805a801320b4004482990520022413c82700112f7e3328bde9a2719046894d29802a34a25ddc03517752ece01b8bb29baf02e46eb4e81802a3a02797c64119a93c6e32b8f1a986f1cf461b47d786de1f5a77cc36f1df1320e1908c829a77198469d4d3d8cc234f25f0c04117c1040601a810085ff023c17f41c1811a0702068c02301a1034e01180d2840f00941034209804a082211ac037046911ae01c846a88df00e4237446d807211b221bc027086d10d6013843497bb19845ee404980420122023c021008d149e04885268a4b0244292404b8042012a067c023019d387636d8e1c9dfb0aec77e42b9812e0ae25e4c0991791340e0208d029adb20346b64535813214d2243c041090d12060208480890b010424244838082120a228c02f08a1014e01d80528a5f02642974533813214ca298c0990a61039e01580e681d700ac07540e9805603a2076c02b01d90c1e04b83068617025c18541c7812a071a0e6c0950399013e01d804e80a300ec0284bdb80822f6a084c03d0211042e01e810a848700fc121423f807e08fa086c03d02191136017844c81df00ac0774309812e0c220e5c0950395090601f8240848b00fc1224453805e114a227c02f089d11560178454844700b41114221805a088210fc02d043d072604a81c89dff00ac77f4ebd89da3af26a6c02f1a993cb636e87d49b1f0d941b082250f66363c35e4f2b841a085c14d42b985720c22794c4d10b7d3c9e39687de9e4b134432e87730e313c8e20a86ba92e326144b84f21809a04f278fc70f0b89231e4cd88c69e3b0ca41cd496d934e25b278dc7350e3213b43444f19834e0e6a398c72f0e6201ba78bc28f0731214e42980729e2b0afc14d4f1385c20b7c1af4f1187c63c3e2ed87f0905720ac039484f80b6251c4274f0d8f5e19b2785c30f01f60d8c70285749e130894078836298eb31d42be4d979b2e0022783c2d505a60d7a782c3a31e0702f419b4f018f6633b247ec9a511f91f5e37385af0fad3bfe058817901d93bf60f182229df707ac0f483989df301342d7813a9def03ec5444ef5981633b2779c5af0fa93bc63b888089ddf08c4326869a9ddb1d3c3f64b6d8a4a2db40394eeb852e0e62774c32107313b9e21e86889dcb11c42be4ee38bf620220e4c19b02ee0722770c6dd0fa13b7e3738e1c9dbb26bc3f64ed1888e1a2267ac3a1073205ec5c747418e8233d247fc9a311fd3b3e18b83db0701) (ReplayFast.packedGroup 6 0xcdc1fd809f02860b447af4eb183ae3f547584fef802a004401f4fed8e02137438147378cae1cdc3474fd98a463e4e02284989d630de47588a0114fe2ad45848b510fc21f7465883a305963fac59e87331fb20f0a758ceb11f262c1a7e6c2030c8238ac3ad8fcc9f03190c3ab8f809f272a8c50e8a591f26176c2ec8fe58f7e3f6e4cb89a1199222dc41c8311079a0e947ed4eb19fca1f843ee82cb07463adc1bc8f911e72174475885c10b7e018403c8a7b16a63fac2b08a6b0e663af27f5c20317fa3aba7f4c4230ce93f9e10186749fcb2acc60f8eb7149632c47f1c5d11e713f567ea81d69f2326d441c89ad116e26bc4638311079a0e947c84fd586f23f5453f8ebb16113f567ea8a5b13ba3e4c7f0c5d119613f7e04f81651fbb0b6c42a4fdb866e0e041fd8eab07fa027c0b182fb01a2219442b4cb18fc232c43ee4f9386220f341d28f930fe13f561bc8fd51d771f843ee82cb1d6e3ac475d87330e8e01bc7ecc17b030217142b08fd78a2a3af27eac7e10fba0b2c1bc805d07853aee3f087dd05963adc7588ebb030201bc5e785c501623d0275dc2cb1d6e15742b085a309ea113c03784171d75075e0eb8abe9fa710c455c41d783ae2c6a7d7c75f0d693e962cd8f650f9d3e8e44b89b49ecb1b5459741d783ae2c9a622c59b0f9e30ee36a8b4e90ef2d143648b4e83af0c447d28fa3154e21dc62285db0bb22bec4f18a2514c230ec58e87c1132e265461f8cc918623f645ae88571eca23747d58fad0a9a153c20580c5104e075c6b94fad8b9617244244fab86223eaa7b2cafb144a278c29c853b104e07dc6b94c45954e2bec3e0899518621fb461d8b1d0e9a3e7c590874f16462c7c32a86c119b234ac7d68fae98771f044cb8cc9197e1eec18882031eca24c619c85498f5e1524338487786223f4c79c85db0bb22bec4f18a2514c22c9461d8b1d1fb22d7442988fd1fb62a3406588771faa31146b181ff125a24c46a088cd066e0eb46b58fd70b2e2ba4022842d0a4612627eac0cb062218542e585c91ad60eac0ff833d1186232c4c38c4d197a1544608840b086d21de2ec85db0ba20c443d785390a7621dc7ea4fdb8b363f5e7eb87ce9fab28944f18d9703ee21fc530831101960ce47ea88c31196165c60e8c4d197a2ba42aa8c11085a06ec424814307563b3a7ecc3dd0fde1d5c7cf8b209fab298451289e30f9e16042be86db0d8603c422b8ae9163e01147e0869f023221ec4b448778f5e298451289e30ba2184c30a85470b9617242a28d5b10ee2a342cd87cf0afa1b0c22b8bf3163d21de43b83390b2e232c5748cbd1821356e0fb81ff1b9121de3e785810afa1b6c078845715d2045c02284931a8221da61dca61144a278c2ec85db062230ec5b283db13560e944618b79183a261c1b08f13070219143238b5d014a365a61dc5d1062230ec7ea8a8d0b36356c2c04c6b98d626aa7eac20301960ce44658c4d0aaa10c45748cb9164530ee3d782030a8e151461d4c45819631146b14fd3964a26bc7d08afb1fa62c747ea8fd78daa2c8a7eaca61144a278c463887512560c443e7859b0b2e2a3457480cb06720cdc60881f703fe0eb430a8d630aaa3f442168d6a9fa726bc46389aa9fa314e429d8b869f6b17247da4fcf81e22fa27d2cfa5157d3f266688ac89f4b2c9c7d28fa3154e3f247bf8b1c9f9b19c45ae84e710913f2e394805b12f93f2658e8f61062217445928be91ab703c41e68d5b13553f1e2c687ce9f8b29b45188b8a9f4b3e945938abf164a3e7c59087c1132e26546648c311f862c7c32a8b230e7a1b047dd868a9f871d3c5b24fc1845a08a45af4fbf874a0cda47dc85311f53ef62c785589f7707d46b94fb98e9e33127dbc7bd16493ed6291861a9f6707d43484fb18d1a1a24164821e9f5f1cf43d14fad9a7e14ba7d5c3ab1f5307fc19a4fa59f4a3e8a7d3cbb513622d927d2c58d0f9e156434087dc991b32344ca4fa3964e2afc7ae8aa71f430c4468c83db074a26bc4da88c711a620e440f8eae9f3f1ccc3ee4f9d99be3aac7cdc83913693e663248f9788c239c27cac73d0daa1a2a7c9c9af135a26d446388b710723e4619b83811d560ff40b1809f030e050c068886511013e3e1ed83609f1b19243a788dd135a1fb27c5c51b09013e2632a86c30d693e1e32782849f0b1f044ca8c311e713e0e32a86889f0319bc5ae872510913dfe5fe89aa9a4334844ca4f7d8c8623727bdc0d11052219a7b4c3171ed10ade10083a705fa09f415b4f7990ca212a7bbc4e91ad53dd636787ce9ee7024404686209bff16bc3e94a6394c637fa7b2c9e3144a29845538b2504061f047b289969ee319043218b010ee22c0a7b7c31111b93db64138880856f1c9c15b4f6b90da215a7b4c8dd13593d9e27a87dc9ecb0c4461f8cc911ba0ce475786450c8e033406283ab170e35ac7b1c5c9086615327b0c3cd191e26aa7afc87f16b9332e30e8ccb0b922e2a4d5c3a513553d765938b1b1eb717545854f59862e0d7a7abc2890e39143e2878519097d3d567a3841d0b0533d614b8cf49ea70f1c1c044a9895212b43d3457581f615d27a8c1a702b91d063a0806f08961a3a7a7c23d0d7d1cc614b87310e353d3639887189e97021428a8f498e42268c14c4f47808200f42c1410b8356042a7a2c50f0a693d0e28c8486815719240554f41834e)))) (q (q (ReplayFast.packedGroup 6 0x10b424c5063949e004400a801312a941860c780a50285417e290845d092d41760cc85d316b9416e4d087c0a0b32ff419b50578026249282ac0131311414e45b83809ef33de40685051813a14fc2b8504f8e9e2d0a826c0bd0ab9412e2c685a715154126011802110ba0462823c4490d21411624c8a54a087232c65e8118a08311242ac503f83ee2e0281ec53f014a15c281dc4430ab140a644181429f932ff47d54fa58dfa0a127cac0cd067534561888ff1066e03140a14c9b8a7603142a74c87976a221a5cbc6411c1926062ee8c8690ef177468a8cf283af214c8148b5c81830de40eb8877159a274452780c115763aec6588f95159503065608a9d01822b2c1ed8b97158626043f889af136a234c41c8fa5157a3f2454181bf19353e9629b89810fe226bc4ad8fa503f2080456487dd12b629345088a4f139e2744391872d0e8a2b1c0b086431b8a19b44488d6b085640627d2cfa5159140e632e86bea0330c7c5c34fa58fba1c8c3968fa4a013190c5634fc98b360c5c1af822f1f922b127f0c0c902392e5e76b8ac89303293c4e88fe08183293450889cf15822a741e690090f7a265c4ce8995134230fc63e8b79186220e43f787f119be14242e885db157a03040fc820101860b7c7ac40c390a62d747d690211aa61534219842b1ad6030c6cb40c196f230fc65f8a4d1422273c6ad8b5d00e6260480c9039150606fc1fe83a9074e406c0608549172d40e643c8ab8a06f08bc56250358d963362819c4312042315a43cc5990b0203c443c5031813a0d82804ca4f0f82265461887f10ba24022817c201205b214c5ae8fad205a40846a9502d81920304814cd6b0852365a5cbd025130e19c418e8b96a04b191c3228d969f4b378c5634f658baa3fe243bc1d706f221dc59989e914ce3d9457e8ebb19622cc47cac5d11f093d965998aa914ca279c514831106f2150c1e683a5205217844d583371d5e2ca406581f5151e3e9458685371eca1fbc4d788910c7e3e545974f659eca4094815c6550cae2cac444c74f165917861d283cd0622230c4658cc9183a30c462688ed07020dfc3f787f107fa0fec0c982db0a12058c17e885316ba20bc4448d6b10fe25240e081430bc2032c29f8de909ca1542814caa916620e947f58b290fba1cf459750279f5a358c810c5390a76365a683c8cb197a31344648d411746032c0228431202e341c608501f8cae1a2a7afc85316ba215c4138d6b1f5a10a2758c1e90531319e46889ad06c21fc40788c66988b1f044cb8cc9079a0cce1998d7290ef3ac40eb8f5f06220f1c43b8a9b18770e947fe4877878e2ad48108b5114fa29044ff854306220e9443b8b190a6e407c7f88fab1d5e0cdc0fa81f7018a311461d89ab167930ee31f8379187640968058ec517c5402e2d7900a988b0e941888891130e237c477892707023fdc622501f874a0c4446188cb19922de460e8c4d11da0d841af83811fee0ff41fd80fd044e058c17e8c45a03e050a43bc311188a166c3e78b3d1356230c5bc835f045e21da811c5371631408653e8a4113fe0c443e08997134230fc66488b710723fc47d583a51ae60cdc0fb80c5203e0f1c7fb81430701407e4408883104e20b42e48428a03b166423c8582a03332fc5f786430c821d7280bc4310a9a1ebc5f74d5b85ae0b7c12846538f82265c61f901886671f044ca8c310fe217642ed87ef132e33247f888b7187e07dc0128311202e22dc61f81ff03ee080c01283110b923eb46ad884f16ba23743ab875b05b6194c205837f0666154280bd015202e14e42a6840b11b9405e41488271106215c0a182db070d1f8e80b87e2a037214c5ae8d6b1f5a10cc2aa501990a6215c5ae8d6b1f5a10a441390158a7603146a944298a7210a42a65007995e237a801c311147a29e480188c316f230741b08f6b014a0e02801c3111fe20cdc0629002903f26544d08b791072207a801ca3d14f23dac80188d09ed70d847898f6b0201400e45b83811fba0dfa7ffc9af118e3eac7f88311182e26d441c89ad116e32bc1e683a51fee0fec1c0837f1d5e0cdc17d81d3018a1ef40a18a3d116722044418827116640041424f5f9ffe3d7c8018311202a17443f5900711be1f8480bc3a3070204fc2e050159ffe400c80389af1e71404e2188674a023165c7ba500f9076230a801d00304060de479c85d1201e402680487dca01f017402f83c30fc140268048cb097eb050c5fa8284a01327b439e89f89ebf3d7c8048b64a01b190c589500b8db61f3a804c9af200f231c6b94f5f96ca3ffc80385d50bb2176c1e689af118e3fc41019009136a20e41d283fd011a3d7c516873d147140264d788c71fe226b445b88d306221f7c1d18337070203140658143110221b40808360a00f3ffc3f69003935e26d441c9002a00b165c2605003918e234c1e683a507f63abc1248f58a00314e432788909fff292c4e68fe100e13ff60658eab199e0cda7fdcb6b1e6b1994146871a80e30f343f889b5107226b445b89af118e0e941e68a0d14923abc7fb8f3500e13fe629b85709fef0e947fac1b707f93cd61d58311054a3cd2038c9af118e3fc44da8839135a22dc18883cd074a3d7c1fd8381066e01c404f8143110622fc17f4ff38b9606f430e4ff186220eb47eac0cd066d3d7e4da8839135a22dc4d788c706220f341d2838106fe) (q (ReplayFast.packedGroup 6 0xd42b950c580b6248a7cac311075a3e527efd0c506222d3451c8a75079a0e943df8997132a332445b8c31066e0e041bf8c9d0fde064c7ef50c59f0a2d32861c9ab163942e62ce904096c716445b14ff588c221e634c87af0add207e7fa8b5c8183207c0608879102a2b22834c1bf080121e640f8acd149a28444e78ac1153a2b2c8348abb10f21ef44cb8995133e268445b8b791862254441c83cd1f0a32743f78cdf0bb642e46b1c31706c23dac29d809d014a358c6a950b9879a06fc858840107520e9c17d8b5d1f5a2124291862290f3207c55c8acb15822b343e0899516f230c485c8a8307b61fc466f85d110f22af2860c22f1eb142e640f8acb158241a455d87c1134220e44ca8c31133a2ed44cb88b7187e2b345268a11139e2a741e681bf21621fc464e87ef19be10041d483a70bb60bec8168b5d105e000c003831d10fe241c4c1814308d60e1c14081dd03b21a7c3ae50af8c9a08a434d5069903e2b2c54e90af21722b043de89a11072267c65e89951862267463e8489159a0f347c28c9d0fde337c2e885db157a2afc2df90691506163c85fc559217b105c85dc4ed089d41a62a18a4d142201140df90b120d2047408d83a916ba027443180d2a173207c5658ab9103e2b3456083cd1f0a1efc2e885d5132a2afc55e8b790b82162c2ae887920e542be40f8acb01821f044cb88b7103a2b347c285d1157e1704857813f216f0e8c76750b58b8242ce8398560a1630f3475550af8e7a1f9240fc0710182207c856c815169d42ae420884a903f01c455a8b5106220e943df8997199235cc1e3881ea15311645a950a7837a05c430e50a58892428e2c58558a09702740804bab83ea2eaa199c58f0ab901c6060833300e2412a850c8c7066d420e2d789a4a09720545974fab89da1712747c68b0d1e1b6c2264c458eb2117c7478cf296a714f42b748b38d861f52038c333062222cc5248a0d079a0e945a98aa300e217442ec85d5154a30ec540859b0b0203c46338361199222dc46c8ff1188a26d43f748b3866603045a988b29f23166c3ea4d158a6e15ba459c8151f22412c4d789ad136a22dc41c88b2937316bc4dc48b3918e0c445828a3913ee0f341d28ff707f60cdc757838106fe3eac17d809f03ee22cc68a504b86222c1451c8a75152e0f341d287f119be1fbc64e8b150b36319c66488b71fe231127fdc59716c53e468018b0496a72d4c0608333102a2c8a5a9c3db0a862d4c7c887ee96a70ccc2a183790e9a420c7c88eb70fe2337c2e8904b0b7e17042ae855909da105c83980e101ae2d4c0ad805f010601ec7fd8ebca13f3d042e250838a863e4484187f1213b04fc84dc5d10b81422628984d6977b42242df4a299b2e41b2199c333135e32bc5148bbca1331a3c84bc99b0e3d3ffe2e580cd1bd128a61998a29183e2acc7ff8b06a12b06241b050938d82195439e868aa11f2d243218b3aa0fb0f347edc3a51d5528a62a18f9106670c441998fdb15522cc479c85d1211e2a3c5148f5d0b1e0f6c7e4c5811f0f03c46ac4a29951e174418883791452163c83e4a298ba2170409f8aa914ca279c5148311161a177c2ee8fc90f7e265c4ca88b716f20f6c5b28f1306c20d7c1c38b5d01fa15a411388af1b2e3e1c46e508f8ba2423c58d50918cca1ee2847c10f16620c442e090730aba158421187c1132e26744ca8cbf1a822de48478b2908922bac2dc8045092a115c1ed836101e2161a847cfeb1fce42361d18dce9fb73f6c79c508ba0e61712844c1a70b89421e426888ea10b1884270861ca0e705e405880e69fb70ccc18883790ba23f6c59285c1027e0f6c839908386220e947558381210322dc4765073964a175458b85d11532163c8398cc918cd3f6e3e08997116e17441888fdb154e170409f83cd1c0d3f6e3e089970bb2176c199854307b642045128a611fb5420645b85d120ff0c442e0813f1c0d2dee1ed822f0f7e2dec7ac507d97fa41ca83dcae91d322c7a839ceb70ab215742e085bf017a05e4058815b082e13b419b808300ea0e8c26b8b6b0fc93f761d28ece86670ccc5988f3915fa299451490730f7e265c66488b707b61fbc64e83a51889334e323864509d22e02622c311066e0e041bf80c503263f72199c333144a29845538afb188a2c92199ccd306663ce2838c7330fc90cce18885d106662acc55185c1027e28344e58a490bb2176c1ed87ef1ac63f9665188de9ac70e1c1c082a705b63eb45ae43338bb2176c1998fe520e230ea199c5d90bb63f9430985d50ba20c44199808b14f2291452e87bf07b626744ca8d4116f20d847ac80f1045e29b480e858708ae125c52a4cd39e720c442ed85d90baa334c52489cb141a2acc55187c107b62d9480a8997132a30fc6648b791ed63d6478980cb1ac62d7419c81d12041334e2ec85db19a63f94801c3db1875334e2ec85db19a63f9652c8a1d1fca2c1a669ccd3066717542ec85db06660f6c5b283a520050cce18887bf132a2de41ed8333006a00dc1b343338f7e265c6648332a0f307dc19c50778e661a3a6bac311075a35d261dc311187541d61bf827b0e35334e048808d14f2334c31150738f822efc7f850718fd62d92837d0611d9d41b61ef83dd16b93e3e18b8f8ea0d70dfc1c1831f028541a616b875b05be2b1412a8e99008a2ae25bec22f16f9419e275852ea0cb) (ReplayFast.packedGroup 6 0x2c8a64cb986422754007800d00160f141ed8a01100620143b7876d229a021a484cf7d2266274419089d522ca205448483c507b6280440188050ede1db4302808692134594484913313a20c844ea8f7d22762774007800d00161f443e98cb9114e1b54364859b13b224944f6894722d6254a623cfd11132081a484c00f001a002c00e8f7d22ce165c4ec913b13ba1edc3e68c4713da10c4007800d001644cc4e8836b124a0db44a980450b261f2c19089d5078e01940338e4513e234ac297916f08ae12544848c3122e21eac35b82e5060d45c63a6876716ca28028b7c7b722db1ad435d876b047d45ae02284311c8b19041178f5911a2235465f8c7d1a822ed4336825509321a6c39182f90a3e39128b3d1670f9244cc4e89169867e1f828b3c7cf102a4596007800d001600728b0c063005600a409e8139020a072a8afc6450c8e2e1a899c00b001a003c8999157902a0072683c2031a0e0ce2899c00f0016003400e91331efa44ec4ee87b7188e27b43e78597001e002c006859b12a6032c4ec843122c2164c4f4830d0f2228041e98ffd07461f7c391872d1e79435610190d4a267003c006800b226627b436a801ca1ab10c45f783390f5e4352899d13313b23df489d89dd0862002c006800f22ae1b444a3864122be254c065916122c735e43365161861a257c4668c99066d457e2cd915d86de1f4a8abd13313b23df489d89dd00160034007830d124a080c8ab895f119a456664c8334a2af10c46bc8fe6a267002c006800f0dc200725cbc6d5172e27b27bed13313c2003c006800b102e45643e985ad12a61f841d1830d001e003400580fb22ae274419089d51efa0f1c500913d06c21744468891b116e170409f8ecea2af0e8c75b89dd061a003c006800b065a24dc19585d122ad4566007800d0016456448d49378a6e032c49b8ceca2b3456489988170fc2002c006833f06560e3c00787dd00ce17142f484d722b71cb400e51598016003489988170fc20cfc195800f22af2f3448d5155827a04e40ce81caa2a71cb438c5151801e003400586c90039453e3998e8ea29b180448d4b97801e003400586c90dc61b844a38925172e27628a5cc9b040a07f40669143886610ac5c05133a26628044f0800f001a002c8a5914312a9452e4f48eb713ba14dc2ea830d1c9a2724031802b0052003c006800b06da34644d78cff1ff203c409991471235450e8998a0113c227a475b89dd0a6e17541868e4d1392018c0158029001e0034005891b228e452c09981350f961f743f087230746450a8a5ca3b021a45260d185c0a28f072c0cd91350b813e667cc89f4a28b192473851418ee63d2289fc5150b8944ce40587e107461f7439189e113d23adc4ee853700c6003c006800b228244cc190838912aa201451d91352286254c07d81bf19da44fc49e5143861a1edc0158029001e0034005813502661f342d7836f188e276449289ed040610c419a8c390ce944ce031800f001a002c50f833f22663df44a9514190161f84007800d001617445bb880512360e2417a85c1034a0fa289fc30d001e0034005887b11b2045c1b080cb078e27441908920a27716347304f7d90162754186800f001a002c1e38f7d0ba244f489d898ea27b2714007800d001603ec1b088d7112a3fe44c68ebb123544ee007800d001644e62fd891a9efb287c50789d5078e0e8c40587d10fa60c34007800d00162ddc40282f51efa0fa44f48083035244e44c785970b0e1aa42415139837e03ec74e4f7d8b26167c2d489e113ba276429b80fb06c2234446b88951b1a11844f886c30ee227b47be89f4a26f067c402513390161f4c015802900162fac899859b147604cc89ac1a1039544ce5bb880505ea0fa40d4819f026544c62c4855c9bc708146f1512f81c60d42896c3a306a90fd611780fb08c201146c68939127a31f443d88d904aa046c1fa8364a257119c2348b5ea2530efc1e0806ea24f0d84892c8d90f69448e75d87e122431f741dd83bd09ea01ba88fc1510b8924be29b80cb125e154288ec52d097d446e20a8486a23314b431e511786c22e6e5cd88d0a22b0f1c571511387360af41d05111833618d2887c2d903b20a0a886cc97073e0bb478a510b84361a2a884c66f220f1ec419a51038fba1f84165910300de13cc882c6330c7a06840e3510383021572869d0d30cd9440653380130022262a5bfc1fd16fd3ebe32e8faea1ff191c18988dca1f700e487d50fd8b1a15f287dc84921e943e65bc898706c20d7c32580f301ee2eca621c3371886153a87bc1a3021143d628290f383322d72878c36105ba0d8a877c53d08b215ca05fc0bf062a0cda876c6830d0a13da7a4c7b71e9143ae22290a2a1d3004c00a803ca1cf1d7c35b50e58b06146468150e38a36340a870c44b1c8d4116048808b2089437e05e9058a1bb20643f05043819641625dfcbbf066d00860118021172a305c82189c69fbf21ec49e4c8d8f7e14dc64645e18bc22ac27d0cc4d112517867ef80c11f420c443088a3913ee29d41d290dd0b5a167c54b8b050bc2354286ec8170ba20de431b87dd0fc205fc86dc2cb0785436624f8415089d435e29b8ceca1ab310c2a84fe59fca0dfa869cba3110d434604a80990c7131de3a38c76a19f10b424850cd805600bc2b189dca197025404c863ca193190c4c350c78072))) (q (q (ReplayFast.packedGroup 6 0x3ff28d7c16300c6003c006800b078a0f1c1e989211402202c40188050bf6180c30291ad9ea2021c17783a0a35736744f4800f001a002c76d887381f606fc18789c3003e032c29b811710e621c461f8cc916f2329c6b2833706c243c47fc85730b92172c8d3c3af21f53676187800f001a002c8d389e101f6205c86680cb235224dc19b8d9d0ba2232c4bb8cbd0b52045c0d886369b3b032c29b892f066e230c4658ca7197a36728d3c5931cc22774065810f061e0cb48d483371992469c4f691ab102628041e98c66a3571f4c3e786dd06e146a61d188170fc1469e2c98e6113ba0cb44648ba3021e003c006800b102e1f4c3e783710da21b9c4a389d90c8210c48b14d078196341a08cc1191b7e0d8a8d2c4611e15468e11f86bea34307fc424519f8eaa214a8cec0cb1db50f8e1f18361032e1fc28cdc42f09c212428ccc7c11b8215ca8cbc02f005a1b6434848e7905a239a8cac45916bd464e1ed89c31376007c3e08997132a22dc6188b7919be0f7c3f78c9d1ac544f64ea83db062e175489e51918c8619244f68c1313e14336007800d001626342cf90cc88131024262518f91b20d8a8c6d12b0c9a23728c5c6bd13e146266ab8946a30f03fc2b85185801e019c38384d69fef055c48d4d71845e35c25dcc22f17713c3e1e58ff687bf0f7c787416b880205ac1fd518389be13844235181a2fe0ff40b681691bd145fe0b9816f1bd145f62cc8580a2f708940328029005a0b3c1158233061227344f886d304e545e6007800d0016190c320897f0ee227c28bbc1fd2041058e007800d0016058c00e5175871a0a628b8c77d010d45ae4c691698b1e3982864c595143f330c48d49099092065c5ae4163801e0034005890913120c34031802b0052058c50f8a0110321f044cb8995187e2de475b89dd219227b41e9836101e245ac8b891690a7603f404e80f3131e15444e4843112ee246c2cc9147026945c650f8a0102c6002c006800f07a624244c487c1132a2de4186835f044a1edc014802d044e08c44e689f10d9a09cc3ca86b6a2d743244f68eb713ba003c006800b121226243e08995061a14e43228986a2d3287c50081630016003400783d31212262440c89e90f8226545bc8c31061a270c4dd801f1b2e3c443f78c9d1e262d72864c7b7005e00b48b54f7d840a0ebc19a4f2787c2356678987ee943f20340b149f5852a1c6a0b1cd59132a058c4fa8f271402200c40081ad1efa180c0438ed522d2287a7bec9f51e4e280440183c5061a2de41af822506c2329c40085d1001e003400587b7138626ec00f89e101fa03fc7be856f08ae1afc4a38233046244aa7bec02f0056003c006800b0a6e15844c64f278f6e00bc0168f2722d627b2793c163001e00340058d59132a2de4618899d1a82265c65f830d138626ec79383d306c20d7c7be832113aa34645b28c9d032e3c4c5ae882f13063b6c5bc8f1306be26ec007800d003e002c8b88925045e089c3ae9021219145c64e189bb001e003400f800b0d9a0da44a389530462408487c4f7d93ea058c007800d001624241b98eb704d61b9436689dd13b2251c21886410cda1c8c3d4851f09221a5c7be4f27801e002c00689f50f6e35644ca8b7922e21adc4a389a1107230c41868029005a0f4c6c1835f12fe08bc4e6827305f20fec1d18f26a2e7346464e882aa2e30c34112916f87a60d7a4fac00f001a002c48489890f7e27d4500874d13313df622b8b791862003c006800b061a0f4c1b087f501e217442b68587131d27d63a6800f001a002c4848989061a270c4dd801f0ece1dbc3b68761128e021c4fa8649030a1efc4ce8995176a2de434d869908ae3df440283c50352161c777823306c2278407e912aa2d71cf434751378ebe40d20b1c00f001a002c0b18edb9d6e26326ecc2031bb13566007800d0016242465dc7bd1311058e64c8162941f080c6dd4629835a069c1ce4163801a002c007816312aa24244c4830d0c52410c4a94629801a002c007816312aa35645008063005600a45078629131e165465d81331d3b44d489b81ca997715e40829133100118a6507800f001a002c4848989061a018c01580290f8226544d08b79194e20e4314813301e23fe42e88805078a0d82314c1b107fa0f143148804941f002c031802b005204f409c819d039604341868cbb078a283a6acc00f001a002c4848989061a410c4e4800f001a002c4848989061a00ac01483d30f8226544d08b7910720d841fe8cb981e206c40994a0f805600a474e41638642283c4ea83a31972356450081631db53a7609e8139036203c474e4163801e0034005890913120c344e189bb0f82265c4ca89a1116e30c45bc88391d9e0dfc3f78c9d06c20ff40c982db02c62d748b3c87f20c13b6e007800d0016242470489889ab332e450783a300c600ac0148d591db617c44f4913522ce2724099857922c1459e007800d001624244c49165837e453665283fc9db7356465c800f001a002c1868029005a2014400874d0ece1dbc3b68761128e091404389f5035219242c0858708ae120c25282751db624926acc00f001a002c0338d59100a20043b7876d0ec2021c26b81a50b8e246a6acc9e11972018c0158029001628ec6ac89c9027204cc314c629226944ce3b7876d010d3566007800d001624244c4830d01f635627bec00f001a) (ReplayFast.packedGroup 6 0x226c13948f7a156011a44dc0f102c6003c006800b0f72161c352848317860072214c7bb0aca048c4f4871513920c3c19689c3005600a400f87c1132e26744ca899f134230fc6648d4116f2254441c836106be100407881b7026a04cc2cc837313b2091c21480030a76031480a855106721724218884b092722741044429938626ec00f810110d621bc7d68849108623dc2918fb5085a10a40238d97092608c4282846e911b048c03181cb001e00340058813078a2014439c80d0039204e2b2812313d21c544e4830f138600ac014800f001a007c005881306c203c409a859b0b1e26244ee87c1132e26846648839066a0cdc1fe83fb0c760aac04e81b71f5a21ac0804813801e003400588d9134232ec007800d00161e4400e463b824627a41fe81b707f6159438a89c9061e0cb44dd802b0052003c006801f001603c409a81330b3616642c78373131227644ee82470f8240544cb8995020233245bc886b066a0d7c44d82ab03a240cc10445858ef645c20fdc16300ca003c006800b078a0f1c4908399237a2022091c00b001e00340fd898f0246179c48d4123824628041e987151392002c007800d03f6263c2ca830f0b0a205c7e489888b0b048c50083d30e2a2724005800f001a07ec4c78595061e1614078836111aa23645da89a10afa115c31689471976058c007800d00161f4c1b787b9124a18fc6e6462d82c61f044fe87cf0d4a1ee22c2c7151392002c007800d03f643244c744e1914608d222ec2f507e1048e38a89c90016003c00681fb131e1654015855d061e17c44078801100a395c17a845d131213842c28123020a21cc31d45858b2a27140158029026a16140e18bda89c31c544e4800b001e00340fd898f0b2a0c3c01580291f0e04e222ec80f001e0034033800b005a2fac1b7862d124907ee38a89c9061e003c0068067001600b42b291b103f616b48d7836f124a117450088131cae1384400862d911a18fc8bc919113da453c4bf44e1861e1c544e481fb001e002c2b285ad235e0dbc22e8a0110261f3c8d889dd02c600bc0158029147604d427087b90c5a3d0c8d487dd09722e5c33b86ec9caf058c031800f001a002c1e283c7100a200c49085f50bee17ac8d64bb9852a0f941d0488d8b5a204c0338801100a1d3417a8bb913e233443bd8f75010e14c40e18e5689c345443e7445d83f6205c1e9800f001a002c38a89c90aca16b48d7836f124a0c3c22e835f045e27c4668801c88bb205c3ee91a9001e003400588d119920cd410189ed03ff1cf400e41fba3622774308871513920c3c007800d001626248c285ab13b2421c50087c3132e26544d08cc916f220e47ea8d8503f60f3c78384010382222c446884109c107ee18791b113ba003c006800b13121c544e491850b561f0c4cb8cc91faa2654653899d1a82276429b832d138626ec015802903f620fc5ae845d0ade15cc27e80f101fa124424b842d084a011c1238373026618c48ac89c31376007c0ff903e83f70c3c8d889dd001e003400589890e2a27248c285ab210e28043e1899719923f544ca8ca7133a35044ec8537138626ec00f84e1107a2104429845d0ade15cc27e80fd092210b4212884b1b2e0ebc0fd83349fab0ec47ea44e18f86265c61f84e1074646e2270c7c3132e26746648d41066e0cd406289c31376007c2708d9703ee07ec023906489c3270c00f842508b2211c248849509c246840234d9d9376007c1ae81d11b3932a665483fca10f1c544e491850b5627648d889dd001e003400589890a6e184418789c313760f4c3e08997132a268461f8b79194e20e41b0918101fe46748dd8c9907fa0fec0e08f07210d46ee2ee845d0add35661e9830f1ab14676007800d00164672832c849230641928d5c1b1026946161968715139215948d78373001e00340058989048e46c44ee85370aca1c544e4830f138626ec0158029003e002c3e08997132a26846648b79194e20e48c2813501e204348db90f106c615c42b981850746141419b833510ae03140e888a3225608d28c2c00f001a002c0d88d7f230a24826bfc3c71afd461638a89c9038606c40b1806500c6003400591ab07460ff41e283d31402203c8c2815d074246ec40391bd85de021c3bb829aa37717d404382ef1005461640785eb0fba16fc31988070a2246128d5c00f001a002c8d551b9901e1f828dbc565061e058c007800d001603c408681a306c206a41e391b587362482669c9c31376007c423867519a619c28d9c82d127e17328d8c7151392168473051af805600a40058139027a06760ce810ca1df19044a34edb8da21f526ced0ef1b2d1c56005800f001a36744c4871513d23b6c1d191ab8fc2467640c801c9db70c3c007800d0016410c76d48738a22021a38ac00f001a002c6ce8989065a043c1ba830f005200b40df87c1132a267c4d08b79197a20e438a835f0802089417c826f124a09348ce811c8e2b002c006800f1db60f3c4e189bb07a2003c006800b1b3a262438a8dfb037e1f044cf89510c4613f4426894507a621cc2f247158016003400783c712420f4c50083d1079e0f146ce8989061e058c4e189bb003e019c75b89dd10e6410c2e485cb131e0e8c1d7891b109217ec1cc8b5d0b7e202427c87149b3b002c007800d22ae002c007800d2356263c8d78d9d13d244ec4ee830f1932)) (q (ReplayFast.packedGroup 6 0x276440188050a6e16142e89188885b048c1ae840b0e2a27240158029085a04d409987cb0fc2048c005800f001a10a4490835d081600ac38a89c9005210b409981350b5e0dbc49289d90b4e27743e687cb03f627846c2830f138626ec017801f005a0e8c38483c507ca0f9c1b0835f010e03f4117822b09f227c45ae8c6513da4094706470993ba14dc007800d0016200c402874d0a3a17442368585010e251c3bc8f9888db058c032800d0102069c1d087dd0e120a6a216c35d001607ec0868a3b03522e32205c06310163a721aecbf30016003c006863b0016003c0068429024627a44c481fb13c21f044ca8b79134220e45f988731972329c4cb8cc9187e0c3c4e189bb003e14dc7ea835d06c63fe42b9846d20ba22345f580c5108e367421691a706690d760fd89e10a6e002c007800d0852248409189e913121f044ca8b79134220e45f98873078a32e46c2899f12a2329c4cb8cc90e2a27241878163138626ec031802b0052007c07880fd06ba04d420581b10396066c6ed861d07362d741d18b971f5921ce091871513920c3c031802b00520d840788873026932e638a89c9061e00ac01483cf1e0e43c420080f123552fce0fd89e1024627a4007800d001626243e0899f12a226546538b790e2a2724187832d1d6e27745f9824706e632e47c383cf04560d7a7c3c30f03f6278409189e90f82265c6648d991faa26545bc8d85133e254461f800b001e00342148921138626ec00f8b5d0ca63eb44248003044e460c1af83630816186a65cc537005600a42e98ddb19723fe26ccc3af1f512fce0fd81231d6e16c44ee89e1001e003400589890f8226546538b790852248418789cd1b320f3c1af8225046645ec4f88bf30ba239ca6ccc9cd061e07ec4f0812313d2003c006800b13121f044cb8cc91d6e27747ea85b1132a2de46c289a11072329c214892102c60194014802d1f0e0d841af80fd044a36446cc81d104620cd44f883a30da609cc5f985d11ce6014c18483e507312fce36985370ade115c5f986bd07ce16126ccc5370f82265465389c31376007c32985d30ade44ac2318d99046936461d78d9106693e1e0fd81231d6e16c4244830f13c227a4007800d001626243e0899713ba14dc4ca8b791b0a329c2148921138626ec00f83c508da03f41ae840b0ade115c5f9918d128d2fce0178029001e0034033800b0da612ec48d8bf30c0217fc2c280871caf08ec35e4bf3901239cc3bd853288170f143e089a1107226745da8997199230fc0b189c313760194007800d001617442b6905d12362fac423840b13e220242c2877d0ee2055c14d83a0881726ec00f869f0c9a102c6cb446d861e07ec4f0812313d21f044cb8cc91faa14dc4ca8b791b0a268441c8ca7187e270c4dd801f06c63fe42b9905d0ba621fc42b8145120602b45f58847080e2ecc2364beb9386007c30a8fad075e2e5e6c58334911b270c00f8337111a37a2056c0c5015921ce0d881cb033e210e0cd862c90270ec40de914c885307ec4f0812313d21c544e4830f138626ec007800d00160f1c1d28429131a204c2d385a5131227643e0914d132e26744ca89a1037a06dc6648d4116f220e475783371eb20d841fd809d04923c1c068886110ce214c421804720bd204e005800f001a10a431dce61131910a6007800d001610a431d89fd074a0c3c40587cf172e007231dc32d00ca018c1bc83c3074a0f1c0fd89e10e2a272401580290f8245344ca81b116f246dc09a4429865a01940318379078610a43e08ddf13f910a6214832d00ca018c1bc83c31bbd10a61d2899719923abc0fd89e1078e26545bc8f5903a208946c2830f1faa268441c8ca7024627a429b8543138626ec014800f001a007c005802d131216c41fd82f905563c1c1248653139a174c139856f0da611a44a341fb824627a438a89c9001e0034005916913ba10a42cd89890f82268441c81fb13aa0f1c1d291931afe28040d8881283f7003c006800b03f63fdc0fd800f001a002c31d81ad0b82246a31dc1fb02c60e6c1d1863b07a628043028873100918ee38a89c9024607ec8b489dd061e003c006800b0852166c4c489e90f82265c6648337018a0cd44d08839132a2de40c285651386007c316836107f606c408082ab0c763eb44354873801e003400588729137003c006800b101632ea316c163001e003400583fd1afe0e8c8da44298e2a272409181fb020a018c014802b026a44d42c041fb8e2a2724007800d001645ac0fd8a0107a6048c4f4871513920c3c4e189bb001e003400f800b0c5a166c21489890f8226544d08c3116f220e478887f10fde327430a8f1307fa2d74446c3af1f5918b6005800d001e07ec50083d30246018c0e5871513920c3c0158029026a03c41b088d111a623644d789a10fe21fbc2e88cbb197e048c38a89c922c228041878163001e0034005836f0f7215f4492863f08ae2374316897f18c219744f68947040615245f9462d8e9e27c44fc88150c5910a62b289c9061e270c4dd800f001a002c2cd89890f8240544ca8c3116f23c443f78c9d1ed507ee007800d001644e438a89c90246018c0e589c5111a0e8c0fd842913fa166c4058b77100a2f6c2be442987620ebc38a89c922d22774187832d005600a401687bb08521f0417c899516f20d841af80f1044a04d4099859906e6) (ReplayFast.packedGroup 6 0xb489643f58c4613f429241fb8016003400781fa80cb003c006800b003a003c005800d00c627440b1802b005a0d4c1b6895300ce1f2c1aa89c500ca28041e983b913aa0c5c1fa89e101f644f41b089e911a216a48668cbf13b21f743918c370e5a1cf42188f3c87eb018c4e88163005600b41aa800b001a003c1dc89d5062e0f4c1a9836d12a60dac49283a300ce270c4dd913b0b26165c4ee89e913b206fc02290b111de23b4475887511a622dc618811b023a3d641f18381193a03cc064822b10a901960338163005600b403189d106a61f2c032800f001a002c1fa83c5078e24844018ed5100a44cc3b0829b034e0e821fac00f001600341fa8791131d0fd6007800b001a10b44a3806313a2058c015802d06a60db44a9836b124a019c2c289e90b3e16a44ee89d90a6e0fd22c2c00f00160034216894700c627440b1802b005a0d4c1b58925045e0db44a980fb06ca234c2c2442d801e002c006806313a2058c015802d06a60db44a9836b124a019c3e687cb005e31943b389ed0f22278407d842d0c5a27a42cf85a913ba2764218863b06ca089435e84810bea200231dc04511aa235c6a08cbd112a3e4c08d8ff90a3e06c46b4462d80ce058c015802d00c627441a987cd0ece1e444f0800f001600341b6895301f61f2c216846d0b0b23bc1aa83a31d5511b64698cff1b1d10b61e28c7280cf002c006800f00c6274403383170853021c490440b92a603ec1b2435d88561532033c00f001a002c03381fb878e248403189d1010f058c015802d18a5019e03189d102c600ac007800d001600b404388d111aa234c46c8cbf187e2ed447789a10f7e27f41a9835506d60db41d1892512a60ff41fd82fb05fa06cc0df81b913f227a4033881b19a2251c0fd89ed0c8218ec4e189bb003e1a7c34d850716ba21242198c210cda07e427490210a9907ee36a87ce810f003c006800b010e23bc6578cbb06be018c4e881630056003c006800b005a0d4c1b58925045e27c4007800d00160074091c81519a1021e1b080f100c627440b1802b0052003c006800b005a0d541d183fd036204d44a980fb037e27a4005800f001a287c4c7406780c627440b1802b001e0034005802d06a60dac492822f13e227e440d8cd080c7021c50083d306ba018c03389b5107221ca033c1fb13c2021c50081231a3e27a2031c35d00ce07ec4f0812313d2021c50085d507a61c544e48063005600a446b88d3112a23bc75b89dd1ff203c4205813486bb07ec4f0812313d2021c50085d507a61c544e4830f138626ec0158029003e0d7421487c113fa169c2d789dd13b214dc21688d111ae234c61f8cc9112a254447789af23023fe48dd8fb51b221fd407880ff109204cc5ae81b11a5910b618781230e2a27241ae80871402019c1e98063005600a41b080f1026606c40e5819b085a26d441c862c885b048c031835d00561c544e48029061e07ec4f0808714020f4c1b080f10266072c0cd81b101fa0d7c6c289e908521f044fe85a713ba14dc2d789d900ce17540b189c31376003c006801f001634c43fa89211e260e6c31683a311de231c67f8335237615bc0e891948853019c0438a0107a6048c38a89c9061e018c0158029132a26845bc883906c203c4099840b8362210c0e5435d83f6278409189e9010e2804007800d00160d7420581fb13c2048c4f48087140217541e9871513920c3c017800f001a002c01685a70b5e0dbc3e689dd13b2249429b842906c20d7c07e822f13e231944f68431040610b43a687f5135e26d44ad892b118e20e48c08d9919a510b635e86b708ae18fc759442991ae234c44a89af1aae15bc3fa89f108ae1d3435e440b83f6278409189e9010e28041e9830f044a0d7c183c8d3033f26bc68f4067810e28041e9871513920c3c0158029001e00340058429010206a40cf813300ce089411f835f06de236482d898880cf10a40cf8715139200a401581a90266020409181fb13c2021c50089e900ca003c006800b00ce0c1c1b7835d93121f044d4899480cf10a40cf8715139200a401581a9026a04cc0c28083024607ec4f0808714020f4c4f485d5061e270c4dd800f001a007c005835d13b2102c2d3836f0f96277449280670a6e1d343fa89af1366231c4698cff12a236647ea835f23763ed41158b8a8853048c0fd80870e2a2724031802b0052002c0e5810d07e2117409a8133010a0b9c178835d08161f2c033c35d00ce2762205c1fb0246102a1aec1fb13c2048c4f48087140217541e9871513920c3c1968029001e0034005802d0b5e16944c4837313ba1f041398537132a1b4c6188b79194e251c3fa835f0d2e15ba033c1fb02461c544e48067091214bc1ae89cd06de102e75b85b086bb0cb4007800d0016091c1b987cd0f560072043c1fb13c2048c38a89c9005600a4007800d001610a4490835d081610b446b88950b0a2774236853707ca0f9c043810d026a04cc2d7836f0f961f344ec823f0e1220042e885191aae462a384c00f001a002c899801c8b0b0d7438a89c90b4e3982236c5850246002c007800d085224841ae840b0e2a272401580290e1204d423681328e1310b446c89a1001607ec51d889b100911b63e5880308da20122c2c42d11ae2254091800b001e00341ae840b03f6278438a89c9005600a408681350266169c2d787cb13ba))))) (q (q (q (ReplayFast.packedGroup 6 0x24ec5bf89f9171a168c4c4801d0f7a265c65f89fd0ac212ec75c879b0fc12e365f587e1171a455c4c44b8d80162fac3f089e103fe2fcc2b0803f00821edc4fc86bb128e24ec391807d00761ef44cb8cbf17da07d45c6806901ca2554715892504e61e741844b8d8016278448b8b9693f3002c5bf81ff13c2245c5c687e1186e12b42b08eb903022dac4fc4c37971a1f845f5c1ff13c2245c5f5801c97e713d42274beb8e863ae42278560971b2e344f04b7f8016278448b8b7f172f1d1400e4b7f801627842ac84f503fe113c2ae8041007606043f08b7f097e2e363cb801c96ff002c0ff893b13c201fc3cd8533102e18ac5bf898883ff07fc4f04b7f80162784391807f122e19a448d85c10b7e13bc26b8b6b02f215842ae844f184e27f250fc4ef09ad28062d280e693fb002c3db803f0082108c256866d0d7643ba4fcc2cb0e963b1c22285590ac216941a380e693d3002c4f449f1857a45d24f6c2c3061127864f0801c93d316347a349e1801601ec01e804100fe21f44c587dd0fca378440a83a3130a26241e9891b13c2183c674916512a527862e08bcd13bb05ec0ad49d985760a624eac30f18b9274627e90f2939b307c6c149c98ee21afa4e2c35106aa0dac11049c38baa186a4ddc43308562dfa4d4c7e51e0a158245ecc0f08ce131c44248a38c822234445889b1145222e5f689931115228e7e08b5d04a20abc424489b845a356c34d488d8402222e0fc8b8090e714dc2a8820310aa10ac19c833d0f620c548bf866f104e0ad4425485583fa0c4c19c484381f6045a2c2c6e10b091e3e2d48f748e2b14dc30cc0cb0c311c2632e877513e91ae63b888028c772034401462d8f1e18e230cc43118920b4a2c2c5a90f9d13161d78205067910be2418586885b0bf4100825088530f14402440b874a0c4475f42d3840643543d88bee83f71d3c3f741db85f20fea0b6c1bf022d058e5c3804708b61252089c80d1009021e29b88dc80cf14dc2b940658b7e147438c40638eee17fc404402f831606343f8402d90121e4c402402b862a2372007c2dd001d00a66b588ad1222443c2628702803f076c0e88334801f0b4c1fd400d8cae41da005c163138a00ac016806313a227e400f89ed06aa002c4e68c37232d002e007800b001a00a44a3822f085100a600f89ed13f200bc01686c118c9007e007800d001601944c489f903f6018c4e88029005a1f044ca89a116f220e421683fb07fa0be404389770c5a278400f86e5022609e411283690815007e0fd800f001a002c032898900ce1f044d08839085a0ff404389770c5a27844ca8b790c320fec21782af133e25446538997187e270c4dd801f124a05b417d89dd0b0a18ec4e485ab13d206dc35c88571096174c27184e90c351ae6007800d001601944c487c1132e30fc4ca8b79194e07ec4d08839085a0ff421783fb055e021c4bb86190c5a278449282fb02da27742c2863b0a6e267463e80631376007c42088650066033c2a8866b0856094c11388268c7714dc0fd89c31376007c07d81b319da0d942b98505044e214c7bb81d68c5b019c007800d001616642c88953037e27a230cc1fb001e0034005806706360d8407980fd139216644c74585801e003400580651312019c3e089a11072265c61f81fb037a46044f48591131d152618d853b11b910be007800b001a021c4bb81fb00ca262403387c1134220e421683fb05f2265c65f89f9085208940898925049208bc33789f10c7e190c365897f0ebe1ae425182ab8e5a1e9a0b6c06500ce018c4e88163005600b42d28e2e822700a401686e504e5021e0fd800f001a002c03289890f82268441c842d07f6265c65f808708520b4c0b68113085e19d433681d10492190411a82ff114622f20b6c00f001a002c0328989085a021c214822503f61f044d0883907f60be44cb8cbf13f200a401682ab05fa2fb44e689f10d9a09ca089c1fb001e0034005806513121f044d08839085a0fec043842905a60ff44ce8d41132e32fc4e1801f0a9205b442488bb0b0a0bfc4ee82492025021e007800d001601944c481fb0f82268441c842d07fa0fec4ca8b79133a35044cb8cbf00c6270c4dd801f055e021c0b684e9109635ac44e811306ca0d7c0c487b106360c6441384270ce2081c12782fb0932125427d88528227270c04384e9003e07ec007800d001601944c487c1134220e421683fb055e0ff40b68849123e22ec4ce8d4105a6161417f89dd049a10c424c84950c3213ec293408783f6003c006800b00ca26243e089a1107210b41fd82af07fa26545bc899d1a82018c4e88163005600b42148549085e138c24c824d010e27341a989d506d20c5c4a9811306c11526007800d001601944c4842d085207ec3e089a110720ff41fd899d1a8215242c2898c8853003c006800b00ca26243e0899516f207ec03189d11eb210a22c2c9c3003e18b442488bb02c600ac016806313a20d4c032806705a60bfc12383770b4216140db89e88c5b019c0de81b913d216844e4458582c600ac016806313a20d4c03289c31376007c6b5884910a6222c45d82ff048e09341bb810f22d2070482f89e08a93003c006800b00ca26240fd87c1134220e421683fd132a2de44cb8c3f197e270c4dd801f086215542a681690f6614ec29c854910960d7c0e88826885b018c4e881630056) (q (ReplayFast.packedGroup 6 0x27048438a4b0dd622346b68e892301421e31f82ab14f628ac52d8a5f0f7a26745da8537132a329c6078b790132025c04a8093011227041378369148e16d467680fb0ba218e44078a7f0bbe2ecc6d0479b8f3626ec2a581731abd3556349807703da0912515c2ab14f62094535863f00ee01d403c8d5508461064862855d017a28ac332891701ba418c3df8997197e332433687230fca0e8c6afc30f066d28ae5398d5f14be28ac53b8825055629ec0308d5521d2431404c8093097e11e4537845716e218fc04c8097121a1a6453f874d101a1eaa515cd5f14be2094862855d00c2355487482ab14f6127c601857d015e29dc3728a4b184e43146aa8423104a29ac31f807500f219b4338872304061f743f28de1149e206430683b91455357e8628d5508460aac53d882514d618fc8438a7f14ee37843918d5ea18b20946aa8423055629ec535863f218a028c61450c5855629ec03088251aaa43a42c5859d095a108c535863f0132025c03b807500f21ef44cb8cbf0cda1c8c862860f14ee298c89087a6a18b35b453b4d5580ea01dc03c8a63104a1584535855910421994331891701ae291c1558a7b00f201dc03a80dd20c61ef44d08839132e332405887b70b821714385871713521f743f283110c4e0e8c5298a6707420f1475548258caa195c41290c514ed209641289af0cee355453b49f993f229fa862c099012e01dc03c873d0f4e1eb44068788a0bf20343d44d5580c201e432b865909ae378453f8d5d1aaa1fb282dc159073d3a7e05a905e9ccf135c82d4dfd8b32040c2174d89848a09ba6aac6550cae399a674c5611947035c2dc48c5a18a149241ac91f0a4920961558ca314f5208e03b80750ba2416a155ca770556394c535478b81ba1582155c8250c7e01dc03a807900c219a453b88c514de0aac2c685a30b3e440c52f8a5714ce02f479f84610cca198c48b80dd20c6208c3c586e31d3e292a411c07900ee01d41558061104a19a48818f3f0cca198c48b80b119d11e2e04c80970f4e1d343b0869914fe2ed44d888228557231453b8669104a0264049806114b643cc1558a570b2e1b846fe42ab94ee209431f82ab014620d45f78a5f12ae30c44b58daf14e623145378a770c7e1c8c3c88a7f0e9e1fb437f84c31ab90aae53b82ab104a1f1c04c80971aaa29dc15588250f8e1e2c3ee47058a6e3e5a155c8c514de29dc412863f0132025c6c48a5f106a14dc23082ab0e9a1d843828e7114fe1eb42ea881b14cd0aae04c80970555362653b8099012e36241558a770132025c38288150f5936264628a770132025c03b8079102a1e446c448c594ee209431f807900c2197432f86c901462ffc71284d7118a29fc3a6866f12ae30c46ae87ec9bfb37f420e84baa2431c442df51038b4643a42b04c758c1a1602412c82518e9252e0df894aa1e71064229506580ee01d403c80610ba2419452f857d0b02357420e8a6309ae170433280b5122d39a60ac85c498eb1f3c63a86770fb931d653b8a6b0f9e01843708a5721d2156452d843121e629fc6688a6f0f9e1b8452b863f0fba39a43918d130cda115c230895714be30c463a50f38f9e18fc0308a7719a21b543708a6f14d6295c874855914b610c43ee87910e461e2c52f866d100214dc4ab85d1194e355a874c419089d17c62cf85a90be2296c52b853708c243a2877c79114be394c41a8a6aa1d310c42b7866d197e24d286ac41917e5242e4858a62a1a30c5c64345f194be17c486850cd8caa1ee2864cbff14ed3c263df899516f2265c664830f012e025404989d5066e07d405e82731e1204d283cc31320f142ee18c822722dd42ae1c887e49bdb02f46f65087a0ca382283bc13b027a02bc08650658baa299c04a85d1013218d282fc5c114c5416e2df8a629a9f080c6a789aa9dd30ee47744b5996b242ea81fcae31d2a2b72819c01901d1409e840837ea04b0a5c38f4ff786a60d3c0c08ff6a02b0c841a783b7876a0edc03750138646196c1a9834f0d161a340c084f51fef0b2c0374fef852a0e6417a871a9f931b4461e487997e2329c43c4fa986d60db40274f9982a2060a7c9c5fd02aa17027c3c58d0ab13dde190912e9eeb1f843ee83bd0e89348e6918b6a9eab256c46391070ce13d363668f4784761ada79ece99182a3c1e0d581089e0b18548a64eb78fde327401782d716b93a7601380250ce939862a48319104d32461ed8b6506be1d346484e2f81ba03940ae4d9da27e17026c7c0cd1fe625346f44d69948e004c00a801112a534b6187835e9a5306040734cf5962243045694ce98e16171453147cd812e024c13987cd04dd242e407890a96a7101c5a94cd38fca0e8c201400b8016448a65dc00b224132e600591289963002c8744c77801631da639c00b220531760058cb098b3002c7f7474180161d02398c00b0e6131260058cf480fb002c03e4c37801634a25f5c00b1e9901ee005807a807b002c01e407f801601fa01fc00b007d2f960058f468083002c0204a0b8016282a5e9c00b1ea92e5e0058c588e8b002c3a24b9380162f4a5c8c00b17c92e3e0058b9280df002c0374b8d80162e3a5b5c00b16d52dfe0058b9093fb032c0df8855098a0474813883f009127e62fd8a629217026404a890a93c31d3437f49c98f6e27223cdd14b1bd107fe00580410076245c4f0872303fe) (ReplayFast.packedGroup 6 0x19b439187271bc229fc7f987f10fda35ac1ea83d7233d22f6445818d14de01844128a2b21e6026404984c10d4a12e2411c06100f20634537865d0cbe135c411488b80c201e40c68a6f0cba197c26b88bd1aba222a45ec18d14de19744128a6b01460aac53d863f128636ea445c88b148e20940c68a6f0cba22f453580a31456296c1558a7b0c7e1f044cb8cbf13f240745f78a5693f30aac53d8825031a29bc53b87c1132a329c0308a2b21e6296c04c809314be16c429b86cb1bea15ba45ec18d14de2f5c5158a5b055629ec07881031be5222e0c68a6f00c2209451590f305560264049810f0b6a16ec23c84bb0f371b2c53b418d999629fc81789f914ce209453582ab14f628ac52d88bd0f7a268441c899f12a232f44cb8cbf031a1e6c31f8a03011227043368d6117da10cc2158a57014616643328663148e245c04d8ff3037e37ec4458d8b0a96212c08e88410091332e4128a6b055629ec5158a5b117a1ef40c689f914ce268441c899f12a232f44cb8cbf0f3618fc501808913823fcc6fe8a570b32291c0df8dfb0b92332c3368bed0856152c0518d8b023a1994331884b122e210404d888b0091332e1558a7b117a1e6c5158a5b0f7a2654618818d13f2299c4cf89511fe637f452b8599148e06fc4d08839140602244e087230fca0e8c1fe840307aa0f5c1578cca9bfb27e4533882514d60aac53d8a2b14b622f43de899f12a2265c65f818d0c7e02244e08bef1ac23ed405182b3218927e64128a6b055629ec5158a5b117a1ef44cb8cbf0f3618fc2c88a571286358245ec8bd14ce259e0ea90ca917b22f43cd882514d60aac53d86931456296c31f807700ea01e43de8997132a32fc5bc896714ae24245f78d610862160c39180f10fca0e8c4fc8dfd20c6080c1878a4b06c23c2437483d31bc937f61dc8a531a0b0c5c68649f987460aac53d8a2b14b61ef44d08839132e30fc3cd807700ea01e45238d05149e0ee452990b113f1341682180cb1a09259e1558a7b145620943de899d176a0184879863f0132024c26084b908ae1a7c1178a4b0dca29da480c72d14ed22f63cd857d0b02107445e807700ea01e403089170cca399a45ec07700ea01e474f418d8ba21e6c4128a6b055629ec3498a2b14b618fc03c87bd132e32fc0c68a5717de358439189090afa22f44804909883a120a480c79b0d2628ac4128a6b055601e405185bb0cca198c6fe8916917b1f740eac81914ed063645e882514d60aac53d8a2b14b61ef44ca8b79133a2ed44cb8cbf0c7e122484389090cda10ac4b38901031a07440ea836292031d342e8906514fe35bc400418d933a2ed424489670a12268441c85d10f3615944128a6b0c7e280c044807700ea270403c80a30cca198c48b809b1b2e209c480846b0d3e0b7c42b818d14c640b638585be92cf17443cd8565104a29ac31f8a0313821a6434d84570a0a11ac0e8857d1202028c6cb86650cc6026c48b4909a10e0aac53d8a2b14b61ef44d08839133a2ed44cb8c3f0ba21e6c31f8a030112270439182b312121a6434d84570a0a07442be85990b22291c533818d046640b2484c2ab14f61ef44d08839133a2ed42e8879b0c7e259c484869ea10f209453582ab14f61ef44d08839133a2ed42e8879b0c7e36ec843869f0d36242622b89090af9421e412863f055629ec5358dbb0e4628ac52d8c29085612243de89a1107226745da879b0aca280c04489670d3214142358903031a08cc42b418d8fca0e8c0cc818d07f9259e16f8967205e29fc83285db0b22299a817c7231bc229da4b3c5090aca280c044884d128a242483285e492131c8c3f283a30b3216445238a6714ee378453f87eb1d5522f64128a6b055629ec5158a5b0f7a26745da8997187e17443cd86930c7e01e407881970b02161c22b841d0906129434c869f0b32164428482df148e299c45e8c290856259a45ec2251456296c1558a7b104a29ac5018097012602244e081f503a209cc8178a4a8f37209453582ab14f628ac52d863f140602244e08a5f0a6e1ef44cb899d132a32fc61f8d41176a329c607879b14ae2fbc6b0843108c2355c15988470aa21a6434f8573233605c416f89088f3701e434988bd104a28ac03090f30132024c25d879b0971355605a85c0917b1074243479b904a29ac1558a7b1456296c52f87bd134220e44cb8c3f0c7e02244e08d550f361c8c3f283a3117a293c1dc8a53078e46041fd82af210e211c61484e90146431602d86f512fa1ca2843c79b104a1c8c3f283a314d60aac53d8a2b14b6297c3de89a110720ee452983c707f60abc4cb8c3f230218fc4ce8bb50a6e26546538c0f16f2280c04489c10856421c18f8e48a10f28ac52d882514d610ac21987230fca0ee452982ab14f6297c3de89970a6e18fc50180891382212c413831d11b922f639187e507460aac53d88bd13a93a2615783fa917b209453582ab14f628ac52d87bd132a329c4ce8bb5132e30fc4cf85370c7e280c04489c1014619ac15981fd0dea211c2a884e9019a03144258d6b104e244445e479b904a29ac1558a7b1456296c52f87bd132e332461f8cbf0c7e280c044807700ea270403c866d17da10cc21580a30cca198c48b809b1d121e6c8314e89904a29ac05186650cc6245c04d81f5055629ec5158a5b14be1ef44d08839132e30fc3498a030112))) (q (q (ReplayFast.packedGroup 6 0x63404c809300c21ad42398453098220cc367818d0d6a11cc6e386b714b6388452f8537021e01dc11f80fb002e07847128b97127a1f2c46c8803078a0d92419c12314fe209452b879b149e1b3c1b5880b0fa11e6e6fa8a5b104a295c113812314fe063441987710f3629ec71086cf14be1ad429b80fb061e0d8c7028e248f37048c53f88330ee237d44128a57021e19a43dd879b1b1307540c680990126018435a8cd908e616d422984c0906737d452d80cb104a295c0918a7f14e620cc53d8df714961b4c86448338cd2026404980611c421b3c52f88331b1213026fbc82514ae309c1018643024629fc04c80970cde29dc39187670d961e9a6facdf714f6209452b8227031a37d4733c7c3132a2de475083629c830c3c1b14df7904a37dc52b4c558ab23cfc2b0482594ee048c53f880d024629fc6d88a7b0ece07545338489044e19a40c68099012e01dc03087ab0f521b343918a4b008a390435f8c27047e006c0f587c3089e265c4ce8c3f18fa3504129820118aa296c6b084311fb2209262acc550ab1390622b804503aa299c11387c3133a26544cf8c7d1a82329c65e8253092e12541018e87084610c45278a5f14b611f42ac8dc718ab2e64051422783aa299c7208a57044a063473386bf0d6e115c53b86cd0d92292c53d8227045601143e1899d133e350465e8497092a14842138e9f18aa046a74fca030112270407b80f316bd31560ea8c549d0f03ec2ba8617023539ae3918d9e9ccf048c53f8e4d8ece29da71bc18d024638dc53f4e41824629fc0c682251c6f2fec53b4e2588ae11e42b98a5e9bfb296c0c6812314fe38843678a5f0d6e1aec29b877108ae29cc2b9864311ba24d26fbc12314fe168c367880b0f9d2fee3b38bfa9beb03c407d8c1514bd37ce0fa8dba9be3265c6f7c641197e19b26dbc30f1741369e786854c9b1312fc20a8452999710cc62b4c1189d2138c3114a2b855a0bfa4b2c6410d350aae0c687b8824728ac52582ab0f5a29bc0918c108f5b0f4c320822f12ca1a6a091c2ab07a629dc04c80971c4a1b2440a81230ebe1eb40518a730e46190c6dc87ee85570aac4d78caf0f7e29ec6c48ccb14dd362653b88151cd5332e15589af195e1efc53d874d1b4d0aae03b8075031a01e45318ccb0c86346453985d10b7e170426982ab0f71332e6658a6f0e9a36246d3ce2514ed362653d8a2b149601dc03a80791b12418c1018a0f211a27526c4c07500ee01e45318d190ba21f32665c07500ee01e4531874d1456292c1e987e907e206343a7822f14ee29cc735872d102a1c6438d8a7b09a61efc48b899516f234b47ac8a4f1906294a515c099012e29dc515874d199629ec3718df6999729dc515874d0f7e26546188b79199629bc3a78a7300ea01dc03c8a63031a1cb438c871b09a6245c6a485c0922f01d402e8917002e0a5c0ad491780ee017c48b81590531357620d84829997063436686b7044a3a848b74a2b9456304673d8a7a94570f4c51587ee97af20545d5c72d0fb928ae53b86e307a6025c0498077135e234c67f8d891756293c1b5827904ee08341228a2b14be332c6088a5a9757234c463809701260c3c6968bd71aba089452d8a5f04e62eac4ae4d8991a61b8c1e981d514ce01dc03a80790ba2175452f8a630f9a418c1878bd706c23f3c52d4d5d812e024c1878d2d17420894523836f04ed332e7198a471e022e82608ccff0dc60254049853717ae33b42b78571149e291c22b80f1187a0dac7d78821026528ae37186691c4228ac52d8bd7149e20544534bd791a6231c04b8093061e34b4112827304ee07d41b78e19148d067e67f819e9457025c049807700be01847c3858d12ba113c00d84150b0638dc72087d5044627e63688d889303304417f49678f0e1c6a4a4c53718ad250e5d9869e925f0f3477a87f092173adc1fe45e3905e25242f14901994e30c44c048bd842a0d52445c3d50eb61fba412c7af0c8a191c6da85508f9b06342e087b906423a1a155c0b91d0e0c9c48b41d583aa0aaa2f8c3d317410cfe26985be85570aac3ee873d14ed0aae04c80950c720aac3f0833f14f629fc2e885f1149e0ee47c28a528be30cfc53d8a6b0fc20e8c3ee872321961f0c4cb8cbf1992442448080a2867f1f743918099012a18e42e890cb0b26167c2d485ad148e20943f087cd067e29bc41185f114d50cfe1d1818d111622f453586c3067e1f4245ecdb100ee01d402f80610cd21d2c6d386b89117296c52f853714ae1c8c03b807500f2418c065888b1b6e29aa445ca5b00f201dc03a906314be0634361888b0d1a108c750892e9117296c03c807700ea418c0658a5f0a6e07d419e8def11851f361d18a4714ae296c52f8723031a01dc03a80790f621f34535873314e6192453786c30fa20cfc49b9062867f0cfc3dc47cd94b614dc52384310c8619045398a6f0d721dc46f88a4700ee01d433a81f50f9a292c7f38da7149d1f360c6807700ea01e436887cd0d6a369c11284571e16418a412d0cb0b3e296c2c98a5f0b5a291c2d48a570fba1c8c04c80950c72174453f882314d610c429b88250cda1ec472648258a6e37c2411ce5314ed0aae03b807500f2242a0c6c88b12ce28ac52d882514d622f452b843110460aac53d818d14de1974539863f140602244e08a6714ee1f144cb8995133e32fc61889511b8a) (ReplayFast.packedGroup 6 0x301e3698c069bfb0ca419389549bef1df44044c59834631626fac1ad1db1379636086b69bc710c42484dcf8d8a1ada6e3c151073d36d623a857c9b671d3c5634db1a21e22b46b54da7809a16d23b6c76d10011e8e391851f0f4536261b78f209b0f14348334d6f81f62a0a1b3c3db062e0d9a6b6c5930af9359e1ed8d5d91ba26b43fb4d138e9e1eb2666c4d3090132c621884611a25324618b8ab698f72b641018a9e98b302d40ad4c5580ba00446584c1b8c8219b25c1c53903fa2e0a5ffc50d09d614ca0b6c0cb02d92e7629b8eb30f6a11a423388d91c912e6e17a8782972f0c3c07d80cb037e2e846df811694ff2e6c5d04a7b98f626aa53bc4bd097e13c42294a7385e601d602e807494df0c5c64845e18fd21782038c32d00e124de187893694d71c9c6f1478180ba05e4037477f8efe02143c04a678f623982446c025111926ee01289ba94bf00e489545e1865a1782038c7e900e1296e01b8fc094af27bc7e24a538e7e4382527c51d1e952436324890c94971dac7a649d181222742523c03921e927e63308f4e93e3199481249d98ee240e24dbc2eb1d61208e2898d5c8cf719ec86a46ab83de27c21a4c1e313b1063605a90f6812b01740098011002a251a049c9b700f3017400880150026282a03bc05d173901d60098c5880bb025452b805d14d627e403c807700ea024c5239062813307d42118690812f11242b0409380ba29ac04a8a5713f2025c52f809514ae063404c8093149e1aac25d42ab837e03ec6668116812f0174535809514ae0634525809714b61124155868d0692158204bca4b104629ec04a8a570132024c29b87c1132a329c52784bb08ae025c2b74a4f80ba29ac04a8a57031a3a8a525c05d14d6025452b89f98dae29da411c05d104629aa48bc8f516b9025653b89f91bca01745358a771ca629ec4fc8095031a01dc03a80790f7a26546188a4b0fca0ee45298f3916ca17443a68a630b7e170475e8417122e1c6a525c05d14d629dc7298a7b0f7a26545bc807700ea01e48318a470db21b045258a6f07a608bc6964a4780ba29ac53b8e5314f627e40c6868b03ea27064e087e494070c9c3dc47cd9d7a16fa04ac09500ba29ac0c6868913f229da1a0c59b06da1f5204bc07700ea01e42e887cd14c5025653b805d14d61b5453d86c114de1b645258097149e280c117818d012a03c4733409580ba29ac0c689f90d1e025404987b906920d040994a0380ba29ac0c689f90d1e07d453d8a47008a08bc60d49f980ba1cf4535409780ba29ac53b86d514f61b0453787c3132a2de436c8a4b045e0c3c1af83c5133a2ed48b78a7f13f2200c3cb809693f31d3471e869a812f29dc04c809720bd272634783490f7127061d189d492d31764679492d8922184c6ab482186d20d4a1c4c58f01cd048e4ae80af17d1028e1e98d2c811307ac11f40618d6608fa02fd18f12d10176155805d00be0d1c6e7805d024629fc0518089148e01844058c9480c30174191807700be0d244e0823f017a022452380a31c66296c6e38321024629fc2cd85af1042297c52b8537086215444968ba30cda190453787711392106c7a4405f8112291c051805d06da0c9404a809300ea04cc09e859b02190176051812314fe202c3f083a30fba1c8c03c807700ea418c186866900be017403083c3064e0e2411189c114963afc5378db10d721d2a4e0c0a30112291c04b809300ee0dbc4fc827891cf078c11040a3824629fc6b780a29067239c1d947a9852e1c6a3cdc0e306a915d62d2855c844f30fc65f8da683ab09bc1128958817f0da42d280e31e41028e53d8a77017e29bc0918a7f17fe1b2c52b809701321d9c3d487231ada29cc32187bf132e32fc3368d610cde108c52d80a30ab102fe0918a7f1ada29cc321809901261ef44cb899d197e2ed405f8a570fba1c8c336866f0846028c25c84c108ae1b946d940bf824629fc6b687bd132e32fc53986430cd21f74391866d1ac2108c62a8a5a811320cc3cd895f1072075453387e1074606fc1fe808907723a2a044c833024629fc0ea8a670f362e8c4ce87bd14f6257c41c81bf0fc20e8c1fe83c5100a174420182d5119a01dc03a807920c625843cd895f119a02fc4ab8ca7044e29bc5018089138207f418783d1066e02f40658a5b12ba297c895857490671e6c5d1899d024629fc4058e1a904b0ff420182d505fd1e6e3cd8a77044e29bc320812314fe19a46b6880d0fba1c8c336842318a91e6e0ea8a6714b629dc0918a7f044e29bc320879b14f61f0c4cf8cbd133a2ed46b68a731b8a0264049883314ae20945f6866d0146108c21584c109721b9422b8a4b0d3e264c0fc824b1b6a06fc08e48258246209453f483394b629dc0918a7f044e29bc3208d61104b1c8c6f0479b824629fc6b68daf21de1c8c75486e11acd1ace0f587b88d5711c473e4227821e209452b8df50f36293c3598a7b10661b4c3e08995194e1aac5cb8479044e297c3d980fb1c49089e3598a7b104a295c3e0899516f2089c23c8d8714bd2e5e0c686bf00ee0ddc11f801703d607845cb46ab8d5638da419c6b31bea209452b812314fe043c3348e4d1b111ace359830d05551ace4198df7104a295c7108a5f0d9e37d43348099012601dc03080fb1bfa1acc11f84bb0036114a6fbcdf5104a295c367879b149e089c0918a7f0cd2)) (q (ReplayFast.packedGroup 6 0x170c75e84cd052e113438d86c50dae1e1a91fc32705e248f614881f2a4770f941f38012a473427c6a687e50716171291bcaab166a2cdc0fd922f9c223a5284fc01b002e48bc33c84531a9a01ac84f85bea45f47a49178ebd2462004c0d692311db2004a91ac0c10f7e2b82919d1fb0fe148c617a82ed0e3548be513922d8b8a48ae0bd87e4a4532ad45a28b7d16a1289e5139227835a06942e14a27802e289a912c17902b5488e61881faa44308340f9469d96322d1434e8af6a43f12b42ae46b38d661afa8f4d1e9243b021404183e8a43704e409d817d01d94866324869aa42f2cac56d8ac51fb62a4a90acadf15922cbc61d8a96a4272c1429b8b14a4232c0c3248b00a41f2c145648c7f152d4836569853715a1482e256849f0af9482659b8b0f166a2bb4230890ca25b3b0c89692071852413e8278b48a40f2cdc3a78b34a407480c566512d8fde26bc4ad8caf0ce244b2902cc291679480e5a88ab5167a48061018c28a2470dac89151ff86d60d3a128c30f04a147be8f78b0ea3fb2cac2ea8b10a3f72d3c58a85d5165d45165a78b41168e47dc3a79144a3f32d3c5a08e65168d47de5a0846115e53b0e7618b370c922cd2121c24303e547a68f491f2a3eb2c5c2ea8b309bb32d1c5588b39169a376456451f3810a020c1f851f1903a1f728f7c5d5165147b61a7835506d203a28f5c643185147a62ff91e7099243528f3c5c323cb0e2c3f251e3978e1ba28f0c65b1405477e46889970f7a2a646db8b16a3bb0ef403751db89e211328ecc32120e5475e5d9835e97d701bc2668bea9b8f0edc6e351d585e20fc28e9c1a3016a04328e8c64321a5243e23085370922243c44951cf8406094a5b8cb7112c9473636b8ce687b30f645ae51cb8caa160c2c085191211472611691c78ea61a6a8c2c013230947162188cbf187e37145c1cbef193615545c1854c98a70c8462951c3861a0c5c1aa91c187722b8a8dfcd9d1d7a17128ded14b06a9437e86f8560a3731f843ee873318ee05ec0c091b79b3a171475e8560a36b0c7c4c351b18f720c8c1928040a35f1edc1a951ad8caa1ad435f86c7047d46ae0838586a353195436391a7841e2f8a8d0c58f1a4d467e35f86bd0caa1bca8cec6550d8e1ada8cccd4d0975180e3028602a32f203489046038c0601d2049c655012546560ab80948c771dbc31d4db58b1636d28c9c8c11049464631385589e2b07c478a518f88fa01028c6c47d0d7d462e298863ca3131f7488490dca30b004400a89849fc30ac417e8256837306e47f051838eea1dcc62a517f8ed21dac62a517b913a212a8bcc4d31ca545d623e847f002201028b8c0150022004c4c7516ba04a01e43528586a2d309dc13a82c106114586330865f007945662d0855ca2af01442d881388c63014409c81330c6216c2710c5ed1c4145463b283030f4d453e0f581e504e5452e1928323130944fe29b8eb2a27b1c7438c81f1053144ee3ab919ea19f460c86751398a6e4662899c3b919f20d4406f8744a25f17042df8151099a01ba896c7c116753c5e1dd8f16a257168c3708ea8853b0af414e5129841e1a32732c74f1cca02aa891c20d069d44863f087dd22131d0c65c4f8b8d6e3e2c35d51038526004a87bc6bf0d6e1b1424050f58efa200a877cc770fc943861cf81a502b9024e3628092a1ab1f94865c3bd21930eec03750c58fc21f74846c3bd18ed421e4068f749c5b0d3c7168354a0cf20647ba48db8fde327446d40bf958a2c045568a93017e2bba744c2b51d11057e2d28559088a15743c08fa908762554070813f156e057c0ad8f41010616fc75e866516d60a343f2871b07461d348338acd0ec22b22833cb6520cb26b482fc8b71d9d38ce1dd828b07310e561ca8e32a0af1d8c3b28010a0ab415433186651249415638c871f05de1d8c7584fa981ae15d202ec05d1f513fde02e8ff6a02b017480a4f7580ba3dd2809c05d2025002e02e800a9977017465d4cb980ba32e263bc05d18ed31ce02e8c7298bb017462e4ebb80ba3aea3a0c05d0e811cc602e8730989301746244beb80ba2faa009c05d0025004602e8010802b017400a4eb980ba3ae23a2c05d0e892f8602e8be0972701745c94b9180ba2e42027c05d009d012e02e804a97b701745ed406f80ba01ba5c6c05d17192dae02e8b6a96ff01745bf50398a7214ec5d9502f840a2fb415a8334a04b017403a8011002a004c02086bc97f71d9c5fd86b508ee01da7ecc72d0e390506425814110ad3f3e16382229f8b196432d89889f830b241aa4f4f80ba005482a4ecb80ba17fc3008eca9e9b13d42b04f4b87a62d3a7a4c3d306c10ede02e83b69e7f0b2c1648356918b186c85388c49e331edc5e2865912493c3602e86cf097612dc2d7804e9e1701745b5871a9e1315f42c3859902113bd602e806f099616fa75fc05d077a0eec1c5806f099a170a316c78d0c593ac602e801520ad3a8e28b85be9d4302bc0844e9f835a3c621f9c45f0a42125a128c22f0c82080c338895712be2de445588cd06be09441f983349d171edc35d8a371d0f0bcc11f4e7d8fea399e70889649cc30174008801522b5394e38f871905de0a62726c05d0026004400a89209c6f1c6471b871c9c7b0f1c7244e378cca38ce17682989a47017469187dc9c4b144c20d84d49c430174266806f0296170270dc6d10d6d) (ReplayFast.packedGroup 6 0xcdc1b18d6f9ade2af2920d05912a93cce057803c9267114c6a6806b0b7e171494f8c590ba23ccc09f85ff0bf649043bc871d0fca09ec1d181cb026a4a1c5708b31162e2c1c54c8537078e24ca943c7bd132a329c4cb88b724c2478e18b8384a307099465483ef1e4a4a9c95686f316b212b424f91832556183a132d29704ca17a475e85c5253e4a3422991e300d64a1a946d2990c4e1f728f1c45308a201ac03684ad09621b4c742815b18b2005c3ee87e50c5e0f0c09a8a1386ee2792132d2971952099437484ad2532114c6a6806b250e1712353c937153109961328ca923e1099694b8ca907de17fc2fd8ebd0b8a4a7c35387e50aba1f740bd84ad0b721fe4742928d089e1bcc8f187b9047601b4684829f06d20bdc13291ae8d4f49542298451142601ac03686d30efa3a1418589f90d4d440e0ad91030a3a170a95dc71905de1c7a95ccb6515b14ade2f592910b7e170425684ab1a9a18d40cd8b58a56b3ce456f52b39e722b6a799c4531a9a01ac03685c5177a31647a080170b063ccc307871d010a0a62958c0810f0e4a6a144c77905121c6a957c15500f54ab63698f250cba42f422792910e3217140358775034e4a32955cef10cba3c9435c86010ff2276438d82eb00f1460e32e8f250afa30542fe8c5523061c6c35f8289136d4a9e32e8f2508a63534036871f177a440c729528b8efa08ec35f51e986462f1a82bd299251533be28b8ebc995333bc6f091e924f61b94035806d09da114494885c5253e2ef43f285d1027e3d042ae8bab0746415c313913d0e3a021413d860f0b1e401c9018ae115ae2a143de81bf07a632a2901c3db1e723e8c1c1500795c62d443de8317200d47a66778e0b0d96127c2568de108462eac3f28793103247a4222855d197206041e18f35057a3c2c31f92a7240634861e98d20a3d3114c6a6806b00da16fc2e28bbd227a3d0405a808523d143061ed90c1135d4aa67d1837ea54f160c0578be4a54b1994881871aa5471994146871ea537052c0aa929b00dd4a865e08c20a53f16fc82985c49c1742f4377875f1c154a762e08b590f0202c494dcf3500f532461878c9099df4a5c67784ad2532114c6a685c500d63d043658dd6a53346fc2ae9053834e4892677d2970ba2378485e85c50fca04fc1d18cef1a3226bc4d68caf116e1f147678ae099df2b8c5a887bf062e0f1c8294a0599de3cea0cec13d140a067409c52978b7e4a2c6a6529595b22b7463d86430ce14a4e1e68ad8a52342f42df528f879a2b72946c01102b54a2e2df8b592513020c75e5007a00e0e12943cdd702b51a9e14f82f70d4e1ee2942c20323d54a0e5a0874f168d33ee67d807ea41f483c58a5281960a2c544a48b4ca4ff0f942ff8014a4fb0a3c38f527b8db21b9422752799626175459652778f720ca41938be4a01b40345875229959a0c3c91452758bf615f2794c3211e5149a60d48c54a4bf2df455751a595ae2a7c5718ab7159e2b6c5698a85045e17548d252498cf23c943638b990ee2495404486bea48b06b42fc8077002a0bd435f523986460c945f2522b960648ac5845235960e2b845a48b1716862b2c29b88470c920c447d0522b83f62c02913cad301f62a12690c0c124d248d45698d2115ad487e72a8efd00f543064698caf0f7e2b8455990c11685309e6138f3aa13f18fc35f8ec29f570c5c6f34f29876e0d521f7c3ef0fca0eec1de838b1f5601ba513c6e10d9e1e1a1f7d09f144e19e49188df507de48c42e08f292456056a1f7c3ef0fb93ca679480109c6f499491c844c87df1ff41f74a279bea289c1f44b598b7e170485e9225243d289e513909f1c6e37d417a91e716b212b42ae9225248a1702850d0a1135d43ce6448bbf95c62b343df8311177d38de6a6922723ce49042df8a4f0a3a43cc0368e36a4833534924523980da394a8f3c2f51eae38da84fca27213e1a1492f923924821f743f283bb077a01bc27691e70ffa0fc2939ce1103f5490604282ed05ce3af473485c500fa0e2c0a88441248149c600885151cd149be5d2926da48e16fa718c3251c6149ae2c3857d0b36063281fcadb207e2a7a934cae3062e48a2933c78500f149962768417089933d667a8aa4a47348e41f5526395c22b2c1888380a4830b34037504996a22d2457a8b17168607ec2308e111219271e82489c6a473490491c5261a41a2b4c6768a84a4bf020c75e9226a0a7414c4cb4e078622381a92ec6491bcd496e0608ae2a4b30e948214c7198e2354260ccc1913a548e62e085bf034a3af404283e8a13f427c91c52479d7a105c03f5239a48e37d48df87dd244a157425690bd247216fa63dcc7b156d495e4ad8e0f0cda48226d9cdb31589495624f9253882a1202925c36906a1491e9238d4d23ce1f743fe924b244e0fc2928cb3d1696190c90151a38da2468a927c0110039492e9238d4d144e17140ac8393249601f2926c8d31af5492e20c87b8a4931714509c0150022284c22952479a9a16fc922d24107d5490e0bd8c58a4831ff43ee52258162489291cc7fd07d547a62c1860e944f47a46fa80132472289c84fd1e5237d289e8f48df500260bb417a909f0cb61c6c75e91bf2456289a91fc5770901427e84f92398cca48c284fc081213e006c00b91bf02b64894035921f089d427e8f4801b213e48e432d8685247648fc0098157035a)))) (q (q (ReplayFast.packedGroup 6 0x382e734801c8c5f04ec1f792fb1e4a1c243178e0b260e0c9c14b80132617055c1d04e0b8d961b347055307a5f61974983813aa61304ec97f912ea60f0074924c3290f7118be97d813b0c5e0c9c630462fa5f604ec38492490d8a1b1c02886c11e4a4bac83887dd23e20e8c1dd83bd06e644bc03785d10c4e18bc2f385ed089649c4831917120ee263449b8952a60b0ca400e52ef9cd21c649778988a4930fbc3b88ee324914bee09d92eb25f64c1436586cd217a39a4980842325094c1609d91bf02b24c0400e53038a32147435f53018cc2280a881c3270cc2440c11e8012a5f704ec33c92fb237d4bfe1dd87e4a5fb0c9c97952fb8f720e3c3f252f9967a2ad41288acc9dbb080c3a78f551db94a164c4895512762494942897ea5ef0c3c46e52f59276080c4ea52f380fa01fc03d9266a5e30a5c1d0523787a648da977c74d25db33144c24c3797ca30da975ccf902754ba659d9207198948f65888aa51a262c4a8e1c1570bda170a881d23d002541261e990489b3f27c403f82658e324aec3c3413b884609946cf813b0fba1f9440a88172206342422786e70d9e2b2406091af95b22a7c1288adaa20709943ee87c70fca32e42769007027609943f283c1197213b46d687dd0f92114437387b9253e470c8d74f31810a3cc2803d29f0ab904ee6cf82650cf21b5436186dd0db6014480391b90fca112c3dc87c70f92205c65c830d0aba4b840c080b300ca01bc8a381ff01ce440c09d8f350b8203c45648b4f0e9a17449748a9f15b608bc71383d31c2634b2974cb65135e234c68652e7a3ee2c5270ace1516c94b960608adea5c720dc54e52e1a53e46fc75e92df8106489296dcac525b32dec54e4e35a576019471a52c78cf21ee26cfcd9f04c94b1659a8aad13562b12959c1e50f71470e0f389e4a1e7230c82fcb7916f5401e13286db0cf249943428e8f00d638de6d687b89b870d541a7836d01d136b62e28bbd1d092dee11789588f9b0c5c6d6426584ca2dec36386c10f9a1f9496c90070d820e8c9328b4d15be2d3c3de899518623ce42e885c3027e1ef482f899696f71f3471b826516f62d445a48b430e9e2b845a686d91b862aca5bdc7cd1c6e09943ee87e521e62dec2258cb9103a1b646154b7ba5b21a14932844d103a1b646848b7b168a2ad494f911523862df2496cb090f7a2654653899d1a822c64811894908c224b2879c7cd1c6e1f7440c8fe5a58e2d3a71bc2651c6e1b045a68e3704ca1b1c36087cd0fba1f9496c8679103a1f941d18fe5200f112c9594fe59e4a499487987190e3e17b43a6827b0b8604fc96290069c6f09943e687e525b219e496d86d91c6e112c5a68b4f15be1f743f2881d1fca4b763df87b9132a4a9c6188fe30b814b6e3ee87e525b20e8c342867908461bc43c9881914861c6c27684d124ca09ec15e8cb90e8205ec0c085c10aba174496d8ae116a22b2c1e6831125523ce296dc7bf133a26544d08d41176a329c41c904501822b3c54f8ad715b62b8c96d858f150a0f4c75552db95c6274c2e8860f15a606146ab8ff5215211843d7853f0eb2296c34f52d98dbe111c36b92b3997243069668b4e9857030461587be9f4f2b845a48ab316861d3c6e1cfa71d292dee6e18b7b15b643049594b7b9f722b745bd8aaea5af0f3456752d58b42349a947c7f1251e1d3c96452d38bce16fa968cc590b814b3e9418cc4a59b2b7c2f08ac8a59702d401e4c2b985640fa964c3cd15b54b1e94192c58f7a265461892c396ca2b7a960d1f516a14afe0d18586a047408c58452bd829e170295bc1771d09493692689aea56303842ae52ad8b1e06342c3406589a20192955cad70baa2b4a881d2b1244938de932844d1c6e1c6438f92bb00d6005c88180830f0d4a9e0bd8e84a4871704921857e9fcb3f942f692b10b813f9626885e90b7d1f3613286790fca3f943e6929d02f63a143dc529d8b8217142ff8ebc9fcb09943f283a30fba378433c929d0ff21ee438d830d04f62b7c5a683c71fc906461c2837f0322050a94ec7e51bc217042df813f09da32e45a6928d8f8a265c45b8adf15920f1c70351e3a3c62b5a3e6c60101061f32943c011029e0a240375029905a40a260bcc17139d49061b98132a30711846e64cf595a60f1c67a517b8196350a888cf7314c943ce9328e372576004a850d17b040d32a66a1817118ad2efe18b88dc895701e44fc8a0a84cb32a41328bbd217a12b425587dd177e20742f691110b812efe1328bbd1a9a42f4256855d017a020c75e84cd0fca0e8c65c90d9030a0fbc30092ab24ea170494e815520e61d34388807b02be1ee40e7830d20b227ec53c8ae116762d0c58b8641066e23244618bb516f21a6c34c8d0d08a708cc1b1c0fd14bd0996654826506c64adc22987e50fba2d641d186270ba2157405e929f099a32e46488bbf15c22d4456590a11e712efe8798bbf12670f6c56f445386c64adc22984511a9a01ac25684b10b7e171494f8c590ba2179c3ee862f026a24be4998ae116a22c5c5838a990a6e24ba499cb6f1862329c9308f3916322c2486b8a9a86c7099465483ef23061ba425684b1093e24cc3f284450aba1f745ac83a3197202f49128181103a0f0c6ce85fb0ff20b0c15e92a519220d8c5708acb13123ea41e383371992477a1b1d2411f52004417b87c5044a265c4ca8cc916f2) (q (ReplayFast.packedGroup 6 0x1b6471d865b0cb22e9478c897f128e4c8c4aa5279974a01fa4e0c13b0d1e07d467c9279159a27045a853218d1e33e4990527999f21b6493c932796862d245598acb264708bc74a830f176e45ba93cc6d902761a3c67c899b2646084c0f087dd0fca1e7c3c987a1077a01bc27b84c9264a0f141c585c10ba23222642cc31190a47f40fd9278a64b0c9c1d082f702ae004a991ccf92645416e194905aa64704ec34786d92643087c16387e484cb134c21087190a36099298fc2f30f0d4c762388420a637196c32c801ca63317042df8151099601ba98bc9d512a93f169418e7a9ae33f1432d86590c7e251c6b88924940315845008558896718e42598636a62b0f149144f4f80223d3a4fac76513e94c4e4118586885f005462a842ea62313443b1871890b315642b080e30b7107de0fb831304522162267c4cf00fd4c3e2678014a61b325c1cf82ed05354c2632c865b00794c165a1890d16914bee00a81570b8d4be65a18ab304a22cea97ac7bd132e265445b8c3125de0e04978c3db22294bbe56e8ae31b062b6a920c05124814bb65528b11162608bc90c52eb876e0c846e152c7845e2a8a34ecf2906420aec34e52a18c921a7a947c041007a15fa92bc6c30d9e11528fccab1168208bc8fc494d929a211a91ec2bd05ed483e5678aa116f62bba904c2ef05d61afa900c5ff0c0243d400a50c99676344c559505f95c61ef482f899497970eec5e5413b8276006420b841920ab1f942e28bbd0f720e3c4ee4fe79d86495a7cbc5f90bfa0052797c51d0f093c965828b15126e2a5a77dcefb1e762b1a77dcf3b1fce2aba38acaf1155e2c4c5638b030e2a2a52775c83b12ad3b566188ca71a6e2bdc58c8b452046355a746c3c715b134de94787ec8e0b2c1c3828b16986f1f9421f90c8944f289c8248b50944f382457b8b451632408c7cb45218a422bc2501d28b0de5259e07d8e408d3b0edc1cc452196062cfc58983ef8a6e355a170ce0f192501965de80652576005209dc13b0fca0b841dd8fb885c31f941d1852105c204ec97583ef0ba23f5c73485c5177a05441c783910fba202c3e38815102e1ee4963863f186e2f1c0f6877f0d3a17e400982f705f22d3c94187ed136a20e47a583fa8d3b0eec03784230d3a11443738b4125f24a0c91b8b05247a14dc3f689af19fe383c4488ff906b6259234ec445168e2d045a792830fda26bc70792e7121918be4088ed48a434c243f282e102760fbc50183bd07761f74037880b0f8e205c2768e69186d0e363c38a270d8642f2170c2e10c5e04ec1f7869d14060e343f285210d0a39a42e2807d00fe0e4438e878709631fe43ee438d87de04ec170869d14061744258838d24f613b473485c513120e4438e874d0ec24bb21c6c4b107de04ec170869d14060e349758966940727c42de8e3292cf0e8c29086851cd226244aa92f512491a163db85bd1d19148690784ed219512c61c6869d0ba20b84317813b07de108c33c84b124f61b942768e69177a2624474891300fa251c4bb893b00fe1efc4ce89951a8230c46538d19130a17ec2f591711316118473790a91e5e12442908bba8cf30c9c77544b1871a1a74170813b25d60fbc21184b10c7e1edc1cc839b1d3e1c5c0ac905513122554900893a896318bc1c6869d05c204ec97583ef084619e448b84b08cf3174421192ef0b7a0e6c19484b0871b1a74170862f02760fbc33c868500ca34dc36c8efb241e13b490785bd1c66482490785bd1c6601941c683a1051e0a540378181003a280c938438d86520e3403e89669df73bec7929209922e0072792c2650b7a4c141cd4d3785c234dc8384efb864e0a5c77d81f29a6f19e434e82e102760fbc7929209241e16f471985d118c20ca41c68989130a34dc38d520f8b8a0e4438f52098cf2019409d87610c02245c38d92a500fa1aac6304f258c5e04ec3788edd888e432a719c32725e1280e0d580ba922f18041948159177249c234ed30905c112c64c489551276251c49287bf04064a82170c4b10c5e483c7928a031d8604ec1f784231c6617447eb85c5177a3b7412386e524f613643f28cbb07460e4483387930f42486c00984f90bf21a748248ec30f7a265c4ce8995134232fc6a08bb51862321441c9045241230a433682b30fda0b8497d874f146a1ca41eb8916a5f728c459583d710a6295c45c92e9837a209234ec69d16a1486e11b82f68d3b1efc4ca8ca7133a2ed457b8b4513fe29f42e8860f16321a7427c8e6f21522eea76ece330c5e483c50192eb0fca174421183a324a2486c5658b4915662cec76e8b42a4371efc4cb8cbf1d8633149748db30ce2080c556874f155d38ce09d8f25064e0fbc71944b189621f92353c5371f1912c609d83ef25d618bc5018f25241e4bec7eb85c502a21ba45de83bb00de11141c883a3096212b43bf86eb084647c400b80ed0ba217a42f38013046e474c17b826b2436071c3535307a5061fb2907cde102764a740a881571e4a0c9c00b8a030c5e4bac1f784230dd212b4258849f24ea4bec2e885ff0bd6004c148839907460eec03781cb088a03b4353d1d3159204d49078b070d4e2c5a907c7bf132e30fc90752fb864e38ce7198fb8940704ec33c8a031e493ee62df85c109da05440374f258c5e04ec93785d11fae39a44c4894712fe3c948438fb913093c9609d926f1fae) (ReplayFast.packedGroup 6 0x8b62ed899d176a08b432092f70bb22d7447a88fd132e32fc67589a110721ca44248c1b17da06f421a84070d321a7c3f58249080100ae4d088390e5a00ac046808f19a500ae7c0872d09120abc4cb8cbf132619044ce8bb525ee33ac4d0883918fa30fc37a802b1d12095c9968ac0855f3e04396848911ce26745da864125ee265c65f8ceb0dea00ac560848911ce4cb44ca8c31193a0aba996c3cd265733e456b42af933a2ed4116864125ee265c65f8ceb132a2de463e8c3f055d4ca62928622934f198c4d348e7933a2ed4116864125ee265c65f8ceb187e17542ec85db1ba6239c42b422d845a1d6c4b2442d934220e44cb8cbf08594c9e274866ca6430a3c03752f7807200dc34f51898ba207dc02a8b3515561ef44ca8b791f9a2dec56c4fcd8e5a44bc14783bb170a416c49d8665064e19e498889f5073e06940094f8190322eaa6f6c4cd09ed239e4818a5680ab0154704481f8b3a15622b3c4231c4604ea281c8491066207a061c2bb11cd01562818aaf167e07dc59b89f3146a29c402a8ec30dde12243de899d132a267c4d08c7d176a30c45d18c4d1072226c59685d51626159c0618b028acf448485187970275030e2ed85d90baa095c3f7875b10ae240c52b80c3085b3a244c942af845e10b42b342578bb617643f583d5215e374c42b899304020abc15a884104ae36540194dd38bb6030a2b3cb7d045e0c642b34a57800e08a4235869e8acf1a7c1b2856d032e3f32281c05503ee1bbc4e68aad1c12159c281489b90324622281cec3166a1ef44cb899518622de44d0883907a62c0485d85028acf44843cb88190276428c8fe45038fde1d5c64e8c3f197e37142a485670e461c9c2818dd32302295a2b3cdc5193a27bc5188a6d1e7619bc215888d104e058442b87451ba5140e3f78757193a27bc5188a6d0e461c9c6e98fcc8813140c204440f8a0a159c207846a87af13d409d405583ee3b0c7c08a71146a27cc59b8b3f158e2abc50782030e461efc09d8997199237b4581802b84061efc4cb8cbf0ce210ac50784e7133a2ed463e889b134220e44ca8c31199200ac3ac805507ae4bda02ac85312ea1ca402a902f062a228a97bce890e5225d44bd8853109e00bc96ec3b107f900ae10187bf132e32fc338842b133a2ed463e889b0f7e26745da90af0d321a6c4ca8c31132e33143f785050332291c52d902100553e060fb8ec30dde27345568ac5166a283c10187230e4e1c943df813b132e33246f68b01158a2ab43df899719922cd410192c51f022b6a6f6cded0ac13e063df89951862265c6648cbf13de28c453692f70eaa4b743f883d71f024c6e06683b106794b763aa87570f7e268441c89951862265c6648c3f197e27bc5188a6d0fd6374c7c0918125b9374e01785db07fa2cac1d18dd2a5ef1efc4ca8c31132e332461f8cc50fde06641ea92f720ce47f297bc5d10aca4b742ec8b2b103214b42c88632a5bb27bc5188a6d1056295c06183131fa943ee486850501561efc4cb8995197e33246188a6b1b8a07ec0cc82dd21f62d74066885520424bda82fc5610b4a41ca7e6c0c3105539de3ac8fcc985716242ac470595b61d3c56e41f78e0a2d3c3828b510e7a07dc6154e21a63641c2615cb450db2417c55a47058e0a2d343408e770e66195c347870518564c8410782191ca641c43ee881d1c424b7456f53218d0239dc39986570d1e1c1461587330fca4b3498dc2c70e66195c10a8cb9099a394a98bcb6515a14c564cb92ef92da2d1c37f8649168139de3828e771699426e18b8e071a1a063c0528bb29cef1c146158e76a07f307c7d3cb6525dd39de3de89951862367c1ed92ee985707dc63b81510e0a1ccc6158b4c936325c44d84c2ba506426c66247058d021cf40fb87051856195c347821d042a394c83884cd197130ae615873d03ee1b647d34c2b8e7a07dc36c8c2b062e3e142e887e50b820e8c09f92f4985740fc70892ee8e0b49c439e81f70db21a04615873d0cae1a3c38287dc985730ac73b52718e7a21f2914c5e70b2215fa5abc5a516ad43b606f83569e33192c34c44a58b0e12942c04ead81ca1582293c82f1246149a73fc8df135e0dfc3f7827b1cfd149e24a849709be149a340c681027539de6488b4316922acc5708e95045e0f6c7564d9fa5061fba6b8c3d316a12d9e7378ff91601289e187925c938349c45d244cf899e2d9a3b6c5ff0ed907de09d81f70cae1a3c67c87dd0e0a09944e09071077a01bc2668e691b3d270616390708e0b195c36c879313361c6a0fbc70503ee2d3a382c1f7169a07dc8f889c10e0a07dc09d87dd0dbe18fc941931b174a17442f39191144d270638281f7250638ec5d28d708e0b07dc941813b0d1e27045a18b490c923c6436f820f04322bd43ee91f10fca0ef40378e7713122e948c885d10bce1c1278cd327138304ec3478cf903ea07dc4e0820f04321f748f887e507460ef40378e7724924c5a73bd319099618ac87649c182761a3c67c81f725061dfc378899b2642084c0f091f10fca0ef4185806f0f7e14a44ca84f71862132473b932483ef1b6436b89c10c7e1edc32c865b1e3233e45a88af70f8a26745da8995130a056498a8acd156a2d2c5a291c9130a026c52089ff14fa0e8413d81f7245208bc6e683d12432141c22d8b5e9e331b6478c932799f24c9a78cccf91382))) (q (q (ReplayFast.packedGroup 6 0x125e4ce8bb525ee265c65f8ceb1a8230fc2188831208a155462b81f5017a1ecc6298497120f1d3c8644497987e10c42aa8b2d158e2e0c06589f5081f148c41f8dc6859b29545788aeb15ca07ec48680ab0baa17642ed8dc505ba20bc4298d6b120e11ac207842b1951045601586e503ee1bd4396813b022a0b345a18b3b15ea190424b8fcd15c241fc4d789b3118e25448bc8acb062245dc4d48b06a2ef256c2188bef22ee19b28bcc72d02760abc691879f1bd945de1598a3d13f60c440fe88911fa214dc4ba8b170e52179c7da8b30a0ff46547e6c72d02763f347eec72d21a9125e01582cd022a1cb424b8ae1232a26b445b85c10b7e04fc26682af1fba2b2a24bc497225d3f3626684f70f3e1f726b1c3bb051e49f43db839e859b382408ac115059a3e048fa42cd822a1744396802b0dca0cfc2e085bf099a208c5d5879325360b344c480b50b0d27d665f88dd22ee19c224bc3050e5a27d41dd9178822b07dc2e8907f0056045457f84971f0247ba24bcb350ba2125c2e88fcd15b215943de89951862265c45b92b91652176c2ec87eb1ac543e61d283fa9ac72de45168a6913d60c5c8b7903921f2358a08ac5d1022a41fe396813b0b8216fc3f2833f0fba158426687930f024a6c1dd9224822b1b94396813b23ba04547c091fc822b3e04372811491eb2b5c1888ac084172b9c2ea8aea822b1ef44cb8cbf19d619044ca8c31133a2ed46a085d10e5a1bd410585bf022a41fc26687ef0d3225940458e4f055e4c5c16e8abd161a20c4523820510c623d498851dd8ba21cb48ee85c10b7e15642b084cd0b1e0abc83951dd8ba2477424b8b2b0bb61ef44ca8c310e5a33845188a6d0ba21bd43a687eb11b60b3c19f85c10b7e1334268929b01294be61598fcaa3bb1744320820b0f7a26745da92f7132e32fc6758995186235042b2849720fe04543f7869912ca066416e93170a0a477421888311ac241140e882b316ba40847d68c56822b17442df84cd0e5a0abc2e0813f0f7a41fc320820b133a2ed497b8997197e33ac6a088b70dea1fac284875b25f2176c98e84311062358482282b3109a20bc5ae8fad10ce25f408a531d8b8204fc5688e0715754c467d68114a5f32b5c7038ac0a3bb299441541158c821ef44ce8bb525ee265c65f8ceb133e25446a08c3f086220c46b08c570aaa1ca429d902100ae148c60881fd09320454067507f8ba21904105899d176a4bdc4cb88b7132a1cb452a8aeb159e17642ed85bf099a0abc55c8311130e41fc3f583dd0d3220bc483840e91af04fc703420b8e5a27d489783bb060a0a3c10588d720b6263224bc81918b9024679c8ab6811702440458a5d08c2125a8cacf3915c1462622d8412970710c465f8c3f170537262aa854d019a37228bcc28f20b6082c4c450c9932e26744ca8cbf12da2ed461880ab121a07ec16e8505148e116c45788e31b020f6c8878727054a19ba80dc3b5042e0c841a74fef80fe135a758c1791cef42f42b042cd8cca4c4416680129ba7006c3319178859b1d94952420b84160a341664dc7808e12626adc17f0c7127c626689f093eb198c269931113ea4bea689c3211b8e01ba46bc2cd20b607d4105883112ed10b665c87e0805710b4396802b03ee2acc59d8d13168523167f984fb8c36212427d891f0c3d10b60fb802b168610b48648b48885b04ec0158ab303ee2cec5a186ef085a356c46287e5055e158456581811ec201bc1dd8ae0918b00ac0fb86ef027610b41578acb1686356c2448f8116622acc59d8203160e2d0c53c89fb1ae24be4117830f0f5a34b4219875911a2235c6648951067236642a588c49ab704ec7c092c121462cec58385d11f024b0409d80551662176c2ec85d5156629e451e84891ab62b84320822f16f61eb418b88d111aa1d6c46e8bb510ae14e4671890308d5356e89783bb051e416c4c48679064e3cd41cf815708b9344e6898b489a430c3c4484cd38bfa0a540084c498cca0c9c62441b580b6212449181b499971d642348698836b2d7429281b48c3f2d7429281b70c3d1cbe4688b7a80ab198c269931c805707dc377805500561cbc3968bab02761f9415790a30ac220640c0806f07763482524c7bf1782159a507cab7141e2a7a397c72f099a14ac22284f6941b02340478400805700ac70449cb81822b62473c0111d6110b639684cd0a5613da12ac22d1e2e4772116c39b07320544990402b83ee015437784890ba246247c0802b155a2c0459587bd133a26544d08c7d186220e412a8adb0bb627bc5188a6d0dea0f4c5b2822d11b608046ad42558e5a44bc14783bb170a416c4a38665064e4c447f79195073d08b62ed88db0fde0bec6ad82df02d6100483481f904aa1854019883d107e3f446658848805717447c0802b139628345248aa315521ef44ca8c31085a2a7c03883d316ca1d6c3de89a11072265c65f8641045a0ac4744866e845b176c2ec8b5d10c6268441c89951862265c61f822d1ba63eb402b800304ae033c80d442d8e5a44bc14783bb170a416c4928665064e4c447f7839f02ae3ac2116c7ef0eb62d74429884911720bfc0b5402b8f7e3e040158afd14b21cb437a848907a610b4116805709b22bf42ed8a590c8226745da92f7132e32fc675899518621fbc73b8abb055f32e43f24257933e25444cb8cbf037e304431184df1835) (ReplayFast.packedGroup 6 0x13da30fc02903ee2d443df8b091432187c56648c5956a2cf43e188c5132d24b675c87dc918b226c5668819199226ac7ba8ae28c3f2cf455a8203168a19044cb830f022911962d28d26881f35ac7e891b5170d0f6601481f7167a2d143208a570c3e2b8c1d18b5107b22b341888feb0f7e416455a8997017a32fc6648567205e15845718acd0f7e265c6648d730dca2bdc52089ff14fa2c242328f811666103c2e4849688cb2b8c1888a4113fe29f45a588dd0a8e47121ecc02914ae187c1d18b51113632e4599874302760f642b080e315361ef40df89a1107244541fe43d994ae32e401481f7167a2d14320861f0e8604ec3ee879f09ee130c1e083bf1dea452c26c91791696226c599832d15c60e8c5a88b09056e1bbc57b8823086220c449681f5248617042dd813f104202f46a187b325e90ade5998b090f7a268441c899d176a265c61f8b3d0c8229044ff8a7d0dca2ad415b91c9118a172c7d68d6b109621945b6920503f23f442a888dd063e22340678413037e11941ec83fc96db10ac2a288dd063e0c745c3461f94ae00a40fb8b450c3e295c1de83bb1dea00a45d2898521961d0c09d83b903ee170450085bf18ba0e441c581570dde13243c987a12436461230fd0cb0e860ef41dd8ef5174a26144f883b90c3e419c59948c58f7a268441c899f12a226745da8a4113fe29f424486e5156a4724462891f037a0ea43118b6d07f9247e6b5884910a6247c0db9328881f2ccc58487bd133a35044cb8cc9187e2b8c52089ff14fa2b3492d83a50622326c4d58d731fe21b9482189bb03fa2bdc4fa840f1b912db61e58b6c94af1f843cb87e48c3f2b3459e8b4b16a21efc4cb8cbf14d633243208a4113fe29f45848dc50c3e172c6b5884b14ae1b9457b8431106207f47e88d43018a16fc5c384c32311295e5668b3d148227fc55a9251040610ac2a5907906720c54413461f96a22d2c3df8997197e2cf46e28acd14d6267c4a8899d176a31f46648c3f0c8229044ff8a7d238a326c30f4a1999f21e5c7ba461f95ee1b9455a92510406472421588c5263619046b58849114623fc5c3891f0c3e175c52b48c58ea21a6428288c493af000c18e81d3032126a6193839e8f331e646ad874492630bb41cd483f8622261a3f1c2870731184e3f0848d97561f743a28eb902f646da166c203022a3142105c0152201045665f8cc912622372015c01701d100a60fb802b0dca0454761820b16862bd45a4874f00520b342e88eed135e26cc43a8e0f12a24c146498b170bfa0e24246813b237e1e5c6eb89dd0fc112362f38b310ba215642b0858f017a2a640df8621091a04721c4cf750f2e04ec3f28cf90ab215841de858f01ce0b767009248859b00a408a820b16922d0c01586e503ee17042df8c5d027e42f43cb87e507460b34570906507110b362e085610ab233e4839858f209100a608a820b16922d0c3a7802b0dca2bd40fb8b3b14f228f44fd8ec3048e2c1c21882cd0ba23bb47328c45135e26b44ad892b1c1e25b46e28bef1e764c1464981d10e461c9c22d8b170bce2cc4014861315c100a653c8a3d13f60de467c8acb1b92172c01442cd83ee00ac372811504162bd459d8b0708622d245a18a79147a27ec7618247059a2b8416e8b31071226bc4d6895b1c1e37145f78f3b260a02ac0e8872708b6184e24b8207188e226480c88dc87133f0c57042dd95ea2c1c2188b49168629e451e89fb1032226c56583111f8626bc4d6895b1c1e22dc4fa8f3b260a1c8c22f906d0fc50b360fb802b0dca04541058af516762c1c2188b4916861d3c53c8a3d13f63b0c1bc906716620b347768e65135e26b44ad892b12da37145f78f3b03a21c8c3938cf9159616fc6e484c30b9636c438142cd960e2bd45988b3b08622d245a1874f14f228f44fd8ec3048e17642ed85c10b7e0544261874519f22b2c6b881fb225a26bc4d682051c1e25b416680ab0e063eb416c8b5c859b10c476181fb225a26bc4d6895b1256383c6e2854d01562e0c0e88c46841738ec08a802b0dca07dc10582cd240e1ef44ca8c3125710b361bc87bd166e2bb49038b3514d23b0c4cb899d132a25b45da8c310156243477681fb05ba141422d8a47115e238c2df8d810986443c15486fe8417082c1c482cd15b5125e18881fd1706372c46e4389822a082c1c4874f207d0e2608a820b15ba0b362e08c5d027e1ef43cb89970fca22dc85b420b83ee00ac37281151d86091c1058b3f1c122bbc5d282cd0b8216fc62e906702a242f43cb91fd0ab2158467c8388859b27bc5188a6d160210c441887bd132e267465f8d411b8a3584391872719f22b140fe8b8320ce2cac2e586131f5a35ac24c883f1fa245ec023420b805604545d2820b0b8216fc62e81570f2e1e4c3d087e50776432c1c8838b0f7a4c64264899518623bb44bf921b0025082e0fb802b0dca04545d28ec3059a17042df8c5d20ce054485e87970ab2158467c80e70f7a163c4ce8995041632146a08bb50fd6022c72790c916250b363728247059a419c3de899d1a82125c3a790c914b210c48224497932e32fc6758a71165a2c0c4188d610566125c2e585c91f950b364eb8a1915e21d3c83387bd132e26744ca85bf197e25b45da84c30dfe1c9c61882cc920f443c6c04497932e32fc4ce8bb5132a30c467592f7059a125c5818a59120d)) (q (ReplayFast.packedGroup 6 0x28a47618db11b8e174488885211b96295c6f98e6502c642a45b38c91182e23746f3856b16022aec1e38dc10d3e1d4484d4e65966a2bfc1f78b0e9be72b945738ab91bd314dc41f4a579bc2442452b41638f7a267c4a89111132e2be458689df14422af47da81629b972b6c5698acf241a355a6e3cb5318b937065808af91c9e2b9220fc0190036107c7364db18bf625043b6802d0ede356c2174d95862e0e026adc5fb035206945c185c6998f2cb454a8c9b837e210a62bc04505fd31461d2831121bd2e0e252931296ff0f94624807c941f2b6456d8641141d2d665ac8b6c94531cb45144b6d8b8248942b047618ec220025a9c80d0051019633184d300c929260ac8e9b20b528a66f0802886870d0c51f4a1986d204e41348356928317ec400492f87ce48ec00a80111319242e081803c872b1ff41ca85c691f703842ba41c19b0a214a014c0d900522d3a0c4c189038123ce3f087dd077232e427a84ef03ef4a7c2b040d983ee00a459c802901b22d3240fc8f303f51e7e3d98fd4892f190424b456796fe1f8224bcbed137619b206cc02901b22d021c4c55d07121562246d0730ab9036601480d91f890e2683991be81b30e2401481f70dd2036424b848d0e462dac564864114ea27dc51c87c1132e26744ca8dbb197e2ed46188ca703fa159c60d879f0ac2428c839818123f62c542e08d9d0b8a2d4c665860f0e1e18a456f8f6f246614fc514479f91f62dfc3cf4389805207dc37480d9091a1c8c5b58161159218443208a7513ee28e43df8997197e30fc2b38bed1836207c1028b05086626ec02d83891935123606c81f700521ba409d848d1d862d044978ac92506242c85191fb198924be40f8ac912174a0c5828a7513ee28e45a387c1133a33145da90fa891b07dc01486e901b204ec8f887bd132e265445b8c310fca123456448fb94ea27dc51c8ac9152e2cbc5828adf0f82032c188899716b6045482c8c3f0a7214ec0fe8205075a209c4dd884b0b921552462c5c1094a02d44ee489d851e416a3e1c15900fd125e01484971699187e2d28558892f00a424b8fc48b9b1ecc2a7449780522d342e680d903ee00a43748b41159219043df8997132a32fc45b8c310ace187c40e87dd16d62dfc0c08561092d1e8626690ca8c3f16ac24687db16d62dfc0e28adf1fc618da246c3a3091a432c56f83cd0c3d173601485cd0f3f20743f046ef8c8236ea24bcac9092e0e9456f45cd81b200a45a08ac90c821efc4cb8995197e30fc45b8c310a561f94391866f183608142e68adf079a0e9430fc3111e7242741c045cd838a01a40b089f714ea18440a8912f0306179c05e80e1162a2c1421991b31bd114ae5b587e4892f29d44fb8a3916822b245828adf0c821ef41e68311132e26544d0811511ba30c441c81fd2042242c87c44358e76014c1808f0b0e3e145c3c343d7879a0e941888e7e81b303640148b4c84c3054478f8d1281b300a406c881d1a463f1206cc1f700521ba406c859d0aba207c07284971d86292206cc1f700521bac3de899518620364941826107723e9a130d2831d861ef44ca8c310fca1c8c7638dbb03ea3e9c19091ed002e056488640d983ee10d401486eb0dd20f5c3de89951862265c65f849700d60abc391852b01b207d41068bed25921fc42e8833f0b82053c8ad40d980d60abc49785d1067e0364192832322b5036619f806b055e0f041a7835504c203640bc915b0b86199438781f28a5701ac157806906420954689912f05da0a5c2f485ed1cc10f5e1b4852b092e3b0c2e68cb907ae32e429483b90a5601342d584b90c3e13dc3918df31b5a4a7c410461f8992132c24345cd8fca1c8c6f99283069e0c8481f449796d604ec24b87e48a5716ac1b480df038a3c8224bcd2319721f6c246c5291bd910d60fb80290dd21bac21a8029103a348c9418cc718b910d62f385c1086a4b5440f849f031a48a221ad2d31a9a3f142c885e7056e17049698055099a32e4157873b16d61e040a78355041a4a3a1ecc9a3225d0e264a085cc85ab15245d942b79dca48e20b1ccbf17de081424b402980520adc3728af707b217440fb8b51168a058c52b83a3091a1e5c3cf813b0f7a265465382d5159a437c3d983111aae2b8c58c90cb1bda0e2216ac16314ae12343cb813b0ac220643d082b70dca0f640148a19069a1e2c157885901c60d2c94f85f90bfa012c13784cb230a08dc01f416380520adc3728af7048e0f642e881f7167a2d143208b51148227fc53e8b0908620b5459988310f7a265c4ce899f197e35044a88d611fe63ed41598d6b1096210421a8acd03fa3f446a180c50196058a21ac1f700522cf45a28641056e1b9457b8b5116120f6416a8b330f7a265c65f8d610ba2267c4a88fb510620acc4ff8a7d1fe6212c44e8d6b195622dc123832d1432081c57189d70746295a16acb090ba2179c58c87c31b820fba15bc02903ee2d441ec86ef118a2ccc2448ab50ba22cf45a28641148229f43df8997133a26544cf89a1197e2ed46538cbd12a220e42b382b70a86158452b90a30ab202f41d18b190b4a2a6c0df91651b2a4214310811d022e065416a824f049a19c434d8b5309fe23ec21a42b783ee00a459e8b450c822d4455a86ef118a1efc4cb8cbf0ace3324584861f15c6496c4d5917914ae2d2c1d18cb91b8a0adc3a1852b0986) (ReplayFast.packedGroup 6 0x452e8968317169e2c146f99213162a24d463483ef250647ec40b8d22a28b37b4157405583aa44b402a9144a22f135c03592d09e7f0b2479f9117069d45165a7830ba5060c2a02ac1d5225a015456f8b390c821cba896c8152241442688487e0a22f02cc074510183fa061a53dc31114f543ee21890d29ca717042df882324d51a6e618869a8e2f196c305469ba5722cf2252c013249d0c2e5a38ab1245e4b0a160cb15242647ec8a242658cae1a3c132821d042a394c26882c11caa01f2160c7870d350ade56f8b1524262bcc59783db1a2d09062188af680ab1bb40ea85970afa11c423a82b7094a482c77e87b90b7e01541208f330e221c5c1f582f706160b04161835494af004452b472f956237cc397419d81c60db42d3819ca1a3230c4d54e0d954a2af41888e0c9c8b10c472250c983c200fa68bc4611a2d391602283db1c8942de2be88230b7d427658c874f162536ce6d98acc95e32bc43a78af6a137481c59e507f96061d3c58450798e8e1f72503cbc31e9d12d619f92af0b8107560b181d516990b4690e8ee2846f03f4062911683ab058c11b84b503aa1bc41688a069f4f2d049098b471f4e2b22168c5bf0a2e17047e682d0940f2b7c50387be9bd32ab4557864915462a946f48a9c97072b5c5688ab702da2a120eac02902c608dc40781d50d0212d47e6874d0b8216fc09f922509864a3410d8b830f6e1a3c39193150f892e0e5c183c715bd41b628b84d6896b058c25a906c939315847568c77139141b63e2899516f2417e56f8b4120bb2dec5584d95967e2dec5574a1998ee1f9434782c7078512d601485bf0986170411b880f03aa12d440486df0d02058c09f928d10b216c410d91d3078a37d41f4922517061edc1868323064a4a9c347807d14321c8c20287c5132a267c5bc8cbd15be271c6ad899516f2417498a4d5b96262e8454a4b8386aa0e8c3e28997116e365456f48c5965a06fc54a46eb9c0e2b22341d0f9159112d60148ee31ab617042df92251706316405a921d031a01ac0bd930905a2135c3f287b91046006c3419275065604a41ab41d582c608dc0ea8fcd0dd217042df851705a22d6425a42d1894a316405a806b1e1211c426b41d582c61bac11b86e900520b4446287bd132e26544cf896d16f232f40ea84b595be1ef44cb8ec31be507562df92971d862d642ac856108ca020c04084b5017a0b344e3903720be1f941a6834b13da075282fc4c30e4613bc37f84d7080a417658a8a7514722d043a88e3ca06f2b5c5698c9b15090b460b182371d861ba401492970b8204fc0838c91118a0b4456f83a5206d0b4656f87bf132e22dc64882d0918b17042528d5b18b22314824cec70fc940de55d8de71579356e6ad8ee29cff41c42e082c70e6f05ec037423782c608dc37586570e661a0434781f51c421efc56f899516f2265c6648d7325b508de11b86810e66195c39b868f043641c4732c3c317eb05ec2e0480f901e317211bc23702c61ba42e085bf027e1c4426687070f7204ec3f282af061a02e41d189dd1cfe1efc4cb88b7020e38fc168ce650701041e82f855880ab129402a810718a9061e1fd83fd05a2061c5fa405580aa00f4252470f89ca4c9a385cac30c822b1211bc029046e00a40b186e90f7a26545bc8997116e40dc648870b1c7e39942e0813f1c0e2b0c5628abb0e1e2af2732c3c71c7f2b6456d8ad115a61c3e3208de68e17324471f42378b820cfc5b485bf099a0abc5b5870b0e1e052c0a7915b002608dc7324e3f894a38fc77150458e46125a81fc3a5159140de2e08b59067e16fc0a584cd16d64a6a207c281081d406628d8517084201fa7e6c08301021e0a7e1c18d0b813e9e324883e9e430aec5c2473784321cda78fc64b0c9a365c52f905d0add281e5038b408d37195c34d4ee5a54a4a1c03e4a07962a2d1c5038ab0934713444d14e9b88d2119c71ec3171c7939fe2e081a30949399619192209be7484c5df4dcb96f62d0a6e3c80d0c252ede5bd8bb71b9937061f48ee282c7058c0148db18e7a3782503c649140d178e0cb85e2998f2b449638f58992740dc54e4b678b8215840d292248d371c6c1a4868e82c700a4843816287b313441ec416382c600a4406802d162e184c5838ae116862cec3208a79147a27ec5b3869b0ba20f1c18b8b9c8d3720343098b070a6e434434d4b6782c600a4406802d162e184c5838ae116862cec3208a79147a27ec1e283171b8e17445ce4b53901a31723b0c80d0ec11a6e403874d19261a6c57a822f0dca2aca503c99516f226745da8997045e0c5c503408b94da022c52a4a578026005449d41638052421c0b1402d8bf600b46d84a29861e437a4c9c727132528567328aec941f006426b494188ea0b74784456b8d3e0d6c4c3452196522c3c64d8a90859b331c589416380522d4c0b185eb18b9058e0148b531452058c24486e51b8e17442fd87bd132a2de44cb8cc90c263b0c52b82cd0f7a267c4a89111132a329c4ce8bb5132e332461f8cbf1d862b644e98a1515b62b7456b8ad315a248345078a9f156e4a547f98dc5181e1c9c8e488730a96247a166d2c525b20c441668aff1bce2c3a166c311059a379c29042cd86222be41668aa48a4326ac551402d928212943b6802d0ede49a20b1c02916a6184c3de899f12a226546538b79133a2ed44cb88b71992)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192459d8b49203e41c46848e7e885f26ec15b842f167649c45a6442f93760adc5708b17160e2d0c02a8b4d074a0c4429b8819085e261c57a88c30a5a354431985ab15314b1e06685cb0a9d26ee15b832d13762d32961d1f5167526ee15b8ae10c962cc4583876113753c7e3d78f1ea4671fa49194c73902e31ca53fc30f14fd491619492c29ac71cec6b151d788fa491282bc72d1bc102b618a80ac9ee70d8407f80fd23ad140e506850290e7320443941b59ee606d27a9c7b31ea53ade82b855884c30984037408f811e3ada0afc46502bd31ce2cf8c7290ef11a443b4c47804a311a961c7b725f90e3628b838ca5730c849865299a5321562359c6610d6545ae62a916aa2670c848994d8f8b96363a886c32122191a76036869ca48b197c92251a9803646a28e4c64923913a2e00d8e8a9cc3004c73052b78bf616fa5fdc6cb17f54a9e1878d0c815b14ec0564b7f8ef22dfa48bc917174949fe0d6927ea2470c8c8914dcf8caa373a398c6650e614a6e1bc92f089b717ac407440989b6102291fc519247d294e32a8a52a29b0e3c953419b83364ada6fec3211bf90f2e1e581b72299407e399901ea52f1a242238e7e910b2254442856f0ba6131a94ac3d50eb61fd2325c9fb147a2d0c5838b31162e2b2c5a892c10a6e0c441d283cd1e7226bc4d689b319fe224445b89511eca192c32692631fe6418481e8f6ca46b19247b1902f181e35ac42987538ea608cc90c52078baa3bb2892c2ff07fd26ee15b81d5101a2d0c5a4864915960c4458b853711ba24d441f88c311d60e9453c8a3d13f60cdc7578fd5018a26ec91a91251dae2cea892c5c906220e9419b80c51faa3abc29b89ab040a07f47d68d6b11762e1c41284670c2a15ba4ddc1f514f228f421189bb16761cf43484ef79dae2bfa779c53f0f82265c6648d73134220e465f83a506223fac81781fd1baa218445c92e901a13a3e6488890856f075477b91251de60adc747928f1ca6165c3ea85bf00ba2ffc6a684c0a3134b5c575918915713a3e77b912503aa3bcc15b8e8f1ca539c65848ae31ce22cca747cef30b2e16042be87d50b7e11c45ff84cd1d1e353480281251f853a3e32b87331d1e1ee405b81e506553bce40b8c5c856f3bdc94a8ef3056e2d028fac6570e661a24903868a9de707548fa8ef303aa44948fa928f09124a5453d8ef7165e2b7c4fb8a3916822c149098b15152e47ec59c8641037e3ce44d789b3125633fc44889511ec615bc18e831f0c42376c2338d97106947d694a8a7b1dee075416091f521810b061608adea52b29ec77b8b4e9de70db4779528f8cae1ccc710868aa3eb0dbc77951259dee29ec0ea8c5d102e44948fa8f9106de0db49724fa3879a2d947d18e06a3eb3bdc8fa8b40a50f3b0c46e51f59dee29ec5a7928315be2d1c9618649224d44968fa8ef715be29ec62e88171dee4bc48929233135e33fc9098b15152e47ec676512596322d1454d8b4b2046192489251f58b8247d47295275961a42c4545526995f21f34544525196322b8c54d9023224b0c5c89287cca4432b6c56b8ad3241a4882921d17b0fca05ec1e1517b89de1d2a160c3cd0581449e6f989ac9ccb45ec3f087dd05963992185cb4f06162d02683cb3915922a5c5798d07156140a640a8ed69def205462e47998f322af26b7cafd15f22aec5448cb39fb632cc6db4c3ba24e2e5477b8d6f074a30ec5488a8f1516291411b883f1122249c47588c311be3d8c8c08d912052381a61dc3a5187629fc5864ef79dee2be2917ce131f1d06a640088050eda1dbc0d45229837e207a809cd51151d375629f8dd4842b08548094a7f819629fa6c4c5af1b11488656e85d51f191f662d6836f0fb1365646988910c923652905c21517c5481e9328349a5760d2438f520586de1f42841ca89079a41f47cd8cde990f487440447a386de420a217c5370c82321c3d141a98b2e10bc0d281a92626171a8fac597031a16028f7c31711ba23442f851dd8a6e471679c8f6f135946de29b890f9ed23ce23d1c5370c82221c5d184311c9e243c336874d0f4546d6058817901d145de1b787d49ce344545faca9b18762b320eac1d500aa3aec3e3855d0b8215640bc813b16d64b8202ac1d500aa29ee4058c5c8f332b4c57c8b0d18762a2a36acc3b1521170e5588adf16822ce45648c6b20b90b0690a8b0480ab075402a82c1102e1f843ee8bf518ed0b060ea80550db6099485b87c718b9099636a86dd25ca1b6c36a868105821ccc13244b38fc241e465c405583aa015453d88170fc21f743cc82cb1a120f0c3a5817b02fe170c31c84d1096614c253dc1d514f645dc7385179960a3d2c90a4e7183aa015473886e1218139c60ea8e5314f7015464881d514f61b9c3718e709ec320e46bf4e7196822c1459c864122f129ee0ea8e710dc229ec5a04e7180aa39c456d8b45166a2ab456291fd1ec1465656c8ac3167a2bfc59490031521462661d8a86a2f32c548fd913fa3ee44fa7d0cfa10a9929ee02a81d51ce21b8456f8b3915922ac4909864114f539c60ea86ed102a39c486e87990fb939c60ea86ed102a015473889caa2972a842058ab89ce3190492d80c115a648345678ad7175611842ea87051ce101560ea912d15be2d0459c80550c821b9c8bc914b15e545ee40b87e10fba32e427785bea2f307548bbc6e71ca5) (q (ReplayFast.packedGroup 6 0x3b0c4058b410fc20e8c3c484291d822ac23c4c80b0f122bcc2e88cb10e9a2dda214c7d7152e3c945cb85d1085121de43b832902b22ee2508c5af0dce45da497c4d325f521de3bc829516fe198c26987208e5f0f9449744538f7601541ebc8151ee903664698cff1b0a34b41b084530add026639780d90132205c259409981b20adc2f585d1013244b440b8d231d862d3c9418b150a6e4a6c7b487f681b32b1406c86490e16291456340d9856e17ac5668abd0ba246dc55d405581b22b8402a8b1716a24b045a18b070a6e21dc79c89af11a633fc2b78467079a2d0c53c89fb07ad085610d821513db09e413a82e50489210e0df87cd1b7e210a02ac0d900aa2b2c8cb8b4c8fe744246f040d980aa03644f642c18c8e457c4138d6b11020e9c83740d980aa036439742659016348a06cc0d90c9219043d887af056e174402a8a11145a0b0459c8265251e2d2c69b89af0fe63652160c2b7159a03043858ac704ca47d40d082c0945b0adc2ff8601145a202c69184b31d8528b6324863f0e162b1c831880b1459284689690290e15036602a80d913db2d048968ac481b3015406c872f956e44b456f464b88ce0f5e18b8f7281b3015415b80d907ae192c2e8872e8fe70dac15b8f3104ca086c10a824504e227b4184834f058a1edc885472f969e449c68c464b87ae0adc2e8880b162a2b24259872f06d61f4437387888bc333b470287cc8823218406743d7856e17441eb912d159a2af404885370fe50f5e15b85d10bfe180489689cf149a284455e906304960f146488b9c81b3015455d8099a25a2c1202ac02100aa10442f58b5101b22b841888b07162e14dc5a185d1074a192c31f86410c922cec5a492710e664b0c03287dd1e86189c31585e107ae12fc49588c7009a026454c464ba38a2d42208c021168610443248b4915c20cb43259057169924f65bc8ca71b0a34b42b7823114bd10460108b07162e2b8402a8b43062228f453c89fb0ba229a2010c0550042104449e8adb0c82192456c8add148b205c7cf493d8f6217ac2f485d1065a205c3f087dd07460b2c68483c302fe24f45228b01168a3ce42f089af118e354454985ad0fae462a522c649155a1ccc5a34a09829e060a208c055004217ac2e8841116022c4456d91dd1689104602a80210bd610445048ad2946334844d74a0995c60cb440b87dd0fc20b2c1e1817f14122b3c56f872315a240a43968ad90e0a32c2504c81714622b7a3f9ce8f135d104602a80210bd6174440b87dd0fc20b2c1d1832d078605fc0c087f3160a28242088b149413484c18887b511b241746c48f248fe7205c3f0832d0fba0b2c1e1817f02c20e8c391831120521cb45048a310fe62c645738b0f213a0f3421887f71fce26ba3f9c5371126237444a89ad07de2bdc57887f2946316a488c4a0986222be44ed8a1d16122bfc83f83cd0fee26bc46388d311222e8429e853f06751046188913e83bb3544548402180aa174401087af0f6229145188b2b160227bc5888adb074a28245a292c91e72363c4d789ad19fe22dc7b2856f07020dfc208903d20c207747b64a0994122d02522c641148a2b648148ade948b29141968bb7018219243208bc903422ce436e91f5168d2f261969178976f40a45eb8ec2948b18042ff8a0910161924320863f148a2ab45168b46955b190459c4a4580220054009893b1f3e25fa516c7330ef248c440147ab8f562f243d24a09902224f68148bab1d85008602a802116222c0429b8adb0ba224f48e28b44927b2c4430085ff012a2b6c1d2831116562d04580824b078a2e5c5499029240a404c59a8da91559102e00880150815092e408876f10050086125802115bd08de87989aa804301541258b050ba2008458a8537238a2d3a0d0c5af009a1b9c287860f0356068477c402180aa092c58285d100422c5411b880b201624f455891f7176d25de0088015002625da3c4cb3915e610c41f78789126908de40583a506220cb451c8b2f14ea2ce41e385c3046e363c3eb8af307de24d465f90450fb9008602a824b160a17441968a2d0622008449b8a45141229a61e38b9c945b0f1c3cc4937874a24da49ec36f1dc1102e009898c8677258419b81fd1ef5092e02a824b15a62b4456b90290676102a3c4ccbf22c5102e5718815065a2eac648922086772b642ff86011c9a18ec1e28b97150a404c9028acf086246ba125c0551ade1744196824b1e620304371833b102a1f5c94d8bd71daa23ac3ee87e1074a1d140bd85c50a2a1e245e481db0f550cee188881524a21f8468c83a3135e26d444888390a6e49d2125d02900aa35bc196833b202648141258b0f07e72b9c1d28e0c849717446b78311074a102c5168b29142a2bb44f58a691556363c49a8939127a118461f8cc91a822ed441c83351b32433c34f8f0f1ad6003c12583f310a5102e408832d0fba2eac205872312ae452c2188efa867718042ff8311074a0cec5869171151618ec1e28ffc867714dc19d440b865a1f745d58723081637a261dc3a5062235444d58a8086770e941888c3b107e0cea61dc311065a20fc4758f0f078e30ea6b7d029102a2bfc6b79205154635e46a75205902a1b8c90250138dc216bc7544d6f865a0f1c6b749bb8032006c195442f89e614ca19dc8c3202502660658c7f01320cea02ac2b716860154196842f0c82) (ReplayFast.packedGroup 6 0x4663db8b4f0efe199c0f890b70ba217e42fe9307002624244d7858311a603c413185c51dfe05440e5813d04da046490d45799af62b22131c5d1260e26bc46985bd0742046656483c51af503be94181b506de3e443738ec30f720c9c5f290b70ba23e5c98389ad12da31fc3918ec701de2d1c076914709861c0409e85c504f609b4131839305ed03be9419307135a25b437f8b4681d709bc0da80eb0cb2196c0778be5130a04645808afd161241fc49285d10fda26d441c89250bf22a241e98e691d56135c1d187470fc903be075865b0cb21edc47b826f036a166c00e8159174a39a42fc857909ae02ec03580ee823303ac32d865911ee09bc0da8be5124a17444a9898506e226943ea91cb0cee03c43f283a3128e2b345a28ab515ee2a6c187822f008a032c08c49858cb2196c5f28159124a17e43db8103239602ec70e86db025a39a475e8bff2009254e0da826f01d6196432d8be5124a17e42e887b711ee1b74796836f1cd2287c0ac8e690fca3af41d183bd0d2203bc0fa80bb01e2251c5668b331536258466b816c928f4c1c4d78947061e2b145608ac715060f4c914494791a63d22492cd550b0103ae58281b50f720ca447b826f12a62f242cd80eb190a17f40e68925177231fa492c329064e25fc6fe8925130a4c8c4a34c858b2e394a5e4c1b50f720ca4193826f179217443dc8329064e2f941868c7f18ee05442e2841b0b0603c45a792831c4e0f4c7214c7fa0aa1f9463cc4cb21952f265f2857d176f106c2df4953836a1ee419488f70dba2edc2cd859701d6254c72985fd039a262c5dccc77077a3e624c5c6890fca1104865495380961b741948327061a37f44c5803f130a01f44a983d322d23ff43e58c98976f1b743dc8329064e3cb43e78be506de03ac5db85fd039a04242c184150d1231dc3ed8f98976f15f42c0841b16ff06342e3426f84de0c8477e8a3f04c109be1378b0494930ba413b473589ea1152137c735036a09bc52487b916fe165c5564a498f6e285c0ac8b9d18f20e7c6698a4896ff2dfc3dc830d174f341c5974b7f8b362ab43dc8a3f0cca2f940818159173a160463c8cd320b509be0da8b7f04dd159e37387ce84df09bc21ac5670fb909be0da8735086a1edc331866504de165c5f28159173a416c524839b052a17f41f84b9da1961334734426f836a1cd421a86650cc6012c228826f0f962f940ac8c790a6a24245d385830afa416c0d5829518a909be33286630f6e2e740ac8c790a6a2e9c82d8a4907360ae402985fd23aa09ba5d3d0cb0fb637b25cecbe5007e01f43e39168886b1ee41938aad0f8e1f2c2cb804b13da0ae411180690e7649f421a8f0b09a24c7c13b4b7f86de166c3ea86e7155a1ee451f866517ca040c0ac858318f2120a556c32706522f942698065223e2daa39ac73514bb1ccc86a489d88821a22132cf2b018506d613281b5225a2c52132c1b5225a1eec02a81b5113a0992526c31b104d22761dc8dde84cb2d3c52e889d036a1eec02a83b922462cbc1328af1002e3b0c1908cf90e463b1c6e181f503c63ba41e28db9155922761328a5d0f7601540da8321077229347008b7f113a05446e18221059233e2556c5d515592dfe1328a5d149a199c3dd8055036a0ee4761832106d647fc1a881f5042e4ae467c9319236a1c8c2e88f3103423cac5a78ee925060f143fa8c85135e255c67f866f14292bc691b8b3c955b4a0c3fa489d86424ae41cf806d00d2030c9754265836a09943dd8055036a2934331866504c30c841dc8261113a3c5c03e807b07e1098667c873904c129763dd805511ee06d239fc73f1da129363dd80551d4a06d249ac3b700de054495c47358cae1cd42668e3491ef24d472d83b919f231dc3a3874902a2344c641910d05222e9c1f844538d1e04ec34541b58f7601540da893508a62c640da8af9157a2c445108a5d13be1eec02a8379149a0f4c18788f7162619240fd89af135a26d446388d3200225b42a488391faa34b46c882330462209c458884b05063fb247bc73320e2019447b90ca88a706d422990291681114e0da87bb00aa114c526c74d205224d45a792830cae1ccc52687190e3649941478297171d0e561ca8720949b1ccc32b86db149a1a22534d1130535114e3dd8055036a24d42294a2d86e21f42229c453135e28b40da4a4d888e4352516d029169e47ec7a587f493e3119c78c4453836a28b42298a4d19fe234c495853713e206d2526c7bb00aa24d40da4a2da0522b224f8cc81205229d45a791fb1459263e30083e7100924e61878d5088a7114c0da493590164312229d029160906d62298ac908a606d459c41bb8b9606ec30e41b588a606d458a48f7899a27c4734898e892b06dc310442982da3f7c7fc41b5949a10a422981b515622d3c5a08495135e3d2c91944958406190453a89f712b6234c7078671199610ac3c441b588a610a45268b2f23f6363c5a0864114ea27dc5a78537048e29a4477894f135e06d48fb8af30ade10c47da8935127232fc61f8d410cda2fbc63f8495056623da0dac453085247ec5a08b4f252a28e44fb8b2f09123d2c3fa875914222a5c0df8eab210a0ebc0da4a6994ea27dc29b88d319fe28b62b78469145929362298b04945b119c3c4c30f07a63dca214c4531672114c56487bb00aa202c3ee85670e46114c5978b15160a))) (q (q (ReplayFast.packedGroup 6 0x8492485bd18fe10846efc4f524ad36e640b87e1219645346d4c4cb0b89368e01f8d9516fe205c20d87e1229a17126cac60f231e2dfa534ca6907410b9617482e50d6d1896312862b0f9d01860168021010a4c0c28c851d0d6a1b440304d8f958636265878db71521359658c8acd1b6e2a6a30ccac9160a484c59c8a97156218645794bdf88622b9c6b28a8683bb2bfc67b81dc8353055c2e0402d83520f5c01647d989a21f625edcbc700411f663b98bde87272dfc03b8bdb0d6d00b63ec8393005935e617a878493631bfc4d887ee87271ee41c985c0805b0f5c0164d6f95f2347c57e403f807e010435d4d218b7e17040ab8b7f08360102689c4771e192d8623d8b6097f30054009803c805b00840168ba50b822fe4624c65f0cc200f25fcc7b9064e463c935402d804200b45fc865f0cc249e25fcc02d004231245fc8d07810a020c98785be99ef0c3c5614c49974a1dcc19f8c4900fd0bce35d86b505e61e1266bc6d104761aea016c02d0fb333dc010402d80422f3401686cf19ad03b635b823d03d24c2c812402d979a00b43ec8051174a00843dc8c5d0b82335c18683210f8e05448e987c901da04e45d38b04805b0084368802d1a0e197c330865d174a16fc937804100762ffc25d4d0780421b445e68cd78f7216fc2e08cd724892f363dc912f179a1cec3f2402d804200b467bcba519d7198432f801c805b00843688ba5005a16fc2e08cd78836055c5bfc6bb14e61ad2016c6d109022f7401647d98042195436187d923c21ee4194803d231e1aec35a8b7f1d1608ec28b84d30f09026632a848101322f8a3ecc0210d8619543ec85bf19a7145c28986b4990b1adc28d86ba97a72f4c8468688931719548d48ba50b8216fc0a884d1248e2e6a3ecc0210fb21b0c4c54bf9a48a1ee24c5c6551037206c2e0815118ee1a248f0926e90371ccc8388edd0d111f6601086c30caa2e942e0815118ee1a2c344898b24a6026686486ba805b120401f86ba8043008401685eb013110762e38159072632143dc42b790361b8c3ec4021805a00842f3809983520ada010c02d0f76008401680990b5210743708bf89997192438047d7899613da294c22f1b49107601680990a5200b404c8817035210d43eb841c8a5316a440b87e1077a432c29491049933196432d807c9927312c03e4c858cb2196c03f4c4b865233da5e9c68d1f62266c5e94099805a1eec04c802097af2c3c5768b3523062aaa38ac715166d2f4e193839881330264833802c9773006c7d84639974a0a44143931900f9026601687bb0c72008601080988c7318e42e88bb9005a205c3f083a307722f4c7928ac897a716b48ae86ed0f9d2f2640b8434977300b440b90c49737071c34484ef00dd2e3e03684ef171d18e60d4802c838f1a341648688836b0204041892e8353205c3f087dd077a432c2798bcf0c7218cc8e185ad038d00b60da80eb0bf62e6c408802d03521f3a5cdc1b501d617ec15b85fb10162ddc21a8805131e2e6c5ed851716fd107e83f8b00807b010401e858681d703ac89681b517720adc2fc80eb102a2f243f087dd1a121d140bd85c5083e135a5e4cbd701d524c6498839e97730f5c0754b81874646f25bfd26b0b8d287e193909089e308940fa8272897f15f42c0882316fd06ee25f84bd09e214ca075cb4f037603ac15b85d1256a26bc469905e837703ac0da81bb0b2e328410b917893eb2b5c57e8a8f15820e946a848f7956e42c454142178dce08561b78f90837703ac15b85d1042e08540dd8b4f1a3226bc4d689b311ee2d024d2c64117da19c439184232289085602591790dba0dac10a426fa3122b3a0ddcb2f01d609bc10b82b70ba22d3c5828b410dea2b7c59c83c714ea27dc5798a971e7219040df8431135e26cc4da895b12a220e45f7866d037642141588fca930b2b8c88a8bf5161109be36e91f4842f03ac15b82470ba206d42cd836f1e5a09bc5a78b41042e0cb45829283260e26bc7078eef1d864bdc4ad89ad15be2ce45798b47062e10c45f788dd1e761c9c623495387a635ec56049479af62aea137cb4f165e2d0458286f515be2ce453a89f715e63ce43208431135e26cc4ad895117de19b47da8ff325f1085e5978b051682324456f8b39078e40fc53a8a3913ee2bcc5648f390c8210c462289af135a26d44fa88d3107234b4787800f16b903be03a916881d709bc07582dd01de2d3c0da85971682085c2e89307135e26b44d988f792b6383c4a892831d862ce434c92f71dde2d1c58291110a922cbc6e28ceb1fe62bcc2188bef08b619b41598b80842f32140da40ef84de03ac0da80ef042e17442fe81090b06115c47b4925969e4a0c98389af1c1e33945a048f7969e4c1c4d78e0f25063b0c3bfc6991681085e7e18580823312f420c8a7681df09bc07581b501de085c08c841d8ba247e208cc57d08e22f9420e8119077228ca20ec36d023304645a742179d861bb45a787d525060db41e981190ba24c1c4d788d31c1e2d049718699189635ea08cc3d30b0203c408c8d7b19260d9208cd2831b4503be13780eb036a0dbc5a780ef06420ee4519924b23fe2f9406f81f5042e3bd467c85d10e464c1c4d7895b16722fb45a040ef84de03ac0da836f1f221b9c5a7877f01de046400d841d17a615f407885d1260e26bc46983d30af1098e3f284f72195) (ReplayFast.packedGroup 6 0x3ad426b41f79b8e07da099c0510032197c7298a37253e171420a855b02b6474c42c83730b7205dc0994e0d8efa08ec35b8e0d0d79328e2ff860113f219547b484431cc907de2ff860113f207dc32f8ca30c0217fc9274ca38c5e12c42ff81f70cbe1204651877d0d7a08945a68adf1af31f144ca8ce996f225620fbcca30c0217fc2588e6516fe394c20a81f6994717fc30089f91af217fc30089f90bd612c43178ca30cbe19547708eb719d201f2651c5ff0c0227e42f584b10c5e4a643dc87c325161bcc3ff81ff016602e474747ff8032110c42c832a8f8748fc20a841b03ed12c63e184b08d5b17fc3008078876b03741da44b1a10e12c21cbc65f08421714356839705ed12c625887ff194619548f087b906522e9c2df85c1099e055c00a8f9899471ffc9488ca29f872e940ab930f1f31328e65187ff096216fc2e08ba51f333b4c3dc86610d463fbc40484ef23c93b4e19381fe99471ffc5d3865f16c206a400a47ff8bfe18044fc87ff0caa1ee41948ca31e5607fa651c7ff0caa1ee4194862f0bd618042ff89f91e8a01f422185610ab216e40708c7998ee1f9463c82628fff17fc258862f0de61ffc92a813b1dc22fcc9458f2a8fff18042ff89f91af218bc30085ff13f217ac3ff807d02b23a3c65185588fff18bc2f583e510b212c4379823b0efa3d142e8865f2516115c20d85c50ac21ee413180bd061a0e5c17b83010e9613645a68b390f7a267c4a89111132e332460b8995194e32fc56490df10aa0ec45a38a6b1ad628e458a8dd50add12c63ff803f09624a4201fc6550886478401f87b889631ffc2ff86011fae03b49298b7f0cbe19ec734807d096240923ffc7ff174e3b4c3b3880907ce3e5e81285bf174a3e42092c65f0249071e32a91e1038e1ee498c803f865200fa769c7ff174e17042df8ba502ae4c3c7698f9199a619842674ed381da00723ffc5ff0c0203b47b487ff0ece20347694f698bd618042ff862f0caa071c3468e6516fe216410f8f2b17c208ec8ce47ff8ab218bc2f585b910b217fc30080ed0bd618bc2b080d71f223b4c3ff8f689f233d143fc902500fa197c72986b704c608ec3918dd8925f445c2df47c397321dc432e8a1f10ee0ca43e18a0b1e5624ba732c5ff0c0239927bdc0b306553db60de83fc9ed3480400e4d79802235e2769ced320490ed61908f29076a0aec1cf4ed1883628da70ec4810d69321e3bd8c869c1b197c240462f8c5e202c75d4cdb8cbe1ee2317ced119b617fc3008e0d0c5e3782706ccdb0c0217fc7688e1d1da24c047068d799e56007266dced119b61d9c5ec4cdb90163b445d38cdb131e201491d8ba51af13d1e2d385589a9f190c6a74f43a23606ea795c5ff0c020052768c80b1da11f0e2ff877709a20f642e386630f8539360088d7894e707f46ea4a49878e3932246c48d0b8128fe00c801b065628fa077c0ef14e62922792c5a71a4d3b4676884351d753c663e787d10b4e0dc2768ced10bfe317278bc5a722b93b761b5901a9da33b4430987831002180476e80111da93c361f487ff1db13bfe5948a9115b2210c5874ef995262cac588884315b53bd69628ada9dc319ec09d4ed19da2200c1f28eba9da33b4476ec5a70017002c2ac4ed185de0bd47688ed591e61f840058d290ac13b466258eba9d83168c2b34e8fa53a158266dc5ff19b5363602f84610f5e363202fc461045e03ec02f8dcc9bc31b246f04e8b8eea3d1a732c48116fd11365f18fb1043e01b42264e5b902e3992729ccd308362dfa6efc0211bbe04ea721cad1241a2b3c56c8add08624742713c7750e41322e7ac8ade8edb00b43b6880b131d1db6016802119161b24408862f0eda37863b39024991700b40108c8b0bf617fc71386cf1bc227e600d801309021df44fc41dd83ba2b0a713c02d191617fc01080ed1bc3378470ec0111c1b0f94700c80b21e937f61b689b881db1984193801324761df40764ded84763ec26f0c02d191617fc010880b1af20f9487a4ceb8efa01f42398a36991700849808ceb004200b45d38c8b1af3005400e4c8b805a322c0104ceb804200b45d3801119171dec5bb4ba787ca37da1a5c1511dfe072c09a41258ef611ec35a402d804200b4030865f0cc219741a58157035a322a08cc65508f2165c08c85830faa0494027434b87ae00841a580611af233ac0ac865d0cc21edc0168de11e6224c401086cf00c2195467586a50da20ee48658e69179e1f1c2c1810315922c141878ba69af300b42f4802100c21edc6758159002224c440b90cb19272f3c734434b80420184330865f0f6e00b42e88d7919261abc28c8041204a183c0ac857b0aee24c405d87d5074602f41a58ac91bda26bc68c8b4e9bdb231c6af4c938042018432e86610cbe1edc0168c93010a01fc0ac8de187e229a26bcc02100c21974330865f005a179c2f48db90902324e64980771af21af2649cc93204a1af403e82eb1895324e79782ef192536e62d48da9902e1f3a645c08100f60ca4534406187ae018263fc5190a3a1ad2030c02126020084924806118fe02040ab807b19161e146dc8da9234536e60308c7f0042492403d82f31b53106c5de4da3962a484c2b74c7f80421ee4924802d1b4631fc5e484350c1e1f1c5564c7f804200b492487b91b464bcc9338db90c1e463c8eb920918fe0e746d490ca98ff)) (q (ReplayFast.packedGroup 6 0x17ac068808b00ee075477e84b504a91a160aa85c68d070cfc2e0848303463092109c5eb00ee022c0ea80d10b8216fc12a84cd029612d40378b6b0cca1f9410983a3217a1ee418690df159117ae068808b225e13fe39d92fe89231394248425596da4a442258e7f203d022e6e3862f169a034404591b90fba1f845b5817b030239dc2e2408b8bd63d1431785fb00ee174406887f9026613fc42c84230d0642f45a0929f200e16e43de8997132a32fc5bc808b15da306c4d2872303ea1c643db8821241d022e58a87bd133a35040458c0504a91a0e340928e89ff034409985eb0bf6174403b862f0d0a133427f85b90ab215744de865720e21a040c0839089ff034403b85d10bf61fe40998685099a134c5a08683084642f432b90710e661a0434583a303ea13fc4ea8ab88d07158406b80e116d601bc79a86828d0b2bcc94f856108462d0427fc7bd133a350404589971992324460b8b1504ab1ef44ca8ca7133a2ed46a084611cde42a46ab849110f202a407f87af09fe250a099c7f90ffa180443b89c1143e3cac0ff87b904aa1a1439c871d21561712068c0d1101e04ca378cb150f9a2a5a351c3d11765199e93190811d5504ce09980d10c5e14d662e880d16990e2e02582728427196c109868a8267371c03b80d10b7e208c2e086f10c5e14d406885bf00ee0e2c0ea81330d4633bc75e80831d4d0e4663b806f0fca0b1c3454133a17a04ca1c5c0d10c5e14d42e085bf00ee2e940a88157261e3b4c1c887ff07161ee43f2867b0e4631dc42c85610ab21ba4333907303da04c409791691bb11ffe9878399219613243e1c01300390e461c88b930fc91bc695690b68a6b14d406885bf010a3af40408b6d0ede18e61f288088a6b021429a80d10b7e3af404085c100ee18bc2b0855916da05e405883e50c723ba4073858f0f8631e463b8c9900fa1a3c344820f0de11f0e1f28ec30f7a26745da8b4110121d3438bd2e70d3103466e380d08d4721642b08559253e16e407080d71736196432d8683924231444aa42919be21ef20f8c32700260a4491d839881a318bc5a6862f0bf617ac06881f1253216e435191bf0896110c3418717055e00740a78c768d0718bc2fd85eb01a207c494c85b90d46110c8dc87f90ffa18042ff87c3003a004c5e281eb03de0bdc17c8adf0f820f1c4d088390d051f0e31785fb0bd603440f892990b721a8c8df844b23721fe43fe86010bfe01dc05c814f00221ee463b806f0c7e1f9415e82c305ee08945a08b1523ee3352351c8590ac24a7c07080d7143231dc32c865b0fca34247f741f181a217ac7a285fb0c5e46e43fe91e103e23f5c2218e0a83e315842ac85b901c2035c63b8c7904c63b4c03e85bd14d10346068860100ee07c41ec91be89633b1c86d43d99bae07de4ee90491e8107c606885eb0bf618bc099c859169a2b7c6288ac881a318bc03b81f702661edc1ec81f10832199c1488399074607b487484d90bf617ac2ff85d10a863ba465d87f9169a4c943de82f9133a26544d08d41194e20e45648b1501160c3c62789d50806416405e905102d215742dc810f01a2219c4168205167107c603b81330c5e07dc2f585fb0ac2156405e85b9026204bc0f88b4c87b318042ff8f2b0026199a0f8c8590f6e1ba43de899719922b24187833706720e8c0fa87e507321c8c0f889ed1bb104ce09981f78c0217fc93f83e52476493a099c133237e05447eb8e69084618bc03b87b91da630dc3918b4d1d861ef40e3c997197e19b459c413380ee17ec2ff84850bd618bc3dc85610ab20b742dc8ed301c23cac21085bd09962f2c037407780ee04cc0e385fb03ee3bc432e8b690b822d9c0d28681072507de09980770bf61a8c0e3c7710cba17ec5d383d9175a45aa099c1f700ee17ec25881330caa1ee42df85c119de3b8405c8b6d231e4afa099c6550f7217ec8f08329007a110c09981c6896307dc03b84b11dc619543dc85fb0b7e170475a8b67034a02e48b586811f2112c609984b083ef07dc03b85fb0b7e170485e8b6d1f26068c6248c630b0211f4020858f0f720c8c85a41f780ee07dc2fd84b10ef62e9462485c11a42055c07644b18bf62e9c5d68f9683ef01dc2fd85bf0b8242f409981f70d524afc5ac41f78bf63a3a099c5fb0b8216fc5d38fc280ef07dc09985eb0b822da419f8ef1034a120403b89d8826704cc0fb84b10f863bc419f87710cba2da45b384810d021ad23e1c1f717321dc432e84b10bfe18046518a23090212ac34080b30ac104ce0fb84b102661a8e9488b671de104ce0fb87710cba12c431785ff0c021ab43518a4b0f8604cc73247c38ee219743e184d30902276403b82eb0d721e5c38d47c38cba389c52182ed0d711a8e2ff860103ee19743b886ad096218bc3518a0316fd1a8e24084150f8615620fbc1f7101e1ffc32a86a303ee12c431785bf1d6e334c75e47ff83ee203c31781f7096216fc85e88590ffd39b632f866100f51ffe2df90bd0b8239cc2b08b6d248602c4041806d09ae006c32f8e6c8d471a8c34086550f7207dc258862f0b7e170405c8b6716da2024770807b101e1ffa770c01b03ca41b4277868e9d6f170442c8b6d0296286275ac5bf010a020475e8b6c8d47371c0fb880f0d453a3e5b388088d4718bc0fb85bf217a21642e084b10ac22d645b380b12486020c404806d0d46) (ReplayFast.packedGroup 6 0xabc65c8fa9039a28245b5415f817e01dc06884450876022c1578efd22b502fe0af80bf002e01dc06884490846022c31785c1096a245c7d48b59017202c45cc855d0b1612bc109415f811617fc05f860100221de443b85fb002e034403b862f1f52057c1558c910892108c3e08293132e1c8c66487e502760e8c1098ac9095e413419b421386ea084c155cb3115962b8458b8a99078e32ca109c2930e461f941d18fcf13da2b2416691ae82bf01dc32e8b990166157424e84ad0d6902fe317807701a2112405f8213088a10ec04585c10556055c0a5807b03aa01bc5b586650fca32441d182c3058e1ee40f5815f06ea09c42e142cd8f7a265c4ca8cc916f23abc12f8cf504061f34540415f8b8215d40af80bd20b22d32155c0bf0b8203441098077088a1124211808b0c5e056c0a888fb02f612343f287230b160a4c5658ae116762d0c1e3848685271ef44cb8995197e2de412f8c1b16222a4c5628adb01f64a9a12fc9c11585056e03784ff02b5084e03b8445087611240458ef10cba1dc45b48df50726436425540bf8c5e17ec03b808b01a210ec12f84490c0217fc21180bf05560b341ba82130aba12bc14980ef0b850a4e21184490426157421d829316d64a9400e4213817a34a477f8ef90fca1c8c1094293887611242118557095e0dd41498acb15c22cec5a18989254a0f1c39184879bde477a149cc910f7a26545bc829322e235a45248ba085271ef44ca8b79132e332465f8c91039a01f41498665254a1c8439185bd03060e8c24381f51a8a2b248d789c105224b12243c675066a2b0a166c62f0bf60344155808b017e01dc224843b04be108c09d84ad0e46157405e8eff1df2084e1488212855701dc045843b04be18042ff85fb0b4a23ec5b587dd02761fe47a192a50075097e30085ff0cba1dc425586ad1416127c252424386ea09c2068c0d1011601dc5b4833f0b7e17042668bff059a1194756878b2146158403780bd0a420aac5b68b6700f63bc4332832304220a340ea8487048607cc25d825f1fee0aba155c62f02ae0aac7a74521810221dc0ad42cd81a2199a122c6df225103462fd808b00ee18bc2ac85610b4a02fc94f84cd01a23ab45b582ae81a302f4068821396622b8458b8843153104ce05981fe81a31ef44cf8cbd206e31442f540bf826610d2045c4db00ee022c05f80d10426112412242138c5e084c05f80d115c218bc03b8b5715322cc48518561162e02f4421421380ee084c224808b017e0344122c44525c217042df928911e5084e06880bf011617045b682130b7e130c2b080bd00ee428c5b3878b16da2d5c736880913921ee43a683470fca1c8c3e08997133e25b465e8521059a190c37f40d18c5e02fc1228ae115962cc435992e1011601dc2e08575027e0342122c0770d66112405f92e1011618bc2e0855d0b7e3ad42ba84af095a3af4921808300d2056c00b88450f7a26541ba824516f245a482f48458d66022c2df8ebd017e321a359c08b0ccf071c03b42139f9a084a30fc06b099601ec0ad41c78c3e42d205fc077038e02fc2248ead039331dc67c40bf8cce071c03b8845088a0edc21d842306420cb404584890c5e150c2e08cf90b7e11949378fb903921c8c16484d70a2e144c12a8e2d1b6a1acc05e82470f8a265c4cf8cbf197a02fc60d85208fc70f943f148458c5e022c0e3807716ae0c844ea832d091217041dc8cf9214615842df81570e4645ec15f82c9017a1f1415083991c5a267c1f28247197a4c3c29089dd1b76073c103889f108a012458a8dbd152d277667c85bf0f1613bc7f741c7811601dc0e3844913b9071e0e3866693bb17045d281511401071e0458077174a17040a88a0124de0c9c4ea8423101e432c3f287bf0e46071a045c62f01162d32155c20b22e20aac6b441078d8a31946e781e113b9022e03b808b0892158405e90410b4a17ec08349dd8d8a19546e78ded012523ce1578ec70e963a1412a46678c5e2d32068ca99074a0f1c333408b8c5e2d3403b808b0ff223cc3ee87e101a20b2c3a544a58e3a34d2045c6010bfe022c25241f78c8629cc41f408b80ee07dc04583250f16037422291bf029e01bc12ac2af19723f02045c08b0c0201dc94c8255087646fc256849d00fa34f41ec425580ee07dc2fd856108ca095226fc4e509be186a4dec6d3047633ac33086b692cf11cc21041f7811601dc0fb8fa9137a108c22292e1237e157405c814f095a12bc03785fb0c5e1f041ba8ac9132e265456f8cbf16f22c544e089670cda275631f87b892cf1c8c3f287dd07460b0c16382bd0ffa3fac17b8279044a259c54049c19d1a36224dec0190bfe158494f84d712ab13bc43ccd090fc907de045860110f207dc8df494393ba412243cc0770ac228040c09048901f01ac2228a00811718042ff808b094b3cac25247ff8f721c7632f866100f9156e2d2855a8117022c2fd807719f21f941d190cb077a111450085611f5202f43e08997133e332465e8d5f0bd72b0455e8c9b15050a1e369827081170f942fd80771d8e022c2328ee9050e01bc7a68255817a041e3e2899f197a2c545978c9b152d02fe59580bf19362c42045c6010bfe01dc04580d109ae432c73481f100f9034622284ef020e1712045c0190876280203bc0d101161d843178b4d01a2022c3b080768427069440440778426)))) (q (q (ReplayFast.packedGroup 6 0x2092096c0ed017e058c3b785ff101a1eac173863a8217421c07640bf81da02fc36086550bfe18041c9863a817f03b48cb80ed0c0217ec2e88077025a02fc16e810b05c61dbc6488177050e2c3c29b81c10c7618fc5fd428785720a1c5a48ac71efe2aba143c643050d0ae658b8abd1efe2a92143c537038105de64882e315c22b745698ad90c86379a085cd3b060608ec0bb810b06ea0a1a0bbc76f0572088c17b82c90ffa1e92096c5fb01da17fc09682dd00ee0b8c18085fb0ba232441b981770e2a0d2c59d8ac324b22a421a5c64306960fcc55e434b8a6e379c6d58a9882ef01442fd80770b6218042ff9077039605dc0be806b22ae17145078a3a86032b8456e8ad9159e31ec321883085c72c1c5688aff15763dfc55142dd87ca18ea096c6cd1c1903b6076812d00ee1db401085fb0ba22c149098b15168e2ce456f864305ba0b8c6fe8dab152d0b8e3678b471672190c58a877d0ba22b2418881c085bb2bcc21883171cd6434a0e0c3c71d661ed422b88d91a661af2096c077004218042ff86c30caa0e4c70040ed969a17ec58a80ed025a19a40e0832d00ee0b3c2e882e316061ef451a8a71165a2cfc29b8995133e329c4a885711a2a355c7f9846905b90b8e09686690bf60704076832d00ee0b3c2e88b0514ea28e4597921316821ef4324899d132a267c5da8ca712a2303c2b88d151aae3fcc16ec4670f7a267c4a88995194e33b407f80fd16ba218c47e80cf1a86137c21b42ab8a7e1ecc3518f72825b17ec58a81c100ee17ec3de8995194e17440768b051a2a115c4cb82ab1d8604b40f8cdf315bd04b659c8ec30c0217fc1f283210772320c67c81f10fc605643918935003a36ec21c81f507ca0c842ff80770772320c62982dd069e1f940a880e9026204b421784b885571ef44ca8ca7055507065a680770bf603b40e087bd132a329c5bc89970efa17445828b1515be345422b83c71be60c5c697835e847b265c3218bbe83830f941908c8302b21ffa076cb4d01da2d1c5648b410f82265c18785fb0c9201dc90988dc83072eec2b841078f7a267c4a89111132a329c5bc899d176a265c61f8cbf1d860b3c5828a3913ee2cbc9098b15168e2b2459c8b411ffe3d8c6078a6b038235aa076cb4d01da1df40c180770bf618042ff85d105c61b146e78655044a08ec11e8b7f19220dcc3df8ceb132a2de465381070f72128424e80b3016e0d7c09c83c724c10b8e3de899524262d1c5648b3915be190c41f40ed830603b41718b4c81db18042ff86c501da33ac19490cc85c701dc3be8183091217ec16785d10f7a265c4ca899f197e30fc6648ca712a244445828a3913ee2cbc9098b15168e2b2459c8da31ec64b1c535845709f60a4c1318ab08527080c439854b23d5098e3698e56830701dc2fd818304c6015456f87bd1f4e2652135caf31ac22ce2131c5ff0bf618043be818304d6098c3fe82f104da1b1c32a87e1233e1ee48a6848108361712136c7e109621f72135c77d0bfe17ec30089f91c1a09ac32a86b524a63ec2135c5fb0bfe3834300807700a216c41b9826b20ee1862135c1cb02fe4122131c5ff0bf618044fc818304c61a0432a8a190f7201ac195801901723742131c5ff0bf618044fc877d030601dc379823b04c609ac11d87b90e3a197c3f28d0909ae17140a783c3060248f2135c6f304761df42e887231d8e44d413582f7057e0a7a135c6f30b6209ac136907705262b2c5708b17160e24dc54c429399221ef44cb8995197e30fc5bc8ca704be49845a38ac91e760e9493490590a962f7a131c7b70d7e120420d80190b8a250c6d641838bf6060c3a687f90efa43145a68ec30f7a2d044ce8bb50e2d060e03b85fb0ba2060c0ac82e283070d2c14981830bf60d2c1f288031e8a01dc2e8863f0f6e32645a687bd132e265465f8ca7142a2c141cb90cb0fb60e7413187d70b7a2f4403e439d883211421cbc7e50e4635845794183873a171494e87b907ca2f2c2fd8077059e1744186832700fa132c865806f21aa1d2c0b0868d169a07d43e08997132a267c6648b79194e254460b8ac9072e444419a8339075e02f458a8183160a36140d88537210a376c8638b8a873b17ec2ff848500ee16f40a887b9064e0e3c03e87e5084231dc39a434b85260f942ff85fb06960064625848105d61af21a5c5ff0bf618044fc82931c1a01441f280770b6201f438e8a371ca6494c2e2810d06962f4c30c42938c0217fc2fd829313f20c9c5e286e885273d1403b85fb0ba20a4c09d90d509ee1f5c2de807d05c70ca449883a3169a1ef44ca8ca715922c141ce80f105c50e7605d80bd05990e5e5958afd15d60fbc58642e39ff22c52166c30f20b10a4e1f288030fb60a4c0ac8f1c85270f9440187db00ee01f41668c7705261ba40368bcb058a1f8c22a85bd072d0b361f280770bf6174476381510cee17141ce841b05d61afc5a687bd132a329c58a82ab960a14dc8fb856e852717ec03b85d118ee01bc374917b09ea1c742108457169a084e3de8995194e368a0e6c79d05c61c6a0afc3e71011042e11d80d1809a09ca05fc6cb02c5022e3b386cb0d7901de6e384db011601dc0688445017e042c0af8017096a0732085c0bf00ee0344222808b0bf617fc300815f064a037400887791f52042c05d85bd029e01bc7ab82cb059238c20e6c0dd00ee) (q (ReplayFast.packedGroup 6 0xcc3bc81271bee0f14176833f025a01f477e85c10f7a04fc4cb88b70dd62b7a019c087010a049c0198183059e01dc5828a3913ee2cbc5a08adf168e0f1c32483170f7a2df44cb8995134222dc46e8b791072322c1b0823101e23f44612858111722edc2e08483027e166405f8a9705fe41a20cdc3c715ad060e01981270102021404380771bee1df41e282f1050e24bc2e08c250b0204fc91284790b76060c59c8b0514ea28e44fb8adf168e2bcc3218831062e1f044cb8995134232fc45b88dd107237141c083870a720ac41d4840e830719548ce87b92362066c920403380662c52093c183010e2d4c3e0899d176a092c5d2812723c201f498c806d0e924352093c3e51dc61d34042808710ee2e945d380811d861a6422b8c250afa3c2408486e9024e04a441b80ef1561092e043803316a62c520e0c3a320b1060e0438ba716a62d020bbcb91043201ba056c35b0d3d01662eb91868067021c5a98565006601dc04380ad03aa015402c80ed15be1ef45a38b410c9201dc6f9899681db020404287790cae1ccc78d82891ba63b942e0405981da00cc2b28077015a015429b82cf0fd21ef44cb8995187e2de46538c81218e041c53a8b4115be0c5c4678005030615ba002c5d3078e38f40028058828b30fc64085370aca2b643208f631c7e152418c8a6714be10ac44241078a6e1ef44ca8ca7218e265c61f8c8116f226745da8b2b14ca2b5c59481c10c8215bc89c8c0f0bc502b65a6810707ca021c31c82ef18963264774874d01da21dc1bc853700660b3c3de8997133a26544d08c3f176a329c64090c704962d044f88a75165e2d1c56485d70ba6192490c8d0b1ffe213434c8af3110615b40bb8145015a296c558424b806603b429b87bd132a329c4cb8c3f1902267c4a88b79133a2ed41f280870c720bbc774874d10ee0b3c2b8856f22222d041258ac71b0a3bbc1b1424b83064862083c0ed07ca21dc0198077059e0b8c3a682ef1dd2041c5a38ec30f7a26745da8997197e30fc6408537132a329c863824b13e2303c6648b2f0bae29d459c8ac910ae299c155424b94da2cfc59a8dc504950b8e1f282dd810e2022155cfff2469092e59f8b2b166a2b142eb85d314d63ffc5c541078aca041a109c7c5133a26545da8b7913e238f20ebcbff233105de36f881a81db03b40198077160e2c140438077101a465c3b0817681db01dc04383e501da2c120c1c46708d20aac0c140ed8ede203440340338efa021c6fb82f1174e0a1c0768e730426092c5a685d30bae0f141678033013601662e985d70a6e1f044cb8995134230fc45b8b79194e20e464090c72302283442688531106050c56f83171eb202fc3e680591ad502fe1d383fb05460df202cc84d10ce1f044cb8cc9187e01642e48d5303ae033c0e88d72806702142b2877d05e202fc1e28693059e020438e807d0d7e073c4fc8457091226f489c88a900650ae61d3884880671ef44d08839132a2de44ce8c7d132e30fc01a853701fa03ec8c08a0d00e62d7442b88a5108200cc15c8f59046a3f847d681d68573283456c8a9f1ec63f8442442878cbe2edc35f424b81da15940438df705e239cc3be8ba700ee02141258019017e2d343be85650f82265c4ca8ca71a2a115c4ec909f03e1092e29b8df705e21df438e86bf08ae15bc44a899f0f7a2d32109c0871ce62cba096c65d02174af478540ed810e39cc07640bf8caa43da045c6c30caa2dfa043c087017e3cac30085ff0022004c03b80211bc20072043c0bf0bfe180404580951d96082c03b85ff0c02102c2fd917100263cac008891311d200c42e8801d0f8226546538ff91a2a11a423380770816465c83187c1132a2de41878f7301fe03f44cb8ca7079e3c7c043408b817e18042ff8f2b0022004c00e80750026004402089d900ee102c8cb808b0ece36c44bb902514ae10c43669284817f01dc0858021017e04b440586b882c719743688e8a825b01dc010865d0ef218042ff85fb05e20bb41c989d90e421b3c666410b817e415c076810b02c601dc2e885fb059e02fc43b80550f7a2654653899f12a244440968b7913ee2c545a083c708d2192a0e0c0391d362caa0b1c0770ba217ec05f887704260152096d20d13a62b6c569856f0ae203f407f8a5f0c9a0c646f3410b817e415c5a687bd017e01dc2fd88770ba226545bc8ca715be368c22b89d9044a0f1c64540ed80ee2c1205fc5ff00ee03b43b780bf0042092c40886c905e20b9c66886bd0f56128c68840bf81da17ec03b80bf02c604b40858055038201dc57c8ad31622465c55e8c91074a1f041e39043132e26545be8a8b19922de46f4804d1ae634b418184f0832332ac3d9853f1baa0a040c841c1817e17ec03b810b00aa03b416785d1101a465c0bb85370f8226540e08ca713e629c459f8add158e3fe41e380fd1279070603b85d101da17ec05f810b00aa20348cb81770a6e04b42448997132a267c4a8911103ee19241438ed7194e345423384690a6e431c61f8c8116f232fc16781c11c7a2ada0e0cff30c9220fc0e08ad8850f2b0441f8ad683ef265c5628adb06223b5c943417793b6287457e8b0324222c045688abb0f820c444cb88dd1dee0c441d287c1132e332419b8d73134220e465f8995135629ac0fb8ef3117205da0e0cdc514d6016c424892316ba149424a4177837e) (ReplayFast.packedGroup 6 0xf1c031418382aa01540438077000a3b8c3a68033028a057c22b819b08e2072c01e87c1132e26744d08cc9176a20e40da8182807b487c77e87110d0a00f20e5c10522f906d664881b513ea072c61786410e163a3436a41cb878e485a0dacad9185a2b6a0cdc155033601520d4c7070b7d066e002808700661a0c0af419186d209c20c1cb0119ca2bfa0aac0870066001402a815f1bea3bc202ac005010e00cc0af8ed900660014771808702261e0c02a815f030624bc2e08c25027e0554357918f0c164a320c1c033000a3b8c04381130f06057c23e914918c5057e0088bf8828b44bc39d828f0776416c5c281450cf200f202ac0050066021c5d28055028b0f9c91d8015007901560438033000a3b8c0898783035231545f08c24800b015404380050ec22d32092c1e9047d018e57e8abb1fb62a22002c005010e01543b08b14800b0154043806300ee057c3b881d5000a195c3998107a03e4a5c8fa400580aa021c3b0815f0ee201dc0318183024a1d3437a87e90f7a265c61f8c81020e051429b8995194e01644d08839078e28340028b40828b14dc3de8995194e01645bc899d176a267c4cb8a5115b62b6409689f112ca05145d9831b1c91060e03b87bd133a2ed43b8874d13b6296450e8ad116022bfc7b8869908d2084a0afc2dd00c600cc6fa83e8820f1ef44ca8b79020e2caa002c7bd132a329c0968997187e32045bc899f028a3d6410982330d2e001468a4145878e0f3c5ae885711c60512083cad70336041c18b823306bd01e66868b8280c70154019808700c62da47a781b507ce060c0af406380aa00cc0438b6900f245c41f38063101245c40da818382ae38cc5e6807b0e26312a03cc08700aa01e432b8bcc80f301540e587770e9a060c043803300f21ef44cb899d132a2ed4653819107ce07c404a4191810e00cc03c81d7032207c64f88c3f190214dc1058011002a004c52b812d00b2244c32082d512c9075e0c880948397021c0af805510122da40438ebf006639843f241838066021c03b81830eee1cbc2058191836a055c7198ba500f5060e043803300ee057c5b4840a80f33bc43b8865d07ce200403c84d10fb2268c1ca417d970e209c6b5888104fa0eac0a183848127086c348406785760a6a02ac09300ee019c02a9087169902b64c78a0680cf00cc0438067015a2d1a033c033010e019c58a80ada10e060a033c09300ce05f4056864900ee1f044cb81f1232e32446f34183901a044c7868800815b14dc5a0880d232e07dc3e040678126060c0be80670f8226745da8753210e14dc3e08995194e01644cb8c3f190226745da864914ea497418d831914be02b42b94183a10e2d02033cb2f232e019a0bec07713b6287457e8b0124222c148cb8abb0f820c3c4cb89951342332445b8b791072421c56883c71eb22dec41f83a51026364487c823305fe064445c412d88d204b2033cb2b144e2b0201cc039006a019c51040938126021c7398077160a29d451c89f7165e2c545a68adf168e0f1c90983170f82379c4cb89951342193c3288c3f116e2de441c87cd06c2460407e8827170e220443090611c0e02fc067884b0b92354a096c5d31a29049601c803522722882049c0871ce600cc03b812d078a0f9c09290c50caa1fec03c809303063a941b9817d160a2cbc58a8ac9172e2a5a0bec0510b6241dc0e5817d174a043431841838d8e262a092c12d07ce021c7398033055601dc01980871ce604b41e283e703062c142448379024a29d451c89f7165e2c545a68b4716722ac40eb86430f7e13e44cb89a1197e30fc41c8dc523020b8c3df8997197e37144cf8951132a2de46648c3f14d634b4149822b123d0b8e1718727056236ea171c50310660bec1fd41d787ce48ec72641258066021c03b86d3204a049423b826703ae33ea0c1c12d07ce021c739803303060aae3bd810b8022042a125c24b064e341c03f4265886220c46a181f5017a314a0c1c08705560c841328033025a0f9c8128125174a060a133c66104723212132c0770b6204b41f380871ce600cc37982ab06420ee45828267073e099462980bd169a484c59c8af304d310c46a14267864205440ac81cb23da099c134835120ee46d2155c0871ce601dc5828b15169a2d1c144cb391592190c143c30f1bcd092e6838183978e01fa096c08710121dec7398087174a00cc0d4810a824f2bd42188b3a821700543e14033810e01dc01980210efa2dda019c087006614d2076c6551bc900ce0938085010e2d4c0198779025a0754076824b1dc60f1417882e7067e0a240858b4116721ef418b8b7d132e26545588cbf16f20d840788c250b02120c25384a30b3209cc14392148217021c042812716a600cc3bc812d03aa03b41258ee3078a0bc4173833f051201dc56b8adb15b21ef43208997133a267c65f8bb5197a0aac0c1810b205a479c5ff84cd1a9a0b8c6aa8c2485c72b6c0ea845709061a7c1178a9f05c6160426080f10206010c6bb8a8485c716642538277055e0dd2155cad90102021433292a50e4636ec6b087b91dfa07d463d8acf229e09c40268374851301dc0ea8b0115a22bfc18b87c116fa265c4ca8aa3197e2de41b080f1184a160424185990946129c13b827306ea0a1e0fa89a483af35345ff81d71b4e12da085c77910120bb40854183867e01f2096c08716a6))) (q (q (ReplayFast.packedGroup 6 0x4c00a8011008200ec019897709121b84168808b0b4612f4222891b24da00442e0855d02f2056a045d171002600540088041007600cc4bb84890416263404585af093e35a2045c013002a0044020803b006625dc370808b14ed129601989770dc2004c00a8011008200ec2448c5517ee165c010857f1d52183224fc19f091b12548c2419f81f6067c7b240338066205424f403380661b242464033902a12945318013002a00444c6804100ea0014010802d230a1af47d789211492229c3a6831720c61f4401983a506de17446b48c710fed129600a80130022129449d898d0082239c48d8005004200b4896916d1242418c648863f1d051296009801500220104045c08b0919128e117830f01f636347028e40893f184c53144898b52122224ac00514c512360108a6289131b8488e44878d8a1af2147c069051e3c2a0d4c53d035112162e881228907164465b44818b4240ea23bc57b03562dfa23ace870d750ede3db83b71e521e041cf89310e1a3c52238d01d206a04148bf44699536178457144638886158222fca61000a29f222ac5d110750ae61d482b888a32a3c3e68ad688733b4421b8cd31c3910de3308e6d0e3a01fc81244218baa347c4d788d319fe1072207c65f081d107678085f0881f10548b643f390221fca1f4c00516350eae586853715f90e762ea8cdf181634521bed023000a088a1bac39f0732069422e437387a644521b1cf59244e0d92155ca1b161508b6072855c84470aac57d4219a5363d62045c0550ed2022a091cd1907a64932059c21907d208541ce880b0b1a1f5440b822d06c6012c61e83731f0e257485e83ab04460d2c20a847f089e01ac03680e7024602cc306808106123404139434b8b060dd42be422384b6088c22790e91e45088e035806d01ce005c111421987d208541ce880b0b1a205c1168363009630f41b98f870896110c4ae834b17d2160c28c837d0432083c03780db17c90df62218655203e1a2c7eb8c770e920eac06d90cd0c1a2f948a7808106110d2e7998ea1041e099c11c8081203e1e148ce422d87d208541168f8708920df2116cf8707d208542c68c3d073a0dcc1f98397180611d44058be9102e08b430681a707da111421d858d0aba02f420790cb06960e6a207cbe90ba2103a116c5d1072e1114405858d0aba0eac2fe80bd20e63f5c116840f969e2b7c56492b5135e231c6488fbe845b2ab48658cad04590fce1f482150b1a30f41cb843b06e60fcc87e84a1081e01a44ae81231a523ccc75080810612453c3f287b90cca3b1a207c3f302461634073855c87e716341bac1ab06e90e5e2c6839687d30e741b986dd0dce1b441f491a1101616341f98f8712ba0e5407080d701e201bc27a843f17ca10742078b4e883b287c43c440f88324a0c4698e7887e7202c40b858d081e160c2be80f1020604142e883f3169e4c1c4d788d308333d2c2bc43f380d22dac1f9813b0ab10fce0348b6b1ea2183428a8d6307e5103e03690d91f0d102e4d78e0f0efd0fce51f92a317c90fa67c386d10dce0df61be839487773e6c7ed43aba11615721cac58d07290e762c68ec11f8e3c5c36883978ab20df41cad0e517d10df62c68375010606ac68190fc86eb3a842ae43738dc620547e343639e7a3054057855c86b72d141178e4086970ca4769430183ea0cf217dc45b08be2d7a17bc65111b90bb66db8dbf19350b9e36887d085c7334c26b42dd88e610f425d42d58f6e1082168c609000a183a155c53716150a4e40b87dc8497040c8b0918f0d7d0906593802d222a0dac5668b0906de2a6c57183a514fe2c64566830f15362c240168ae3074a35444618b79254e03c46618e7084572c2458c89bf1f0e1a043ea41f195c62b342b283a5078e07c210ed12d169d084e1908351202a0394164806e83ef08d445088a51b2e01cc29e85d308c615ba0f8cd651536234c4778eaa83af195c39991f503ae146c354878710464aea0ebc6570e321c6c20d882324ca1b1c34791b1133506d67908dd28317062c84a41a98c9e23720cdcb0904822cf20c1c127160d055610e868a828b1b1c8854129950a24e455b4121802a0044009897e822716540c641078b5618ca056c8b1122a241a043c8dd19fa0d7a002c4db000901e632a91b080b314dc3e08997132a32fc61f8cc9194e40bc7ff8f63025a01645c54077918e258201ec6d11bd500ce2e085bf0022187c26b4005810e29ec03c8005010e01dc01e808700663d3c76c8113169901e601e8033010e2d3440680ac80ab195436086b4807b00f4002808700aa01de75182d080ab015401e8005010e020c0838077174a3c2203bc005010e00f402a8107184a00cc8f0807900ee040c26741078a36144c20e8ee280f311fc3bd91ac80ab00f45b4803d000a021c041803300aa3a8c6e0405580aa00f40418005010e01e44a0807780ee16ec25f4079810e00f40028bc30f7a26545bc8079078a041c612857d01e204a40908d7b15920ee41908350820f021c28985be80f300f400280871d463b8a02ac005010e00f423f8c250106321c02a8ba50211015623f8c250206092a01ec087006600140af8df5010e00cc0028055028a05540ea80771dc606a401e8657020d00f602a808700ee00147718033028a057c0c192b718c6134c0788105007a1f046488995133e2de465e807880c7) (ReplayFast.packedGroup 6 0xbb2009c0130af912d600d865b241512c6220868e895b195410d814518ee1f6c87644ab92963ce2253c6551c8d1296191832500f505563a481548937126c8ed44778bea11da24fc36d0b5a22ca24ac65714ba0d22246c6c314ba47d2244c6d1042911de2fb801088b71b0c5cd4429865201ea1f8c67f0ac1034e08d811d013a034a1f6cc850d763e2c9298bb887cf1d8c3b2801087cb131419c8855067a0c541d8914281a31b9406843dd861e38ac68e8b9e876f0c841cf43b5973e2a9a184c3171c050bf623f8c7f21f903be2fc85fd0aee03bc72b801085db05141b5821b0e9209e41728308848338d427683912179087610e8b090dce168c85687ce843b1b9c10e8acd1b722ccc2a182fd06de090454d859701962c6417680fb06e610a43b68f5c85fb150c373821d1b722ccc5938021005a26e44c242f380422c8a0d2c39f073206941f842d399ba0b4c1f383e500210b4e66e880521ea181400842bb81b601ea14dc021163d0a5e1878e1884c32d1455a8b7b15c5095614b89a884871d6c1ee87ee845b45a404080ee8443112412242138cbe11f4105c57d0bde079e2c184770af9072663f8b7e83773a744f5415f8d6a406417941498b0e160423c85ba80ff19740088e53228101f63db8323064a4bca03dc07b00fe01f400840418d9a1d7c32e872d0e361c64525815f0d6a334c11c80110082052403681ba82931b34396865d0ebe1c6c38c815f0d6a08e45258cd3002201041128b5100de0a3c6bc8ae28083106c020806b00d2052471289b7173a17041948e9e83772fac593419f8196080c1878e1918720b4a0bcc76b0ed200420afc65d21cd05760028b2282a7001459240d181a2090a0a6d29f23b21712085c31715a503a66188b791e7215a47c740af83fa000c42a833502de3de203acd972042101c2a8405d8b7e2ef43138d9480a7014c40b87e1074610d449c88cb189a230c5bc88c91746032c196861100ba2b3c03a87cd1a3636a202ec81700b902562c98da880eb2de4087854300ba1f3468d87d306e21b440108ae880bb10c42a887dd0f5e388a029c8170b52159c087832d06e21f4a01dd0c3154d00c690e88030a3a201200ac3b9064235f440b880b102a005400b801900761a4c074803100a6037403a8351138a01743e487cb00da157c1da844f02a63d0c04283f080a703a40188d7d00761a4c01980151016205c00e8321077202548da80af12621ee402983f101063a7c8d585810b2e2422074c321002a005c63080e9029a0722074c32107720e7c07492b8807700cc19087b90076195458f403b80760c8400a87b90066005c00e83b900ea02548da839f01d24ae432e8b1e81d30afc67c4095802a005c19083b9138a01b412a4075806200540198d7d1016205c19083b91c62163405983ed01860fc41cf8085016a31d201dc033161600ec00a8d7d06420ee406e83510f96157201dc01d1afa205c405803b0067005400c80171afa202c0168ba51cd21e2c1308fd68063005400b83210772320c058869d138900566be8815003a0c841dc8cf9006200cc00a835101d246d4763839f0e1a1ee2029cb0b00772c6c5938afb033e2a3200acd7d006600c43b68cf9102a202c19083b906d600546e1806b00d20edc3dc401586420ee416480c304423ba41cf8375002a006c0f381a500d63b1c1f88721010a1352019c03319f21d2439983b9064200c400e91b5178a4ae2019c32119f2314c33e87b8806333e46be83b9006231dc3a380e50426314c3e586870ac500c60188cf9006600ec6be8cf9102a014c3a584f50ab1014e1168b6a807735f440a8053003a0c841dc87cb0f8e168c1a782130096078c061873905360bac13b40339afa00c467c880b102e0c841dc8ee9073e06940198351042638bc27784f50b7e3e1c79883f080670c841cf87cb0ab2157427a8780806333e46be88151016205c00e8321077201b4034873b057e1d2476e82131dd20e7c00a804f0f921f2c0ab818d0ab20fc43dc90e9010a1c747a181bb15e22fa422b85d1124900761dc87e106420ee41b6835101be3ddc3b680d5002a0d3c0f182bb10160074040829b16d633e200ec32102ba24c41f88c96802b0c841dc90e11dd1004e28781ba8023123401d899518623a5c008803102be0252008c01100ea004c00a8031012a0f4c019801d00762654618804119c21d3435e810b0d821b2c49d89770fe217448b5917119be246c10588191136184c94284311319056e0228526806300cc7a7801d11ce12548c287c5134220e44ca8b79186226745da8997187e004c00a80110082244c474803118aa08bc1e990bb06ca45bc3d887b3063634640ad87ef0d3e17442b681970eb645c45ae884d0afe365c437845b080e04044bb858b0b222634105854d20d20bf47d6415b99e61d6428286a082431ecc3d788370fd62df2045c7330cae4262014c6c70caa1aea00ec48d0076268441c89951862022c10580330fd20f4c00e809503f60484085872d02b61d34531881900521f9c3d283a303b5056e00a801300222d948338920803b0f4c00a80130022056c00e415f802a004c00880410cba12aa0adc03b132a30c400980150022010403a86cd1cba1af2045c0331e9e1ef44ca8c311a3217442ea815f22e100ee01987bd1e9d00ce0098011002a007400a8013002200cc4f484a48067)) (q (ReplayFast.packedGroup 6 0x195436e8215016600c402286bb1f12335c5ee84bd009647d4176803b0b0e3b145d7807a808b011436e86551cb2085423c874d016611f45f1821b012a324402f8ad713ea230c61883e916ca2cca02fc03101661b7404a821508f2195423e8be303ea086c0228e5900be3244031819d1c322b220ceca831ae62a12031c03115be017c3a6806317c2202c3028805078a001455f8cc911da3f6c5464063918630c41b98b6517e9017e55d8ad1074a018c6678eae808b11e405986550dba11f45f1821b03ea46a403d8215044a096c1738f2d0aee202c3dc830d017217040228cc915f62a3414b8abe808b23448b78b268077180c7974039864a463c23a4031807200c437190290dc201440ce912d007500e601c81dd15f500ee1eb81dd00621b2458f803903ba2bec01881dd0dc62a9c01886e103ba2ba401886e10d920e5c01d864119220114541805f1579011601d86411922067c0ee8203151a08bc022825311561ed201dc03900621b8436486e320522b0c5558aed166a2bfc548839709462c3a01cc03b07e6077401886e115d2067c0ee80310d92205410e8015163e2c9c0d780391c52226c5858d17163500e60ee801500621b2437185430dc240a440a8038843b077401886c90dc640a458e8aa7163e2c9c55f830f045e08d20cfc1dd00621b8436486e3205220543d9821d04461e445938aa7163a2ba458f822f033e38a455f8235846a45ba0cfc0310dc2077410e82230f221b243719029102a067c00a8038843b00c437086e300a240a410e819d846e067401d4237902a38a401d421d902a00c437086c920521b8c1eb81dd043a0e5c5878ae7154a2c445698b7b046a448455e421d8f661ebc5748aa7151a017c58f403b83ba40a458e80310d92077458f821d046e00c437186c900761e4412f83d704c1097e18781dd00621b8c1e983b4846f077455f421d83ba2afc40a902900621b8c36486e100761e4410e81dd00621b8c553823591aa2ed463e88d1197e19041178dcd0406473c2458c20843b2bb455c8aa115de2bdc1878203045e0f4c8b783dd11a21c8c66489290fbd00ee0ee80310dc22ba40ee9029163a0f5c01886c90dc600ec5698abd154a08dc588403b80621b240ee8b1f205200c437181dd07ae00ec23086411b9a2a9a01dc96319922afc01d8ad483bb00c436488150c260082094c7e1125a1572075c37315a62c345458abd0776346201ccb27163a2ba45538a8d15aa2bec7228b1e806300e440a91210fa21f3c26a8129102a1f3c3e880391b5e44847ba872d0e4640a407583710b5a166c1be8031159a2cf45a58ae31a9e2ad2018cc912052205401884db09be1d343b38ec3130e221c46e8e4311862ed446883c71dea4bb45eb920f1962331a075c129102a1f3c01c8daf0fc20e8c8908f750e5a1c8c81487e903ba08742c984c10b3608d48ca84c501d62aec5818d4f15a103ae2188efb12be233441c80eb1d5630ec542423584de2b9210ec8150fc2448401c8daf0e5a40a409487e90f9e1d140bd8f750e861c8c10e85ad1396324412f82a5046a261c55c8acf21a22a82152c08d0445097e278864300e22b7211ac8dd135a43ec6b7421d902a00e48908a2c83bb1fa440a8f7506e506be1e68ad4825300e440a91211e3103ae47b8ac0807320546d787e11d7244847ba8743205200e476084f8807300e46d78745102a1f847ba82ab06e61cb49029121192205ec1d18743011a2afc58d8a8d1ffa2bea05dc0bb00f5023607585c50b82145426b865f1d8900e601c88150f9e3dd42c9859f0446396c2f680210bd218940bc8d39002100e66d78745102a1f847ba82ab06e61cb43e7920522420e8c0b09029035e164c2c2859f007208d4461403986e632443918c1703ba04a416c88910f6a224c44388df11b222545d1837f24d200e427d81f503a60a9444888df07021ed446c88ef0e460c241b08225014a0adc17c83f9011a450c86941af9b5e20543f08f7505560dcc39692050f9e448464883a3205206bc2cb85a3043a08d447588c313ea04a416c90b1121e1754545423599222de44c384bf04bd06be6d78745102a1f847ba82ab06e60fac39687cf240a4484648824702fe05ec1d181610e4640a423b85b3046a18fc7618d2b1496004416c88c316f20d841af80f1044a06bc2bb86ba85b313c40ee8643152a3544581423599221ed446681dd09fe1a4c1b98c9111221ed446f88cd11b204a41b0835f07020dfc0ec82d9046a459c45044ff86e6324401087b5112621ec46688d9189a271c4fa8afb06c200d487d8ab9150e29544fe44fb8ce63abc7e944779b5e20543f08f7522423ae43a1902909f10aae40a920522423dd46d787450fc205fc75c83a30e861cb48148477055644ac27cc56117e643a4762447788ee18b45ec447788ee189476642ab8fd21e441be8005102a00c4648902909b6137c3b38ec30f6a233409483c719221ed446c8abf055635ea094c12915a113c68048ac289bf200c0d6880089b70044168876f17b113562d78370899f2b8c1888acc898b2a7454f8a8120062a8a260c565165a2b045548d251a9e2b5a0cfcafb157e2c745468ae9033e2a9a25fc6431ab50e2e1b58350856f0adc1c544bd8b2e1b3c23c8ffb0a3a079a204c283116a23e420444bb8dae1cfa23ac4750d6912e655e8abf0baa001456642ed8caa) (ReplayFast.packedGroup 6 0x395403c841b08f6017204dcadf01332ce45a391fb2426190c487407d800a00f60188b4e807700c40198021000a00b46fe8a1125c900660188033000a00b404c80e71caa18fc01e836b00323b7c0d04019806200cc01080e7007a3f241b586d1016a001401680990076205c00c807d06e6395402585b301de17042c3813f01621ac41c5827707460be45a78adf165e2a5c0df8ecf21020ffa01ec0b5006600c401080990076205c01e80e7000a006403e8e550136005c01681190f96279494f91b50b82174428a84d709de1f941d18b4f15be34644da8839165e42c454b4119800a00cc016863f006200840d586cf023206820d5c373169e2b7c51c8a75160a2d1c5978a9715e62ce455881a1062e319c2c08cbf11ba17446e28bef0a7212ac2e5888c816b00cc0188099000a00b407880b50b82174456f8b4f245e3462073c03b102e0014019802d016f00c48bc403d8076205c04c80330042001401686551caa1ee405c85c50b8202347eb806b08b500ee04c8019006600843ee803d0d861954259907918ee1f44171803b06e100f63ee87e105963174018803300420014016826d22f61d2c01e8bbd09ea13cc0739011016d039e0188033000a0264016826d0fba395462e85d10e46039a0d0cb4f15be2c5454b921323dd039e1b9863f160a2d3c5798b3919e2358205bcd130f1e183a04cc0330042067c05b8005005a38dc019802101ce1b0c0cf80b7013231fc2df4099806200cc01080b701ce068400d819f0076013c03586c3013214cc0d587b91c3e07945f141ab816e16fc05b80330042039c0d0801b01322ef4168409980421b0c96988170f1e02620d0c6c3033e01ec2e28bbd0b7e05ec0e48c7f0fc211f40d0403b80660084361803b0b8a2ef42df817b18fe1f840d0c81705a1020e361801b0106083c133823917ba091470d84a10f0a0b9413940e7806202dc0738ec72459067e32f866100f5057e0358ec7055d039e05b8033004200140168dad01ce336c03d40e7816e0014019802d1b5a2f6a05bc031000a00cc01080e7016e132c03d815f0fca00b40cf8d0881cf057c018803300421b44002829301ce0abc265807b033f01f45e3415f806200cc010800509de02dc36886c30e963b1c16587e1102e1f2479f80e7806200cc002802d25c902de05b8ed1086e0b8a06dc47d146d02de28b878520da020438e8e52806700c400280331d76205c0af85591f0e15842d387c70b464a7c26181a10fca1c8c05b8c7701ca036c85a85d11e623cbc21c8b4f25064c1c97789ac816f00cc0af8561253e06843f284ef0ab2169c01880b720e6067c07340b78062057c2ac85a30b4e012c0198ebb0f8e06843f28561253e13bc3a582c90f960b1413c80050f163fdc51980b7061506860af85590b4e168c02580330ac24a7c75d87cb0f8e00c400287db033a1a440d0878b055e0d1c26587b900f607b45e382750615068694f907301ce34240cfcd9d141d06760c082c7069a0f0a0afc0331d76205c018800525c246fc2ae895d027e169c3e387cb0b46012c0ce844b02be068465c817b15920f0c16382c304f2067a0d0c005237e057c221804b027e4b843f2867b18ee1a1c3dc814f06ae07fc56481eb04ea067e5a791a525063e8a0cec03325c215742d191bf006242f45de85bf07b200cc970855d0b4642f42df8ebb102e25745de82d10a3a17448df85a70f8e04fc2a1803118fe19ec3f283a3000a0dcc0ce8ae3137e11a454d8f5301f611b446f419d9a3226b445b8ecf15bd057e221844b0caa3e2c1c887b903d6053c0ff4033806602560188b468067022c40b8033006200145a7819d1672190c0cf83890b1a1f1c2d18095162a47ec0738561237e42f40ab85bf1e620b44797851902be4a0c8fb840b260d067e018819d167200145a780331592169c2ac855d01ae067c0598ab1034201ec93784150ba2160c07881228343169c2ac8423260209445a0419f8b4e157406b8031033a2ce43218005169e00cc564808b102e2c548fd819f26024c1c5a09283135e26b44ad8e0f12da393c579880f21961f943918e2b0dfe2ac426181a10b7d067e0028031169e022c40b91fb0b4e15642ae80e101ae108c0ce8b3900f630dc3918a051a3106760ce85a7021315642ae80e10211067601980311592022c40b8005152e0e245a7858d162a47ec07d8122812b005c04a40e781ce34a4824415fa60228dc03d4109889631dc86a40b780f6197c002856102be106c0a64095800a05641948ba51b3a3cc43078df514d1022e3b6800b0fc2169c8658c931da9018e1b782e6802b018c01886570e66025436180b7004200547cf880b0f8e205c08487330cae208c04590e30e3104262be85830356181c30685150e31005605b809500620054691880b0f8e075c630857d0b060c9478340b7812a1ccc0188f9f18c2202c7c386c30cae110c1ca80b713d207bc084871f0e3602041c6409580c6407c04a819d0b1a3184099c1e5026615720cec6570e661a2480f91f524ca005484b40958cae1ccc80f86890882105c24a40838cb6469a031c03b0166011601882f2807702cc32a8045249200ec03d91a900bf08e4603403b808a018c00a80b30dba195410a8031003611f451b84bd0d76335c02f803a80c7202c169405f8caa123439984411a7e2e3c27b403b80761e140418e80808b))))) (q (q (q (ReplayFast.packedGroup 6 0x256368865d0ee21ad410a8094821b158422584431972043213ac1390ac109be21d855884db09b453c803114e909b63e089a1107228341e9845e84cf407c3998689069213b4157425f8876157a114d0af0452338c283846a84b7197489b425387ea1872128ccb500dd09162698bbd00fd0906269802c846f07d47574235947a27ec5af41ed8cba07b2116c005144908ae3a88836843f2ef416885be83e3039463b41e58c8e0c744c341b58f6e0c345d8413b8162157a099c2c7030201ba034c65708a606d403481330f7101a62c68ebb0cae04ec2d3804b02b2114c1a484cd09a2150c00287cb0f8e388473f87b907221f94798830d03ca1aac034871b043e1d341168225046a08ac0f88b32846b0dcc70a422380c617143d081ea843b00b43dc41e98d7607a423a421787320dd40d282f10d6d002e005802081eb03e407a8b5e812b2ddc04a8b74842b14645bb420f8cbe198403d41ff983a255a0f7c6c31f0500e632e87b9094a00e4269847d1bbe0b520f6c75f0e3507ae0f589310b82171428a801083d7055c5d441d783ae0d4a0eec02d2199075e23184a48273196c09c41d5864233e463b874701ca3ca41f887b8839b01e461a41c990723a220e1c5ef0be600420d6c5fd0bf200420d5ce131a6106860608158820b0c6417b409b8b0615f4082809b0391011e21887af18523584101820503fa3f4441e8d6b09d2138c2aa84990196011a0cfc30f07c505963ac8c2282bb205c3c7415980622b7a0a7c4a50f7104f62d68c9482771b6c67341398cb201ea091c34908a50466792802081d307f407490fe822b142416b8852821b12941aa40138b2e328402790111c3e1b3c23c80130c5635b2081cbc11e7500be2ed802f0c3903be0b7855481d70c54062833881d31ebc3d9811481cf1fa4075407f803601fa06ec01b081d035e17481cc81ab2f2400c40b9948a006203dc0dd00f502c606b807a8133035403d406382b201ea030c0b100f5005e00b8a9680bb48247134051829e01ea019c537120100b61938428803b1f9434883a30601005e00b82f30b4e3d1c59192b1003a04ec5b58018803b169c59192b1000a3d1c00e80170aba00645b580d7142e090200ec017005a2c5410b8ab100662b247148341003a202c56f831700ba17440ea8b22806700b458a8217065a00cc40590c1002e0144591405d969e2d047a58d191c262e7a028c5af004215640818445219500ce0168b15042e0cb400b900b0132170a016c017006600b456440338aca00740198adf1016205c5a791fb1e7226bc46980171682284482e403386da37fa016c2f30b5e02e41878017168215940168b390c8216bc4058817169e47ec591855d0ab2040c05e84450746432c19b8adf118603a48e2402d8b5e410200bc0170232150c02e80ef1671005e019815d005a47ec00b892718622d3c79c806115bd00b640b8062802f039c5648f2501ce2b246fe836d005a16b476d8051093e2ce45798033160a484c2188551017a04f409c81c3021a005c19289e4805b039c03181230f8e00b459c8119159237f400e91f5016900b601980e7165e04649098b0502ba47ec5648dfd15e62d3c58a810f147227dc21888470aa22c8c2e5802d15be3ce44d78cff20a2033c430915f121d048e01980e70232484c5828ac91bfa2bcc1b688b31db62ce402884310aa202f48aa8069078228ba08ccf251591039e19680e71672017459186c302ba2d3c01692cd0f4647d400c405d8d860cb40ae8b4f0066169c02e830f023236a45974119962a0464112830722dd046632a86c320820fb2073c0e701df00cc0ae8063160a205c8fd805d15622d3c07783a31646040e2d380190aba038429540ef8406403c4b040e781de10c45798543065a05745a78a1101cd03be0198b150a6e150c196806302ba2d3c53a8a3913ee15342a88171018a205c59791fb1ec62c8c0168adf259a0c441e68f3914220e744d789ad15e6116467f8891116e0b047b240e7964600b496640b980162c8a031c15d169e018c59180190116348c96640b580322c8a019c15d0065026e08191608067166c0198341013602d4591860b0f7200646ef8e552472463c4d340b58b36349a030c02d164500ce030859b169e12243ea92cd2602026c924918f0afa160c2e880f10065026e0cf86a50206160a030cb4f0b360dbc03087b70cba19840cf81030b02160c23f86a51b520064966860d0102069c0d68a6880c30dbc2cd806106de2d3c966809981162c8a030cb4f0f922c8c966806105fa49dc23e81e6812b06b41c9408d965622245994083837a188203ec1790d7901e61e98acc80bb169c1b78eda80771edc01cc323007100ce5a781231591006601880330042001401680190076205c2d68c13192a09b201dc019007600cc0108005005a017424480790d861954866834113762f8c0f2844c80f30014019802d003201741b98031004212242cd803b012a28e453a8b05169e2b7c5978af316722ac403c84310c86319c65f8c3f116e23742a48dc50ce214e444683a90b960e040b2855480bb00140188033005a2b7c018803300ba001404c8b4e80f30c5c56f405d803200c4019802100ba018c1b78005005a12b432a80830f720cac05c85c512aa023202ec005003200ec0188033004200b403e809b0d86195456f80c106da12cc25a88b308ea) (q (ReplayFast.packedGroup 6 0x63c1fe41b381c6492a0cacb27032a2afc8cb8b22835f1f941d190de832b2c9c04e8ad5210e2c8a08bc5e505aa251207bc1b301ee045a0c7c19503323fe20c5cca9019a19ac1f240c5878e0e941878997132a332445b8b791faa4a9c4ac8337003e0e04062818f02862374440853905d90446591906715aa0274088418984de11c2088c89b157d034607e8324813f0f44173409d96460e94188837901a20f1c24b8997132a268404f818b19922de441c8d73066e25646828d9107f6003c124809d02220972068c48b164a1efc7b089a0813f2b544cb89a1107226545bc8cc9074a122c592831101a2174404f8e7303122c7c58d83c7031607bc5be85d31b22118c1fd416991720bfa04fcad506220e944cb8cc9066e268441c8995186222dc59381af0bbe0fec1fe8e0702d2023c04f8c0c83132b5440c85d1132a2de47398bab163e2c8468286490ad220fa068cad5132e0c441d28cc9066e35cc4d08839132a2de44f180d1163620645d58b21035225646828d7f0f9a074407e816903120bcc44740d195aa03442458b250aca1efc56a83a50622265c4ca89a119922de441c8d73066e3c3c1e389591a0a36441fd8fdb0492003c04e825d82020bfc45f886e81a3122c59283a5065a0f1c18b89e316161f041e58997132a26846648b79194e20e46b9833712b236441fd81f520a208940e88249001e0be455382ff03ee034445c869307b2102a111c0ff06c206645b942218aa232a406741b588f2161a027c04f03ba06d2027c6c50892013c1118c6508e6088412e8028836b013c2248c41036a025c7bd90cc84471b1432a873d19cd013e362865519ce1cf402741c78ba2071c7ae404f8d8a195482085a5009e11246328ce7044231dc2b092b30575088685c84490d8a195467382dd12ce143421741b58cb60882032c43500ca00b4111414d88d606d202ec14d00b907ae10787b880cb07ac3ed806480bb134c32e833f0ac2293c20a805d002104ee2d2813a852731ac6e541ef84660f3c1af418b934220e44ca8b7907a2062c1fe415d932a30c41e98c9d1a3226745da888b02ba2df409082e50f620c6c436856b0ada04020aec22f1d25048e291861705720ff2079c3d3183e3c1468c40d5861e43c205cc073118100762b080bd0039022e06f8451172100be4cf8951132a30c401740539d120ac43774021804219543b68733024649940f7401781e60e9c1d483dc8017002c06a808b002e31cc0298abb01722af429b848b01aa2a0c0ac881718ba17442f040b9902e122c2f38c5c80a7205c691813c802f005c05c848a802f002c06a80311672005c09e8c7300a62c1209ec0190915022e40b808b0915035624588170b5a04f4018801901aa1f841498d0916d6071431b863d0bd214c2005c15d0016122a251c371056d0bae8f4807a835706ac7c7412585d6049224fd18d24ed105e32c84170d110c8e19188bc80d31ccc03444998baa00f4002848a84831d4c19241eb8a56054488f824103d504ee224813b2399125e2458fb6892b399c3f7448d844a1d34076448b80622c8a23fc08501020b42214c7b317e2329c214447b8e861f9a23bc911056d11d6314860c82471ccc091447180f61572236d2b116d5022604287b901123212235c443005911a62e885bf1649075e07183690436075a231c07311820bfa09ac90b026911860ce868e88bf1b5c823409181222b3222dc401055a0d5a22ccabf1dd22b52229c0b51699114632c865b013111360548100888327fc4f7874f13e501de03b89ae8873054c9604437837a06dc60082b6885315ac2b9440f85da0b92205cb1f1aae2ba21fcc45116190fd60db810087e70ec47b642a585d20ada136c2e3056d00d601a82a4846b09b411a4047806a09b402340f5806a09b407a43f1806a09b48b9411584da00d408a4075806a01d215cc26d057102be13680ae85f700d413682fa87cb09b401a83e487db00d4136914283ef00d413681f682b700d4136815a82fb09b401a817c87d309b485043dd806a09b47af4059806a09b402c43d9806a375206cc26d01b10cee01a833a87af09b47e543bb84da1e221dac26d23650e761368035092d0e5e01a826d13f90e5601a826d1c910e4e01a8c46871b09b401a882a871709b401a8dc8871309b401a88da86e300d4136913a828309b401a814086db09b481c435784da20ca047c035011d0d0601a826d11190cae136803511450ca601a89d0864f09b4523432584da297a185c03520410c1e01a8fd0860309b47d642fd806a09b432942f7806a09b47b54009806a0022179c03510510bc601a8d9685db00d441342e9806a2e1a173c03504da2d72172c03504da215a171c26d006a214a16cc03504da20ba16ac03504da2132039c03504da01ca169c26d10590b16136884e80b709b402d42c384da212a160c26d10910ade1368d6a8557384472742a7862e2b8212fc59908e211e44c885830cc2242a116c26d006a22dc18b8b651e720f6c7c78f2707c614247b580730152029445a88dd1d9e0e1c1538fa482cf0dfc1c3816720c1026e25285a501c6097a01ac22d055600d451e40378da611e42cc809a806b00dc01a8c5f1b4108b61168a40855700c451c400b8042167c40b800a8277196c32c813a83cf1b1432a847919b212dc28881e6854b0c64526427789722b0210ac0810349) (ReplayFast.packedGroup 6 0x8450887988113025400980651922234c8b78225118e01a40ac83a5078e00e403f800b1e72039c4da80b31072076a034c227012a01940ac83a5078e00e4123807f002632443dd84991a6206ac4d789ad136a2e5470b88c7116e20e4112837f07f6076417c80b300d2017669889b510720e9400789af19fe06ac07e80ff078e017429b808881671b74032815906de08dc1384095802600c45644069805e0066018800b00ca01a400c408981b207da03fc07f01121a4c022408980fe0a6c01c80650016004c03f8005091202da03fc0b3007101768418af8807b0f347ce40398016001400981a0802b089c00c8f5a802700bc00c8013008a00542d18efd0311005601c8013006200f405980151dfa1bb44ae8c6f068601ea01ecd23101600c401c806502b200f40058373246626bc46986f08073004c08c802e8027022400980950da20174792803880bb0224009809500fe1b4402e40958e9a00c405a865d01b6053a03fc58d23d225741a5847d00f5017601c80888027022402e8013091200e601c813c802704f404480310026012c03281590cba08241b586d1012a058c3dc803d22d212945b2822508fa01fc4d788d306ce03c4631802e8413022402e8038811302240188b14811300bc005805d003219742b287b9094a134c122808902c60822044c5650112087a122c01909a619746ef8b61043d017601780651e4a006432e91e90f7212942698bbd00b9089e0058031165d08260328244834301940d04039807200ba0f1d0b11f363ce2033c1e300cd06ce002815c832b22d4887406580ca04f2002c005005d05c688f802e80c7018c0174065805e287c03240238046009419e416f82b22b8209cc1390219057601e8b508223421430e82b702e20ec419b40838c36020c38782b6821b1584086844b0d0e0aba054c2c11069027633287a8805f065404e8abf092e26545bc80a3032a125c4ca8c311a3200bc58f815d02222c6c0ca809d157e125c4ca8c311e22222c4b482e7132e17540548003000e43fc07485408153044458d81950baa122c592802f163e0574320809d157e125c4ca8c311e22222c4b482e705c6268441c8b79133a2ed44cb8cc9197e278c0b781b307e61fbc15b86970e1e095c1878d7b0ad602a417b41b387a606520b7c641205e014c10283150fd630a4178840719c905760ca8497132a30c46708111163606540ae85d5013a2afc24b899518623c440178b1f111625a4172886d05c622e444c89a110722de44cb8cc90fd60c3c0518d7b173e364411882ff0412100419c81bf2095057624b8995186234640ca402f832a0f4c01740f3821e05b40788148805f122c0ca81111636027455f8497132a30c43f885d119be2c2c64e89a110720fcc788899f12a22de44ce8d41132e33244f1830f1ab235ec6c882e301e20adc0178a8d037e05240888b1b1d32161c57484570a461244311402f832a122c592809d157e125c4ca8b79014608944d08839132e33240888b1b061e36446bd8c311ab2337c58587ef0e9a32741f98f11005e2b544f1810f05ee000c05482fd11ba2bec31f858f093d02762458b2516de065461883d302222c6c0ca8f11013a2a3401787f10fde32740888b1b037e122c592832d0f82267c4d08cbd12a220e420083fd05ae045415688b911ca24741d9805702de05cc31189810a4902760178ad506420cb40ca87e909162c940888b1b021e0f4c1dc809d03aa06cc71680c3154e1efc22c8375042a26548f991d5186211d47888d1902ba3d7458f858f23d2092c2c0409d89162c94017819502222c6c4f18afb0f8226544d08c3116f220e47888d191a3e1fbc64e809d019e354c2e586150b92116c07940cf844e218405080cf02de3db2050c0a12061089e43482e320960b7c1b2409d8f660272069cd530b9a027629d82f6805f034c2458b2502222c6c0ca83cd0f82265c4ca899f134200bc6188b7912a220e45b28f3919be027411382c2811f0f3404783f710fe0b04151906a844f1d341e681111636278c0df90b10802188c1d383a905f2045428f82b71646148c39e8ae90dae1e9a04ec48b164a06540888b1b013a1f044ca8c311e722d944d08839133e2544069802f132e2bec1e689e3163a0b740df90b108020e9c1d48115056e10cc608822685bb0654088848b164a2c6c3e0899518620f3466f8b6516f2034c01789970587327418b822d00060bda04ec0d309162c940888b1b013a2afc0ca83cd0fd21f044ca899f134200bc618895110722d9479c8c9d1eba0b0c58e82dd23422a3216ec7e902222c6c4ca8c311e723d742e88b65134220e44cf8951079a278c0df90b10802188c1d383a905ae045417382b70246095c83d42c382222c6c04e8abf13c642948d08ae9151a06fc73a840102460b5c17340d389162c940ca83cd1912122c592811116360b0c1d483a7013a2afc1e687e913c617447ae85d50bb6176430a87c1132e26744ca899f134232fc6a08c31197a20e45b2840105ae045417382e510c222e415b8301120613a42728afb23422a3406982dd163a306c58f8e9915d21c3c8cd864508dd0b768528c5715d10b0e1e68c1f1e0a3ce213ac44b04e90aee18b83c7132e26544d088b716f220e4682837f07020ff41fd82a3014a10da137c7b7094a0d14258425d89fa045a124c2c307da2194110418f836e))) (q (q (ReplayFast.packedGroup 6 0x3fcc25187ec819700240b781530e4633e40b180890342054c0ae80950e4e1c9405b8039019623bc4d78309807202d43f78c9d05d61d5c13692dd056d0bae78883710fdd032e3938725016a24ac46382eb0062032c7ea8e1910aa0adc33583070aa10bae32180b7016a00dc17585cb056e0bce46388910a8e215418342eb8cd2150c0c1807f1256256c05a838b03fa405a0b6c543016e00c40a4814181e205b2004c1a1012a054c0ae80890e4e1c9432180b7016a10dc0a085d10bb617641798039079a116c463830908a20b9c13f88910c8614ec29c800900b60b4c48c88831b02050c1758972801314e429d8643075a3e541bf81fd11c200244b889191b0111464638301058211447ca81fd06150c2646386430eae2244800853b0611116e01c8095016a237c4b7846306fe116c1d684a288c700e405b8095016a09fc14082e706160c0416080cd075a310a22dc3870e0604fc2618292861302d41738209058207f47ca42f382ba02dc2ec85db086e025432180b5079a08fc011827103f626bc4d68891200222dc4b6853b05e609fc140820885e70dfc6c083a908ed08fe0ae83cd048a02dc2ec85db0ba2190c33491e908b6129423e858701e2077c3a687ef135e234c68241df88fa10143218a3705e61b34112823f01b20c2416781df0a76082222dd1e9079a150c05b80b50f72197c22c8149203a161c04c8183017604fc1ba9175059e0b9c171826d05720c0445c8ecf1f42237c45b830b11a623b485d912488b31ee432f91e925960dda0a0c09502a6068421b814088a3033449588c70aa619ac7ca414182820572079c3db01e634620a0c7270e4a190c391814105020f6c79c89ad116e10e66c9837e82830f6c21c87550eae1be448780b50a7614e418382ed056e05041d49202887302dc05a8d5d0fee0c1c4d982b712a23fca21bc379043d0bae44b8386834319a4022809502a6057404487270e4a1c8c3f283a300fa05bc1e681e305d615842ae829d03410bae0ae816f079a025401181fb136a20e41d180b7085e10a42ac82eb0b1e10da175c15d079a025401181fb136a20e405b8065055601fc2d2843683c705740b783cd0fca0e8c33480b70816060421784290ab2078c1bb813f18b20b440328cdf135a26d445b8839027a038c21c42d18b1e161c839847d05d5078e0b783a302ba02dc2e8851508a20b442c781e30061114605e815d02de0f341d180b706d6019466f89af136a231c41c843901c60fb221cc3a3086f42c4018442f8536414c01744299fae3af496f8376881705743f283a30ac2157414e816f079a068214ecfd709da42f46778377055e12a40bd8ec8834300bc11a813f20ca1fc203ec7e50746057433480b7012a33e486583bd053a00c41f28065048a0fa403f82ab080e15842ae90bd087e0a6c0179135247e055c03191d303421b3411c807c880f057405e816307ef323c1f6cd5f00710aae04a802304e20aac90343e98b4a32d21f2c15d0c8619a405b80b50b1e43ac199855900fe42f421f829b046a02c419f836b00220b3c1f280231dda26d46228163107209b41fe43e58cc249da14ec163016e043c0ae8eab11d630c43f885d1046a0ddc27690b284db06f40db826c83e70a740f9400f8c92003c8e343d98c921d4461143c781fa0bc201bc6cb006d0ece2d0812880b30c3c02c4001862600021d3c7b1085100be2e2802e86ef17040174375a55e00ba028c051005d052e0a5802e82a30544017415782ae00ba1b7c4cb005d0dae2fe802e86cf17b401743658bd200ba1a2c5e7005d0d0e268802e867f17e4017425f899200ba114c4d3005d05f6266802e815f0c440be4007800e08a2000c001015d009e01383e481a303fc0684037806e097a094c81902510cf63e0804484a3167412841778db205da07ac85d01e90cee01383ec867300941f442678cae099a179c65f2319017e330805e8083001402041458caa051216ecd4701690ab662780b4854f105424d429b8b7e00ba0d6c1ad005d0a4e2e3802e81e70e94954400b801603ca138c00b209d092e0058292848b002c21c4235801611a20a9c00b02a5089e0058a12843f002c153414980160522104c00b046907de005908e8083002c02041838016060a093c00b024d076e0058dd88363002c6e541a1801649020b1c00b1ae105660058858829f002c940413d8016498a09bc00b23e104660058d4a81cf002c1bb40d980162aca05bc00b166102d600589fa8167002c40e40a1801616d204ac00b169102260058b4c80ff002c57a4069801616e2032c00b162d017600585b6808b002c583403980162b2a018c00b1531008e0058b428043002c59d401985b2260a009cb4f15364684566830f002a265c6648013017a038419b87451b2500563df815c80270ccc54d400b8f7606cc0328159078e01fc018800b002626bc919401380fe00c458a8095002a01940ac83a5118e3abc0fe83c711a6004c6488337014245bc01182270072091c03f8499007a34c44d689b510720fcc00c805d0a860cec29e86451edd006604a806502b20f1c11383a51a6226d441c83fb05f235fc0d888c71d5e234c0098c9122de08947c780f103ea0cdc05e803906de04dc13885a70da2011200ac01500622ce200ac06502b20f1c03480151e7202244d7401580fe1fa401c8013001601947ae80150032) (ReplayFast.packedGroup 6 0x31fa1a6ccf9081507564da8839135e256c02d80950042468401881bf07fa0e8c3f2874501ca15842118f3a8273043409c81d501ca31dc15787e508961182035c73d055e043409c87e500d601b41a6874088370f9c7ec44178fc20ffe3a280b287c311142ad43db8fc22f3c1dc842e879f4b5423280b302b21f7427a842c87630ebc839802f06ee13b48c843af8aba158431384ed0535027e1e7809e87331d2c197c06f0aba06043f2431382de087c6b3418380fe00843a786f500b6192463490d300ca108c615818281bb3a7c06e42ff8a5641c475842fb8b9e0b4c49f42f98fd202cc17acc6d05971f743f082cb05360ddc5e7873681271b6404941198c7e046438d42b5805e0a6c0d38e8485530544153873100c50a9e11486630e3108ce1f0875b04661252137c6611cc5096695d801106ce0a6a11dc71902fa01ba10ecc310066302417341d78caa34aa0e4c34306ca0a6a0d0c17d0535054e3a68f0a828f02cc3f0413b80c60dda09bc5d1053503761b2801081971b6406580d88177106c84440a58ba20dda033c0210db201dc34587b70cb202ea02dc0090e4621f404440578fca00f60ce8560805337e405b40098366002402b8029007a00e202ac6550d820374344403d80421c8c15787e504de4332014c7e90012008402a816f005202cc862402980ae002404a8153007a00a402a816f00421b0432a80d900b6264410e405b808a02dc03282450a6e051c033892711864b1c05a8d9900b5019e61889870dee1fb202ac07100531fa4391813700ae002401087230d8e195401480550d6e0964849405585f21fa43a6879502c61fbc4da88391c960fea014c7230012008401e8057014a01140a980550e9a424c0fa806700421b1c32a87230d12108c0a280390fd202d40b187ef1b4a26bc112892b118e0cd41d183a5039205bc27481a5108e00b4032847d0051015636386550f4e1a241538054814b1b1c32a876b04760c0c35e87a7054e1a2202bc03d008a054c0048021012a1c8c01182710276015c05281758c921fa486280b30db201dc0a185d1035a3bb418189ad12da05343f2802f2196130c20b84eb0e0600b43d3827b05ea0e820a6c0630fca196444e90ca82871b6403b837700c6105c14d40578012054c01e813b04e2008c022809502de091c32480b7016a1c8c5b289af135a26d48008891116e20e46c983db0a760dfc1c0827f05520a0418382ed117225d444082ff0e560ffc02b81b7028504ee138802302a604ce06c87e902c614a2052c065048a1a9a03bc65b198100fe32c84430d1100f6004809502a600f401f802304e2360c4da8839136626b445b89af11a600c401087e9016e02d4391816300ee05bc5bd80d903ae00e47d18d2d1af60fcc1d281ef1d123c3c052823107f60dfc37d87dd016604ec02d82ff00fe138c45c82fb05c6176428540778fd2058c01080b7016a1c8c0ea803907e63a240ba805a807f00f4018800900421fa4391865500ee431405986c1007e1a2203bc16f029a00e41d283cd0fd202dc39187dd0fca02cc684909303ea04cc199806500ee337a0a6c0e3021900f600480210fd2054c05b80950e4600f401c81d50fba05bc059814d0046294c157414d879a06fc40f81fb075226cc15a8951182100f605b87e9029a00f40b18eaa807b00f40b78009016a06840e4414d807a05bc04a8009004202dc0df80b50e4623bc47888c712a20f4c0a68c11039105360df881f00460534866403d812a00240108089016e06fc0a9872320fa0f341d2803d11da23ac40f8065116e30c4011837f0caa294c36086f90d1234ac3fa844309ae08d215ac0b506260ad402d4313879a02d402d90b10552409a0e4c3af0762016a0d0c72302eb136486a415382a601140048021043e0c3c0ea803882a70c340048021016e025405a800502ba054c27485cb219a008c02d81630341054e004800502ba0c34010809502ea054c0b181c9124e30c40fd90cd0045072604487b30e46153421184a7004606860fd81c9136905d63d987b1061a0024010809509b21374273854d124e30c44b590cd004609c40fd8b650e060f140b7827b21960e620a9c15d016e058c3d980b50e56016c4ba897b12f206f41758905135e26cc49589510a9a094c2128034828f138c27484e7129a270a02dc05b12fa1caa065c6c1019502ae20282e8801302ac3d98009034202540a9815d0e4e1c9405b8163086e0c4c18a8147135e24ac0ba832f0662033419d8f5482eb02dc2a785cb067615420a3c32d016a1fbc7888c9d05d610343ab826d056e21fc1808309019a0ec40a3817511d910de391800902de33e401c440d8fde1d5c05643b7876e24c403340cb9d2a008a056cf11193a0b9a055c15302c60684206815302ba032c13880230012025439380b7015617643fb89af135a383c4b68e7d02ba14e429d82710046025405a823105da22c48878bd50a022432055c5390a76190c39380b7016a02ac2ed87f7135a25b421b823105da02b221bc0b70bb639f2055c0b506da49cc055440d82a605740658023001202543938643112226bc0fd815d016e025401182711f1a17642ed864311ba258c448896f07aa0b9c45783ad0506076405543ad85ce238c3218bd51b02103448640cb834202540a9815d0e4e1c9432180b7016a032c03282450a6e22444a789af1812)) (q (ReplayFast.packedGroup 6 0x4dc98340e5811e0ecc0728088821342f4874871e81cb023c2d0801b0252039483883a3021232440d581a7159906ae04785a102520394084801b20e234243998657090216848ac832f01620a34748871a834f413482c4187a17e0a6a094c08f0b420394084806c81cb1efc4ca8c31169e023c2d0855901c742f404dcd490535023e04d859d011e206429691050c7a05fc86e408f8112006c07187c1132a2de461881290136167400d85590aba10ec839802f06ee0d0c2e883670022039468c808e81cb039401689308253026c2ce801b0ab204362ae90730375026e00d809b1032419c094810d02ba00c401c806501f6121416541298b1204a2086c37300361f044ca8c3116f20bd46b2409b8112006c07187c1132a30c45bc809b021a41c432b873301ca023c68c8ce10ba21d341bb871b02f60af41e1410d8036038c3e0899516f230c408680e5011e34642e88377053605c68398e76821b026c00d80e30f8226545bc8c310fc214ac086808f1a3217441bb82ff053504360b88151217a46441bb409b8036038c3e08995013603940864159830205ec07ac1bb0ac1026e04d801b01c61f843f28c7701ea05443e28995021b2de40fd40f586ee06ec8c8409b8036038c3e0899516f2026c0fd80e5a1960ec45e78cbb216600ba04dc01b01c6026c3f240e3a2620d14839837681372c543e0899516f2026c55c8a8701c62bda04dc7c1132a2de40728723013503965638a951696038e07d8e5e81373d2c3e0899516f230c44cb8cbf1b1e359479d86430fde32742138dbb0eae2b2420c8a9703fa03d200dc005003501ee59983cd15ad006e00d8cb900f6468407283bf0772026c69180b30e7205f414d802f08fe069c1f3913c8137006c65c807b0136468407280e3030e13641dc83a3079e04342b08743053a0a6c2e887c106e6265461881591a3227fc15d8ae281cb006c65c807b01c60392086c06d03661572040c933169d01ee002808100f6348c059801b19720ee41b983a3013605f414d802f0ba2069c09f841b04f61f044cb88b723c632240f0408180f6020400d408f821a2a6a040ccb9077205f421780e480f7006c1dc837319720e8c04d807b010243ac3e08995134230c45bc883907f2078466f8eab1515020604d801b077232e40c3807b03b20dcc0d5874307d613641e083bf074601b404791e9053e02042b0829d037610fc15a829b06ea089c0d6817906062e22047c7c1133e32f44e389a1107226546188997116e0dcc046808f03c3459454d408f9a321fbc2ed870507f60ff40de808e83b301a4036c06d0ab906ae5a787c518660be203dc89b00f5043657187cd163101ee00d83b906e6026c03d87c5132a30c46cf8b4e80f7006c03d913101030d1c0f5407b803632e41dc837301361f144ca8b7901ca01b421783db033a0d1c107862706de0ddc03d8363244a089404081f281cb15841d78f668037001400d852b01ca1f943968d23021a06ac059401b800a006a035c3c51dd20dca00dc10d003606ac035809b0fc21f940a3855d0ac202cc39187970f1a108c21d849d094a0d540fa81bb02a201440f086bd1d861efc1068dbb132a2cdc9499223166906ee0178fd706ed06ae2ce855c8037039400d8147828e1d143f24189882e33e200dc10d0b3a006c036c42f0852156200dc09b20ce04342ce818901ca094400d84a500da08441458215034a021426b9103053617449678b4e82b31fc4599408d9666023473d410d800a043483887e51a461cb4059852b01ca06aa086c00502b2076404d87e5113604340af92d5169e1c8c3e28997132a32fc6188b79037634642e8829b172613bc0f881fb8de22b7a0f8cb151a3217742ef8321034a021416784d705ca101454b80350be104360f8810c82b301ac04d87e10fca1c8c0ac8b3d1696309c21181fa82b3076403587e50fc202cc3a280e505a21e343cb809b02b208d485e827485a301a42ae41d983b2468416885890ab21f945f9841506950b4689880e521dd076604d806b0fc21f94059872303b21d143a187970f1a108c85e844f01b6083413ac1710f82265461881371a6d083659e8291168901ae3f0806b016507ee0ac81d98ac21564072858907fd075685e842e830f32e41dc8747089609d409cc4610ac1026e0c392d50136061c09c859d031207541df83c104a1075600d84a50a5603941aa8351041a039a09cc09b1a46061c09c81ab01ca14ac1dc8cb9036705f421741ab8aba158431390bd0535061e0c3809b1a460014059418781361bd47c091970e5a05740b181b301c602dc67c87e50666087c0b783a300ca347c0d589af135a26d407e88d3116e20e41af8ecf06fe0ff41fd81d9037a0a8c0c341b3a32e058c0ae809b1f0202dc396803119f20abc3f2821f02de0e8c85888ed116e0e0409f817d005d026e0d98089113602dc0ea80651a3e26bc4ad84210062038c02d8139004244840fd87970fb61e34168809b0b4a1e6c2b181f51fd10b46032802100fe0aac11ac0e30ac22fcc20a8a3683f702dc0ea8065084200c407187e90272008467c82af07c201fc0f182aa83ab0d3409c91a1016e0f4c04a81d50fe207ec11a83770046063460a8581217a0b442b0434d87a617443f880b70fd204e4010912103aa019423f84210062038c232856100fe42f4155802f034e00441a687970cf6) (ReplayFast.packedGroup 6 0x57400d803900b6025400a816f079a00fc01182710c923e8c4d8813f098600ba01fc015007a00040098452802b00f40ae807f010a000486280b30e7a00540428001007a008c138803f012a006c01c81752646036201fc0950c9202dc032920705c226ba01ec005000204dc39e806d007a112402b845e807b01b401e8001026e1cf401f801b010a19a43f283a31a1201ec3df8997133a26840478cc9116e2ed441c8af715c6496c2678b451ae63c3c12386d9035e07d480f815903762d2c037813f001e0f64150838505ca074c249408f8036021401f803d00da000409b873d0fca023c68487dd132a30c45bc80a5015e17441b581ad067e3ce469b83e70a5e195c06b87a70db22a7c6488373173d02be1bb829b02f6208c62c8586814b26546188997116e2b6c9648e071e7204fc052408f8f82265c4ce8995199222dc5da8c3116f2329c60c808f1e722b6c5678ad31fea42a43ac83ba80f7006c0368001026e1cf43f28d09007a021459988f515ae01ec0d78071183e1fbc221927b1e7240ac1c885d1012305ec1bb406d807a000409b873d0fca432c225830f035d00f60368085000204dc00d873d007e1f941d18091089200f422f4091959a2adc1e68ac10f8a45944ca8a83186202442e8827706ee0a6c2c78333244a068c411857e80db021400d803f00d236cc0e68acc807f000409b8013002b0004360873d007e0772009c6c10e7a00fc8498a530caa013c3f28391058e05640bd832f03da1d7c1bb923f136e1af2000c0050002004c0368b3d0036133c5668ae3074a00544cb8cc9066e02f4057858b0ab902be00d84cf159a2b8c1d28085002a265c6648337017a3df44d08839133e254492d824716662c6478783a513fe150c2ae85a5153606fc7ed8d75015e20941e485d3017101b600080c70b16006c0588039002605bc1d283cd0aba02f403685d107ed01b6851843b0b16157403690eb06ee04fc91280610f02052c7d18665051a054a063c01b016200e4009816f074a0f3404280b7000209140328f391f3a26bc01888c70b4a006c01c816f074a157405e83ec816338ec00080b10b161574009801b06ee48940e590728163006c04287c1132e004c4ca8c31116e3464047c5d104ee4aac1bb83cd11ad004e0008085002601a40634013811e2cf400a899f12a232f44cb8cc900022c640428b3313fe006c5668543002602c454d81bf061e03ec7be8d9b015d023e04280690002023c04280c78b16006c05880c6811f023c000808500ca02dc05884210061023e0008085003601a4058808f0b16031e08690a2811f00043e089951862023a058c5a507d2157486580e1028d023e04280131a3101a621a81a70165004e00d85d106ee05440a390cb088a071a000c01b010a0004009808f159a05742678ae3167a0e9400a8997133e416466489511efa2ccc4ff8acd0a8602c40348a9b0ba206fc06380ae81630ccc0ea8fbc811f006c00080690ba2004c6488373011e00e40b783a51e722f9c4d78031118e3c0c19940138002006c042854300d217441b581ad0162038c5a58acd02ba27fc0098b3d16661f046fd81bf132e267c65f895114d602bc85381730599038e0428001003601a41b581ad0162174404780b500fe00e4010805b012a07dc05b80e3135e26cc4ad887512a2042407a80308213006c01c83331f7a038421181470ce60e8c865820509b20f9207ac543037e188407a811d017a429c2b080af0846081433940f5891e3cea071c1630fe102c621a82950166106c396817d21a902be30e908505f5023e000801b1c7601a60c383770536163c0b840018002021400d806901c62b340ae89ff099e2b8c5a58b3d16662c643e083a50c860f2c4cb899f21be2d6c82c8cbf199222dc0d48951084642f429f8d730cda0a6c0fe87250ba2429c057406980020604042801b17561cb43f283a31a12023c1e18ec9057a0b1c08485610ab202f42178069045204bc09880b10cca2e343c98279018231ec0b78ddd156d038e0008181010a006c036806901c601fc01c8065004205bc05b8245074a0f3479c82ab135a078c45b8745027a038409f80f481c70214000806d00d206043e08995186206ac07185608357006c042806d0aae03843a28d1904ee4aac18881ae8003060400081a78e5a1f9486581a582fa00bc03ec2a902ae0f9a000c00102ba0214010824503ee006c01c818100b606943a281471b26432c26c807d040a101c2b084231dd619ca000c1a71696006c56680850f82265c65f8b3d15ee29ac58c8b3313fe267c4a88995194e33242a181a5028e0e8c86584d91abe02f42ae856100d242f4087829b0002174485490a720a20a920d3c7c1132a069c2b090bd08aa0a6a0d3c085034a051c1d1801b017a069c85e829b0ba206aa0d3c0bd034e06aa0d9c2390d7906ae3e08997199232246af8078834f28a413b41a582a206ec2b0855901c201a20c0c089026f0214094c7c1132a30c40598b4f1a920b2a072c15118ed023e0c0817b0ac242f40174085800a023c2d080e5010a2064296863d038a1d143ee408581122d3c072808f0b42006c85c8085025204dc6489159017a03840e0852a826f0fa423690d48253006c5644085811e168403680e5011e16848ac83e90ab2432c1cc843b0fca0b2415f802d01621f0410a81a5132a021461891031d7a)))) (q (q (ReplayFast.packedGroup 6 0x2ce45a7800d003600443df805b132a02046188c9d15be000458287bf132e26546188b7900ba2d043208adf13ee322c18b83e30025017623c865d14dd016e00880690035009e2008a2b07f9004e1b688dc80232d3c0448e7b1672004400d8027162a1ef44ca8c3100022c143de8997132a0b7437a8c09256a177429b8adf168207943ad864105ce2374471831f064a0bc4215841300260a42013c011162a307c00d8c090d261bd456f80810f7a0e244ca82df19d1004e26e84c68023022400d8001160a004c5648b39162a00445a08641050d004e00d83b9064233e4295873b02a2004c49880dc8037003400d802701122d3c73d8c1f25062b7c79c85d116c5009e5a7802708a500be4d7821f1121009e02d8b1500022c1400d8611168e2ce404087270e4a2d1c59c864315be27dc29b87bd19122d6c4ca85df0bba0c7418f8c3116ca009c017405b803600044fb8b47160a2ce458a921315be020432187bd19122d6c4cb89950bbe177418e831f197e30c43368b65004f10ac3ab840e80372d3c006805d0002006c013806d1f8a016a036c001001a017400d802706f24a0c7618089168e2c1459c8ac9168233143df8997132a32fc4b680e918620a4453587010dfe222c204402780be076c02d8b0515921efc4cb8cc9197e2d1c59c8ab10e4e190c10180e901d619c419d80cd004d017e23c859116c6017c36985f30386084c2c18263005a4b2c177845d0741006e0448fc519f2022402e800d1d8e01b460f801a80db0b248bd802480370ee4190800118a60d3c00d811f1a92120a02ec05d0002022458a8b4705122c1202eccf901122d3c1e98723000227dc5a38b0516722c54909864300ba2ac43de8c891b76265c4ca89a10bbe080465f8c3f186220e46e287ef2302128a02ec001160a190c4fb832d048e1f046f3805d06320c6c4cb8995134232fc618890110721fbc3ab837105ce2264178842b0ce60ac4103400d801a022201fc733011d004632e808500da0d9c1b2828f007e00441de8151052a24c439082290059023e02b8024801b00345a7406d8eea1dcc03683670021021632e806d051e004a036c7750ee600440ab829302fa1c1c86a405d8bbe03fc5b9403f96d608ea009c29b02fa08a4865806f0276054412a400d802600040368adf007e1ccc32b87bd132e26546648c3116ca1d3438c9265001a07d46b98ac900af05f4157403f80da020456f800100261bd43088b050f7a26546188b65134220e45bc8997197e32247c7803f00ae065c2b2805c80db3d2c009800100da01ee32b873303921f9412c817d219501b637a803f00d30d14012837702fa0544865852a80af2ce457982d71e2605ac3d887b300ae394202ec7c1132a30c41f8403f95e62c1459c84310f82268441c8995194e2de46188997187e32fc58a9213237646044a480570f62190401f87ee80af2ce457989f7106209ac38782b107ad00fe1118f13003300643ae401380262d1a00ec3e307e1004e0098611007e0072027cc1f262d00fe0448b4f010200fc61a8af30eae1d542b280890f7a265c4ce89951a8230c45bc92830caa1d3456f8c8b062e0f8c53782250586115c8ce815b156100f601e821c807f00049098b1501022d3c04487bd1912265c4ca85df0bba30c45bc87ef0eae0b9c01ecadf13ee0c5c7a4810503520f1a00ec0130c2200040448b4f15e62b7c582808116721ef464484310c86265c4ca91eb197e22dc61881f5003a37145b287270df21d5c01785650ba218441f88377030a064c9128e0707060e1c56483a3061a0d52017cb0513ee0224909814f19520ed2009c013011100961a2829a8027004c5a78af300022c145a385650c220d1414d837702a2055c0178ac90f8226744ca8bb51862009463b87e521960e3c12f90cd00222d046cf9307059e19240b28199071900965798b050f82265c6648c3f197e2d1c4fb8b390862190c53580e91b8a0e2c012879f076900be5798cf900561c8c59c87bd0862040a009c089169e1ef44ca800100262d1c58a8b05242600cc00ac995186230244fb8ac916f2265c20c830f1ab2041407e81a9081d004e0448b4f002600543de899518620ee46cf83c5192e00ae0728cf8802b004c0008321077233e43a48c7702a24ae41db91a906460d3c06f80e68027184400080890026022400a8b38804b2d6c5798831066209a200acac9002a1ef44cb8cc9197e00745798b05106210c401282b3162a053c29b84e903160ed200ec26b1609006e01591b52219004e59c8013002b190c5a3401380021ef44ca8c3116720ee43f28723132e32fc190866d0cde066c0fa834f18a6004c6a4815f07721f940008015025618d427985310a1a0a6a00ad033005604ea009c13100b900060028001010a004c00a87331f3e195c8e680b2802b00f40008013009e008c0ae805b012a09c4324801502de0f344d884c3085e025a00ac03d0002004c02780230892057404280b7003600e486280b30e7a1b5c8528065240e26bc463801c8027006c01e8039005e05bc1d28311010a000400a8f9f0166195c399815d002641c46848139088600fc02b80d900460f340d8813311a21d3445b907480af195c39986d902ee407c03b805106920ddc6c39151035900fe0ae816f079a00e41d280b700ca337c4d788c701821b6411b901e805f02140348015807a) (q (ReplayFast.packedGroup 6 0x2ccc0008b0913fe01a40448a9b00da38e455a850516fa08bc04f806b061609ec0fc885e81130de4196856516122cf45a281bf010a265c65f8dc5134220e44ce8bb5133e27fc3a9808901020b041238b7d064e38e2042c9a11072265c65f8084811306fc4a88cbd0b96032431180f704b902061ab82c52325006e5848b4b167a190c4cb88dd197e2d142a48105062e2b8c0408a9b00da2ad44c9801a8103268441c8997197e190c0df8081010b1c9c6c58bec810332fc00dc01b19f101be0008b09167a2d140068b330c8627fc1be8b190bae01ba03ac64300df265c46e899d176a26541d38549020a0902021c5d1133e32f44ce8d41132e332461f8cbf0002002c584800d16662cf45a5864313fe01a42a48043009223740378acd00be011c57b8479006e161c0a08a9a80df15942e889a1107226545bc899d1a8200345998001161227fc034807b15c60dcc68280f1032e161c0a481b508ae043c57b8de30202048c4354049861e0c5c566807b15c5010e000800b16122cf45a58643132e15244ca8ca7187e003459989ff00d20df458c88dd020a0a1c2e98015062e2b341dc826515ee1b2c021805d06b2027c035857305e201d40618405017a46f2021caf716320df44cf8cbd132a329c59989ff048e01b454d80a1037e03ec08d85730086012422b8a77015620f2036c369226501764cb8c3f134220e48c08f63197e190c036835722ca0922027c2e908221542009c357031d002e704800b00de176c2ec8001009e004c3e089951862017459b8d83166901767618e7b00b61f044d08839132e36cc040805d167d004e5818aff1602107c0098abb16e20de43df8997133a30d465f896d176a0f545358073032a0eb2027c00b00de0034000804f1cf60cb4761844121361fac2ed85d90baa020459f87c10eb6265c4ca89a105ce30fc5bc883900a60c04042810f019e034a042c7c1134220e402985d90bb60b64491807312f623044cf8951133a2ed454a88c504ae009c129872902422d52040c7eb0bb617643ab837101020b9a027c41f1cf5002e042806f0bb617542e8800d0002013c59b80890f8226546188ce115fe1f044cf8cbd1586176c2ec85d50ba21fac3ab800b0f82265c61f8ac31992017c4d08839132a2de44f58cf71b220bdc00182fc81130004034800d00f62b6494987c1132a022434d404f809e39ea008cdc50021013e349808500de176c2ec85d50ba2003400087eb011a02443e0899518622de402780191ab22b1a027c7c1132a30c43f585db0bb21d5c1b8840d0c861f044d08839133e25444cb8c3f197e016c02740919606190c3ab82d510de1efc047c99516f2265c55d894701e20c3c0a488dd021e1132046c069001a000403d808f011a2b72047c75705ce0dc4000800d011e1f0404487c1134220e44cf8951132e30fc65f864313a6013a047cad1011b1efc044c997132a30c45bc8f8f058603c40878148810b01bc2ea8b13201a175458787c1133217642ed875706e20b9c3f585d513be000457c80818f82265c4cf89a1197e30fc4a88839009f24746e2806d06020adc027826d0a4a0ff421880ee80df0034046806f001a2cb403480810f7e26546188ce10aca1d543ab838d032e26545bc895281031594596807b15ae39ec3aa8757071a065c62f8f8e80f747a467c83b90e8a0544886406f801a2cb40068b291cf6003458685df06e21fac652800d161a000457e806f0f7a265c61f918080df2bf44f386430f7a265c65f8dc5056e01b639382b10cdd01a6044800d0251017e3cf92c680bb1d6c3ac85db0fd603a41f9805305f9016e15689ce809f09b41808622809b32044ef403f82c61fba019c00d0772062200fc307056d006e39187450cda058419d4013883e013a008ca6b056d00360068f81001a206476b8013012a0004022815d001a07dc00d802304e2004400f821f02de206429b91ef0626060c01885d10a5a041a00fc03300c9006e009802103ee057404a81630002011400686930022007c00d8064803f087c0b7853711ba261c3da88d11186225c44d8039074a35ec0518ff11356381c1bf801f20c209fc2708880807b3c9c1c4401380260034019c819068a0b2a012cc3116f23384246835e8037206444d8345004a0ddc01980bb003615f2019cd0908f5006e08985868027004c7c0800c80270034938800d0002004c5848b3d16322d2c3219067002b3eac57140138f822654618800d1a32174440c82ca8023419c006c089002a00cc8608033002a324400680110026006c32b87330b22000436f80770fca407c34483a31a12067421e839102fe00f45828ac920862a5a01ec04d026900ce0088013007e006e00a8013002200347f285910d8a11e432a820a802b004403d8b4f1f8a0034009859100221b140f38213088e00b486586c508f2195402f81e9042d004e0448011001a004c00a801b0f82265c4ca8cc916f200ac36286df04c100ae5718267203e3eec566401b983e00440098ce11a321d342e886570e661c6c38c87e502fa0af4048806e802b004403d801380262d3c0008b05168e2c549098adf0f820c5c4cb899518622de4793803c80272d3c7e280110caa00343628001168e2c1458a92131e961f044ca8c3100661fbc68c80150e9a00ac67c85d106420ee40aa829325720e7c3a380bb0366049424340118112) (ReplayFast.packedGroup 6 0x265c2ed85d907a6360c2a487ef05d610344f787571172007c3d9830b05ee42ec0df8026803f265c46e831719f21c1200dce09139a47f2009c9cd1655002e0048069000e1cf400690930d82129c0fa800b00261f044cb899518622de400d81d71d7a026a00dcd191e2233242ea85d904ee0f4c2a4830f052e0bdc3f74013801601a439e86c1028a003c3e0899516f230c44cb8d19187e01342ea8aa507a642ec206830b11ba33e4085400b80d21cf4360800d00020f4c3e08997132a30c45bc8d190fde32743ab800b15820a1c0cf838c8017051400583ab001f00ec866400b91ba0c5c9954009800e01a40008b0900120f4c3d892110f8200944ca400980022c240068afd000e01a41e987c1132a30c49158d191e22347c3f78c9d0d82174457c874d0eae0b5486680db10de12940474007800e057400582710046008404a800d0012003c00080450a7614dc3d9815d001a02dc05a806902c600fc09987ad135e26b44da895b11a625b441c8ccb0022043c00980391af634b40f78231061621ac45d8101036e009a009c32d00da05bc13e828107262fb2008c7b3016a00c40df8da503de009c118830b1175003e003815d001609c40fb800f00720574518803e801f0034003815d001202540fb800b004609c40ae803f135e26b4448896d061a087c66583b904f60e7c0a880328017001c0fb809500d2003400080090016003c01c80450a6e01943d9815d004202dc05a816300221fc44d789b3136a256c49588c712a220e402f8d91002600c401b807f024e3ed433982b703fa0c1a009c8c7016e02d40df802905e60442008c163008a14dc032853b0f6600840ae80b70ba217642ed8011021e00dc093801303fa19cc4ab8c3116f20bdc01f40138a7614dc29c80b506160824435840d020226bc46980d4802301140b6814910e203c45bc8d7a801f001c0008045001614dc032802103ee0254034800d0012057403d816f001e34644d789b312b6254400980310052151479d400f82c60004022853700ca47a43d9815d0042003405b80b500d2174400788d1135a00fc206874d06160a0485d80d90d9a036c2528459029206d41b48099024e004492581f5074619cc0ff837e801f0004022853700ca00840348cbf12da003c009c037024e3cea008c4a501320d4a007c00d016e05742ed85d90ba2058c00080450a6e01948f4802100d205240788459031a129414981df09862782005c007004207dc04a800d0002011405b800f000e01a40fb800b02ba346403d802e8017001c006802103ee02540008045016e002c007c03902ba058c18788dd130e23b44d68927118636447b183088017001c006815d012a00840fb8001008a02dc05a8069001601ec4d68163043e05bc20689871122249c46f8f63047e0ae413e837e801701ec10f88dc800f1ef44cf8951132e00040058b09001a2ccc59e8b4b13fe006c7f98007159a32fc0088a6b187e190c0748042800f00040058b09001a2ccc4cf895100363fcc4d08839132a2de44cb8cbf167a2d2c4ff806900922d146e28013000e2b8c11e83730432014c118801e800f15944cb8cbf16122cf46e2832d133e25447f989a1107226745da864313fe0de400383d91ac20994393808d06ae0204007826c800f0de42b28997197e2c2459e8dc5133e25447f9899d176a25b432189ff00ba06dc0df8a9b00da2ad44c991c9056e0b8c45688ff0ea2001c61782830a022f5202ec379132e32fc5848b3d1b8a0cb44cf89511fe6268441c899d176a190c4ff8621010a020411580a88027265c65f800116122cf45a28dc5065a0034599899f12a23fcc61f89950c8627fc1be8b1911ba2dcc053801315c601d40f281b701f202141244013968a00340008b09191a119c5b980a716662654653812d132e32fc59e8dc5065a267c4a88ff3134220e44ce8bb518fa27fc034837900ba2a6c0368ab51326004c195405d932a329c00090d716110126034801b0002002c006832d16122ccc4cf89511fe6265c45b8cbf167a2d2c32189ff1b8a017403d8ae300922a6c01b8af7033620c46b087230e4e0adc1698cab10ce01ac1838d9313ad01ae61f88dd063e0882024cb3300f62b8c4cb8cbf16122d2c59e8dc5065a267c4a88ff3134220e445b89ff037e37e402485390a7615148f58f3b1b160d0439182b707261f9465583a313ad01264cb8b4b167a190c02488dc80bb2c245a58b3d0c860df458c8b73002a2cf4321899711ba029c1968b0913fe0de4082835900b9006e0058b3d132e332461f8cbf00022c240068b331696190c4ff801b159a03a402f8a6b0022010e18388dd062a0cec2a8833123d5006e0058b4b008601bc2b28997197e00045848b3d1b8a26545bc800d166627fc034801b0a7601ac57180891a0a0aec0cb8101057221aa044c00b1696010c0378001001a01a4599801b00d62b8c3d98565132e32fc5848b3d168a37144d08839133e254465e899d176a32bc32189ff037e02140448ab5239202342e583a903720324311840307fa2144126824f06520dec42d830a811b14ec29c899d176a265c65f82b7068223fc1838bef000d0226000800d00162d2c59e8043168a2ccc0df806f00d2006c0358997197e2c246e2824715c6268441c899d176a27fc1b987530576009c15c88ba80d71ecc59e8b45133a2ed44cb8643001a))) (q (q (ReplayFast.packedGroup 6 0x1b34525826f0f4e0c1414c4007801605740348003001205bc01080070046190410f81630002011400680b7016a1bd400b87f1121e26bc4d689b3136a14e429d88d3116e254441c82191f1e07bc7f9823105da2204458816720c202fc142400f91a622441b682188017000c37a8069001a000400589ff16122ccc59e87c1132e26544d08c3f16f220e40078b450c8200441b98ae300a608645bd8231003203140098f63002900660de83a907f9005619c83d70ddd004e3208307072625d43778c2908661ca2008c6410f82267c4a88997199230fc65f89ff0dea0024566830f00be40bc2a480e916b600441ce830b060e0f5c271809f010614142848c2e80230c3c3e0899516f20d7c1188b9f06c207bc02c8997197e33248178c3f00be19044cf8951197a26746a0854916b60e74185804707ae3044435839707e9003e0018069001a0104003801b24b5002e00186f5001a000400c801d003e0dcc005800f19221f044ca8b791862265c02d8ce11e2232740088013002a23741b6835e804b17642ed82d500e621bc4608027037e18548258d52803f000c03487c1132a30c41e9872d0fde1fc43a685d1054e027409d401d801a00643e0899516f230c44cb88b700d2000c39686f50d261d7c32e871b04f6006c1b98c9119c200747888f130711007656b8c5b1581006e00180690e5a1d7c32e871902fa0a9c03e8709013a00b4865839b193e04ea00cc7bd132a30c468c801780d2000c39685d103420aba00ac6951af1004e56c89d30f8219044cb8995134208cc6448c3f18622de441c85d90bb602b402982e50602004c5ad836d22dd004e3d9835d0069004656d87bd062e3e144ca85db18622de401e400f96522b5c59583170f7a190411989951bce30c45bc801c80172bf4580833d07a6265c4ca89a118622de441c8ad1262e3ce45bd8d3104860f7c28482c305c6002a004c72d19f1001e03480030e5a1d7c32e805722a5000e0018069000e1cf4334800d02c600244d789ad118e234c45b801302de087c007803901820e9470392a7066a0cdc09f80f103ea02f4033400f800602540ae8001008a00244d78013043e40040b7800700d2383c06589b5107233fc469892b135a058c00680b7016a1cf4196801101b206c485d8d05094e003c2118065048a460420e853701fa013a008c247028a086c687802304e218fc3db88dd0022022c4104013800e01a4001809502ba00244d78e0f0196234c463873d005e00e4051801301b208bc011909303ea00a2009c73d00650026001815d001a02dc0038069007e347c68c827100ca174400b4003801a000c5968b4b07a61f044cb8995134230c45bc883919be002456e8ce1193a3c4418b8f1305860b8c00c8b7d001706fc45c80268013000c0348b4b07a61f044cb8cc9000e002459f802f158e0c3c01b925e80131cf48668cf9005a2b1c01b80548007000c32487b10f5e001c034800b002a0dcc0048b450f821b0400b8997132a0dac5bc8179010d002600a800b00061924004800700d2004c3e08997132a22dc6188ce11a321bf42e88017158a3cdc1d28ada802f1cf436084a703ae3af414d401386e6159432886490f6218fc034873d001a343c3e08997132a30fc45b8c3116f2338464e87570dfa003c00989ef1e6e2b6c788822d002e3d22007c6c1001d0056001864900d2001c39e8cf90f82265c664801b168a0054566401b801a001c034873d0012000c67c87c1134220e44ca8b791862265c664805b0016194432487b10036004c68c8ac507a63c442ec8f2707e6364417e401b80d21b048668015005a01e472e80da8017000c324800900d2001c39e800d001627fc5998b4516321f0484984a7132e07d42118cc9129217243f283a3220e0aec8e08acc8017000c003800d0036002c3e083730f6201a439e800d132e265445b8c3119c2346437e84392555002e034873d001a33e43e08997132a3324618800b002b1cf484981f51b26441a005cac109723462001c009000e01a4006800b13fe2ccc3e08997187e3324012801f159a017c00a8003018a2b8a001c565168a1f044ca8b79061e07bc4ce8bb5132e33244ff8031006e2ad41ad8b7d1b3220dc1e8875105ce0b9417e830110da37ec0018100806f1cf436c803380ee05343f283a312c206ec7d94031968a17440188ab506b620dc0cb8509022d00565a28b330f8226545bc830f03de329c4ce8bb513fe1cf458c812d002a00cc7fc8c8d07de119c0688af7072a073c36b83c5006e1ee432c806314d211fc09d40378f6e3b9c0164033968a17440188ab5045e0d6c2b692a080631cf40a1401f804a1f044ca8b7900d2001c39e801f006201a439e81ad19f22b8c13089591a0a1b6410d80930606089407882730322012c25784a10b0500c63e0899516f2265c45b8069000e1cf40178ae304c20dcc18b86d91a1e086c03b83770cb204fc0308b81070100be03480070e7a33e2012c7c1132e332403480070e7a424c36081f5004a2b34014cd9312c100960a2800f003f2c6467c8014801700340058013003e1f044ca8c311a32176c2ec805b0012006c2b287c1134220e44ca8b791862265c6648c3f07a615246c187ef158a1d5c1878d2d07e6364417b83dd03a20a5a00fc7bd132a30c468c87bd001a002c00980070012006c2b280690e7a268441c899516f2) (ReplayFast.packedGroup 3 0x2b5c3e0899518622de48b7836119be08940058adb16fa07bc68c87c1134220e42ec85db06da0092005c75f01d9002632b872d1a46099c02b8a42800f002c0108001008a057403480030e5a1bd40b1800700720c3c004800f02de0e943f880f3135e26b44da827b118e22dc41c811912c23f546c88ecf0a924402007c06900061cb40d280031fba01a2004c00b000e00e4187816300420004022815d001a02dc05a800300d2174412285d90bb600240118641002205bc12583a5001e237c47789af06fe0fec5b282db054604540b440118e5a01f41bb400980d2000c396800d0ebe197400d825b0e361c640b78d870182)) (q (ReplayFast.packedGroup 2 0x1c32b80690e5a0034000800f0012002c01c815d02de0e9403886d900ee47d480f8689097607d421e81771d5e0144461837718623f8a005c00100d2000c3968007001e0024006800b01821b6403b91f50cae1a2421e84bb02ee01441bb85d11f0a2ff4015400b801a32441b9800300d2000457189d315a2) (ReplayFast.packedGroup 0 0x50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115874 : (runProg 6 (evenMask 217) (s2115874,get4 s2115874 0) p2115874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h45 h52 h56 h58 h59 h61 h62 h64 h91 h105 h110 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2115874 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3258 u123 123) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3938,Z858,Z858⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2424⟩,⟨⟨(R u71 Z311 71),Z3445,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4015,Z1022,Z1022⟩,Z1794,Z2579⟩,⟨⟨Z496,Z3644,Z496,Z496⟩,⟨Z1190,Z4117,Z1190,Z1190⟩,(R u7 Z1971 7),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3824,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1451 u61 61),(R (R Z2219 u105 105) u123 123),Z2854⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3318,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3959,Z894,Z894⟩,(R Z1687 u105 105),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3500,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4036,Z1057,Z1057⟩,Z1829,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z557,Z3694,Z557,Z557⟩,⟨(R u121 Z1249 121),(R Z4135 u45 45),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z2016,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3864,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1480 u125 125),Z2262,Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3353,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z948 u91 91),Z3977,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1725,(R u57 Z2490 57)⟩,⟨⟨Z425,Z3550,Z425,Z425⟩,⟨(R u70 Z1095 70),Z4055,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1851,Z2674⟩,⟨⟨Z583,Z3749,Z583,Z583⟩,⟨Z1297,(R Z4154 u56 56),Z1297,Z1297⟩,(R Z2086 u45 45),Z2792⟩,⟨⟨Z761,Z3900,Z761,Z761⟩,(R u126 Z1526 126),(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3412,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,(R Z3997 u45 45),Z986,Z986⟩,Z1754,(R u121 Z2529 121)⟩,⟨⟨Z460,Z3594,Z460,Z460⟩,⟨(R u7 Z1130 7),Z4087,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1920 6),Z2690⟩,⟨⟨Z633,Z3784,Z633,Z633⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2834⟩,⟨⟨(R u65 Z821 65),Z3920,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1552 27),(R Z2404 u45 45),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3263 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3943,Z868,Z868⟩,(R u1 Z1647 1),Z2430⟩,⟨⟨Z315,Z3469,Z315,Z315⟩,⟨Z1034,Z4021,Z1034,Z1034⟩,Z1799,(R Z2588 u122 122)⟩,⟨⟨(R Z521 u91 91),Z3652,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1213 u96 96),Z4122,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1978 7),Z2730⟩,⟨⟨(R u7 Z691 7),Z3835,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1455,Z2250,Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3323,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3963,Z902,Z902⟩,Z1698,Z2468⟩,⟨⟨(R u1 Z383 1),Z3512,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4040,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1836,Z2626⟩,⟨⟨Z563,Z3708,Z563,Z563⟩,⟨(R u121 Z1261 121),Z4140,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2048,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u71 Z729 71),Z3880,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1484 32),Z2266,Z2909⟩⟩,⟨⟨⟨Z163,Z3373,Z163,Z163⟩,⟨Z952,Z3981,Z952,Z952⟩,Z1733,(R u57 Z2499 57)⟩,⟨⟨Z434,Z3568,Z434,Z434⟩,⟨(R u70 Z1102 70),(R Z4059 u56 56),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1880,Z2678⟩,⟨⟨Z607,Z3757,Z607,Z607⟩,⟨Z1303,Z4159,Z1303,Z1303⟩,Z2126,(R u126 Z2797 126)⟩,⟨⟨Z787,Z3904,Z787,Z787⟩,(R u32 Z1536 32),Z2340,Z3096⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3422,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z4001,Z993,Z993⟩,Z1763,Z2541⟩,⟨⟨Z469,Z3613,Z469,Z469⟩,⟨(R u71 Z1146 71),(R Z4104 u45 45),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1925 6),Z2694⟩,⟨⟨(R u6 Z644 6),Z3792,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,Z2183,Z2838⟩,⟨⟨(R u65 Z830 65),Z3924,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1581 u91 91) u96 96),Z2410,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3295,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3947,Z876,Z876⟩,(R u1 Z1656 1),Z2435⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3477,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z4025,Z1041,Z1041⟩,(R (R Z1820 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨Z528,Z3661,Z528,Z528⟩,⟨(R u57 Z1223 57),Z4126,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1994 71),Z2738⟩,⟨⟨(R u7 Z700 7),Z3841,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,Z2254,Z2889⟩⟩,⟨⟨⟨Z88,Z3331,Z88,Z88⟩,⟨(R u27 Z913 27),Z3967,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1707,Z2480⟩,⟨⟨(R u65 Z399 65),Z3521,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),(R Z4044 u56 56),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1841,Z2636⟩,⟨⟨Z569,Z3715,Z569,Z569⟩,⟨Z1277,Z4144,Z1277,Z1277⟩,Z2060,Z2783⟩,⟨⟨Z739,Z3884,Z739,Z739⟩,(R u32 Z1493 32),Z2270,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z189,Z3380,Z189,Z189⟩,⟨(R (R Z973 u28 28) u52 52),Z3987,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1743,(R u57 Z2506 57)⟩,⟨⟨Z443,Z3574,Z443,Z443⟩,⟨(R u7 Z1113 7),Z4079,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1892,Z2682⟩,⟨⟨Z616,Z3762,Z616,Z616⟩,⟨(R Z1318 u122 122),Z4166,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R (R Z2141 u44 44) u58 58),Z2818⟩,⟨⟨(R u1 Z795 1),Z3908,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 (R u27 Z1540 27) 32),Z2382,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3432,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z4005,Z999,Z999⟩,Z1774,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z474,Z3618,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4108,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),Z2698⟩,⟨⟨(R u6 Z651 6),Z3806,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2193 u44 44) u59 59),Z2843⟩,⟨⟨(R u65 Z837 65),Z3928,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1585 u91 91) u96 96),Z2414,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u126 Z3304 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3955,Z884,Z884⟩,(R u65 Z1676 65),Z2450⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3488,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),Z4029,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3670,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4131,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u71 Z2002 71),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3860,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1476 u125 125),Z2258,Z2897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3339,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,(R Z3971 u56 56),Z928,Z928⟩,Z1720,(R Z2485 u110 110)⟩,⟨⟨(R u65 Z411 65),Z3545,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1086 70),Z4051,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1847,Z2643⟩,⟨⟨Z577,Z3721,Z577,Z577⟩,⟨(R (R Z1293 u28 28) u58 58),(R Z4149 u56 56),(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u57 Z2072 57),(R u126 Z2787 126)⟩,⟨⟨(R u32 Z751 32),Z3896,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u126 Z1514 126),Z2274,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3386,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z3993,Z978,Z978⟩,Z1748,(R u121 Z2522 121)⟩,⟨⟨Z453,Z3579,Z453,Z453⟩,⟨(R u7 Z1122 7),Z4083,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1905,Z2686⟩,⟨⟨Z625,Z3776,Z625,Z625⟩,(R u27 Z1334 27),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2823⟩,⟨⟨(R u1 Z804 1),Z3916,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1546 27),Z2390,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3437,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z4009,Z1003,Z1003⟩,Z1780,Z2570⟩,⟨⟨Z481,Z3629,Z481,Z481⟩,⟨Z1163,Z4113,Z1163,Z1163⟩,Z1958,Z2704⟩,⟨⟨(R u70 Z664 70),Z3813,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2203,Z2847⟩,⟨⟨Z849,(R Z3932 u56 56),Z849,Z849⟩,(R u32 (R Z1608 u28 28) 32),Z2419,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3259 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3940,Z860,Z860⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2425⟩,⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4016,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1795,Z2580⟩,⟨⟨Z504,Z3645,Z504,Z504⟩,⟨Z1196,Z4118,Z1196,Z1196⟩,(R u7 Z1973 7),(R Z2726 u61 61)⟩,⟨⟨(R Z682 u110 110),Z3825,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1452 u61 61),(R (R Z2220 u105 105) u123 123),Z2855⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3319,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3960,Z896,Z896⟩,Z1693,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3501,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4037,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1830,Z2621⟩,⟨⟨Z559,Z3696,Z559,Z559⟩,⟨(R u121 Z1251 121),(R (R Z4136 u45 45) u56 56),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2022,Z2753⟩,⟨⟨(R u71 Z723 71),Z3866,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,Z2263,Z2906⟩⟩,⟨⟨⟨Z141,Z3355,Z141,Z141⟩,⟨(R Z949 u91 91),Z3978,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1727,(R u57 Z2493 57)⟩,⟨⟨Z428,Z3563,Z428,Z428⟩,⟨(R u70 Z1097 70),Z4056,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,Z2675⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3752,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1298,Z4155,Z1298,Z1298⟩,Z2117,(R u126 Z2793 126)⟩,⟨⟨Z772,Z3901,Z772,Z772⟩,(R Z1528 u96 96),(R (R Z2326 u110 110) u125 125),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3413,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z987,(R Z3998 u45 45),Z987,Z987⟩,Z1757,(R u121 Z2531 121)⟩,⟨⟨Z463,Z3596,Z463,Z463⟩,⟨(R u71 Z1139 71),Z4089,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1921 6),Z2691⟩,⟨⟨(R u6 Z635 6),Z3786,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2169 u110 110) u122 122),Z2835⟩,⟨⟨(R u65 Z824 65),(R Z3921 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1553 27),(R Z2406 u45 45),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3291 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3944,Z872,Z872⟩,(R u1 Z1650 1),Z2431⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3470,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z4022,Z1035,Z1035⟩,Z1803,(R Z2589 u122 122)⟩,⟨⟨(R Z525 u91 91),Z3653,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1215 u96 96),(R Z4123 u45 45),(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1979,Z2732⟩,⟨⟨(R u7 Z694 7),Z3837,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1457,Z2251,Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3324,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z903 27),Z3964,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1701,Z2469⟩,⟨⟨(R u1 Z386 1),Z3515,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4041,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1837,Z2627⟩,⟨⟨Z565,Z3710,Z565,Z565⟩,⟨(R Z1263 u91 91),Z4141,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z2049,(R (R Z2779 u56 56) u62 62)⟩,⟨⟨(R u71 Z730 71),Z3881,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2267,Z2910⟩⟩,⟨⟨⟨Z164,Z3375,Z164,Z164⟩,⟨Z954,Z3982,Z954,Z954⟩,Z1736,(R u57 Z2502 57)⟩,⟨⟨Z437,Z3569,Z437,Z437⟩,⟨(R u70 Z1103 70),Z4060,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1883,Z2679⟩,⟨⟨Z610,Z3758,Z610,Z610⟩,⟨Z1307,Z4161,Z1307,Z1307⟩,Z2135,Z2802⟩,⟨⟨(R Z789 u96 96),Z3905,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1537 32),Z2342,Z3097⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3424,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4002,Z995,Z995⟩,Z1768,Z2560⟩,⟨⟨Z471,Z3614,Z471,Z471⟩,⟨(R u71 Z1148 71),Z4105,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1935 70),Z2695⟩,⟨⟨(R u6 Z647 6),Z3801,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1416,Z2185,Z2839⟩,⟨⟨(R u65 Z832 65),Z3925,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1582 u91 91) u96 96),Z2411,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3948,Z878,Z878⟩,Z1661,Z2437⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3479,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1043,Z4026,Z1043,Z1043⟩,(R Z1821 u44 44),Z2594⟩,⟨⟨Z532,Z3663,Z532,Z532⟩,⟨(R u57 Z1225 57),Z4127,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1997 71),Z2739⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1466,Z2255,Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3333,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z916 27),Z3968,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1710,(R Z2482 u110 110)⟩,⟨⟨(R u65 Z402 65),Z3522,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1076 6),Z4045,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1842,Z2639⟩,⟨⟨Z574,Z3716,Z574,Z574⟩,⟨Z1286,Z4146,Z1286,Z1286⟩,Z2061,(R u126 Z2784 126)⟩,⟨⟨(R u32 Z745 32),Z3885,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1506 u62 62),Z2271,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z190,Z3382,Z190,Z190⟩,⟨(R (R Z975 u28 28) u52 52),Z3988,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1744,Z2511⟩,⟨⟨Z446,Z3575,Z446,Z446⟩,⟨(R u7 Z1116 7),Z4080,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1895,Z2683⟩,⟨⟨Z618,Z3763,Z618,Z618⟩,(R Z1319 u122 122),(R Z2142 u58 58),Z2819⟩,⟨⟨(R u1 Z798 1),Z3911,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R u27 Z1541 27) 32),Z2387,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3433,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z4006,Z1000,Z1000⟩,Z1775,(R Z2566 u58 58)⟩,⟨⟨(R u27 Z477 27),Z3619,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1155 71),(R Z4109 u56 56),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1947 70),Z2699⟩,⟨⟨(R u6 Z653 6),Z3809,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2194 u44 44) u59 59),Z2844⟩,⟨⟨Z840,Z3929,Z840,Z840⟩,(R u32 Z1589 32),Z2415,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3307,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3956,Z886,Z886⟩,(R u65 Z1679 65),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z368,Z3489,Z368,Z368⟩,⟨(R Z1053 u69 69),Z4031,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1826,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3686,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4132 u45 45),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z2003 71),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3861,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1477 u125 125),Z2259,Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3341,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,(R Z3972 u56 56),Z931,Z931⟩,Z1721,Z2486⟩,⟨⟨(R Z417 u105 105),Z3546,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1089 70),Z4052,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1848,(R Z2644 u123 123)⟩,⟨⟨Z578,Z3722,Z578,Z578⟩,⟨(R Z1294 u58 58),Z4150,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u57 Z2074 57),(R u126 Z2788 126)⟩,⟨⟨Z752,Z3897,Z752,Z752⟩,(R u126 Z1516 126),Z2275,Z3052⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3388,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3994,Z979,Z979⟩,Z1749,(R u121 Z2523 121)⟩,⟨⟨Z454,Z3589,Z454,Z454⟩,⟨(R u7 Z1126 7),Z4084,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1912 6),Z2687⟩,⟨⟨(R Z627 u69 69),Z3778,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1336 27),(R (R Z2165 u105 105) u110 110),Z2824⟩,⟨⟨(R u1 Z806 1),Z3917,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1547 27),Z2392,(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3439,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4010,Z1004,Z1004⟩,Z1784,Z2573⟩,⟨⟨(R u27 Z484 27),Z3632,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u32 Z1168 32),(R Z4114 u45 45),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1965 7),Z2710⟩,⟨⟨(R u70 Z667 70),Z3816,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1442,Z2214,Z2849⟩,⟨⟨Z850,Z3933,Z850,Z850⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2420,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3260 u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3941,Z863,Z863⟩,Z1640,Z2427⟩,⟨⟨(R u71 Z313 71),Z3452,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4018,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1797,Z2583⟩,⟨⟨Z507,Z3647,Z507,Z507⟩,⟨Z1202,(R Z4119 u56 56),Z1202,Z1202⟩,(R u7 Z1976 7),Z2727⟩,⟨⟨Z686,Z3830,Z686,Z686⟩,(R Z1453 u61 61),(R Z2221 u123 123),Z2856⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3320,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,(R Z3961 u45 45),Z898,Z898⟩,Z1695,Z2466⟩,⟨⟨(R u1 Z379 1),Z3505,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4038,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1833,Z2623⟩,⟨⟨Z561,Z3699,Z561,Z561⟩,⟨(R u121 Z1252 121),(R Z4137 u45 45),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z2034 u56 56),Z2759⟩,⟨⟨(R u71 Z726 71),Z3868,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1482 32),Z2264,Z2907⟩⟩,⟨⟨⟨Z161,Z3357,Z161,Z161⟩,⟨(R Z950 u91 91),Z3979,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1730,(R u57 Z2496 57)⟩,⟨⟨Z431,Z3564,Z431,Z431⟩,⟨(R u70 Z1099 70),Z4057,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1874 u5 5) u45 45),Z2676⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3754,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1300,Z4157,Z1300,Z1300⟩,Z2122,(R u126 Z2794 126)⟩,⟨⟨Z778,Z3902,Z778,Z778⟩,Z1534,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3415,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z3999,Z990,Z990⟩,Z1758,(R u121 Z2532 121)⟩,⟨⟨Z466,Z3598,Z466,Z466⟩,⟨(R u71 Z1142 71),Z4102,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1923 6),Z2692⟩,⟨⟨(R u6 Z638 6),Z3787,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2170,Z2836⟩,⟨⟨(R u65 Z826 65),(R Z3922 u45 45),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1575,(R Z2408 u45 45),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3292 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3945,Z873,Z873⟩,(R u1 Z1653 1),Z2432⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3471,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,(R Z4023 u45 45),Z1037,Z1037⟩,Z1806,(R Z2591 u122 122)⟩,⟨⟨(R Z526 u91 91),Z3656,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1216,Z4124,Z1216,Z1216⟩,(R u71 Z1988 71),Z2733⟩,⟨⟨(R u7 Z695 7),Z3839,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1459,Z2252,Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3327,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3965,Z905,Z905⟩,Z1704,Z2470⟩,⟨⟨Z391,Z3517,Z391,Z391⟩,⟨(R u6 Z1071 6),Z4042,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1839,Z2630⟩,⟨⟨Z567,Z3712,Z567,Z567⟩,⟨Z1269,Z4142,Z1269,Z1269⟩,Z2054,(R u126 Z2781 126)⟩,⟨⟨(R u71 Z732 71),Z3882,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2268,Z2911⟩⟩,⟨⟨⟨Z187,Z3376,Z187,Z187⟩,⟨Z957,Z3983,Z957,Z957⟩,Z1741,(R u57 Z2503 57)⟩,⟨⟨Z440,Z3570,Z440,Z440⟩,⟨Z1105,Z4062,Z1105,Z1105⟩,Z1886,Z2680⟩,⟨⟨Z612,Z3759,Z612,Z612⟩,⟨Z1312,(R Z4162 u56 56),Z1312,Z1312⟩,(R (R Z2138 u44 44) u58 58),Z2806⟩,⟨⟨(R Z790 u96 96),Z3906,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1538 32),(R (R Z2353 u45 45) u62 62),Z3098⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3425,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z4003,Z996,Z996⟩,Z1769,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z472,Z3615,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4106,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1938 70),Z2696⟩,⟨⟨(R u6 Z648 6),Z3803,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1417,Z2188,Z2840⟩,⟨⟨(R u65 Z834 65),Z3926,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1583 u91 91) u96 96),Z2412,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u126 Z3301 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3951,Z880,Z880⟩,(R u65 Z1670 65),Z2439⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3483,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1045,Z4027,Z1045,Z1045⟩,(R (R Z1823 u44 44) u52 52),Z2607⟩,⟨⟨Z538,Z3665,Z538,Z538⟩,⟨(R u57 Z1226 57),(R Z4128 u56 56),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1999 71),Z2742⟩,⟨⟨(R u7 Z703 7),Z3858,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,Z2256,Z2894⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3335,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3969,Z921,Z921⟩,Z1715,(R Z2483 u110 110)⟩,⟨⟨(R u65 Z405 65),Z3524,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z4047,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1845,(R Z2641 u123 123)⟩,⟨⟨Z575,Z3718,Z575,Z575⟩,⟨(R (R Z1291 u28 28) u58 58),Z4147,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z2062,Z2785⟩,⟨⟨Z746,Z3886,Z746,Z746⟩,Z1512,Z2272,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3384,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z3991,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1745,(R u121 Z2516 121)⟩,⟨⟨Z450,Z3577,Z450,Z450⟩,⟨(R u7 Z1118 7),(R Z4081 u45 45),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1900 u69 69),Z2684⟩,⟨⟨Z619,Z3773,Z619,Z619⟩,(R Z1320 u122 122),(R (R Z2143 u44 44) u58 58),Z2820⟩,⟨⟨(R u1 Z800 1),Z3912,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1543 32),Z2388,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3434,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,(R Z4007 u56 56),Z1001,Z1001⟩,Z1777,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z478,Z3620,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4110,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1950 70),Z2700⟩,⟨⟨Z656,Z3810,Z656,Z656⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2195 u44 44) u59 59),Z2845⟩,⟨⟨Z845,Z3930,Z845,Z845⟩,(R u32 Z1595 32),Z2416,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3315 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3957,Z889,Z889⟩,(R u65 Z1682 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3491,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1054 u69 69),Z4032,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1827,(R Z2617 u52 52)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3689,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 Z1234 57),(R Z4133 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2004 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3862,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),Z2260,Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3351,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3973,Z937,Z937⟩,Z1722,(R Z2487 u110 110)⟩,⟨⟨Z421,Z3547,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4053,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1849,(R Z2645 u123 123)⟩,⟨⟨Z579,Z3724,Z579,Z579⟩,⟨(R (R Z1295 u28 28) u58 58),Z4152,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u57 Z2078 57),(R u126 Z2790 126)⟩,⟨⟨(R u32 Z755 32),Z3898,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u126 Z1517 126),Z2317,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3390,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z3995,Z980,Z980⟩,Z1751,(R u121 Z2525 121)⟩,⟨⟨Z457,Z3591,Z457,Z457⟩,⟨(R u7 Z1127 7),Z4085,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1915 6),Z2688⟩,⟨⟨(R Z628 u69 69),Z3780,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1339 27),(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z811 1),Z3918,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1549,Z2399,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3441,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z4013,Z1013,Z1013⟩,Z1786,Z2574⟩,⟨⟨(R u27 Z490 27),Z3633,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u32 Z1174 32),Z4115,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1967 7),Z2713⟩,⟨⟨(R u70 Z670 70),Z3817,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1449,(R (R Z2217 u105 105) u123 123),Z2850⟩,⟨⟨Z854,Z3934,Z854,Z854⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2421,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3261 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3942,Z866,Z866⟩,(R u1 Z1644 1),Z2429⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3454,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z4020,Z1032,Z1032⟩,Z1798,Z2586⟩,⟨⟨Z513,Z3651,Z513,Z513⟩,⟨(R Z1210 u96 96),Z4120,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1977 7),Z2729⟩,⟨⟨(R u7 Z688 7),Z3833,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1454 u61 61),(R (R Z2222 u105 105) u123 123),Z2857⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3321,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z900 27),(R Z3962 u45 45),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1696,Z2467⟩,⟨⟨(R u1 Z382 1),Z3509,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),(R Z4039 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1834,Z2624⟩,⟨⟨Z562,Z3707,Z562,Z562⟩,⟨(R u121 Z1260 121),(R Z4139 u45 45),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z2035 u56 56),Z2760⟩,⟨⟨(R u71 Z727 71),Z3875,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1483 32),Z2265,Z2908⟩⟩,⟨⟨⟨Z162,Z3372,Z162,Z162⟩,⟨Z951,Z3980,Z951,Z951⟩,Z1731,(R u57 Z2497 57)⟩,⟨⟨Z433,Z3566,Z433,Z433⟩,⟨(R u70 Z1100 70),Z4058,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1876 u5 5) u45 45),Z2677⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3756,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨Z1301,(R Z4158 u56 56),Z1301,Z1301⟩,Z2124,(R u126 Z2796 126)⟩,⟨⟨(R Z786 u96 96),Z3903,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 (R u27 Z1535 27) 32),(R (R Z2328 u105 105) u125 125),Z3095⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3417,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z4000,Z992,Z992⟩,Z1760,Z2537⟩,⟨⟨Z468,Z3602,Z468,Z468⟩,⟨(R u71 Z1144 71),Z4103,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1924 6),Z2693⟩,⟨⟨(R u6 Z641 6),Z3789,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u27 Z1348 27) u59 59),Z2181,Z2837⟩,⟨⟨(R u65 Z828 65),Z3923,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1576,Z2409,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3293 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3946,Z875,Z875⟩,(R u1 Z1655 1),Z2433⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3472,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z4024,Z1039,Z1039⟩,Z1812,(R Z2592 u122 122)⟩,⟨⟨Z527,Z3658,Z527,Z527⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4125,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u71 Z1993 71),Z2736⟩,⟨⟨(R u7 Z697 7),Z3840,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,Z2253,Z2888⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3328,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z907 27),Z3966,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1705,Z2471⟩,⟨⟨(R u65 Z396 65),Z3519,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z4043,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1840,Z2632⟩,⟨⟨Z568,Z3713,Z568,Z568⟩,⟨Z1275,(R Z4143 u56 56),Z1275,Z1275⟩,Z2059,Z2782⟩,⟨⟨Z735,Z3883,Z735,Z735⟩,(R u32 Z1492 32),Z2269,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z188,Z3378,Z188,Z188⟩,⟨Z963,Z3984,Z963,Z963⟩,Z1742,(R u57 Z2505 57)⟩,⟨⟨Z442,Z3572,Z442,Z442⟩,⟨Z1110,Z4078,Z1110,Z1110⟩,Z1889,Z2681⟩,⟨⟨Z613,Z3760,Z613,Z613⟩,⟨(R Z1317 u122 122),(R Z4164 u56 56),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R (R Z2140 u44 44) u58 58),Z2817⟩,⟨⟨Z792,Z3907,Z792,Z792⟩,(R u32 (R u27 Z1539 27) 32),(R (R Z2354 u45 45) u62 62),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3427,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4004,Z998,Z998⟩,Z1772,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z473,Z3616,Z473,Z473⟩,⟨(R u71 Z1152 71),Z4107,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1941 70),Z2697⟩,⟨⟨(R u6 Z650 6),Z3805,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,(R (R Z2191 u44 44) u59 59),Z2841⟩,⟨⟨(R u65 Z835 65),Z3927,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1584 u96 96),Z2413,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u126 Z3302 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3952,Z882,Z882⟩,(R u65 Z1673 65),Z2444⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3486,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1048,(R Z4028 u56 56),Z1048,Z1048⟩,(R (R Z1824 u44 44) u52 52),Z2613⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3668,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4129,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u71 Z2000 71),Z2745⟩,⟨⟨(R u7 Z704 7),Z3859,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1471,Z2257,Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3337,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3970,Z925,Z925⟩,Z1716,(R Z2484 u110 110)⟩,⟨⟨(R u65 Z408 65),Z3531,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1079,Z4049,Z1079,Z1079⟩,Z1846,(R Z2642 u123 123)⟩,⟨⟨Z576,Z3719,Z576,Z576⟩,⟨(R (R Z1292 u28 28) u58 58),Z4148,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u57 Z2067 57),Z2786⟩,⟨⟨(R u32 Z749 32),Z3895,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1513,Z2273,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3385,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z3992,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨Z451,Z3578,Z451,Z451⟩,⟨(R u7 Z1120 7),Z4082,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1901 u69 69),Z2685⟩,⟨⟨Z622,Z3775,Z622,Z622⟩,(R Z1321 u122 122),Z2158,Z2821⟩,⟨⟨(R u1 Z802 1),Z3915,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1544 32),Z2389,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3436,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,(R Z4008 u56 56),Z1002,Z1002⟩,Z1778,Z2568⟩,⟨⟨(R u27 Z480 27),Z3623,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1158,Z4112,Z1158,Z1158⟩,(R Z1952 u110 110),Z2701⟩,⟨⟨(R u70 Z661 70),Z3811,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1426 u91 91) u96 96),Z2201,Z2846⟩,⟨⟨Z847,(R Z3931 u56 56),Z847,Z847⟩,(R u32 Z1601 32),Z2418,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨Z892,Z3958,Z892,Z892⟩,(R u65 Z1685 65),(R Z2459 u64 64)⟩,⟨⟨(R u1 Z373 1),Z3495,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),Z4034,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1828,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z556,Z3690,Z556,Z556⟩,⟨(R u57 Z1235 57),(R Z4134 u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2011,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3863,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1479 u125 125),Z2261,Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3352,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u91 91),Z3974,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1724,Z2488⟩,⟨⟨Z424,Z3548,Z424,Z424⟩,⟨(R u70 Z1093 70),(R Z4054 u45 45),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1850,(R Z2646 u123 123)⟩,⟨⟨Z580,Z3746,Z580,Z580⟩,⟨Z1296,Z4153,Z1296,Z1296⟩,(R u57 Z2080 57),Z2791⟩,⟨⟨(R u32 Z758 32),Z3899,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u126 Z1525 126),(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3410,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z985,Z3996,Z985,Z985⟩,Z1752,(R u121 Z2528 121)⟩,⟨⟨Z459,Z3593,Z459,Z459⟩,⟨(R u7 Z1129 7),(R Z4086 u56 56),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1918 6),Z2689⟩,⟨⟨(R Z631 u69 69),Z3783,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2167 u105 105) u122 122),Z2833⟩,⟨⟨Z814,Z3919,Z814,Z814⟩,Z1550,Z2401,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3443,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4014,Z1019,Z1019⟩,Z1789,Z2577⟩,⟨⟨(R u27 Z493 27),Z3642,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R Z1186 u56 56),Z4116,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u7 Z1968 7),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3823,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),(R Z2218 u105 105),Z2853⟩,⟨⟨Z856,Z3937,Z856,Z856⟩,(R (R u32 Z1611 32) u64 64),Z2422,Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115874 ok2115874)
