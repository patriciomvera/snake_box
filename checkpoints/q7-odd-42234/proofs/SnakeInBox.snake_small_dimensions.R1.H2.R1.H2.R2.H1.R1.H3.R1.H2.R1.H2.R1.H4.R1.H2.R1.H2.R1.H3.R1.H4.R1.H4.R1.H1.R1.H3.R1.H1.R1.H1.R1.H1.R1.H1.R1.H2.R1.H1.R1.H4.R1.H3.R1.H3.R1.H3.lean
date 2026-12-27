import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506485) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 119860995244116) (lf 125906229469349) (lf 125906229469349)) (lf 125908377182403) (lf 1925315)) (node (node (lf 9961593105864873607174) (lf 3490145) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944578930204834) (lf 120410416439491) (lf 9150634525732254580904)) (node (node (lf 253975) (lf 12080021509) (lf 253975) (lf 253975)) (lf 3959840787) (lf 6107586627) (lf 17248886993)) (node (node (lf 2080595991) (lf 14630469649) (lf 2080595991) (lf 2080595991)) (lf 4094074925) (lf 1008927827197264028) (lf 3482023))) (node (node (node (lf 873787397950718084) (lf 3506497) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 136354475212896) (lf 96218610196643) (lf 96218610196643)) (lf 5302181955) (lf 15906676901)) (node (node (lf 1187977) (lf 3342701) (lf 1187977) (lf 1187977)) (lf 12684992683) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 119309428007061) (lf 15704342533) (lf 119309428007061) (lf 119309428007061)) (lf 103366241058964) (lf 118761551593620) (lf 25233924200)) (node (node (lf 8191210140627843104918) (lf 102264782405656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341855) (lf 69825364451359) (lf 3244303))) (node (node (node (lf 1237127) (lf 3490121) (lf 1237127) (lf 1237127)) (lf 128104447402149) (lf 12101532530700077023240) (lf 16040911047)) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 7449731143) (lf 69826438324327)) (node (node (lf 102814874558611) (lf 12482723847) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 119311307448473) (lf 2089087)) (node (node (lf 2617548835) (lf 125355600674856) (lf 2617548835) (lf 2617548835)) (lf 4094042145) (lf 1144036915530023070) (lf 3195163))) (node (node (node (lf 1286289) (lf 3539285) (lf 1286289) (lf 1286289)) (lf 58827026571307) (lf 8560262138234951729288) (lf 128108608659657)) (node (node (lf 99516339626131) (lf 3408255) (lf 99516339626131) (lf 99516339626131)) (lf 3288719405) (lf 12396576851988690042896) (lf 17114718415)) (node (node (lf 10805813403) (lf 16643981319) (lf 10805813403) (lf 10805813403)) (lf 103366643761306) (lf 122610379350219) (lf 17249067257)) (node (node (lf 29140078338083) (lf 116560715481146) (lf 29140078338083) (lf 29140078338083)) (lf 1630403) (lf 123709890961569) (lf 3424553)))) (node (node (node (node (lf 548883) (lf 3424567) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 128657088397396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125908377247941) (lf 59930430971973)) (node (node (lf 1302663) (lf 3424613) (lf 1302663) (lf 1302663)) (lf 3020251173) (lf 1053955576194228418) (lf 1630363545496281162)) (node (node (lf 86871553228934) (lf 13422362629) (lf 86871553228934) (lf 86871553228934)) (lf 33538661720085) (lf 186922681647172) (lf 1153052362330144944)) (node (node (lf 6375596055) (lf 15301640209) (lf 6375596055) (lf 6375596055)) (lf 103916332548268) (lf 6510338139) (lf 3178761))) (node (node (node (lf 303109) (lf 3457347) (lf 303109) (lf 303109)) (node (lf 1035920284480454790) (lf 136354743648356) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 127007083520195) (lf 1062977070777794724)) (node (node (lf 1204243) (lf 3309935) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 15906480325) (lf 7315742797)) (node (node (lf 7969822190145161576596) (lf 17046683653) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 170428463464470) (lf 5570617367) (lf 136904835801273)) (node (node (lf 6509830175) (lf 123155503644696) (lf 6509830175) (lf 6509830175)) (lf 69823216705583) (lf 123710025195727) (lf 3490067))) (node (node (node (lf 40134926082057) (lf 3244363) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289445) (lf 110514274869385) (lf 66527500755045)) (node (node (lf 46730922074131) (lf 3539321) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 14966989007) (lf 69826438324271)) (node (node (lf 120407194820755) (lf 14227767303) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 136904298930329) (lf 210015244501054)) (node (node (lf 3422871587) (lf 139649252048936) (lf 3422871587) (lf 3422871587)) (lf 1441185969645944864) (lf 193520556818464) (lf 3211553))) (node (node (node (lf 1417349) (lf 3473751) (lf 1417349) (lf 1417349)) (lf 10994520702001000833058) (lf 58829979623499) (lf 136904835915977)) (node (node (lf 117108525703317) (lf 3539327) (lf 117108525703317) (lf 117108525703317)) (lf 11879702701) (lf 15101206735) (lf 140203773485231)) (node (node (lf 10805813397) (lf 10200743953) (lf 10805813397) (lf 10805813397)) (lf 4094124077) (lf 122060556427466) (lf 141304291852512)) (node (node (lf 55528894308389) (lf 126456320278586) (lf 55528894308389) (lf 55528894308389)) (lf 55530236715075) (lf 8302034753247350751392) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 125358956118106) (lf 56627600613411) (lf 56627600613411)) (lf 8412670172895966150788) (lf 1603340847951945764)) (node (node (lf 1695903) (lf 3408231) (lf 1695903) (lf 1695903)) (lf 4094042157) (lf 7315497035) (lf 16040960235)) (node (node (lf 18143619751945) (lf 14630469637) (lf 18143619751945) (lf 18143619751945)) (lf 1387141674136010772) (lf 186922681532436) (lf 1153051262549885104)) (node (node (lf 12819112095) (lf 15704342545) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 8523620447) (lf 3178765))) (node (node (node (lf 1351813) (lf 3227973) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 139653412798566) (lf 22542605918217) (lf 22542605918217)) (lf 1035941177349128326) (lf 61029808136231)) (node (node (lf 5570207763) (lf 3391859) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 5436465227) (lf 13429720636300764741676)) (node (node (lf 1269787) (lf 1105937) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 188022797254678) (lf 136904768684216)) (node (node (lf 87046200935750735069642768) (lf 136349643374616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866527) (lf 140202833862815) (lf 3277077))) (node (node (node (lf 6198790635083801870468) (lf 3244369) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128105521225897) (lf 128107132035269) (lf 66527500754985)) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 16040714443) (lf 13503584176538449985582)) (node (node (lf 981871590655615122) (lf 15033171975) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834533905444192282) (lf 1117015867454554264) (lf 141304358887615)) (node (node (lf 11476967587) (lf 119858847760436) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 123710025212121) (lf 3178789))) (node (node (node (lf 1679533) (lf 3391835) (lf 1679533) (lf 1679533)) (lf 102815948431523) (lf 12175256455500821782594) (lf 15638241481)) (node (node (lf 7822122132367603810436) (lf 1106053) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 434227) (lf 8265082710607389065360) (lf 16040960233)) (node (node (lf 14832345237) (lf 12080021521) (lf 14832345237) (lf 14832345237)) (lf 4094124085) (lf 122060489179290) (lf 3219847)) (node (node (lf 88255274414894044227608580) (lf 116561655005256) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 46734412161093) (lf 9445746396616225063072) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 139652607492186) (lf 56628003266595) (lf 56628003266595)) (lf 56629748359235) (lf 15906709733)) (node (node (lf 139273) (lf 3539303) (lf 139273) (lf 139273)) (lf 7315365933) (lf 14027432139) (lf 16040943819)) (node (node (lf 1261025489527685128) (lf 15301640197) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103915996881045) (lf 121510330671253) (lf 25233924200)) (node (node (lf 14966579355) (lf 17046683665) (lf 14966579355) (lf 14966579355)) (lf 516143) (lf 6376087631) (lf 3293453))) (node (node (node (lf 188423) (lf 3375433) (lf 188423) (lf 188423)) (lf 10920940892388331929636) (lf 44535120453641) (lf 13208364209916567142438)) (node (node (lf 3422773267) (lf 3539315) (lf 3422773267) (lf 3422773267)) (lf 4228259887) (lf 5302214727) (lf 15906676941)) (node (node (lf 50031738707987) (lf 11274616839) (lf 50031738707987) (lf 50031738707987)) (lf 101716906541208) (lf 123709622493385) (lf 3113020)) (node (node (lf 1008894837821505680) (lf 109962437656616) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139650795946142) (lf 1008928926708908190) (lf 3473689))) (node (node (node (lf 368657) (lf 3391829) (lf 368657) (lf 368657)) (lf 8560118005452542083208) (lf 128107668971721) (lf 57731139051561)) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 8781650092566125297862) (lf 16040943791)) (node (node (lf 4093878299) (lf 15435874311) (lf 4093878299) (lf 4093878299)) (lf 105015911211163) (lf 52232909905947) (lf 140754603065534)) (node (node (lf 1400995) (lf 128654940913716) (lf 1400995) (lf 1400995)) (lf 13356277955) (lf 123710025179297) (lf 3162407))) (node (node (node (lf 647185) (lf 3342687) (lf 647185) (lf 647185)) (lf 129205167055019) (lf 129206509478091) (lf 16712016073)) (node (node (lf 2080579607) (lf 10200743941) (lf 2080579607) (lf 2080579607)) (lf 483379) (lf 5704933395) (lf 16040927441)) (node (node (lf 2214846491) (lf 13422362641) (lf 2214846491) (lf 2214846491)) (lf 4094074909) (lf 121510733455565) (lf 3326211)) (node (node (lf 125905692565667) (lf 126457259802696) (lf 125905692565667) (lf 125905692565667)) (lf 97926090784102505085681668) (lf 1876131) (lf 3375413))))) (node (node (node (node (node (lf 286727) (lf 3522869) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 123159530176596) (lf 125906229502117) (lf 125906229502117)) (lf 117111747322053) (lf 1925283)) (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (lf 1053944579064422562) (lf 129207314800843) (lf 1925227)) (node (node (lf 87421443301523) (lf 12080685108) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 6107586579) (lf 17248886961)) (node (node (lf 4228112411) (lf 14630920282) (lf 4228112411) (lf 4228112411)) (lf 4094074909) (lf 995415378645057692) (lf 3514795))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 139653010145376) (lf 127004935774371) (lf 127004935774371)) (lf 6912794691) (lf 15369543845)) (node (node (lf 1319057) (lf 3162479) (lf 1319057) (lf 1319057)) (lf 15906218155) (lf 14832771277) (lf 1941613)) (node (node (lf 101715631349897) (lf 15704563818) (lf 101715631349897) (lf 101715631349897)) (lf 846777897163456660) (lf 120960574849172) (lf 141303956185305)) (node (node (lf 1318945) (lf 109961363914776) (lf 1318945) (lf 1318945)) (lf 4228341807) (lf 8523604047) (lf 3260687))) (node (node (node (lf 1368199) (lf 3539273) (lf 1368199) (lf 1368199)) (lf 101716705222823) (lf 12101532530700077006856) (lf 16040911015)) (node (node (lf 84672462880915) (lf 3449251) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 7449862223) (lf 61030076833871)) (node (node (lf 120407060603027) (lf 12483354682) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399003) (lf 136903762026649) (lf 69826438225983)) (node (node (lf 2885984291) (lf 126455112319016) (lf 2885984291) (lf 2885984291)) (lf 1441185969645944864) (lf 1843297) (lf 3244315))) (node (node (node (lf 1417361) (lf 3359063) (lf 1417361) (lf 1417361)) (lf 58827831877675) (lf 8560262142083443769480) (lf 16712016103)) (node (node (lf 117108525670547) (lf 3441023) (lf 117108525670547) (lf 117108525670547)) (lf 3288719401) (lf 12396644407632502292496) (lf 17114718383)) (node (node (lf 10537361557) (lf 16644104312) (lf 10537361557) (lf 10537361557)) (lf 104466155389082) (lf 122610379350171) (lf 141304358969569)) (node (node (lf 55528894275619) (lf 119859250413626) (lf 55528894275619) (lf 55528894275619)) (lf 1663171) (lf 123709890896033) (lf 3457321)))) (node (node (node (node (lf 548899) (lf 3473719) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 136353669906516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7822338331541218279556) (lf 59930430971941)) (node (node (lf 1433735) (lf 3457381) (lf 1433735) (lf 1433735)) (lf 4094009387) (lf 1679437) (lf 1630363545496281130)) (node (node (lf 1253401) (lf 13422862408) (lf 1253401) (lf 1253401)) (lf 1387141674136125476) (lf 186922681647124) (lf 1071986469257216176)) (node (node (lf 6375858207) (lf 15302008932) (lf 6375858207) (lf 6375858207)) (lf 103916332548252) (lf 53332690034767) (lf 3211529))) (node (node (node (lf 565253) (lf 3490115) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 139653278580836) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 127007486189767) (lf 1892455)) (node (node (lf 1543675923) (lf 3342703) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 15906611405) (lf 7315742765)) (node (node (lf 7969822186296669536392) (lf 17046741118) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 170427658059798) (lf 6375923735) (lf 140754200363224)) (node (node (lf 2214830105) (lf 125354526933016) (lf 2214830105) (lf 2214830105)) (lf 69823216705567) (lf 140202833862875) (lf 3178773))) (node (node (node (lf 79790579942186610048679940) (lf 3342667) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160357) (lf 119311039013063) (lf 57731273498697)) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 16040730831) (lf 69826438291535)) (node (node (lf 120409073901723) (lf 14228185172) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051482) (lf 136903761928345) (lf 1720444884026638398)) (node (node (lf 3422904355) (lf 102266661453876) (lf 3422904355) (lf 3422904355)) (lf 175926021586976) (lf 1585320401457250336) (lf 3244321))) (node (node (node (lf 1679493) (lf 3490135) (lf 1679493) (lf 1679493)) (lf 10994736874783114616866) (lf 58829174300739) (lf 136904835915945)) (node (node (lf 117110136316053) (lf 57349) (lf 117110136316053) (lf 117110136316053)) (lf 11879702697) (lf 14027432137) (lf 140203773452495)) (node (node (lf 12684894365) (lf 10201735192) (lf 12684894365) (lf 12684894365)) (lf 499771) (lf 122060556427418) (lf 3162371)) (node (node (lf 55528894341157) (lf 128655343566906) (lf 55528894341157) (lf 55528894341157)) (lf 46734412128323) (lf 9445746397716005191840) (lf 3260715)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 3154452519) (lf 126458467762266) (lf 3154452519) (lf 3154452519)) (lf 8412670172896167501956) (lf 1603338648727093284)) (node (node (lf 1695919) (lf 3424615) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 5436448837) (lf 15906726091)) (node (node (lf 10330320810210796666888) (lf 14630821978) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916265447589) (lf 121510599237829) (lf 679987)) (node (node (lf 14966595743) (lf 15704662122) (lf 14966595743) (lf 14966595743)) (lf 516155) (lf 6510338079) (lf 3195149))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 57727649128487) (lf 136355146301546) (lf 57727649128487) (lf 57727649128487)) (lf 1646665) (lf 1612349146718330950)) (node (node (lf 1812127763) (lf 3424627) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 5436465223) (lf 15906726117)) (node (node (lf 32437673631771) (lf 1187975) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280873) (lf 188021991850006) (lf 1153058409375531192)) (node (node (lf 123705863954585) (lf 139648178307096) (lf 123705863954585) (lf 123705863954585)) (lf 105015844126878) (lf 140202699612367) (lf 3375385))) (node (node (node (lf 7379382255801213173892) (lf 3260753) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6789194545579406164104) (lf 114912455598217) (lf 57731273269289)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 14966972615) (lf 16040943847)) (node (node (lf 1286173) (lf 15033491552) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 1117012018828214424) (lf 141304358756543)) (node (node (lf 1351843) (lf 123157382692916) (lf 1351843) (lf 1351843)) (lf 5570601027) (lf 141302345490653) (lf 3195173))) (node (node (node (lf 918828892453732484) (lf 3440987) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204227498147) (lf 12175328513094859710530) (lf 15638241449)) (node (node (lf 7822230220957683957892) (lf 1187845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959857203) (lf 696403) (lf 17248936173)) (node (node (lf 14832607389) (lf 12080783412) (lf 14832607389) (lf 14832607389)) (lf 4094124077) (lf 123709890978005) (lf 3227907)) (node (node (lf 95119098552483) (lf 119860189937736) (lf 95119098552483) (lf 95119098552483)) (lf 55530505183301) (lf 1892581) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 6912532515) (lf 125359358771296) (lf 6912532515) (lf 6912532515)) (lf 5302198343) (lf 15638241477)) (node (node (lf 270353) (lf 3359083) (lf 270353) (lf 270353)) (lf 90673421238059478307651620) (lf 13758980293) (lf 16040943787)) (node (node (lf 1261025489527668744) (lf 15301910628) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103366442524836) (lf 120960776315076) (lf 25233924200)) (node (node (lf 12819095703) (lf 17046839422) (lf 12819095703) (lf 12819095703)) (lf 516127) (lf 8523604059) (lf 3326221))) (node (node (node (lf 319495) (lf 3408201) (lf 319495) (lf 319495)) (lf 10920940888539839889416) (lf 12101532530700077023300) (lf 1612349146650951718)) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 6375989323) (lf 15906676909)) (node (node (lf 10404224882845128286226) (lf 11275395112) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136351858458792) (lf 136904298930389) (lf 25502253116)) (node (node (lf 1008894837821472912) (lf 116559507521576) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1144019321196232862) (lf 1144037465621479582) (lf 3490073))) (node (node (node (lf 630801) (lf 3424597) (lf 630801) (lf 630801)) (lf 8560118009301034123400) (lf 8560262142083443769540) (lf 66527500509225)) (node (node (lf 83418980840616371454885892) (lf 3539325) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040583343) (lf 1712209) (lf 17114718439)) (node (node (lf 2214830101) (lf 15436144742) (lf 2214830101) (lf 2214830101)) (lf 104466222637226) (lf 1558297154224275530) (lf 140754602934462)) (node (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (lf 13624713411) (lf 141302345490641) (lf 3227943))) (node (node (node (lf 647175) (lf 3375457) (lf 647175) (lf 647175)) (lf 129205167022243) (lf 120410282221763) (lf 16712016041)) (node (node (lf 2080579607) (lf 10201636888) (lf 2080579607) (lf 2080579607)) (lf 417827) (lf 745555) (lf 17248936145)) (node (node (lf 2214846487) (lf 13422960712) (lf 2214846487) (lf 2214846487)) (lf 499765) (lf 121510733455517) (lf 3350935)) (node (node (lf 125906229436579) (lf 128656283091016) (lf 125906229436579) (lf 125906229436579)) (lf 97926681079912863791333380) (lf 1925351) (lf 3391797))))) (node (node (node (node (node (lf 548871) (lf 3359031) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 125358553464916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907840344261) (lf 1053968771944300706)) (node (node (lf 1433745) (lf 3375461) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 129207314768067) (lf 61030211084363)) (node (node (lf 83573018345606) (lf 12482723845) (lf 83573018345606) (lf 83573018345606)) (lf 33538661834773) (lf 1744981) (lf 15638077617)) (node (node (lf 6375596059) (lf 15033171985) (lf 6375596059) (lf 6375596059)) (lf 103916399665325) (lf 1008927826794610844) (lf 3547567))) (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 126459138850916) (lf 127005338443943) (lf 127005338443943)) (lf 6912860231) (lf 128108474179749)) (node (node (lf 1450129) (lf 3244399) (lf 1450129) (lf 1450129)) (lf 11879686309) (lf 15906513101) (lf 7315742821)) (node (node (lf 6789122479188201341064) (lf 16643981317) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3422871575) (lf 990910679573102740) (lf 141303956185273)) (node (node (lf 2214846489) (lf 116558433779736) (lf 2214846489) (lf 2214846489)) (lf 4228341791) (lf 8523603999) (lf 3293455))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (lf 101716168335497) (lf 114912455614661) (lf 1071984270166769830)) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 14027448523) (lf 61030076833839)) (node (node (lf 120409073885339) (lf 13422362631) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487963) (lf 136904298930377) (lf 210015244632158)) (node (node (lf 3422855203) (lf 128654135607336) (lf 3422855203) (lf 3422855203)) (lf 175926021685296) (lf 53332689952801) (lf 3277083))) (node (node (node (lf 1679505) (lf 3408215) (lf 1679505) (lf 1679505)) (lf 58827831894059) (lf 8560262142083443753096) (lf 15638257865)) (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (lf 3288703017) (lf 123709085573321) (lf 140203773485287)) (node (node (lf 12684861595) (lf 17046683655) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 121510733373595) (lf 17249067233)) (node (node (lf 29140078370853) (lf 123157785346106) (lf 29140078370853) (lf 29140078370853)) (lf 1613893) (lf 141302345474209) (lf 3162411)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506487) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 8412634141899923931268) (lf 59930162274341)) (node (node (lf 1695879) (lf 3506533) (lf 1695879) (lf 1695879)) (lf 7315234859) (lf 5436448843) (lf 1630362445917274154)) (node (node (lf 18143619768341) (lf 14227767301) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136125460) (lf 1531270608053633044) (lf 1153052362329948336)) (node (node (lf 10805829787) (lf 15435874321) (lf 10805829787) (lf 10805829787)) (lf 103916332482716) (lf 69825498701915) (lf 3227913))) (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 128658296356966) (lf 1384489) (lf 1384489)) (lf 927851487757353094) (lf 61029942616135)) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 8707854109071898132676) (lf 7315693645)) (node (node (lf 7969822190145161576584) (lf 139271) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 170428463366166) (lf 188022797254726) (lf 140754200363192)) (node (node (lf 6509830173) (lf 126454038577176) (lf 6509830173) (lf 6509830173)) (lf 8523341855) (lf 123710025195679) (lf 3195157))) (node (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447385737) (lf 119310502125705) (lf 57731273498665)) (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 13893198023) (lf 69826438291503)) (node (node (lf 120409073868947) (lf 14630469639) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455803985946) (lf 1117015867454554312) (lf 1720444884026638398)) (node (node (lf 10699336765825203077155) (lf 109963242962996) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 175925887369248) (lf 1585320401457250336) (lf 3277089))) (node (node (node (lf 1417373) (lf 3539287) (lf 1417373) (lf 1417373)) (lf 102816082665643) (lf 58829979639883) (lf 128108608430249)) (node (node (lf 117110136348821) (lf 1105925) (lf 117110136348821) (lf 117110136348821)) (lf 11879686313) (lf 15101206733) (lf 140203773452463)) (node (node (lf 14832378013) (lf 11274616849) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 999920078253801626) (lf 3187075)) (node (node (lf 88253503491431971867082756) (lf 136351925076026) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55530505150531) (lf 9445746397716005126304) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 128657491050586) (lf 56628003282983) (lf 56628003282983)) (lf 1630279) (lf 1603340847750348836)) (node (node (lf 927837191354318982) (lf 3457383) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094009381) (lf 7315529805) (lf 15906726059)) (node (node (lf 1261025489527685140) (lf 15033171973) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103916265447573) (lf 121510599237781) (lf 24830951474)) (node (node (lf 10671579287) (lf 16643981329) (lf 10671579287) (lf 10671579287)) (lf 4228341807) (lf 69825498701903) (lf 3244301))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 139653681234026) (lf 26940786647049) (lf 26940786647049)) (lf 44535120453701) (lf 1612349146718330918)) (node (node (lf 3422740499) (lf 3473779) (lf 3422740499) (lf 3422740499)) (lf 3288719403) (lf 6376005711) (lf 15906726093)) (node (node (lf 50031738724379) (lf 10200743943) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280857) (lf 188022797156374) (lf 3113068)) (node (node (lf 123705863938201) (lf 98967321215016) (lf 123705863938201) (lf 123705863938201)) (lf 139650796044462) (lf 140202699612319) (lf 3408153))) (node (node (node (lf 7379454313395251101828) (lf 3342673) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034123428) (lf 128107668906181) (lf 66527500738633)) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 16040714439) (lf 17114718443)) (node (node (lf 2214830107) (lf 15301640199) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 1117015867454455960) (lf 140203773386943)) (node (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (lf 5033746499) (lf 123710025179345) (lf 3227941))) (node (node (node (lf 253969) (lf 3490139) (lf 253969) (lf 253969)) (lf 129205167038635) (lf 12175328519692063703115) (lf 136904835899593)) (node (node (lf 7822230220957885309060) (lf 1089553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187619) (lf 6107603027) (lf 16040960209)) (node (node (lf 8117414157133615939732) (lf 12482723857) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124061) (lf 123709890977997) (lf 3260675)) (node (node (lf 99517145063587) (lf 123158724870216) (lf 99517145063587) (lf 99517145063587)) (lf 55531042054213) (lf 1925349) (lf 3244337)))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 126458870415456) (lf 6912598055) (lf 6912598055)) (lf 56630151028807) (lf 15638241445)) (node (node (lf 401425) (lf 3391851) (lf 401425) (lf 401425)) (lf 11879686315) (lf 14832738507) (lf 131407411765419)) (node (node (lf 88520954912905) (lf 15435874309) (lf 88520954912905) (lf 88520954912905)) (lf 103366442524820) (lf 990910679573102740) (lf 3080313)) (node (node (lf 14966579351) (lf 92369177608216) (lf 14966579351) (lf 14966579351)) (lf 1040447) (lf 6376087583) (lf 3162383))) (node (node (node (lf 581639) (lf 3424585) (lf 581639) (lf 581639)) (lf 10920940892388331929608) (lf 12101424440460528091144) (lf 15638257863)) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 7449731147) (lf 1067481769849749676)) (node (node (lf 10404368998033204142098) (lf 12080021511) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136351858458776) (lf 123709622493337) (lf 25502253116)) (node (node (lf 1008894837687255184) (lf 119858042454056) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228358177) (lf 9371954918371161129118) (lf 3522841))) (node (node (node (lf 368669) (lf 3473749) (lf 368669) (lf 368669)) (lf 8560118009301034107016) (lf 7969930299079227113608) (lf 15638257893)) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 53331750412361) (lf 16040911055)) (node (node (lf 4093911069) (lf 15704342535) (lf 4093911069) (lf 4093911069)) (lf 104466222637210) (lf 1558297154224275482) (lf 1153061708313116862)) (node (node (lf 29139809902627) (lf 139650057355316) (lf 29139809902627) (lf 29139809902627)) (lf 1614019) (lf 123709890961617) (lf 3309863))) (node (node (node (lf 385055) (lf 3408225) (lf 385055) (lf 385055)) (lf 837765199746654370) (lf 129206375243971) (lf 15638012073)) (node (node (lf 204823) (lf 11274616837) (lf 204823) (lf 204823)) (lf 417811) (lf 680003) (lf 17248919785)) (node (node (lf 4228128799) (lf 14227767313) (lf 4228128799) (lf 4228128799)) (lf 499757) (lf 123709890928845) (lf 3416479)) (node (node (lf 99517413531813) (lf 136352864600136) (lf 99517413531813) (lf 99517413531813)) (lf 117111478853827) (lf 1892547) (lf 3424565))))) (node (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 126458065109076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377215173) (lf 1876069)) (node (node (lf 1695889) (lf 3391845) (lf 1695889) (lf 1695889)) (lf 3288703019) (lf 981897982156300482) (lf 61030211084331)) (node (node (lf 86871620378758) (lf 12483338298) (lf 86871620378758) (lf 86871620378758)) (lf 29140480991253) (lf 46734814781461) (lf 1153052362330144976)) (node (node (lf 4228112407) (lf 15033573472) (lf 4228112407) (lf 4228112407)) (lf 103916399665309) (lf 1826911) (lf 3383707))) (node (node (node (lf 172037) (lf 3391811) (lf 172037) (lf 172037)) (node (lf 783718705347707014) (lf 128658162139236) (lf 783718705347707014) (lf 783718705347707014)) (lf 98531217785703672605851654) (lf 130307497435301)) (node (node (lf 1712273) (lf 3285391) (lf 1712273) (lf 1712273)) (lf 12685025453) (lf 14832738501) (lf 59930565189677)) (node (node (lf 7969714099905612644488) (lf 16644087928) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 170428463464486) (lf 6376022039) (lf 141303956054201)) (node (node (lf 53328528793625) (lf 119856968712216) (lf 53328528793625) (lf 53328528793625)) (lf 8523341883) (lf 105785658228184424664121374) (lf 3326223))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (lf 101716705222821) (lf 128106595147973) (lf 1908841)) (node (node (lf 29138736029715) (lf 3506553) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 14027448519) (lf 69826438324303)) (node (node (lf 102815008776339) (lf 13422878792) (lf 102815008776339) (lf 102815008776339)) (lf 94902964506261946789871642) (lf 123709622395033) (lf 210015244632126)) (node (node (lf 2886000675) (lf 136350717116456) (lf 2886000675) (lf 2886000675)) (lf 175926021685280) (lf 193520556818512) (lf 3178785))) (node (node (node (lf 1286277) (lf 3424599) (lf 1286277) (lf 1286277)) (lf 58827831861283) (lf 1663051) (lf 15638257833)) (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (lf 11215841098488869093392) (lf 14027448521) (lf 140203773485263)) (node (node (lf 14832345243) (lf 17046757502) (lf 14832345243) (lf 14832345243)) (lf 4094124085) (lf 122610245001371) (lf 17249018081)) (node (node (lf 55528357437477) (lf 125356808634426) (lf 55528357437477) (lf 55528357437477)) (lf 46734143692867) (lf 9445746397716005191888) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 2751782947) (lf 123159932829786) (lf 2751782947) (lf 2751782947)) (lf 8412670170696942895236) (lf 1603340847951945796)) (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (lf 3288703013) (lf 5167996997) (lf 1630363545428901930)) (node (node (lf 18143619768329) (lf 14228168788) (lf 18143619768329) (lf 18143619768329)) (lf 1387137825643986964) (lf 1531270608053633044) (lf 1153052362061512880)) (node (node (lf 10805829783) (lf 15436226662) (lf 10805829783) (lf 10805829783)) (lf 103915929829532) (lf 6510338127) (lf 3260681))) (node (node (node (lf 1220741) (lf 3195205) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 136354877866086) (lf 26940786663461) (lf 26940786663461)) (lf 1035937878814244998) (lf 61029942616103)) (node (node (lf 3422724115) (lf 3359091) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 1695823) (lf 7315693613)) (node (node (lf 7969822190145161560200) (lf 1187847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1396149972701069334) (lf 1540282755110715414) (lf 140754200232120)) (node (node (lf 6509830169) (lf 128653061865496) (lf 6509830169) (lf 6509830169)) (lf 140200551866543) (lf 140202833862863) (lf 3227925))) (node (node (node (lf 110512261243017) (lf 3211601) (lf 110512261243017) (lf 110512261243017)) (lf 101716705222793) (lf 119311039013061) (lf 66527500755017)) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 14966972619) (lf 13503516619794991923246)) (node (node (lf 837756402579759250) (lf 14630838362) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 1008925627771322520) (lf 141304358887647)) (node (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 4765294659) (lf 193520556703776) (lf 3457315))) (node (node (node (lf 1679517) (lf 3359067) (lf 1679517) (lf 1679517)) (lf 129204361732267) (lf 58829979607107) (lf 16712016101)) (node (node (lf 6641530511650192507012) (lf 1089543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 797232803100295312) (lf 15101206729) (lf 9372022478413690945710)) (node (node (lf 12684861589) (lf 11275477032) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 120960977551514) (lf 3195139)) (node (node (lf 88255274378863047984037892) (lf 139650460008506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042021443) (lf 9445746397715736690848) (lf 3440941)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 136354072559706) (lf 6912548903) (lf 6912548903)) (lf 4899528771) (lf 13134568226422339960868)) (node (node (lf 1187857) (lf 3506535) (lf 1187857) (lf 1187857)) (lf 7315234853) (lf 7315497029) (lf 130307900137643)) (node (node (lf 1261021641035644936) (lf 15033475168) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101716973625493) (lf 119311307415701) (lf 2039929)) (node (node (lf 12819095707) (lf 16644186232) (lf 12819095707) (lf 12819095707)) (lf 8523341883) (lf 69825498701855) (lf 3260685))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 139654620758136) (lf 57727649128485) (lf 57727649128485)) (lf 40136939708425) (lf 1612345848116068390)) (node (node (lf 5570224147) (lf 3506547) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 7449747535) (lf 15906726061)) (node (node (lf 50031738740763) (lf 10201653272) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 1540282755110715414) (lf 25502253116)) (node (node (lf 725166411895472272) (lf 102265856147496) (lf 725166411895472272) (lf 725166411895472272)) (lf 139650796044446) (lf 1144037465621479630) (lf 3424537))) (node (node (node (lf 237585) (lf 3375445) (lf 237585) (lf 237585)) (lf 8560081976655523119240) (lf 128106595131529) (lf 66527500738601)) (node (node (lf 83417800140907063963435012) (lf 3473789) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 16040845519) (lf 16040943823)) (node (node (lf 1946378261) (lf 15301927012) (lf 1946378261) (lf 1946378261)) (lf 103916399583387) (lf 1794139) (lf 140754603065566)) (node (node (lf 1368227) (lf 126455917625396) (lf 1368227) (lf 1368227)) (lf 11880072519325024026691) (lf 141302345490649) (lf 3309861))) (node (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (lf 102816082649251) (lf 120410416455883) (lf 136904835899561)) (node (node (lf 1237015) (lf 1187973) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 5704933443) (lf 17248936169)) (node (node (lf 1302559) (lf 12483436602) (lf 1302559) (lf 1302559)) (lf 4094074925) (lf 123709890977949) (lf 3293443)) (node (node (lf 99517413499043) (lf 125357748158536) (lf 99517413499043) (lf 99517413499043)) (lf 55531042086981) (lf 1876163) (lf 3309873)))) (node (node (node (node (lf 1597603) (lf 3440961) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 128657893703776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6912811079) (lf 15906676933)) (node (node (lf 663569) (lf 3457387) (lf 663569) (lf 663569)) (lf 11611234469) (lf 15906480331) (lf 15772246187)) (node (node (lf 119307280490633) (lf 15436128358) (lf 119307280490633) (lf 119307280490633)) (lf 101167217803412) (lf 120960776315028) (lf 25233924200)) (node (node (lf 14966841503) (lf 98966247473176) (lf 14966841503) (lf 14966841503)) (lf 8523341871) (lf 69825364451407) (lf 3211535))) (node (node (node (lf 1122439) (lf 3457353) (lf 1122439) (lf 1122439)) (lf 10920940892388331913224) (lf 12101532526851584983048) (lf 15638257831)) (node (node (lf 10403094675) (lf 3408249) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 6375989319) (lf 1957999)) (node (node (lf 120407194837147) (lf 12080701492) (lf 120407194837147) (lf 120407194837147)) (lf 136351858360472) (lf 136903762026697) (lf 25502253116)) (node (node (lf 1335331) (lf 123156577386536) (lf 1335331) (lf 1335331)) (lf 4228259873) (lf 1144037465621381278) (lf 3162395))) (node (node (node (lf 9887797121271134814212) (lf 3490133) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1400875) (lf 8560226109437932765320) (lf 136904835916005)) (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 53331750395977) (lf 16040911023)) (node (node (lf 4093878293) (lf 15704580202) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 1558295504352788506) (lf 140203706269886)) (node (node (lf 55528088969251) (lf 109963645616186) (lf 55528088969251) (lf 55528088969251)) (lf 13624729795) (lf 141302345474265) (lf 3408169))) (node (node (node (lf 647199) (lf 3440993) (lf 647199) (lf 647199)) (lf 1053937981860438178) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 188435) (lf 11275378728) (lf 188435) (lf 188435)) (lf 3959840803) (lf 679955) (lf 15906709713)) (node (node (lf 6375612447) (lf 14228267092) (lf 6375612447) (lf 6375612447)) (lf 499741) (lf 123709890928797) (lf 3449251)) (node (node (lf 125905692598437) (lf 139651399532616) (lf 125905692598437) (lf 125905692598437)) (lf 125907840311491) (lf 1892515) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f961bd8be397a21ce25f0ca3f11812f7e2798bdd81a6142a5edc65507ea183a5ecc76513352f5e2b48982954b2b9c307476d92f6193c552898e8ed71db43b54bd5883e14b25e9c8c715d2142a5e8c8d5179f1dfc460871c979b0dec39c4bcb81a60c325e4c45f12f52f1e1fa860f178b2b942844bc381021b3c3d288771151098e13182670aba156c09a813908de11a452c4bc18ffe1842422c8cb10890e2e1ed849b08210e261c5806d07112efe39c8bbd919e1e1c46e8a48969b13b45a64bbb894e102a5dcc6530c9a13bc4fb4bb7894e10425dac6df0e1d2ece0318065014e1af43884bb193fe19645154baf9216194c32c8bad923e17cc48d4bab975227e432c89c29753192c32689b8974f151c2f74ba586ca0c725d1c393078d2e862c38b76973f1c445cec2cf0e0d2e6e5768858973322fc38c4b9791c62e565938718907f22b441f4b8f95b21c623d3c7fb0f4e2bc44804b83921a2e1c5894ab38b1217223d3c7a717061fec07e88f90e3a22fc462877d0f022164468883f16262434075854112122acc5c7891c972708341934b91874e2d125c7c31d06ca1cdc2fd85f3171b24843528918956700ac012864f15652e2e15d83ca97132b7445f4b8790be2e1638d8783118d1e9e5c187fb01fa23e407b88f311da008c38e88bf0efa21644688b13121a03ac09581290f4e0154290851f094e05b403981fd06462dfe1b287388f4f2e0c07e88f901ee1fec38e88bf0efa2164589890d01d604ac443804f11fa1e9c5bf891c97071fec07e88f9066223f43d3871d123a22fc3be888716fd2e061ce874696ff00ac01485f31232195c3094b1d866a1cba58ac3350e59298e39a888b95aa233a3fdc925162a03f447c8a631202222c0148027066e23f4178830f0ff620043be87830fbe217c58e872b0a862d1a5a9c6d5151d2c7601480250c8e2c7258ac92516a62c525bec8d50e692dee3c388dd16892d4e53189010052009c178830f0ff21e1c46e8b5316f316445bbc39d0e912dd62c88b4516e72adc2964b719186219a5b7ca690a592db646f886294c703f447c833514c6222e396872f0a862434589885d0f02222c5b44a6396a6298c1ce8767122a2d1446e8787110a2da2531cb5301fa23e419a839d0e62150c2a4890d122a2c4c5318b44963b2c7411d4b6b953622125b4c6470cde2d9e5a7891896cb107c3194b37829a030a578c029004e0bc45784af9896a2cda3d3c21715f11dee040877b0f4d2d8e1b8834a96c313ec2c4855c96bf05342b84b5d8d961d125adc14d06c52d6635c80728fc3230c3f04b5795aa22125aacb4b0e712d4e3b0892896a32b9c54c4b4f805600a43094b4d8d721c425a5ca3d0ff92d2651e885a968f2c4c4864b458b221d225a1c6eb0ead2d0656a887a967f1dfc43f4b3d90be1ce43c188d894c7298c46e4b3b8cc61caa59ccb3510392cde25b8744966b234c3fd4b3391a6221a598c8c70f77220c3dd4ab5956a1d1a597ca9b10f52cb633c872a96571b0431d4b29900a237c40d4b278efe23023dfc8cb0f7d2c9633f8ada9647067c1dc4b218e92130c3a34b1f810204f43cf87c1919a1f0258ec2170cc6247258dc71d15ae1d2258cc52d09821d1258bc78711ba1d2258ac76712292c4e0158027161d2c462048072961f13cc2864b0d86d61ce23f1c7810fc52c2e38a87f911be22ba584c4830ae12c1e36d8758960b1ce4581c8bf1603234c4684aff8efa234439c4afd95aa1fe2556c02b004e2ab257dca510ff12be63288029004a2aac11d4af7958a201257ac5730ad52bce3cf86cd0101200e3c2880295e30c3c577c7fb15db1df4575c8bf0e392ba63c1885e95cf1434572c88b115a2172571c30f15c3217c56fc88310012b76469885895b70ccc39847ff94e61ffa56cc74715af22f456ac8df11b92b4e54d88bc95a300ac0148acf8c262b36543871e959710743194ac98e8e2b1e46e8ac58f0e2b0e45e871c8fb722ec3ed48118f0e2042560c029004e0c3a555caab0fc52afe2038464957b197c39548418f06210255dc53f0e552ae6212852d098618ca55bc867156b230c4714ab3883e10fa558c4fb0b322abe212852c955b13d42864aab8f022aa6462871e954f1e1c45e871e954b1b6c3874aa38e3e2a1654287fa95431d9c39547eb8f8a229c3f54a9f85e60dc41854a9d85e2085c18786370ff22a6e46f888e95330fd43094a978ec615243974a9589ea1c52549c2f111ba238c3c3877f0ff2206c404830d078e0434194482d87a2123c23883fb108a232c4164a918d4a1a2244dc8cf11be226a547c7610ead2a362ff80209517127c1518072951309b41af4a87910e2a1646988be9507040407f8a7a95030c9c31a8a7f901629f6456889494f7086c10e8a439486003253cc0c50a1529de1ae819f0ad529d60a6856a94e71e044454a7181fa0ca2537c3f50a1129b610b832694d714c42858a6994c6218a533c77d0ff60c32532c77d10b2142a531c78710ad295e00681eb14ad29863cf8a5f80be1dc63b887928ed71dac0064a5d8c02180c0104a5b81aa29660068a5780be1dac465879094ab0c9c529c8bd14a3237c4024a4f8f3a232c4264a4d8906292e2d9856894930e9c3a34a4786f61cda522c3f513e9290e040876f119a1e7a520c79f010128fe39a8a3d8efe235251dc8af11be22f251cc0eb0a41) (q (ReplayFast.packedGroup 6 0x25ec4c380fd035e107c2e4853519af2db443d4b2f842e335c39585430a7e14ec4b5897b130e06bc20f86530b922cbc31b4cd78c8e19bc31a898b19a7223c3528cd299ab029c052870f0e1a191c331867b0cf21a8c4c7896f12f6085c20f8637111e334e3c388cf0e69334633e896e999f264c36a870c999b1a944bd86711315332e1878087010616fc2b985c09977029c0528cbb0c8e1c6c45e88bf0f0e1df446e88d10e8a1cd435f86a30e1932ee05380a5197533261bd8cbc998f1ce40f48cc591b6200c1854cc39336021404183b916ee23743c388cf19831ce41b2836b06ba25da65fc0eb025d32f6445873899771c4438786a319731afc65bc735196b222c3a24c87814e02843238655190d32ce2e4873919632c0443e4caf85e20c2a63bc41518ed32b6072832099570cec075833e995307a43084ca783d2184a652c69b06c5328e563839d0e953286351860e993f142454d8856993b06bc2e44c9b91c632664618808992f238c64ac8c31125324e0f4830b0ffe2a62648c8e715d2142262ec0d30ba32f4c38f430f8b0e021c0418c91133616fc2e8830f18b9324603280610b0a16ac2c14c8f94d2263a646c86b1106203260ccc19064e22c4469880699170bc4457c787115e1c52644c01b003a1812642c86511a622c25d9c647176529a6279841f07ea14b45348508967f029c05080871266019447b84310822117a546c93311ee17f4546489598b225aa3c1c71d171231523c0c1af0e3a1724372cb3f11810c3e0328061061e174c2c2430f8e5e1b944bf85870146028464485d30f0225cc44a896b024e0cdc062896f05e21cac4bf8c85131607a418788010f06217c62a4c8589e619d432f897b131e107c5b7cb6f18a922563c08c8512e51e062798335066625ac4b780fd0a62218c43487870f02215c44a872b191625ec3378a6f1315322e32380a7014219a44c782170a1218dc1f2841508b9322603280610b0932162798c7181a631c2372c06500c21b942c24ac589e62b12372c0f712fe13cc2c386e5132e2b162988a6b958a218a372c97f0b0e174c642897301ee13cc372896b01a629aa372c97301ee25fc27980a30142020c499810905e2006c05e80c1025e0cdc4b786e5101a1e0c43585308dcb0214031832b0652085c1c8839d0726263c4cd89770eb20d8c372827e990b028c0508083126632146448997020e0cd40974c8981ee13cc05380a30142020c499853110c61e1c42b88bd0a120f94083812f06621c7c4b786470cb6321e232897a990b03dc06284f314d5320e5b688bc9903196c38f4c7f98b221ac07e839305f21e0c406832898e331c462a4c7d89e631625c2cb8510d531c6638885698eb31d41864c7b93262fec5d986a50c2222143c3888f182a181c05380a50142019447b876118161c3c4c786bf0c66105420f897b0a7e117c1ee8410982b2fec60a89870a8a14ec4bd897f09e62f161fa8bc5153130564cd899317662fec30385910d4a1844442878711ba029c052806500c630543a24bb38e462fec4c986a50c2222143c3888f0cf22ecc4bd4c7989e6142263bc6bf0c6531d65b687f898e31e1c638477f90ce1dfc639c8e316f131c64318c5981fa14c2610cbfb132603146108c5912d531a632a8acd153131663528c5912fe150c2a0899712f619546294c598e6a23543bf885b18a930860628607014e0294032806318b21af4630899718d2191c610871098df0ccc3964c2197f6191c6108987014e029438587610d7e266c0d785910e8a31b646e878718d721ec2e44c6997f61844633ca3f111131960d385cc9767019403186070d7a029c0528bb30e1a198c35f8c6396ca263a630cbe10e39306e3be8c1a94771c5451d871e98bf029c05086470cb22f2262ec99718b71c74576c8bd0f0e23745bb488795da221a62cc6a51325315e244857098ab13cc2854c53959a1842411c8e9078e1e163c2882298a3085c4b74c4b8d8218ca622c99b188716443a24c218a8a14ec4bd897f09e60fd4573861497f7264c0ed8bfb0efa1ed46218997184231144b781e912e60c7c18d80c506ca1a946288c4b12d531462a1854b12fe25ec27983f50a1a2d2439e4c4f8f0e22bc60c4c4b81fa312a626c39305f229c2610cc431842265a625c117022a01240d7897b0a8a261a624c2f90651311e10b8634988b0294050867b04b928f651e888898872bb45fd4c418c921c6261fc6470e3130f636086349877195c38f4c3997f2264a61bc3f30c1d30d61f48417087d30ce27e876a986303f408b4c2f87260ca2616c3e50a4530ae35287369853085c31b4c2789ee13e452c4a5394a60ca2612c80511be1eca611c6a50c1d308639387290c0e307e0528bb2983b24bc47980970192034452c4c1b91a21cd260cc2f90e29305e1938ab51011305635f8c08982714cc21b81168edf23343b74c11835a29865308080981f10542994c0d81fa14ca605c0a7014a019403186db18131af43854c07852a0a3c1e64c0581fa0caa601c2f106513006347868b092211c25ffc6a5148d2fee5fd899297fb1b045c04bfb91a22fe6352873497ef06a41cd83ca954f2a9c4474bf58e3e22f43c3888f16c92fce067830c961f034c5874bf1835e17325f7c41f0c6d2fb61b383c697d7095c35f820d0c692fa63c8805e97cf029c05286470e212f5e2c3858d17ad) (ReplayFast.packedGroup 6 0x357e277870e96b31aec5ac4d5d81021e743f84d5b85f20e9c1a543b78b1227421dac3b7011e0ed26acc64f083e1c6464185349aaf235443f8d1d0e7135561d685a50e912ad668a874691272ad44494d538b1a1e026a8c6491a9f1c6c56986369a9b0dac4f54d4b894a13c26a4c2f91a8f0e4c1934d458cf631ba458c8b10e29350e21a85c69a83085c5404d3f8dc634f61d787589a770bac371870e9a7300bc019852094df13d45374d3383d22f12698c66f0c512a561fa8a950c1e29cc45a47ff83d21ffc6544cdb92c602523cec8cb0f391ffe3ff830a990b0f6c2444c63942e14fc4f94b6b8c662dac3074a5d8e2a3214296479194ba263c3c8899b0bbe265c18786db0eae1c6445f88d311a21d4252ec98f0f22266c18780a7014a021404186470db6336c3874791931e177c4cb898b0b061e444c3857312fe13cc52e871910be22fc1fa88d312f6234439a866519e91e462ef8997131e262c04b88f30b22318c38c88bf1182234c46188d110fe238c39c87350b8e17246218b4502ba0a6435286ad15f20b1c02f86cf0f22228e46588a298c7265c52ec64719ea318251fc66508c92166179830a9013142457286128bbf160c42c8573130e177c4c7830f14ba150c29f896b12f6107c40486470e4619bc4c58c7b147e2d4c4cd8591193928fe43f887d1186234c44988d10c661afc69948099a62029c0528761151e1d6c396871107221a8c51f88091126318c329896f066625cc5d9c2f114e129762c188590ae6261c2ef830f14ba19bc5d94d358ec21caa671ca63188529764c58ce3131e34dc4bd841f14ba34d43194d378cf2340269ac8911126234c46188d111c6310c4cd8a8f0daa30e2699c0a7014a1c3468fc6a30e69338e4c786470c96338a52ec6bf151e266c4c780a7014a297468f870a94bb1afc547899b0d82264c2c88a5c9a3f1a8c39a8cc3919e237646f88dd16f1297633c8a8f11ee24cc0328a5d0c02103429080bf19853446106863699c734044bd488f814e028420a841f19c521662ef830f014e028c030806512fe16143b385ef0a9215144b5897b131e13cc20f888f1316029c052866f0e221c3c35186b30d7e264c42c88d310ca303242cc85911a2227445885090a161cf4345871507e20f9c0e5828b1839223e05380a507ea192c284885710b2237c469888f107618cc21f86bf009225bc33d870e99f7237c431853299b734443af45df8bf6177a42dc8c310b5177e33185df17670184032872b0ece1d844c38585133616445d988e111ba234c46f88d110f62f344b98cdb19f52ece3b389870ec22de44cd45df976601840328d1f0bbe261c2c2854312d61d84698c99b1a5f1644696c1af0b922206440888311ce2dda444c8c31111347e05380a51a3e1c3c35f86db13361cd4695c8cf1a53237c46e8b809767197c5d9898a8f6f230c3db4d159a2a239254ec1e91539349e1ce8d229a4b1a7c2b84d2385e234645e64d218c9a329a41ec8c310793436042806311ee24cc6864d1f814e0294351870d0e221b4c32e89930d4a262a68ec15d0b91346e3608c469a33235464c8328901f20944074d17873a2b2268aca7d0c65344e00e80c118ad1d46586875112ed34463a883b29a1f1a7c1b14d0d83b2297413f4d0b81820d72684c6db0ead341e20f8d058a5a18cc681ca7d10d1340605380a11266021c231846507fa10c267fcb970e9133f65cb874495bf191c33d8ade99f732744b54cf9931e1b044c94cf7992e1d12433c73511aa230c433852c99eb029c05286a30d4a1c2c369899299e7191c3278cf299d30d945824bd98d7e1d1a2c1c30f014e160c051806100ca16042f78ce917b133ce55f897a99d3260c2cd874109f62ddc47088d310e215740988cc295db2bb43904abf814e028455f4c51882a14b256fcc510c69217e38c8b890a111db642f8adf0619160e674806100ca1db44cb853b0b0533ae07e8c59073a3234194476d80c201943b6858299b30ca454183268f431e84040476d93061db42cd899b19d2177c29c8cd898c71afc36d8c6299b325ec05380a519d63362678cbe10e3133be07e8ced883e14ca675c6bf0db6263c65dc64f17e92c0e58187188edb33a42ef876d1976266a44ac8e31186219c62c476d99d2177c05380a500c2019444a86470b0614e43b6489599d2260c27d806100ca1c7c45e88df10c6160c29e889499d30184032858099c313ec2c48c5899bb19cc4b746e5835e172437287208efb220c440475180ca01843a887650b011d4666e8751061e2a3c4cb871d126623dc45f877d11a233a44c987350e721a941b2898b19c217e42fb8361029a0082674c8bf0efa2344187893311ee29740a685710d3e2dfc1b04ce7803a053462b4ce388ba25ea66eccdd061e338c672c6d50ebd338e1ad8ce1810a018c0ec827e99bf0c741908201067d33763b0836517c6265a66dc0a301420cd42a18cbe999713ec62c4cc1835e3164597ccd70b911e1e1b88738861f332c0438083061e174c3a987610b72265c2b1871d117e1df44688cc0861f0c3c6658587014e029459789970f0e3366387870d199b30fc3518be08f0f1afc36d86d5131e264c66c8647187e22f445f87870efa223c46886330e6a107c6664cd9814e02943888cd58d463182597ccd50d7e1b6c36a898f13262cbc4b7867b0e56150c29f853b12d6))) (q (ReplayFast.packedGroup 6 0x85c6e947c38f5e1f0a705c3a70651382636088b111c21d12703c3ab07522982702caef1265380e06c8e018eea1ec26ffc6630e5937f662c89b29bf7238c6fcc2f90f5137de09c8a589beb03641864df38f5e1e52367c8a90d9d19a6334872a9be3027c04d85cc9bdf0bc445848478f8a211c2704ded9436162450849839306006400a801710dd37ae4578ac29bd30be44584de785e622c26f2c71d142d378e0bd80b302aa04ea213c3ef084d378625e8a409bbf22c44704837807a12e4213800d106d37761fb85089bb711cc3b988489bb3280c2c48a009baf13ec2984dd59baa16442cd8a0e9bab288c2c48a189ba70be41934dd184de1a826e7c4c909a6118a6e6c39306d60f126e5c44f08aa1c2a6e4c8b910ee36a445a4dc781fa14d26e2c19902a116f604380830b79370e51586571391370632b86e49b7f06740834dbd89a610c2614cc291b7728d43528a2a9af306640a74c298c1e28aa610cc2113152b461b58c2a92cf183c43b4963874e1d224afc9c9185228c22ddc08f0b7d16de2dd80910b6d256e04680890b7d255e201845c92a70674084494f83a60c6a02ac0a100a9252e07e89a6928f14840b8851a928703ac0944931803624c249fc06f029d24ee10b8937916218dc294c529065524ce0f48a9e92630394491c31f063a0aac10349138a7e241e334873091ef07a418548f187260f12476c53f11bf19d439848d385f20e4c10b832716520f12466c1e70c211ffe32687fe919719245684021921e008245dc917117522e649388b8916f24ac45b48b5924622d2459c90b116522b648188ac914f23ec4534883923e220a43bc91b10ed21d647f887490e3241c438486f922621ba04ac8f7012921ae47b886a90a723d4429403f805a00fa01ac8ef006920660118818918700c46bc4055805a0152028c02d00a1014e0168052809b0264026404b8132012a026c0370099012e01b804a812b23c404a40198032025200bc0170129005600a80948043252c01048bb92a6008245cc963004122de4b38020916b257c01048b3928e0082456c93f0041229e49b80209107256c010487792ae008243ac93b004121c64a1802090df253c010486b92660082429c9310041022e0458020811302240104045808a0082021c043004100fe01f8020806b00d4010481991da0082046c08d00410106020802080bf206402f400d90320032040c87701011dde43b87768f2f229c3cb4779914e1de23bac8a70ee9211e45388528f1f229c3c7477391761dca3eac8bb0fa91ebe45d87ae8f1b22ec3c6482b919a211a3f3c8cd0fcd1f4e46687d28f5b23343d647e591961f923ecc8cb0fb11ea646187a88f47234c3d1482991a621c2409c8d31025209646f886e902f209440b47bd904a1ef23cdc8830f3502ee44180ba904f220c43a47ef910621aa1ebc8ad07ad073645681cc8e2b22e438a47cf916e1c523d4c8b30e291e9645a871487af20a41eb47a3904e0f5a3cdc82b07ad0a6e3f7829a839b1f3c0e640bb8f5202ea040c7a501011e5e3d1808080bf1e6c02f47958f2a017a3bcc79700bd00363bc800c8eef1ddc00647758eea00323b9c7730019324e32c8c92978f192c5e34a8380722a0a53dc03b14f534de29f8d369aff0cdc6bf4ca98c9a32a2173c09d05cd06c604d81b081b3009c06c40db804e036a0f6c02903d907c601481f083df00a40f7421f8076087a213c03d084d0fee01583fa905b00ac41643f980560fe2026c0250099012e012804a89c7027c27144e1813e138206bc02701ad35e614f8d789a97029c6a54bbb80662eea5dbc033176d10c60228430885b0114216442f808a10ba207c033081d015601f805489e3029c27840ef805e03ba078c02f01e103ce01780f285df029417741b7814606da0ddc0a30375014601f8050837b028c0de4053807e014a083c041020d04160208104844f010c113410980820422205c033081503d601780f48373028c0dc4229808608a2115c043045510460198410881b00cc20644138066104a105c0310415081e0188206841300c41044205806208126bdc02f1af5321624d8c84871700cc1c548638cee1cc2402c0fd0e3a22f446f880510c6303e1968329041a1c4c60786449b7307d40fe827e9b6f06bc1e34db582e616146d9c071071d36c624185689163234c45844cb8e12132c3884daf91c62d12460c8c3118231026d6c48309b1227e456889e9b57367c38e4da997a230aa6d3c04f025d3696464871c8d2f1a5c2b747fd91861ff26d1c4fb16e522762cd8a008f3f234c44e47939b2e1b1c040879f119a1e4c39a86ab0d52017a6d0c4050c51367e46888be9b3b06641ae4d9b8d6a1adc039479d8f3a02026ccc2a304fd365e1c187389b2b0b1c16283269b270eb42cb87489b23033c1c1830c8f33017c43b87989b1f166c6c6c4fb0a59129638484a50e1d362e17880fd0656323429a4d898e72361e58088648edf1dbc006477180be1dc43f94831917620c26c2c2b9056e0c9a6c1c71318b13606427882f919a20ba6bfc67f0a961cca6bec67f0e5935ee05f816301e535e60e8820a83ab07541ad4d778bea17e46bac27f06b535ce07e89a49ae3013c23248d191a6234439b4d6f8a961cc26b6c29f06b535ae10d86349ad31b043a24d6789c2293e52780809acb09ec1ad4d638cee1cb26b0c4fb1401) (q (ReplayFast.packedGroup 6 0x3162596c54516593dbe19a88fa9edb04bc095818f03713dae37080949ed318dc07d8e1a9ecf004c008800f0cf619e443a8c9312153d9606a8f6387ee0fbc52c4f61979a22b27afc8af119d3d76267856e8bb306f40db85d91eb706443ad4193832606e27acc6af1eaf0df439f4f5583d618427a9c0eb06393d46037806d0d793d3e1b283209e9b14cc681cd030c6d0efe10b80fd083e194c0248c0d10d221b43f187bd101e08f408c83bf06593d2e33c84649e93108c2128a429e8f0e4c79a83289e8b31e45064f4386f623427a0c8d50e6d3cf62798f3c9e7f13cc0698f3d8eda143279dc4ef08c53ce61ec84309e6f163c6e34f359162201a799c2e707993cc635f87089e5f03f44d94a6794ce201a796c39313dd3cae1788f2986f60c32793c35d05420d8a15ec2bd038e09a2792c1e91e4134661ce82f11a32291a791c37f03560f32790c8890c213c7e0c981b69ddb3bb43074f1d930e005c00a88ba9e370bd43d44a5783c6295a1c0c3810d5e1cda78cc03d14be3c52570c371061a2b842854f178bfa17fc45a4f15897e3c4e0c58a409e230ca4161832a9e1f13f420b85329e1b031c17b830c9623147c290817316213c2e00b801900813c262cf8b5c9e0f23543c34443813e026422189789e0b167c3a24f0389ea1572542ca8506193c060e1828904d53bf640a88e31df93bfe3de886c9dfb0d2434387469df7233c412855a9df3205c46d4ef795d21f3a77ac4f31375111e22383d908193bce2b9851e9c5b38b471a4ef18afa1032777c0c50a193bb653987a49dd707a411d4ee99caa07a44c44ee7807a00e42994ee580be2152771c0d30a193b8629c85731d0508d611a8edf93ba274c761c5911d270e5c75787489cf7198c3984d9186ea1ce25f9c87f1aae385c5f44ba387ca31e258fc3730e6d23c60d783ca8b8b084431a44df87b6126c20643959d66148a11acb1f139208d4515836d900624ca11ac803046a283411bc78711aa13cc17987a8846b0db44e48e93146e0dc4179830d018a3b744ff899912ca24a451182350a8626cc2c485930b1e36440d7823709be1e1c65885ce846f3b0c73d8a41072a2fca11aca9f06e20bcc18680c51dba27fc4e48a230a421e1c1f288d511b620f43c288f1046e08d422185c517450db64e48e93146e0dc4179830d018a3b744ff836d06e227244cc89651252288c3c38ecb11b2236c26f84dd0efa1e145bd85c911e2297c0d482e314813b7629f8ece9db713d42844ed9882e3b325bdc1ad0b912c7e5bd8b1e9d6b3ad40d84b1f872e39cc58f85571ba93b5e1b882f310062f2a76ac54b11bd3b4e580880696972d2c1864e73874e39ca768c6cb083a34545ae4ecf880e1482766c4fd0a593b2e3c38cb10b8d3b265b688389d8f13cc29649078a96241a762c82510f53b0e1b7836d14bd3ade75b85689d830e5c75fc3671b6d3af609a855c9d77012421f4eb98332030a75bc1990add3ad63cb87cc9d67058c05f80ee97e70bcc1b38db70696204c40e436f85e60dbc5f94e4585e63912758c04b08813abe75588e0851b0dcc39b828d06913ab626e841b08813aae5808b0c9d531abc4664e0b85f2382a753c3971d450eae071817487531d241d483ab0e721cd42e38e4d06e612545304a558ca2085c52a871a9d4b12642784ea386d636da750c3f108853a7e4b980150032005c4564e9d82da04ba496c88b0e910036239884b00be24b4006448d891a171a401c80311b61e1a74dc7790f8a0ca474cc181016604f274bc18b0b1e290274ac4dd087539d63268612963f26144a882f306e21e1c46a88cf0ffa204456a830d06961d1c3a48b2102ae02b473a8185163d3a4e5e8878695df2bbc1864b7b874e2dea748c01710e93a3e00b88b89d1b204c1a54e8b815613fc2984e89800e0362743c6c1145d30c626e85cc804b009c0128c309d0b101c3144e83880e146a740c1dd14b139fe27f80b30a6139f6200851a9cf70bcc1b6830d0ef202b473cc7c5027939de0be85c89ce739cc3a44e758d921b3450f85fb143939ce4708e7196021e1a737c7bf17d12dee3c38b7b119d39b627c80cd0a1539ae53e87a49633168c58c4e69898214b25b9c5a316e62d72726c5951c99399e068811a9ccb1e745208e5d17a614241fb83ef17d2032c3b74e638b22390a730c5f30bea287472fc6c1143d397627b84f90edd396e44a8b449cb31e743d0877307d62fa272bc0d5019a2fa43ca876b0f1a0844026823a9c8b0d9c7224e498a96392272ac099013a08fa729c6591531394615d82c504710fae27b83eb0a11393e59388149c9b2be42e347eb827a1fac1354e4b87ea1442724c6750e5519a62a586689c8f13dc3d44e4581a636dc59ccb390619390e27985309c8303f44ce4e3f89e61ea271ec2f306de38ee06a830c9c73006400a80429c6f1f9c5204e358092110a712c1e919521b347124e3383d2195c55188589c63133c6424e2f909a13825e9cbd30e390db6179836c8a0f141c3094e2d907e1ee2571c0d315c62f72715c4f709f21daa714c5030ee5389e1cb8cfe9c4b184c520849714bd388e4c6895914c1388632d89f69c3f1b045244e1d8a0222c270dc2150422290a70cc6c119f9385e26f85c686db0db470ac1e50615098e40a887304c60d22709c78511d1383e4b183a7042e383a708c4dd14c1383e64d8dd29c1b) (ReplayFast.packedGroup 6 0xddc70a47db86ee0c2c3d6c28f0789017602e82f10026004400788b90e3a22fc487837989e622c202ec1e1122e004c008800f11721c7445e8a5103ca2db401988fb05e223d44778541121608cc1cc8f7d00ba001c27f80ff065614c4299858f083e1f6c3d0405d8e3a23243c288c70efa22fc59a88f511de017474b8a4109ba171a02ec50511ea23bc3d683791fae357402e4379835a0ef46fa405d8f5a141402e80d91e51017602e83791e653df60078013002208cc1cc81e1122e22e438e88bd14a20794463877d16da00cc47d830311ea23bc017802d045a0cec7fc8e971482106c7eb8f7d0a693fe6181822d0676003c00980110f1e21c4119839103c200cc47d806900ce00bc0168ff901ee04947fec1b91ff706347ec4ff9801e004c0088233072222e438e88bd16da294417888ef00460cac7878217041e247c3b784ff0a62161c7fbc6db0ebd08ce0f089170026004400788b90e3a23243c288bd14a200cc47d82f10606019c017802d065203dc42c8233045a0cec0928ead834606e40c88d85831a3f8242cc379035a3dea119c50506f60bc40f089170e3a22f4528832901fe0c9c0f288c90f0a231441f88bf166a00cc47a88ef061a08cc1e2478f83c2245c01988fb05e223d447780130022003c1c98367046e00847fb85430a8222e4485871d1ef622fc46288bd119206b40d48b35107e29443c28859061a374c19483c5015608bc119c2331b0a03643d587b10f3a1e3c0258eac9fef003c0098011046e3fd669c80209fe739c44034ff19ce222fa7e8c06900223f441b14fe18026004400783c717da0d947f04fef897e18ca7cbc6eb1f2d3fb67c4881c8fb71f6c10f4fdd85b60ee26e2c06700260044007839107261d6c3ac88710b5e16c42d58dc49ecf0b5404a4bad84f20ebc1b141e186f607845d6892b0ec600cc47d85491fba3d9c4874f818f52207a5d6cbad006623ec0f085491fba243c178830300d2019c1ce838f1fbe3e041934fdf86f62bfc4034f8180260044007803311f63e0419b8875041e23d4477839d1d422c846aa8a4106f60bc4017802d00460ca47f180ff024e1dbc0d183c71c8e207a750c37b073a0bc447188e90f971ff464c878506160c9c11787ca925b166c4968bcc975b004c008800f006623ec0f085491f020cdc43a82f107320b8c10983271932207c3e5c37b078907867ee890f0b8600cc47d82f10026004400788b91fbe151c4858bad0e3e22fc45e88c9166a29443c28e3b03ca07841cc8d85079606c43e487cb0f1a3a820f2c2f10736040419441e185e23f7448780130022003c45c803311f63f7c2a38bad0e3e22fc59a8e3b117a2db4462883f121613cc47a88ef03c21e2c520841b0a5a14cc25a80ff087611041f883e700960794740c37b0615079647a88ef0046079474041e185e23f7448780130022003c45c803311f63f7c2a38bad0e3e22fc59a8e3b117a2db4462883f121613cc47a88ef00463a843c4878d0f3a106c2968533096a03fc21d83f107ce1e543b7837703c20c2a71dc3791c753a8638f88bf15ba0dec7504bad921619543278bac9d431c7c45f88c5166a20fc186830b019a23d447780231fda1dbc0ee81e100963a827f6c3e718f108ce16f820d005a00c4323823304ae23fa7f5c5a3083614b2750ca5f1f3e3a827f4c37b078d3f7e0098011001e3f7c45c4fe78e3e320c5ea4bed87262fb27efc71d11921e1445e8a51006623ec181806900ce00bc016838f06f63f8c7ef81269fcb1e743f882e69fc70bc40098011001e03dc08481950652066c1c98fe186ba21c27efc03311f601a403380130022003c0d181b3078e0e441c9839d10e224ac1ae835b02a216ac3af875b05aa179413f8db101293f7601988fb0a7a34e27edc66b0e613e361f787728067003c009801100663e327ecc38f06b93f5607e8d2280670bc40098011001e3f4c01980209fa70dec3b640339fa60e6c1cc837b0066245c69c853f12163f547e44fd78b1e30c27eac0fd05e223d447780230ffa32645b88f0d06160cac78781c10ede3a5c520841b1b8d3f4e1bd8033122e06bc17883c7103e32645384dc59b8a025416a83629fa31b5413f403381fa0bc41bd80330a761514487890b1827034c2798f3f061a1fe44008b6d0f76304a019c00f0022004c1bd82f1006600bc3b6852100413f3e33d83388edb034c3b68bde9f9b0c347e5c7fd1f9323545e64f6785e23d9a7e3c117184a0caa7e2c1e91ca53f0e5a587369f831b1c3ce4fbf875a0ca40c487489f7b1ab439a4fbb815a04ea7dcc71d1f6f320c2994f85806600b43238f85175d3ed620b8a429f670f442384fb196fe0d727d7c80f06553eb6322891e95c313d45704fab97aa220a73bc5931ced3ea608085309f4f16d42b44ae181a62b827d2cb7f06413e8e45788bc9f430f2c0ae83c49f3f124c63c4f9d9f360f1c0ad8c549f37057c62a4f998b561d6a7cbc6ed01293e560938f9381fa229a7c8c39d064d3e3e38e88b89f1b2f9445c4f8b917e3e265808bcc95472a8c1854f878a9a04aa7c2c4ef08c93e0e32b81e918a53e06007802f005a04bc7bfc12b031e04227bec0f7034604927bdc3c7179f2f3c40f4f6b8dc63daa7bcce2b0fa207b27bbc3370e5d3dd61bd8f3e9ee717b439185e89ecf1cac3378f6712353dc63e787ef181931d627980d318ea)))) (q (q (ReplayFast.packedGroup 6 0xc7c19a88a7005a1ca439385f30db6246c07e80671716245c29d8545121e242c1fa8c0f065a0834322842d1abb16bc3ab4c0f900e2ee656e8c78971700b401780310066240c18f87290db6004c0078011066a229c07e872700ce1e3c493c81f06420d946db478f99322dc4607406787222c1a016c033120600bc018878f12560e740168917063e0c841b2873911aa236c59387850e3a0f1c49381af1edd00b60198903005e00c41908365063e1e3c495839d001e0044009802d05f60bf447a88ef00461ce446a88cf11b632545938ad50f0a1c7459087470e920f1c1e289270576161c0bf81a306661d9c59d823300ce29042f7887511061dbc5dc84ef0c6e1064485478f8066240c017803117163e9448b80331206004c008800f11aa3264593871d124e1d8c3c78b1d00ce229c69cc0fd06592e2e0078013002200cc481802f006234e446a88d911b62c9c3be87850e3a249c18f8321066a0d9445381af078e17241c88b8a9a7300cc481802f00623e92582c3ef0a1100b60198903005e00c419083650e722c140198903001e004c008802d005e00c448b831f073a24ac1c888d511b22c9c3be871d124e0cd445381af0b922e2e2c387610eb52c16016839d12561d94016839d1b8a24aa47fc36511f72c1438f478f873a24ac3b18dc4805b00cc481802f002600440078031005a201c4058c99101e2ccc56e8a7d103e232438e8927063e0c84199833506ca21d445383c7078a0b8c17281a5035e06ac48b80670ece3e1459d88830466246c7fa88f511de008c31b86350982290452f83f71cea077c72e8508846719bc395402d80260044007802d103e2c9c7c783290066240c01780130022003c018831f066a3e4a0f0cdf301ad00b619480f70066240c017802d00260044007803106420d941e381a31f2901ae27a850a80cf00cc481802f002600440078031063e0ccc43a8217123e01763b38b3a80670174495839d0066019c03588e90f0a3572035c05d125607845bc891680cf078448b805d0f1e24aa019c1e1122e01744958591073a00cc47d82f111ea23bc017802d004608cc47f871d124e150c2a5890f121613cc0338807101a326456e8b350fde1df440f88e31f3a390c7f58e170fb61d2c07b810114be049452081a31715019e17881e1006623ec119805d125601ac1ce8067005e00b419480f7024a068c0dc818d1a7223a43c28fe09a7307840338233005e00cc47d802d05e20174495839d065203dc09281b9031a068c07f832703ca245c47f871d124e150c48784f30a96242c035859111ea23bc00980110046003c5c8874b10e236541ae8fe106ca207c3fe8b7106163fac29681c11f6923fe035805d12560e740f0803311f60bc4033802f005a22f44648a510f0a0ca407b8125034636140dc423383c2245c02e892b00260044007823311fe078448b805d125616441ce803311f60bc40098011001e150c2a583370e52243c485887509e634e41938217123e17cc48d83f51b4a1afc3a58e1591c637d642d8c789b4b191420a8a5c9a73203464c87ef11c62f54296874b123e105435f864491ff078448b805d12560e74178820d064e1e3e64c8c7280d70174495839d006623ec178802f005a004c008800f0f1e023c0cd8191024a01ac1068227064e0cdc4078da5117101ae3c78191006623ec016802f0336049404781e100ba24ac48b806900260044007806b05de0cdc119c8b9012b1c7446e88bc80d71e3c0c8803311f600b4017819b024e04940bb809103c20174495839d122e164417888f511de004c0088023001e025448582330a860cdc393890f10ea01ac27986bf0e96238c47387fd19322dc43be83771c760c9c7f58e17042629823c7c1e100ba00cc47d8067005e00b400781b902120ee47ee8127024a024c16682d7012a08cc393806b812a01ac485423392160174495839d03c208ca04ac1e1122e01744958591073a00cc47d82f1060600b40098011001e00c42a5854111720cec487871d04ae13cc45e866d15aa29445b688830e960c9c318852c80d70174495839d03c200cc47d806b086613c404a88ff066e08ce119854c812b0c0c116833b0e521c3a02ec1e1006623ec181802f005a004c008800f0f1e21c402e8e151bea20343f78d39121e3ab427983af076202540848127024a152c19b87270e52242c1138f6b0eae161c2698bd51f5934e602e803311f6150c69c4ead9d5a0c0c0f0800f002600443c7887100ba385401988fb005e00b479981271e520492799cead011e003c00980110f1e21c44a981951fa21d7a794c06900ce1c9c3ad81991fb13ab66fa880d0fde0c0c0f0800f002600443c7887100ba385401988fb005e00b40848127024a150c2a58727121e242c3ac875b09e63e5c2c38faa9beb0c0c0f0800f002600443c7887100ba385401988fb005e00b46fa8127024a150c2a58727066e243c48588751e520dec75687590eb60d741ad84d703323d9a756c2f11d593ca6181806900ce0e3a756c391064e085c48f85f31926246a70ac06900ce06e40c88ffa80bb003c00980110f1e21c40f0803311f60c0c0348067005e00b445c871d117a2324528878500ba35741c88e151ffa049a70ac00f0026004445c871d117a29446fac30300d2019c1c78fe29abb078401988fb05e2019c017802d065203dc756812686ef) (q (ReplayFast.packedGroup 6 0x1d84546898b0be617d430d861f19c52a3656f8767130e1d844cd85df025a25fc28d83dd0a3e0194303840d0cf234dc5468cf5197134de03285df025a25fc28d83dd0c0e34dc2064ce38dde1c2a65cc0850106021c06f80e512d63a7c0d7837b148e0e74647c031078d04b656f85df014e0284032850519c6262c81f87611e96266c4bd812d1972323a820c1af18d932e64c580a7014a018c03285fb0cc6264c35e86a519721c2a81fc3dd082140f60a68d0f0add338e2fa89930be6263c56f80a7014a021404387610cde1d9c4cd86ef0e16261c36086a319c540ee4678ad5188540e60a6856ea06f08ac12b4adf8e5619bc4c5903713361cac32385df014e02940328b3b0cf2263c4bd90330a3625fc81a86a30e1a1afc1ce889315bd40de39586470bbe01943378679131625ec819851b12fe40d4667c0a7014a1a8c3528ccea06b0fd4633860ea0670f74206503196662192817c3dd1f6940b60318d4504163c2a815c8b1100e29c2814cdbf0185409e27d8ddf11e92afe05180a1010a020c04384f317a6031409380f7021214c447780c10b0e15ac4c1488f86f636aa330c88f131e198432e86610c8e223c3c8812d15d91986330897b111e263c05380a500ca1c7445f88bd16662b542f985fd13161e44206812d0a361d144bf86bf157e2f6a66eca4106fa297a55fc6a30e15198644786610f22316c096c0a70146161c2c885e9130d02f6096812f017a0422330c88f131e029c0508661157e11944bf83e5174313cc5cd8508911f029c0509025111e409c46288bd14fa2db45d08cdd12f640a44bf84f30a5a1054338846299bb2db456a892f014e029404b88f3083e2f5429a900f09fe13f435f86c10d961d2431b8993030e1acc70d8cdd0e152e864c58ba12042261a814c62b0ce23402813d0250e31223e8128719111e22f2812c62b014e028404386470c9e40744bd488f95362b542c8898701060214043859b1306028c2c380a70bd215cc4bf84f30b461694497809711e61c6442f88bf07ca2b74580888f0a161cd439c815f092e0a6452f8a410d9a18e41618746a04715a44c150218b2224bc04b88f3188222fc45e88c7164e2c0456a877d1aae1cd4621891b168a1abc35686cd1cee298280fc0eb0a3d2e863248719014e028c45e8ad5203e2e842f4501f917e2b7431580a70142021c2c1857312fe13cc28483e507ea25ec80d845ca03b118c79c8464a0370f842184bc18cb207a45e089328a531c4c294501993de346c4f55017863640561c2838700e5404e1d786e90ebd40463358ada9ed32a6c5b6900f0a5a14d436584fd09fe3da2807ca9b0c654036199833500a1402e18388b0a013153c028845ea00f209c4735005895605cc0394e298a0238a2801c16102a14006414855b1e061d2425e8183015a055c16387970f421f143b9813b05fe22c27ffc8890c253ff627785390bcd30de3568c369ff7385c2e385c909ba05745304ff98e8e2c8403482bb1481185e01580290c2d228601182fb0ee51ac602f88a10d613fd607280ed02a13d767ae856a9fd725ac00b8019002a229a7f1c2f114b93f8617883269fb30c9c194821701fa26b27e8c45517753c2e05280a104ae1ca41294ecd879e3b32007c00f1e152c460078b109c73003c71c408b801e022a4adc00f12b5022600780888083003c020408d801e0232021c00f00850116007804496b3003c5ac4d9b801e366a545c00f151501ce00780729f8b05cc0b3835e9f6b12a42064fad8b361d127d5c54101dd3e5e2a081269f2b126c2434f9382ca053a7c7c29f04f92a8e1788aa29e2712d47894f85863a0c84199820699d713cc6754f7d8b22171a52bc3f707de295a7b5c6491ed53dbe0db85ec9ed717ec4414f679d923ab47998f669d5b18444668eac9ecf386c52082390526297a799c2151ca218d2794c17f02293b260f38ead83be296271dc0fd02292e265c4850c9b8b13cc573c0d315cd369633d8aa09007200c54f46f58dea17b2573c3f515ce3f126c2c41f181f13ec2c4852c975f0b940f3823892570d9c17987fe924f0dfc39c491f8daa1d6248dc5a316b9242e27d890a922f1b043a3490f87d2184a485c59b0a61240e1d08a6091eb166c3a448ef89f6162429846f787ea31e215bc4f30a6505f637385b30ebd01a60be817f0e91019e3af86f70eb500ce39b803196022072016c2c3005900be0e481c1061500b615b83c480470bf427c88b08027173c25a84e0801f00cc481802f00623d3c00740118d4636aa007c0130022003c0118be31171008e033892b00d20e74009800f002200cc481802f00620c7c19a88a7066621d401688f511de008c07e85910b46169448b853b0a8a243c4858baf09e601241df891f0be6246c1fa8c0f065a0ca4107821305fa1e843b98c351d923c3a034c39d0026003c0088033120600bc018831f066a229c1908365005a2ddc47188e916e21e141e381af122e14ec63e890e80cf00b401780310066240c18f872700d2004c008800f00ce0e441c988710eb234fc3ad8f6b0daa09fc0cc836280cf004c007801100ce220c0198903005e00c418f8335114e0ccc43a802d124e245c29d8545121e242c5c5c4f3077d249e009800f0022019c4418033120600bc018831f066621d410b8335114e03f41968c99124d019e009800f002200cc481802f0062) (ReplayFast.packedGroup 6 0x25cc28487390e6a125c1b282990d460c8430e82010e1625bc35f86510b8a18cc1e78c1c8bbf04b44cb80850106018c043898b0bbe18642fd86030c02263c4358c41015222fc58086431d3e082c5f58c1f12fe3ef44974c4586e20c32497c12d132e310445f8add18aa034c0968997188222fc56e8b010702315406a84f3118a1f8c497809711e631141fa83ef14ae2f9c72b896e988b2ccc8058612983f021c04280830c863a7c03186190c06082c5f5812d132e262c2fd898f188222fc300886b0b7a148c05f856b130613ec6f74beb931604b44cb86190bf6263c62088c514fa22fc59985df014e0294050806507ca40cc307861308aa1a8c0f4896f17d61c2a321c98b025a265c30c85fb131e310445e8ad5117e2b7459986010c0621ac2ef80a7014a01943218bfb0a460f94819860f08aa14e435189870e161afc36a8c4497f71804301886b131604b44cb85fb131e310445f8add0c862c04031806512fe40fc5fd82071f492fee0968997188222fc56e864316022f9c0ed8fa497cf04b44cb8c41118a29f445f8b33014e02940508c5315321a8c4bd867d08be31dc38546438b7a02140418087018a02fc072856b12fe01ac4c146198bbe262c096899713262fec3528c528bbf262c0968997014e029405080650c8e1954324897b131e17ec3218c09183e1c2c320845f207e14e43b445bd825a265c04180870bbe186462f898b0b7a17ec604899317f61a946298be70bae16fa2dec12d132e177c4cd861918be262c2c380a7014a263c62088bf117a2c0456a87450e921afc36083911326180c300886b1a3e1c342eb85bd12c640f44bb4c5f825a265c4cd8587014e029404280870be617d4671898f0dde1d144718b270e32191c327897b18be1c2a671c5f30bea33e265dc0a7014a0194819861b0c3e1c2a65cc12d132e029c05280a10c8e192438584630c82263a330c55b0d0a1d1230cc5df133604b433089968bbf177c604898f0c3225ec62f812d132e262c3248c7b8d4633c262fc0a7014217dc338861f181736f422f4c0980c601942fd85f30d79186660585df0b0e04b44cb80850106021c3278619181216ac4c184fb1fcd186605380a50c321c3c35f812d1976265a605c5df0d4604b44cb808500c61bf43b287530c86263c3278719117e2c04604873706ca0dac6bb8976981304b44cb864f0866177c351806300ca262c35e9033206a180c300897f10d62f5e28d8a8d8a46037c2aa46438bf617cc60545df825a265c2ef86470c862a344c38bd70ea630244c785fb0be6264c4c58c218d4a33c2604c12d132e10cc32385870c561c643c088bf12d62c0458689770e7204b405180a1010a018c1b2837b1aee0d741ad89730d02343419880bf1a1604925ebc5df0c8e04b44cb80a7014a0214031870d0daa1d544c98719117e2c0439a87390d4a0d944c58d77167f2c344bb4a8d8bbe191c2c380a7014a021404180870b561d944c1870d09f61afc36d8d07131d190e09689970c86177c4bd8665131e19f44b786711316191c2c38b3f130e2a344bf851b0a821e044b54b3f825a265c3b28ccf18c12a3609689970b0e025c4798719117e231445e88c716662b7453e8b6d0efa3aa42e385c909e631547cf8ab902b61d3e77284e08d23213c270464387ba0f94096899700ca190c4c5903f081a177c32386650cfa11544c7896f0a3e310445f8b330c1e184c35281e9132625cc30180e510d5190e30d85df814e0294385874f0e2104b605380a1010e190c4c585f30bea17dc096897b0cea10c422f861f0d2104b6321898b0bea17cc4c7812d0bbe029c051866f0d221a8c54689870a761d9c2f6897f0b0e13cc5ea8adf98362192546c5c30c86262c2f985f50cde1a443108993131e04b405380a50142107c546870f0e4e1d8412e899b12de1b0462186531a292a7664a8632951b190c4c585f3131e107c2fa866f0d22187c31086a3086617e42fb886b025a177c0428083010e1afc3798a9d1d3e291c46a8c950c6618ec329820d15192a7658a854f0d2703942914691814e029404280870e161c443b086ee8c8704b42ef80850106021c03286070c8630244c786910a7e14ec56f897b130e0314610841f0c06180443580e51d3e1a4c59f867b153a25ba349c087010a020c34880650bbe04b43038adf1842180c300886b01ca3a7c05f8c09131e14fc4bd841f0a76261c3498cb90ade22144c18b6d181d2cfe05380a50e161afc36a8633133629f44728c428d23302430380a7014201944bf903f0d2225ec33c8b3e8d23190c0968c7b0d2204b43918643014e02945eb870d0d4640d25ebc691025a1c8c604898f0c86177c35f86d50d32266c62f898717ae29a262fc5df014e028c2f68587182b13cc68346919812263c321812d014e029463d84f3083e305435f86d50d2234144cd87110b221d9c4c34c15814e029438586a3178d30263218607025a17ec3318c0b1829190e303812d00ca302429f897b2066192c321898e9813191c30380a70142019481f8643131e192c59f897a8c87191c303812d014a02842fd85ff1812190c3208c5f12de40b4393825a9813029c052806300ca302259fcb3f07c2117a65cc98f0c06018c1818607041604b404286a3195225bc1158f0a95bf14fc8198522951b3c2c4b7412d8bbe04b44bf851b15be029c0528085010e))) (q (q (ReplayFast.packedGroup 6 0x5a40db5071828a0d82837c6c113b1380670080d68fb31f643e8506d842e086c0f64fbb8abe156c0c28fbaa0d71b843ab50698cfa1c427d1c2f91f45419e0cd80c2a0cb1a8c26d8706a0c7164453484f311c62384473885b16e22c043be8c7918aa14b439a87391efa0fdc0af84250d5e1d3a4cbc997049f01841278050a0c31314752505f8206022282ec73520b7222c5bb50598e120a741775057817204ea82aca491116028a111c22304b1411e1fa9046996b32d45fc5053883e1b045b550518146222c4b1504f9602028a826c6c112fd2f0e56a88250e921d142ad82c7097a2f0a825c3f52093107c823c64b16d5411633c854508b5410e17c89caa07b127424450358b12171a817c4f3205b3d7c39a502593ce07a44db502383360eca810c5710ad2059c0a7500b80da16127f3c0c1029d3ebe4cf8c1d1395003e0308015001d3e9627b81e314b53e7e13b835a9f1f05bc1c74f5589e6297438a84250846203c66c4a6794ce29c27a4c46108c612842084f4187ca118279cc2d91c73018471c493b8c9a24ea78bc64b206931d61788c748d4f1a9c7aa4f1580c2058c0394ec980523b2252bc02914ad388e01e8f489c3700ec70d4ae185e62b82466c91d1c4520de32688cc87ab0f5441b4ea98c9a3aa2789c09f1e253c2e01e8f148c3f187c8174ee583a23e3a758c5fb1e2d39ee0308017002a00644414e6981be030a71cc0171c7121863de88609caf2d546574d9f91aa1ce26bdc3e50c5135de2c7852c9a6f0dec6574d15818a1442688c6bf170130460d48c1096832d047be4d0d80d23fea685c58d0b8d341e64285689a0b1aa45304d01962a153a67cc535156e2d125bec85b16f933d60758cf386620c7a671c1af1c7533161bd8cc499a30dc439b4ccf86d636aa65dc39d1fc10a4614a8291047132e67d78898991b07441034c878a82147a63bca471d3d317e075832098bb0dec6cf871898930dec7928f4098730e4c6244c31866215040758da6983f0be47ec4c1d87263a8a604c4251e6d2fee0d7837b17d70f1c1e682b905cd2f9e5808bf897930bc41954b95838218425c3c6cd167f1d1c16186349633076c6294ad3992a344255fc01d01dd28fe65e87469337150c73d48678b2213cc43349979e963ce4231429385260a641e64993892a173a4c7c29105cd262e2ca8c30930f1a94615861106ca076c18d41cf839e081a4bfc39d0c9a085c4bdc8930c6925de4718b711c8525ce1bd8cc5148d25be531896b8b1a2dda497c59114e232346e347718ee20b9a479c4fb0b362f5243cc749030e14c2435c3f10a1120e63c48eb0905b0fd43c8cb8718f11d4656e879f0a121a2425d882c8c870bec4584619883e3da441c45df81a60dec1788a67010d169e3bd88790b4d160e07d85a50a6110c62618e68861f2db456a8b1883c307ec19041a7873e04b63668746814f2d2403540a386d61cda050c37d0789021e1ce8a70810b12142b44083834e1722032c2930789018e1c88db680c304b44cb80a70142021c04180a3131e02144bf80610bee10c403188d510b62c9c63c871907ca191c3278bc880c701842fc85f710d6020c187858300ca021c2fa8ce7167d018609689970106028c042897f09e6263c4c5864900ca01842c2885f07ea25ec81f80a70142021c62088bf16022fe44c98601086211742a3896b18ba25cc56e850b018a078403187390e6a0d94306832117ce081a051c62b0be61e42042c0830b0615cc4c3812d132e0c3c0438065131e02144c585f50bee17e44358ce712ee028c4bd864f0ba31c642deceab117d028e04180870b0615cc4c3898f010a262c2fb8431014e0284203867108bd02160968997204231044cd88bf1602021439a4097829a0d82042c0830ea2333a041c097025a265c03285bd12fe146c2e8898b2066020c324898f181232e2041c12d132e2b3403280970b7a25fc28d85d12066262c1ee83e50146021404180870c26183c35289930bf6180c43580e51d3e34040f48cd08ba3146c09689970be6263c6798719118a29f430c45bd8146031404b85bd025a265c0428083010e01942e885f30bea17dc4c784890ad2260c8128b8700d5174604b850501460314096899700ca262c81f8c870ba204b44cb80a30b7a025c0328505207e262c6438b9511aa0214041808709ea1cd44c186a50ad6264c5fd8d7a814b1a9430840a3814625ac2de80970a3e25fc0968997010a020c043806509e61c745e988bf01a62b7458089730a1207842ef86430bea029424490228c87025c4bf85df07ca04b44cb80a70142262c64383f517f625ec51f86048bbf0f9405380a10bee0f844c5845d07ea25ea051c0970a3e028c4bf41e18bf2180c61c898a814716f405180a7012e17a44c3812d132e29ac55f40978b7a04b44cb80850106021c03285df0bea17dc2fc848910d615a44c1864312d6025c4bf80df0a461864569871c812f13ec2fb85f910d602a42fa8993025a265c04b88f30e3a2f4c45f8add160222c463c87390e6a125c7cd83050d560782321c083010a021c2de80650bbe17d42fb84890ad2260c27d812d132e17e4435871d014a22fc462897f116229f430c852301ca18761788e9e8c3304b44cb85f3131e101c4bd864f083e18cc35f8cba814b13d409689970be6263c05380a50e3a2f4c45f88c5018a034c56e8b0114fa) (ReplayFast.packedGroup 6 0x3a3a8abd157071632ac2b7814d22d30f7404551679932300a8abd157071644fc1dd838b149624fe2b78019002a24fc20851658b0e458e897874911c623845938b010e3228a48b0cbf91465455e1c591570ad1457605f913ca2af0b3416d91470e1a1d4c1da514788a21284209514180de01c41c64cab8bf2180c8a08cab22aa005c1d790f906aa32142b48587059a0b6c1c883e5228e17fc8ab86470cf645728afc37b13a945768ae87492296238c4448f5ca2bb28ac4ee89c9146236ec8acc2f106f61ffa8abc01f22ae45628adc1f70561456633c870d094210328abc725129d451e8a08cab190a15a42c39155002e0ebc1c883e50c8e17fc8a4871f228e22f458b8c28a28332ac8aa80170bf245028aac19f22a7065c2b54ea79c263a9a8a0c603011e450400f801b21f2053c89e915180de453e89c840ca28317e48a0514d875e0ec400b5141a28232ac00f83e50716103c2b486650cf2067c00b83af0cfa191c1c886032292161c67f912d945644b48a2514b938228945138917192e346a8a2cc3b139145068a0867119564504228801f08220e2c89f806f228a0ed28a4d133146d451e4428a7315aa23143a4871b146d451600d814f0ada005c8a1c2cd05b61d4c3865141803e17e4207513f833e065c2b6513d82c6053a5f7ca3117de27fa655ccab2277024c04883b2a273115428f4b6385e62d8a205c67108152e265c48718a26f28744f489d71d7e26b284ed09d137d44c627989e0a2431c645194cab8bf2007c6558679081a126c890509f93fe272451a8a2b1462107c611909f1109448e4448c951eba447e5138a2513ee434620f8c4a9ebb184c61189d903d22712655d12307220f943238cab1eba161c301912f21a2199c67f9132a1a3448c7ae8603195616a426484d70126007c1f28647222e01c420684550cca44c27aed1231eba0d54655814506b2007c1c883e50c8e15a423b848309a21314206807308aa199433e91370bce43440ed81f7223e444a89bc3e522630e4428f87690e1a0b7c8979133226244cc39088bf117a2c9c5998ad50e8e44ac61191359f922762898c0eb22621c82899ca33145228bc48b8b57184544c645e88c915aa1e148988917221a1d22898ca1f11e226ba897ca370e3244b65438c28a23f447c8958acf1d0f3a1c519512b944e1b045124cab9eba0514048801f0b66292c23b84c5081a115422b867d195644a63b285e6995701cc0dc851f195602f475981f7202d448e2fc9122a24f28dc42f8a0ca24b1c645175123871644865259110a237446c4ee511f8e8e238c4448b270c26447638c8a28a23728dc4e48a2b223307a4567511785de44563b4870ca22728dc4e48a2b1b763e0c4ee5111812602441dc50c9842e4322887c333063544362c88a1ca217164451051098b22286a883c31b06420cc4078510585e22952881c44f0942102a839c5730a7213bc77990730bd144062de871ca1ff29ec1935071a02a41c287ec2d7077106560ca80c102112a9e20f84f3087621043e743a58c922a9c31a43a387460e9452050fb8f3e2242871c2150d8a18d27d2c01721c539b654c8e6d0a223e9428450f99eba43de642856e95df148c0628aee844707d411150f586ea1cf25d3c4ef174d43ce18088ae9bef04d46fb50f186e23344877cef9069543b65f490eb8f7e04ea874c521128e03ba872ce6721c9439e166870ca1cb067c26b82db21c7005400c88b69ccf135c0cf82db002d06ae0d58e66a1c31c3c38382a905dd2bfe1b58ea315fe207286fc9f7185627ea86ec0490e422cc408b50db898e10b286cc53d2116147a7c3c0551f0d41de2d69076a1af1b6486ac2eb0e15434e2798a5c9f831b247e04fb789e63edc38c50d180e6433e38186fd056143362b58569028a3c7e23f80728fb30dec01683c506161f6c117821f0fb207ba2f8c5f11e3e179a865c53f0cf234d21a6c351069a0bfc180837506e62962864c6c119ee30f2585cb0b1265431e3768758a18b1c042f547cd8f9a06c2861cdd516ed430618d8cab0641019614c80648f5b0a543d650bf85f6083c7c850bd84e20d6a85dc35920f942e636b86d9002942de300860310e942d606f8c86a00b40144e08651144940163248657138501860309004a01b0184806501780c2405a804c06120112c460308b10802f018400b401580c2005200cc06100312d660308b589b3701846cd4a8b80c22a2a028c06100a1014e030805280e701840394deb89e637aa859c64903d6184414c830aa163018471c80150032005c0228644a15f192430750ad80c215ec2bc8072a15705ac7a9509981d64262099c79502661e82854c5ff0bfa22e2853c5f70bf222e2852c2ad06413a3e03080191d1d336e03085b30b6a336a851c6a51e2d428625484ab0a45427e54d9078a13b085c50e509b958e23d280ac061202942667a9831f212f0aac0b9838ca12b0abc1568322a12700c405150918b8e2dec3a746f58bfa17fc43a46f38de61bd2748c06100323a42847c1671fcd36760cf8d9ca11b147c29185390819422e030857d0afe01ca844c8a10f29421e2bc856ea10b018400b8015003221c283fd07f0d41420e1c98cd8a1031b54350875920ff180c83ec2d304f941ee0b8831ca0f3085c32986369d73067475c507780c211fc0398577027e15aa83ac6ed0ebd3f9e0ca8fe6a0e7)) (q (ReplayFast.packedGroup 6 0x44746118a33187627128e1c569232e47060488c84a24322245938c23224146fe30281d9002e075c37187590e060b72727c9e714522754179836b0e32393c1a751bd9a9a23ea140c3bb0502137c206840f00de129c8438fa71912053a31fc9ed13ce277c4f4841f1aa10a0633286db09be103420787590ebe01bc03890870e0616d42d9814f00360054140863f05b946ee8b2873917f235327d7cfaf13a50eee1ee83ba971f16a426c43bb971e0eec253919d8cde46728dcc2d3059a0ac28dbc3af0b6600625c7c3dd171d46d65e689d4a3670ebc1d880190b661b8426c51b18ce619f420651ab8b22287a8c7c19f231d3f46516910513892e3e30d83bb094e10342288fd1235614642b98b8f0ed2439c1dc819b0296067c8c7919f8c06467a7eac877159e22e27e8c61b077646ac2b98b8f0af60ec40dc83af215a14647e884a707220f94206845723620aac14f867d1faa0c741b0833f032a3e5a8d8c3b1075e0e444438fd49b5b16cc3738dac9fab191c332867d067604bc7ea82750c061b543508483235f005474f8e7b1d22441445c4fd5a35e276c7ea89b0a35f1c6445f8b331eba28944e0910513a946b60cd800ea3570eec5ddcbbb176d3f462898fd09df30dac77c51a993da1e1c4ed4967803a12144b351a78aee01ca8d2ca09234a283279ec9ed13b60dc450589ed1362276c06982f31e79469648b8a06a34705c40b98320a33703f44d0519385b61d5a5c7c61b171d2eee3388bba99ff2784898885e971f2e3c1dd8cff0ac2464c8cd51a1a04a2b3a8cdc19f076533fe67f83b49df31e1c77c834899ff0eec5c78cff08a2129c1f283dd0822146485686030daa2a3c8cd83b32046065c8cfc0c30111466e33e86650daa0e4432382d3059a1c3430191571c1a235439c83650642076c8b2861314e6231438d916f961a27b28b2cb0d13cd383664c8b270e3627b44e38e0d145d33fe2538cfea1cf0b6c8734cff89be33fc2064b8f876a0eec5c78573094e0f943239165033e1d4c3aa85b322de466c8738019233b19e4206519b8b661d543a9819f21ce466666d91958032005c00a88b510ee1a94566860ea2cb0eec8b2801d07b6259a8b2d18f0776129c20691650765463e0488197190a15c28b2c3bb171e15ec049808f190a15c40a78665191144fe502879114512e3e1dd84a708262edc8a3838b07220f943238b8f227e19e48b2514385f23bb289fc3bb07162edc67fc01d12cf259c2b84cab85f237aa5c7c01d12ce15c40cf87530eaa16cc873801892cf059c0cb814e8777186c1dd4887a02a0c821ddd143227e45541dd8887171e46244b38cab0722191c8c783fd0cf233fa8c7d1552312161c1c884df1b621afc26b90e5003222cc2fd8e7b0e9a45a64718c9516c9450e89f91550776221c5c7918912ce32ac1f287530eaa16cc2d583dd1b6245bc26f8455233621dc1c89198971f221c2c383bb12ce32ac1c883e505b60ebc16991691b62053423f84df06c2405433c86470cfa2e3c51b89db138e446e7508b76971f1c7c45e8ad50e92446a443d13f22aa0eec4b38cab07220f940428a75219a15ac2b4808b10ee023413a835509be1154228918f171e19e47479195110e450a8cacffd23312e3e45b808b011a0e4432386bf0cf22e3c747518f9956259c1dd8a75010a15ac1aa90cd04ea15a41f286470d321d5c8a18a73118a1c7c5a988b8a287191c30981db219d44fe1dd896719560e441c5913f207215a48b48db10eaa135c00c85870c8e103c33c918e9b631a841ac856e8777186c1dd493f9b6200521ddd14322aa0eec6558967127e45548a18a4d0032005443b839107ca465c3aa87530b5645bc8ca84552332466e33c88b8a333006478e80150c8e2b3c38c88c90f0a1c3433e82df10ea07a474f901f11e2229a8cac4df232a10328cbc5690ad6137c8ae9138a287259c49f91552326137c22a84510a3e45742b59143076924fe1c5913f232624fc2b484d7207e4656038907e927f0e2c49f519385b6374483f49678c36259a67fc8b70b0e33fc45c5191992e245a8c7c8b919fe22da8c6ca752317453c2b45189802a133c81c51878f2200823ecc02f0fb13aee4fd89c5145a3aec4d751858d0e0d22878c2f321e140664f49019136d3bde77b8c78a30727b44ed82f306953aee20f8ebaa30328dc51989fd145e45fe48b841f192e312a012c02511f145f689889df13d226dc1df89a0a2f344c462c89a0a2eb1d1c7e4906ea2e713cc6efcddf122d259e4b38cab21f205348a7915507ca45cc8b483b8a2e715a432383af1496006445a88770d4a183c53988c50c0a1c643318cdaa29f32141ed808ca04b40944e5506fa0de275a4b3c96722aa453c1dd82db22e645e41669174a2f728a451989fd145e414e3529052a2f3453c8aa83bb012616fc8b9517789be15a28bac5d721f2457477945d78baa175c3864ea79d4e258a8b9c0931a0d454646b80a28e4745bc38687230ed1453e4b390f9032e45748a785b30eaa1d4c2d5916f21ce006400a9151029d45c6198831ca2df114425084f0a29f259c87c819722ba15a424d83db229d455e381867d04120e2415849679956455c4b3867907ba103a8b6c2ef0e19259e4b3839107ca191c8b2838b0ad145ae5438c2292cf0e2c89f83e50c8e292c00c8015081e22d443b86a512ce29cc46287190cf2) (ReplayFast.packedGroup 6 0x217c91a5245970e298291aca07137641345045133873a44ca8ecc919131228a45128a05138228ac43b8a2723b244ac0df8719118a33f46f58a7d0b4a02bc8718e23189548be3019187117148b60a585ad0ad9476651491d91409453e53e8d1aa2530e748c04d798b5644a21c5c49b07164054312835b06ba221c0a68f1504ea09c48a742818502198c9178281245a48d433c919d09be01bc03884a70ad215bc75b8d790b7e006c64480930dae4912923c8e3192a40622ddc0930b75491613e86a0a48736b428f522f850248bc29d8ef3245a471433c924189be36b291fc3a7229548f67508b80a47736b487c8c850122457291ac3bb050248bc9169234a47328944e1893313ad48de51e860ea46b19e48ce876100ce137c03790870eb216d42d986e3239148ce7698b0ca4632944910522f850248b433c840ea45b19bc140522b86420c6c19a80f09f331d8c7cc5229a44226ea913cb0d11aa32649105225917e2c0490f4e779cee3fea5decbbd1619488e4fa8bf51439488610b8d48a43f1ce41b58bcd139548761b5837b1395386e70d8636a43703f47055219946e28c44e489ff242b107c90a521793da28cc4e38a2f0d82346c64b8a48874b27ac1d289c4a42b47a438f521385f2346c2798e6aa40f27bc51889c924020be410b92070f49484629e901ea41f1b0460a520d917e22f456e8ad50e8a482c3608c79140d482e63c8a08a2931d248a486c1240948260628320a40f29f45f75205872e27a2901d10b146d48062798a0ca3ff292462189e4a3fb16b48fdce270ad547e635f8cfc874b0be41d251f7a10a258c7d251f5a1b20cfa8f9c56b0ade16cc642413d869e0d240c1813ca3e328745b289f4a3df014c19e8252a3db31644d642bf869e0d2c15f826aa3d716d48ef51e9918a29f483c51e5883e41e28f0ce8f002e217c01051d1940e2f544f851cd9be22612140c61b05012a16542871aa3870cfc491519792c627a28abc6e91ba1447618689d49e7b06e47cb4eed8292022274ac75f088e15a2727c1fd06351c8e18e824b0641175e2798eec88a3470c87c911d0a3d111e2688c8485430a8419043a5874e2952140c44705020f9432383a5094e2edc28c90ad238a10348d884510cca175c39186990c0602240a48571033a030a391c5d70ed2389c38682a5054e467c19080f7046a455c4f645d78ed2175c36c90b90dae005c43891011171175e301870d053a0a9417482a70d42120c8f243a5888e0a041d291b10cfa01bc038849b081e473c2b78dad1d6e35e400d90b90d4209f428f809305d6175c3914e278292393a1d2c281074a389c34c8eb69c4f0e94140863f0cca114422a84471c4e3cf428f4e27811e10441c580710ad216b488b43a5850218fc3328e270d7e1b6485c86d7002e3a4473d8e8f10ee085c1d24e27850218fc332844708aa0eec32391cd0806147c8cb8dad0b0e120c71386030d3e3a548e3822900e60ba416e51cd87ca10441c5806f0ad215bc6bc85870262180c05491e1239a410c5bb88e311c21ea48e891309e7b0f943238f3d0b0e16b4713823513da279c4db902513d21c6c8f3ca871ce9389e0728603116e21c471388b89b5b15a488e856e8c7f17ec3404447850218fc2538447081a11446d686d5176e42b430191b10a32477c2da85610d42374414f82a123cb0c848e351df8776019a8e3c0151d2242147478e9f2343381443b5157a0861c8445f88bd1666294461789e7136e409473a89e89e7b15ac8cb80bf1c9f180c044463f87760a0403385b50daa1d6431f867d0bf6115422891c708ae191c3018e950326479419d80bd1c9e100c28f807322ba455c34f856e9c9f0f941c586a10ade097c0988f3d0e3a22fc40990431c9e477c8d051e5a3c2147c80f80e5114e22ec43888b923c706bc1b583931ef54786208838b00e245042b782071f4f45741904e9580de104428f80ed01c6410c441887510e222e41c98a548c7f0a042fd86d507ca191c26f840d081e473c34086a10ade3e9c03785870b56097c0988d7922ba02a428f8555228245c4821863f124a25844ca89ed13fa2884517841f0726477c52e881509fa326441e8e9519b118fe38c88bf118a22f45938b33166a204c41f8b6d0886410c31f91df87260d4231fd043120a25044f389df13ca272c4f4863f21663b6410d91dd8ed62fca821c2f12085476e50f9149168947364cc892912ca28ac4f78a371462272450682f9042e1c7c45f88c5117a2ccc4588a7d14a2184c27b895f0c6a0c9c0ef876f09820e8a88ec19922b92d5e294863685030a048e6858707ca191c5ab866722392d5e2c38647225a476c4f68a2914661a944b18b570c1d476e8b1871b117e2ccc8ea512da25a28da88ed11d225d47662798b88a23b447438c88bf117a2ccc56a874923ab0e9c8ea4f7f825e24c47bf51d7945628d46148a3d17f147564f38c2313d547368e691c50ad2470c1c551d393da28a451989fd138e276c3528bc0a3a3204c1b58d5aa3830e5c4f35073a03e15a48e09072a39b0a041f28647239e199433e912f239a44728e7c4df081a129c2b451cd8e3e231445e8a7d15aa40645bb83a7239744345a28917143d45261cb89eaa23b27b41d3914885030a0433e911ca33316cc2da9198a39300540a751c78b561d942f391c58ae62eda88ec3e50c8e46ec46a8889164e))))) (q (q (q (ReplayFast.packedGroup 6 0x183c88f51f393f627144ec8a091b8a26ba014c3dd0051479e2d985b50eb21b8c00c51e18b6639dc00c51c191c62dda8b1c2f10ffd442e8b189ed146628a488586a520a1458e38c88bf117a2ccc56a91db2382458c61191089f4f3e4c7d351c198464702862d0c50bd11c1615890cf0e0a17b28cec64723331c648bdc8bf22932c048dd51338726279a890d1490e8942de85b89faa2370dec6495119a02a0d6a85ec37b20dd42de5048a2d1acb13cc5ea4cfd8992135c3864029805233f46b24f9f988e270273bc7611a7d33f667e828104a600a473b8e310ade05146d9919c9cef33f40148281077639dc8c690bd237d39de1f28e3120723adc73b85b3216e3e7c00b50b7916a191c33786790cc61d8443b88b311061d64352841f0d7e2daa73bce310b0e39dc0ec835a9fab1b145304e778cc619ec81c8647116a22dc44190c910e935962b4849b233933f63018d6500520a04337867909be15bc1ab86a10daa33f26b2c3bb050235940148cfd123f1d8448f4cfd805219bc140867909be40e433d8253011a022c8e78eb7223500a614080291cee180c2c38647216e3f548d8849b207215bc45c83570d421afc36a8cfc9fab42dc1dd8281005239dc301861b04a6191c1b28d0f207222e44568fd510e9343e2b38d0ea16f186c73b8587005244cc14083bb07ca191c6b290b7236219f424d9039117220644298883116621dc38d88c5117a20fc56a8b6d16ee22dc2d588bb083e356476c8d510876137454150b78c3600a4140825307760f94323835d029a42dc45c88ad223221da889c5b5029a2eb48c44e778ad2126c8d8861b04a600a4140913307ca191c53a86031c3322e44568877110621d439081e923cd00a614091f31c623adc2c39133233238640df861b07760f9432391130cfa47841ad8277002e16a4897916322f61c648908719117e231445e88c7166620fc53e8ad50efa110c88f87450c1e2b3c61182c70d5e00a44ae89fb1cee287a8f0d113236201c4129828123e638c42b79161828a0e3a890c8bf118a22f45938b01107e29f45b687370886447c35286af12ba28b449089fb143e356476c8bd517e602dc3b55113a332186c129828123e638c42b781450b0e44cc70c83bb07ca191c340911323c20d6c1388073080644fc90691210e3223548b051e1a226161c1f2836523c247e48f58a32a3e744cc8cc82811c32186c12983bb07ca191c8e791bf0cfa09c41ad836523e6444a8fcc721117e2ccc7ae91e0a3e744b48f58d6c9c1313cc70451998502386430d82530776191c8fc91f3028a0f948cc86e304ee0d6c1c782e903ae0b728fcc3bb1d29476651991eb1451386689982810c8e46342c38e31207222e444188b51c320a0430d918d1c6240e404583e50c8e46628dfc5690ad6126c0a280729c33386445b463f8cca199c31f511b8b0e462474f8fa522363a42899c65d0502199426f864704a6199c81c85ff226535b65198a2713b235b44e2513387ca44ca8b5c5ff0115452e51889c913fe0efc4d95133917222b443b911910e9427e12082dc9fab21dc6b6c1e91545256e3608c4324450e2e13d836284a70a041dd838b04a6129c28c90ad0c4b40546b6888684a70e2c129861b0c4a115428b8729081a0c7c03881d30cf6081a312c2530cc60e2c28f80e50c4a094c30d83bb0cf2137c8e78fd512b6094c1f282810716186c80f83bb0cf2473c2c384df1faa180c33d8647213e07641ad8365225a3aee8f58619932225744fd8a2d124226bc4e286191d7544b61ce914a9fab161c75b851f01ca407c2d98fd51166220c4538605083e371c4348a7d20f219ec85b4fd58c0646fa312c38b04a614ec77980ed2422186c33c840d09421d9c2f8425385020e2c1dd83e504a6115428b862509be103481c8071225a3f542fd85ff011609fc1ad83651b913f5632386812266076c0fa8fd4a2671a04679855499fb33f445b512d8716094c14085170c4a484489686670bfe470a896c3bb07160a0412984550a2e189490884df2072473c2d485871d6e0f943238681225a44cc301801703ae076489782eb225247e416e51338b0e44ca312c625228f1024443425385020e2c1dd83e50c8e147c07680e504a619748b584df1d6e199c31f85ff2152022c8a3516b87ca100c80a807306b60d74138827504da052c45c9147811a4652129c38b0a3e0394076901f05020eec1f286470c36451c24d84030ad2161c12991329777220c5dd88b284a70a041c5864707ca0eec80f851f01da039430d9147093615a42c3840300a61a0475b82530c06292c897864715da44a28a3d01500e60d6c1388275117221dc44188b522d6310286ec0fd21b944ce45c88b3114e220c5ddc0fd1ab1094e0fa801704ee0884175835b062a094a1c5cbbb0716115430d840ea25b16ac033438b8c36103c33c861b081e199430d8281228e103c1dd838b0c8e44b433e91d9226547ae6118a3d18554786514912b19f944ce1f290390822122c89980710c0647842b485bf09ae024c88b51e18122023c3779116a3b3186c1dd82810716191c1f290390822122c207867d2266180c52591eb237d44ce45c802110ea022c43b803510a60234044871923c222fc56784f709f22b745808ec90a22057c39c512d8c360a048a3840f07760e2c81c83e50c8e19f46bc922f23b244b491a84f32266) (q (ReplayFast.packedGroup 6 0x22fc3608be71f3d047657a84ef0a7215cc7fe90c50dfa06340b08029036e117408e851c97ff275c5ff8a24a4f727a436089eaa43329244f040b385f22d8c6178181016629ea90bc5ad0ad5460e2a08a38a1bb49e48568394830f17d40c3501981da437277ec1430ad5138e3bd885509c5387e1b882f30691138e21f84410926138a0c3c6710ce6191c0c39218874b15cc9084187830e19cc32392170e3222fc46288bd164e2c0453e8ad52032387c1d28a2d05f20e9c1b58efd0e6d0e9668d83a49c3f270c70f89c48f0704c48c146978d2e0d820c3c1870d6619cc33886b90f062d628c0c39d146d1e0e0a286a30c8e1e0c80a835d072233c48c05279a15a15aa3c1c6a30c8e1e0c51b888f13b949ce03386710bf217dc339864724e605341ae836511f628bc4e389fd0e72107c46a8c9520f149ce2da85b324e549d633886730c8e49d41c89278a20b0ec41d78015220949e693c8a2f138e276c937d26f179949e638f912f118a275c4da8a7d24e2295293ac6710ce6191c03385b30b6a17dc93a814d1e4e0d741c7806f02e649de2449038a4eb17e42fb927381163a3a925c2f11bd546268c48a749d1f006473d8e8f24963a42938c2f1139a47944da523d828a18fa882c391075e0ec48824a4ba47a292a882ce7b1d1e4414748526f842e235464c8fe0a4db16cc83551cb86ba158c0335105a20a3a7a8d3cad523962c5a8a7c36305ba052c00b5129964e30fa892ca630e8d43768568522a07f05348948a749a1b15ac2b4814508f601ca67bc14d14ea3c9c1ae8571215a0eec0b985eb893a161222cc5ed08b217aa0c3c5f5030d256e00a8e8e8f2713cc67643bb8aea469a0c3c1870ce219cc81f41878776161c33886730052191c3c98cf70b0e061c686898d12b224744e189f90e3222fc45e88c716022b543be90dd143a256c93550dd8ae6484486e8522830f0c0c2c38d0d131a25645168a07224a22fc45e8add16022b545b687450e92390c0c38fc10f56453c085926c9eaf1aac7ab526d98aa1ce40af92698156035a8a7c4f323d91e4e1dd85870ce219cc323879319ef28bc4fe8a330d8233dc5b247938c8e161c38c8d0d117e22f44c68959123a28b44eb8b0115aa1d143c98748a1bb031486e89ac9c3715cc28d4d0d8e32231445e8a7d15aa2db43a2874916ba1b044c8892113f6271476c841f1ab2386c5ea495b8e921d1416390ad0e7217241428d0c877719c433986472432453c1dd86710ce6191c4ad92630bee17e444188b50d8249a4853526b8a36148c0758554a4d317dc2fc8bf51165256e323895b145e27f45198a210d8245a4621495b8c8e1c6445f88bd16022b544ad898d12b2247451689d7221a2c5c3a287938d920e843c9495b8e3222f45b68ad5118a29f44ad8991124227ec4e28a1f168a164420f891b1ab22f5476c8e1b830e13fc70d52658d9a1e72931c01b029a29d407291290af2080c44352578af2221a8a7c3bb0ce219cc01486470b8615cc53a851b0a4614f406290a7229e26644b28a31146a27244ff89b3083e012438f88c5118e20fc53e87bb088210fc31990e3022e12dc24980fb149e138a8a7c6730c8e1c842fb85f9118a220c45a914f10e9256e38c88bd15aa256a91ec4810119483e2408018a01701c48054ad9937e346c50f43bb8ce219cc3239219077619c43238ad9145e282c4fe8a332406483a8bac59111751e0e3c18a2f138e28cc4ed86c1247944be7c58718a25315c424e901522170d741b082d304fd42f63b987e887770eec53a86710ce6191c90c90a715b3191c3398671073a2c0c56c89f9145a281c89284f3124e22fc45e88c915da2b7456a830f0f0a169443587470d9223341be80651b552b6656c8c8193f6271420f91e9190140fe32392188f071c8445e8ad5164e0e748ba463f85560e3a205c8ad110622e488288748777191c33986710aea15dc03983bb202a080c19080c50bee17e4205839123021c6c45f88bd15ba2b5462a91a488170d740a6921922521e0c01043bba4ae235439c88e324320e7485e87468053094c331840b0776019c01444138032052c2b8402984a600a481f92630c7e129c1f28647082615cc885912ea4c7498c1298029094e40fc2b983bb215a146431283e50c8e18fc333912f24ca271c51089db24cf3a845bc52658e3222fc45e8b3316022b549328c2323f149968848b76a4c740fc01484a704a6104e3328412a07f19741294d21945e271c5148d2113b5186e371875c84a700a425382530c3640fa930c37b13b5497e1d38f2c95b31c643608ad8a4bb28dc5de89ec99ff174467f514ba402452a92dd0152455461e7478017230d496610b89baa3f32f344ec51df8f22281a8d8ca330f2228225c7c4e9171d094e129866f0cf200a425390329c33270c518839d1fb1094e129840b23bd094e1ee825285031ce41b589ee84a700a430d8573215a129c1dd83e50c8e0a0412991b124b2475c793814d1c3209c41ad836523b247e43909109117e2ccc7ae5259a15a180c793814d1c31495e64a8b270e4228bc51b89fd21a228ca8f3c76123cd49564ef89b9244227e2918d2311179494e093833ea4a32c0c90f4411a2922382205c3dd00520eec14084a7249e102c208524f8ac63c9c856524d84e20d8a925d215116549262a1901ea45f14ec862522381e2248a906c889192a) (ReplayFast.packedGroup 6 0x7a494d926114b51a5e80a8696a55705140a986a3132a258449286470b0e49e450592a9144216542cb873518ce4a6c46a8a5f192a085452052a987764332953c5c714be12cc952c84f084d0e0e087838319a54a8e3608cb499a7061c51489c70c8e28bc5198cd31a353ec651e8a469caf0bc43d44c658c06180445c45cb9482138403485ca87070e0c0c3810f1ca1296e505899512c224942798c651f921ff47ff8f1b0f520c441f782f714b539464e38a2913b607a49308e5698cb4a2c51e873892070e7c4814383821e061c0148a29145e271c4ca8961124a1a0421986470706460c70d89b114423ec44f68e5112c6238c47088e711123254580877d1d5208546c8929f1f7a017c52f885518c94a7e36584250c65319652084e118c93ec641b8c27072239443a488e70efa386c5109183193a26c2728ce1b24050e0e0878187145228bc1c186809c1f13842e343839416271c94f83831c1e27b21c1c9c7253610cc32383831442319c9518c2700e211fc2758e510d7e1b5c36c874512b623840a58b011f6139463b48e50a54726544b0892507221d2447188e111ce3254580877d042a249c02f8a5f10aa109c365897e884f290427081a90b950e0e2778111202a109c2d685a912b609e41c1529fa53e13ac0889202a543180c0a688b8a53f4a7c9014c678d5a319c945529f8b0e109c62e529b9d5228f47ac4c5da44e27b2213d015084e29d4042811c884f0eec13a83838c02025c08ec6031171043e0c386810c8e0e0c087811d084e1a8c35b8d9b15da31744ea515ba15a4332213c1870c8e0474213912f13a9109e08e81870706043c2138681106e191c38c88bd15aa44243a48391184e258c4f3513984e6456a576d0ad203203b489c411d8c8e04745764acda03201ca213c029030e386c340411d830e1a041c1810f106e161c08e8427221920de35a847f09d6100c2bc84ac884f0e0c08785870c8e109c35b90ad24f23c545668ca10a45109e0c386810706043c2c3811d106e109a8bac8bf118a22f4580928714fa2b547ac8b87251d20de3238b970c8e1c640c386810706043c2c3811d0c8e45d41ce88c90f0a20dc94d929d813602741e5513d8ad6021434985231c4e44f294dc8c514fa08548d588bf16662d3c5809287161a4a3c4f25175917e2c04593839d030e1a041c1810f0b0e04743a386bf22ea4a6c0428a750c063f24456529b96fe4a528bac587202a4a540428a750c0645d294ad0ad04ea445c350411d8a7215cc57a8ffd218a021437e8161031a00a408e81b70c06147406f8044821f043c3238aeca513005474851df896618ca88bc56506c13e8623f84eb0959381e6c88e069ca3445c3868e2585921a82613d01511fb0d741ad8145252920d63008020884f16444df417f8e8e1b34520879d14be1fc41738fa082bb231c3be88bf166606bc4c985cf092642ba087ce25030e1a04219864702fe26344ac891d1386281c38c88bf118a22f4463810f15ba2c043f18ad50efa287439a85950b2e1ce435686af02ba109c728874705720b0c11c442783be1834288885f02be309a0aec959131a1e740ae88cc82231ad40149292821f170c2198647117e2c047ac8a07124e23243c288bd15aa23143f18add123a25644c685a30b4a13cc47e8a5f251a1f2441a82e3073e0f2c3a381b1058a08f4088810f1712109c7db48fd940e0fdc8ef417f9c4a4a244dd896d127223f4323871b117a2b544628a7d170e23243c288bf250e2c044938f5920e61e6452f8b210fee2904173817f07950576426815d253313842e7528f8b2a165c520892714bd4a2632387191c4a23143f192992511085610a86cd0c6920de4648785117e2ccc41b52898c8e4a249475299813a02643239297842e08f2944c8bf0c8e2ccc75490730c8e231453e88bd14a24a2294ac27500e54a4e35a847f0aea12b2947c8bf250e22f456a88c514fa2e1c5998ea9169e4a3c45e8ad5164225f44628a7d235616945208a5f252322fc5808926a51f231453e928ea50f2c047de51ab807a00ec31b5073917e2ccc94588bd15aa231453e8b87169e2c0456e87430c6a18cc01d84bf251938960c38a251382191c38c88bd15aa191c48c898912aa281471287470d9a2c844648785117e028483942e588fe12b2050c2e5014141ce5808add140a25544c48919251a44fc72ec4970e6938964628a7d117e2b743a1818b0b8a18d431982151e16397471188b1015e31521c1c64707062bb270dc5391c35328632383e51942094a646c29f1919240e4938902870738945168187144e0e0c8398680906f019441b50738c8e1c6445f88bd15aa271432392870b0e41cc8d5528f8e86311a943cb3314124a2c4628a7d170e3aa45808add124225744c8928716424a362d28a411f36297a944c21725114a1e5048b331d522c0456e92871f373e6c39c528b87ee1ab430752898c6e14ac1965287941224844c887430c663c641fb91b09c4b061c7128a25250b191c610528389763eca940cbe7117d49f65998b01130d41ce29c857320e6146a7e8c18d02c206da712c6470e4222f456a8bfc8707061c323927d07050eb62b98ffc870727144ec871b118a29f445f8b33144e3e0c3578a2d124225744c88d6d1fa20e0c62383ad0d96389293ec721117e2ccc93e89c313ae289493fc1e9014949f639088c514fa))) (q (q (ReplayFast.packedGroup 6 0x2cfa5fac3f516662b747364bdb93b6043c33e89fd030e28a41fa899512c224943238285179a2354444885b186e39b2145c17f1416043c33e89fd030e28a4517828b0d463c5a145c10f02fe0a2a1c1c6b707051f9e2ca85971b22381c5f492650e8d172e34b80730c063bf445c428b8b0e172c9014251a54215c20bfc187021e19f4323855704a205fc4c48a25225627dc5138719117e231445e879f14fa2b5461e8c4b122e0b0c25f8f0b08321f9c4158c01074e0af4355828b1b5505fe5ed8251021e05fc61f4b1f870a393a0bfc8bf166632845fa817f250233320bfc8bf17ce22fc58089eb02fe0e963578b1e82ff191c45e8ad5118a29f445f8b01132225744908a2d13d64a1c5c3817f18ba16542cb8d9114c105fe11683a50ae6148c062817e97eb22fc5f38bf5215a333445f8b01045a148c06280eb1eb205fa5fac8bf17ce2fd4666c8bf160247e25fac071050a22fc580822d03fa221c06280eb17f205fe4648785118e1eec45e8ad5117e26444ae8921145a0e744d79287164205fc0c48f2897b709440c3810f0cfa191c5ed8a2522562fd44fb4bdb84a2043c33e8647187e2f6c6664c5da502287a5edd281117e2ccc94588bd15aa231453e8b0115ba26444ae8921145a27ec5c38c6917b60a5c62e4ccda5022822391c08d0911094666682508aa70eec2a9444385e613cc457425184a2110c3008587030e44240148697077601cc3018efd10ed094622180290b0e141c12843518e2613e47bc81c1038618d43a186cd06a20d243cb81591cf1141e85692790ad211fc78a852284a3191c38c82510886043c33e8647117e231445e8b0114fa2b543918f1f0e721cd414c85069e3f180401485870d2e0eec0398efd20cd1c8e2218587021e445439191070ad615a40a18f1ea20f191c33e8303117e18041168591166627d448a8a0312a222ec1fa81bf17b62a643578f7910bd1c8e0878443117e2c043008587220e1ce41b2872308fe01cc125c1710496468a391c571017e1c8a125c24b0639441e12888bf16021ce4323810f0cfa110c88a8735225e0dd4356829906ca45642ca859722ea07d48d181f5220d45d645e8ad5118a29f4441803510a62064922515993ea2454501898512a222ec1fa8be9037e38ac42f512f93ca24144a0897522ea27a288ac0290b0e1a5c1dd80731dfa161c1dd80850cfa419e323860320cd154e2f385ed036a154a833c8bd15aa231453e88bf16022b745998021110600d4459885310320fd49438b870b462b3c85782972519110e12881870886191c38c88bf16024592221c1870b0e09442219073050a043c32390670e3222fc46288bd160229f456a85078e721cd435691150b2a165c283878706ea275c4b88901127a4912283c9050a0d44564f2878713a5141e4e5894112ea141c4f450678c8e07f438c88bf16022dfc65682ed0c02419a839c0710ae62bd404291fd22ba4232833cb7f06ae09ce0f982730561399627989ce8887191c5818647021e19f41288285169e110c38c4b4f961a27a2221c443161a2782221ca5b118a29f48d588bd15aa2e1c45f8b33169e20fc56e87350d5a0fd42218c5da51a41cc5904a5b961a277a1abcb0d10e109463238c7b030e094408786470e320d5c7c589d486af161c2e5910884a3161c087867d0c8e09441ab915b0706296c89789d694b7180c2c3915b07060bb413a8071050a180452d814d19ee025c2b882ab09061da427890e70d3a037c11591ee94b722ec45680351032214c2ca85970e3222fc46288bd16024a1c53e8ad50a0f365c92243578b0e1804323857314ea43341c18603225e22b2128c10f0cfa191c38c88bf16662b74580825113f2281c1fa87390a1214441b280c50a0e076c184832113ad0946323810f0cfa161c52d8719117e2c0462e8251219a1c644628a7d235622fc5998b4f117a2b545808add0b0e18041ab827b04f2419c2c2847f0ae205344568021117622cc42985950b2e31a45c3838103c63992833c171028a15c42418f610d3b33dc833801486af1c644628a7d235622fc5998b4f0b0e18041ab91590b090d5e0a2817306c10946323810f0b0e296c38c88bf1602317430090cd0c8e043c52d8719118a29f48d588bf16662d3c2c38b0118ba1a741248251252641ec23f831b06ae15c283dc073202a05c41915071a0f601ca34ec647021e296c38c88c514fa46ac45f8b33169e161c5808c5d252609e413d8a5b0ed2191c087867d0e32231453e91ab117e2ccc5a785871602317434e847f094615c438686d720e11a76039869d028a15c234ec4830d3a13c488a52938b0e334c8acc47f0c061a8436b86d90ae241c60a6814b1e3a214c8ba4cd3a0e201ca62ed00b0706021453a86031ec1296e2c3810f0cfa191c2e592a905da09d43008a5b225e273a52dc8ff0562025c0ed81f318d222ca2e5c0290b961a5e27692928b97172c1248251202d0e0e1c282ed0705172e6139015070601cc1dd814506c20b4c8a983b8870709d40fe82b0821f043c1c18a2f18ba271a1c1c10f19a6043c1c186a3138e061c5148a2f0d021adc6cd86b50b962bb48ac89da8b97061c3408a2f1452271c95581530d4626544b089250866191c505869714421cd4633929b11aa233c46c8a5f192a2b543be884f042a2d742e54697830e28bc51489c7028a191c1dd869713b6) (ReplayFast.packedGroup 6 0x16d40c9854d01791546932900b0cfa4a4c5fd91a32016043c2c2855108fe42025fdc67d2016043c5fd916d0aa201bc19f907a8aa31c0433e8051201600a408786d50b0a180c300847f0d424a340338dbd08bb154422e52938cfa4994087929325314a8658689e4a533402c94c91a38c06081c8d15299a016180436a8585071a180c23f82070d420c8413e80dd01154a4e323810f24ca19f438c88bf20162fec949916da346402c36a858509d634fc8b65293960219f4932900b17f6043c36a91a30b0a180c23f86a1251a2dfc8e548cb9be2232c7548ab921214a363a990bb0ae149968fe810ea48b05842b551fd8eca47be36a91df8b561d5a643c0e9190d295e0668a56a2eb36b429148239046245a8b7c51f0a36459e75990f8a24f09d404b50f3829a023284ac5410a3541ce389850a9b4f03a47794b5f8a8e0cc407381b51b4d0afe7dc842314f60caa140d0952159061e58689a0821f043c3238a370e3222fc58082810c8e043c0c38a2b057e161c879867d13fe41cc51b8a230e3222fc5188b33194222f45b688c514fa2cd45808b2712ca24a44cc8b5f13ba0dec1c08bef17aa3b6401784ff23b93a963868ea50d412d7e3238a2b0b0e19f44ff8a370e3222fc463877d166630dc893926b215a0e0c5af512796022b7451b8a23125226645068b7b07ea3e243728f590f2a449c28887af09f313e406b51158d862a0a839d0f3021e0afc33e89ff146228dc2c381871456191c8398d590e3222fc45e8b3316da32845ea8713240244544ee837b15dd44569088f2ea1e7043c87989ef222a44a61b58d9ea1e7061c3408433021e272415f8587145628c451b8647222a451443f88d5117e23145998a7d19423aa48798a2322521e044d99183225f2f344ee51298b0e24a44cc8a0d25162dec2e38a5f109e138425b91dea1e728dc5159145117a2db445f8e1b0b5216b47d289c90b0e191c50692011c8614b42119129022244bc80a90f2a25f3e244ee512994562ccc9458965125226646dd8927116202d475650f3822209e41b08cd30ace051460050738b5216b47d285610aee0eec6008b5e9d13150480f4e339c5643cc3b54bfb83a6081a2f5cbe914be1e7442781a92531154e91089c8884f297c7b3884f0b26109a283c27103ee433a15fd11511aa2dfc88a88d5103e20540878187145628dc49489990c8e17ac89489ef06d6028c61586a31b761ab435785530a0a15ac0988507144636445f4879514be1f943d787f320e6277471982f3150a2fec74482bea0e700a489e4507805241cc2834553830e043c515911511aa27bc05186af0d5a0dac40a8a31146e259449489990c8e155c506892717d21e543df87d5225e1a044ff822d07ea31a438c88bf117a2b748ac855303d9456600382ff038604f2897c67d139248c48a25129830e043c88a88d50bd644a40c3810f16bd44a653a80850c0622da2f5cb5f161a17ac4f75115821e44a451b4b5f946e191c6dd8cf08bd7445430085eb0c0644bc45b848316bd17ae0a585eb24f209d41b045eb82960d741b0819b04f622dc061857102e217aa897c6031f4a22dc13c8096a22b0eec13a86010c06025c45b510785a60d7287dc2f3115d419e4fe8573145e15a4233868921f62d927bcc0c518a93ca6407832c9e3f09b41ad4dd180323c72600cd9b0db2374215ec2bd18013c2e81c802097ef297c3f98a4105ce2fda77ec1af01ad39e64f282f313a539b62c889f49c0f027c04d85ce98bb4a8c4fd4b97883e42b4142896311c623844738b71192a2c043be8b650a6a1ce42e486cd02f63fea0bfcb33160230dc145410f821e19f45cb89fd145e107c323817f1da226544928c5d11c633365b88c950c6e3b64541853498bb46043a44bf5950618da5edc96313952e5e3238b9702fe2dda5dfc09f0132107c2204acd883e371a3f3c8e316e23592353c3311361154e6cb81e317d238ac45783a5860e1432145c3a51c0d0446276811082ff061c087867d0c8e05fc514828b0aa628ca2e5c6a7147a0e022a9ca2f0d8227f41a8cbe711222d92145c17f0516276c17891811f92459c1a6c5270f510a2e1458587021e19f40c3834d215a02142b491cf08fe2b321a6c17f021e161c145834d030e41cc901434d8706456a145c17f030e28a4087867d13fa191c50583f505160d344ed835107021abc91b4351924a25844ca89ed05e60d4446a888910b61ea461b8a9909f213dc0f187730f2a035472543518f0e27b21a6c17f051627b4505810f0cfa27f40c38a29145e26544b089250b0e08b4323855706060d34510855302fe155c323810f045a061c4928961132a28bc514867d13fa282c14589ed06060d34510858706a218042e5434d87ea319c78b86af177e1f9c46a88cf1112216c64a881106992efe1fa88e311c2222442d8c9510260d322e5c0290776172a1a8c17f05160d4259fc6bf177d0d46142830313da043c33e89fd030e28a450583f5145e26544b08925045a191c2ab916f11aa233c444885b192a204461b834d953214247bc84f70382070c31a874309860d340c28350851705fc505810f0cfa27f40c38a29145e26544b089250b0e191c14589db167e2f6c51045538dfa1bfc35b85531b352f6e5ed92a8967f0fd42ca859718ce3c5c59f86af11aa222442d8e6c967f0e046cb8be90f3a1b345fa889111c2)) (q (ReplayFast.packedGroup 6 0x433a578c5b50b6642b42b091570c02471a42cce270ee34574291427d848209f40878765049609043238835045a19f43b885870ea6180c38c88bf118a22f44638b2716022cd453e8b6d0efa473442c91130c0222cc45688bb110600d443b8819083e2f541bd82f107023b6431b84ff061607048ee4859a15a158c13a83628ee31d9436a915b20261804142860304ea1a84672848307220ec478e87191d3e39ec00a8859117e231445e88c915e20dec459885310ee2ccc53e8a510f0a2d9461b8fe1078a0b143b848358496090408786470e4220d445f90ad219a2cd488986010c0622b443b887511ef0dec47b4c7b977616cc2784bbb8daa1d5a125c24b06af090413ec64724a1092e1ab867d0482043c36a864704fa1c6445e8b6d0eb21b541d78603049509f632387650e3222fc5dd8cff0c06349413e814506c609e403385b30b6a444c00c8c7a9a4b180c6da835b04f2019c2d985b50032005463d4cff8eca0ebc1d887530c06180467f918918f533fe6da8c7b19d30534692809698f73e244564bbb8daa09d43508483071a0ebc1d88f891d3d0d5e12086470e4222fc580921f0482191c39088bf16022cd41ab810f0daa31ec13e8145177616cc674810f0c062eec88985b50b6633fc3a9836506c609e400c8e9f1d2221dc47bc2f111ed33fe0878bbb0b6616d43a9835b04f22f3474f4c7b821e1b541dd8db518f649b4674d1050eb131ee08786d518f611fc30186a1251a472a63dc10f00e605145dd875311f92eee0878067161244121abc10f106a1b54301820907120d5c93687570eb216d48dc8551803215421abc10f23fa402c41a83890c060824867826f06ae16cc2da8019238d0d5e042806706ae454c49f4aed8eca1d5a41ac10f0daa180c13a86010d42120c1c68391075e0ec48d7438d9a1e019a120c241071a366c35b893b15da187a1c6c2410c8e00a41c68719106a24ee0369018906b00a4087883500e211fc2bc827d22e920d60398383117e2c0467481fd0c060c84072860106ad0e361208681106e0e3422ecaed00e50e3608782410d0200a461f88bf160220dc36a86470c060e3449d845d0eae49b441a493ba306386c2918693227a36b42c38485114e1e0445d445d821e180c014845d02fa019c41ac5b50ac218048ab8551802a0d5a22ec6812306043c3a9896706ae0cfc498438d8c06460c6139015224e4a541c883af076218045258e910e3e220c45380fd042e09ee45e8a510659092e1d8875724da161c8db80151cf600846b288b28483191c63d824084931724950424184960e34300824924ca043c36a86470c06293413d867d0e3222fc580835701c2050c2b5856f018616d434f801505d63a943a982dd04822eec083427b8c8e09ec38c88bf16020d5c07091c284f701b4103864701ce0c8413d81650e3215ac06188bf118a22f42c380f714fa29445b68e430a62281450389bb0e2624ea1c6c24b049200a4087838d00e611fc172870121010e36323810f071a1c6445f8b0104960924301860108ba29341ab81fd05da154403385b5002a09bc5bf82b08aa31c6445f8b0106ae20d400a88ff23711176340843300a2043c36a8603050a191c9328719117e092c12480290c0211741c88b0106ae02a438f833f1c1a231445e88c71246207c3f18a7d14a22db405f856b0b0e45e42a89229140d117608780670eb236f4380845c906b16d48a9438d8496092432388350e3222fc5808cff00e60e3423f8dad22e133fe30181fd17770cc4300831f01ba0d5a41ac24b106a281450389e1137648c461d4835805209243408fa100e6180c142824b0c8e043c93286810e3223243c288c70efa22f45b688c514fa1f8c45f8b0115ba2ccc219860104f602a458984f30aa20e440338b4f22ca4a842c38ab925164734848455189e63b9c56e8b130efa2c045998cff22ca154494583ef0c1a4a745868f9d1d5a26da2a8c4f31dce2c4c5a7916525422ae4945929d161a3e742f58f33136d09ee2e888708497092408786d50c8e092c037815300da05146138cd3175a0e441d88db104f6462424184850042220c01a881910a621dc38c88bf118a22f48c38b0114fa29445b684f307ee0fbc7ac8ab90f2a228466c424b8492043c13e8383049509f601486d500e611fc1728db10e021d62125c24900521a047d08073202a180c89388350c8e043c93286810e3223243c288c70efa22f45b688c514fa1f8c45f8add166610cc12480710c060e1489388fd0c02292c45d8883006a206442988770112022c43a83912516461c52a8c4707de13cc7ce88cb05fa130c2c98f66849349940878647049215443408719117e2c0458689e1049609f45dd4bfb876245345fd427d8daa09f430186011a7e1d649368021076200525fdc019002a008213ed00b0daa1614301860108fe0084350928d01ba053467b80c304f205f42da800e8493499408786470aa21a0438c88bf15ba09245fd824b201618043238719117e2b7436a85850c0611fc83f86a100ce09f42b1808b1b7e3de40614bfb9776092e0b9824a9777402c36a86470b0a180c300847f0d4209e45dd83b121764a342b8926d0b0e3fac3728f1c97771804301817d00ce161c2da8feb002a2eea124c24902e205cc8b842498662402c36a85850c0611fc25186a104923de4679424984920934386928d00ce) (ReplayFast.packedGroup 6 0x2d941f484598c6e445429a42e583b632644f6836b12c224941c982f924421ea41a5834909fa13fc098825f0512099c3bb9279219e1f5c1c4830303d90a3e1c88647014a0f944f6836b0cfa27f420f8b6507e60fa431b86c50d860a3c2b5926b0f050a3e1c889ed06d626544b08925215a0a1417c80b3069641b43ea8132841309044f6810f14661b541048bbb0eb209040878cdb0b66161c36a8a21145228bc4ca8961124a191c16682d31d56201c40e886510fa224491089c70cfa27f4752841f17aa3b643518d9b1c2e18dc27f915102a6086c539876b1b9a18441478be88413043c1208a330daa28bc37e80290932224422c875319b6180c1728681106e082422e860122ae022c2b0869284131bf42da860300520e241048af10c023492172c7030c8e19f44fe841f0c6e083416e826f215a18041724459821e09045198ce5048228cc37e84991122201c01489ed145e1164382882da442271a382ca3312ce42b430188b90052191c33e89fd083e2d9431b82c50e0a07f40728cf30aaa148222cc60108b11c164f689db05e60e445198961124a42b44b391a91df20a1430188b911aa071c05487a904d613f485e44999d5627b2172c7010dfa00a4172867d24d60e2467f445990b215aa1abc8bd14a2231453e88bf042e0be449b42918d8618dc17c88b109fa13fc5418a7b0b263562120c10f0c8e0a441ab849904821c1448c898912aa289450287191bd622fc46288bd160229f449390bb0cfa11644e083bb042e1cd414286370d52108c8444705a50a0902294c98d177e25e2120c3570482191c5138a2d132225744908a090e3222fc5998b01251620b44fd867d138a3aa48d883ef124e42246f544998a52126433e84330c8e1c64463877d118a29f445f8b01250a24644c48955144a270450d8f9f21c61b0c39c8735124e0a648b64529893219f421983570c8e1c6412088ca89330d5c3238719117a231453e90bb0c8e09041ab8719250244fa1abcfd505220d5c08785290b5615cc57a83ad242215a40a581450d0206dc2f686ff0df212643ae901500e60d640fe87048a533f543238e0d17ee161c5fa867d0e3222fc46288bd118e29f45288b6d0efa47344c38919144a270410b90e30c6e14a4458853105f60bf48c34bf58c8e1c6445f88c5117a231c5808a7d16da1df45fc91cd12322fd45124bf79c1a043c1488fd50c8e2fdc33e8719130e22fc46288bd1232262451289c114fa29448718217188e18dc35f85290eba22c41c882fb05fa0cb48c3c1011c453c8e1568886930f191c38c88bf16662c046509183067e261a5fbc6470d0208b438c88bf118a23245808a7d0f0a2fe448c898912aa28944fb8a1b16ca1b1436192910e721cd414c86a917ed38367ea83570482191c5138a2d132225744908a1f0e3222fc4638b330f7632848c384330cfa460c4e28e0d135e164c2c78f22a34314ac31b4f23835e22fc5998ea911921e14463877d02ba173c270884d109e1e7452f82e31e45461e340926b215a15e40fe8b1f110e0cc40628aeea2eb005c00c8876a27f289c50489fb227b0fd48d84c3f9ef227da5fac9f716ca107c76c8d590d862fd2218ca7b0c6d0fc600e84888523043c3b282410c8e0fc4219867d227a44fc61f88bf118a22f44638b010fc629f45b6877d11964a0448c898912aa28944e08a0514363e7c871821709e61ce439a84310522249c8b6c6a90bd5232e463877d117a2db452888c514fa22fc5808b33144e28b44c88921143e28244e2928b09e63aa410b88cb0c6e14ac196892707323c628a9ca75201640fa89fc67d0dfa00a43b28647187e460c45f88c7067e2ccc58087bb227e0314577898720f544fe2918923063e07dc856513d87e219f412086472103420439088bf16022f9c8da508193b235b61bd8d6c87e3043c37e80290eca090432383f11faa49ac61f88bf118a22f456e8b0114fa42045fc90bb96da28944fb8a05083e13cc3c9907f8c6e0c944574fd58482191c80c871887e3043c3b282410c8e41fc61f88bf118a22f456e8b0114fa2db48408bf9123226244aa8a2513ee281450d913f1ef21ce449383f116ca164c2c7873505323f52859c6c50f39427e10d8326a103289c50489fb07ea482a83fc681021e1d941ab8241215a15e461f88bf118e2c043dd901903fa2c7c4438331018a2bbc5fc907b9436338c4d55019917e2c048fc92812369404e5fc91b49f4324cc4dd4f79944a35945024f1d93e2110c4e64e9193d2277c8988bd498af1afc3718e7b002e005400c8b65116517668e4801918ad116627785ab08b235e42a392450bb1386e17c834a9c1b287c3c089ae989f13cc6274c77a4422702577ca1f19c626ba1abc2412339092e1b382f315dd0906087824b0dfa0d5c6cd8145175a1b5435182410c8e1c6445f8b010eae16cc2da8c7698f7180c0454835917e2c0405188bf1602291c4e54771802a421474f91a11d2109f63b8856a8497092c120810f0daa191c13e8357106a19f463d86010eae161c2d591130c061c644598853115a22ec441803510ee206445f88bd118e0dec1788b33166a2db43be830b150a42cc61b8ed903c62dec7458a5898f71b542b990ad0af231ec176870c99ff022c67f80731b63038c2914cff8e0633fc137909e9a4b20dc0458cff00e6050c071851d02ea15040dd4cff84de)))) (q (q (ReplayFast.packedGroup 6 0x222458084fd09fe029461b8d911d9105fe378810f0cde19ec33c864715ca05fc4ff89ef146a36ec20f899912ca24a44e4895f16d60be44488a7d07e60fa43d28b33160213fc87a8eac82ff191c08786790cde19ec37885d702fe2b9462e916913d624844ae8991143e16447688b97046a49242c8841f138a26444ae8921135e18647b483f3110a233c754828b1b222d145f488e316e2325429a821501f61e728b4c647021e19e42eb866f0cf61bc45728c5d0d8245a48ff4c5d9cda31720bfc10f0cde19e4323817f144a28b450389f920a71a941fa8c15a46e2fe2572ca2b247e279a0bfc647021e19bc37885d70cf205fc57289fb13fe27dc85e8e6d19692b965728a2b2176442460a4ae587ea2b948298a1f22db16445344ae59e8a2b94614417f94062784486897d129227c45028a0d113616446218ed111c205fc472515786ce324a89fc9e114122814506889b22531a9482a511593d62bc44e24b6b8d4a308c5b588850d822a6c4af511387ea3d722ebc6f1021e19ec33786790c8e22e488985d6917315cc57a853b245e22e428f5113a252481c889913f16ca224453e8b3323aa455c27983f5222a1e928abc3a713c144a69039113225244fe4dc89fb13e2484c4ef512991262d9288ac2f913cd444e44d90bd24f61b04279841f21062712472cb65112229f459988e50e8e46941fa8c28a1df41bc4ee50bd93f61b044ff50bba25628aa44dca090d822832378c10f0cf619bc33c86470ec21d6c93687570d7e1b8c3788029217608242bc857b0bb2065c2b88467217a27a45128a2d0d4a2a4444d80a2a17b423c46a91baa11f326464a908ea177043c3b087570cf619bc33c86470d7e175c85d871305f227ac4f089df13ce1a945e345d793d2175c51650bba17613cc8449130a1771e9438a8a7d101e423e5b29254a11327c45ab89baa08f107c35290468baf289450389f90d4a0fd417c85d6a1070be483bce6b20f1419e2b4908f0ae1295e06a8a569fab0be41b580a3072643ba221c9bb088626d2747c4d10911383651692211389349603784889a2729c44d74cff943e06bc4d74c6593ca338c4d04bf781220074240814f0ae12eee74f8a9f21091fae1e283c7056a05e43f54987877641dc2b440c18182344c2b8849d0ad5216617c908283cf44ec3af410f821e079c42c8bf7130e336c1d79272930f079c5fb8bbb03ce21640878bf724da2eec1288986989f3aac4324bf790b227b40f3867113fa19cc4e38a2f083e2bc45174bf5a44228ba5abc41f15e3488453f907890b3079c087885915e216d42d98bf5021e19c433986470bf234fc5ab4bf5821e1d4c9394af183ce21645788bbb821e19c433986470bee17e49398a9d075e2d5e00a8e8e95e3043c0f388590bea49b44c3c987021e1d942fb85f924ea454c0464a9d876233dc0444987821e17d433886730c8e17e493a9273130e498c1d783b11d1d2a0e35d8b59028a49e24c3c10f0bea17dc2fc927524c6023249bc73906ca4302465c18d02c2472245cc18d22b921660f386710ce6191c1f0482d840642b493545a793d20dac70d445d8312169a1f0c719117a294492a88c514fa22fc5808b4f083e174431b8217136d0e3624e857084a7278492c8dd284833a7c1b89084841315ac291819722b9079e120810f0412079c66d838d14660ebc15985ab0b0e28bc514845d17ce1ed441683e104a612a435e90151e3d20b643e88650d4a28844ca89250c8e282c2798bf914d2390c29685c9205a23544fe80b502f6222433e8e23014a077c4e3445d945228cc3528a2f0c8e276c9308a4723b223545b88c951e4a11744e3438d871a366c0a28bac871b09e437183af071a1a82283ccdb075e3194927911283cf043c0f3806687c309045198a21041228a428382f113b60f8493591830a4626c40628ce28a0f09045198a29145e191c2838bf9084a1b0c54e88d48a0f1a945178995124a191c4168bf9205a0e6c46a84fd09fe29ec64c8c9516ad079e120810f04120ebc1d8895b03ce49b2213c6a520590f863238573215a2fe4510838511aa22243db80a503b60c8406280eb19c626c20f3c10f048208241d783b112b612bc1c88a2f145226544b089250c8e1d9451083e11416094451986a517f23c5c46a88d911b627f4444885b0fc2326464a877d0f0a19f494580a51846271c0f383ef042e438c1968327016a3e7421343e18dfa00a40878701048208241d783b112b628a4517825110b20bc44ed893b07c2181428390ad00e611dc2b44507870a141a1f0c3e307c246ca42cc3af0762256c1288a33095e0e44416c6a5132a25844928bf9205a235427e8c9919b10946241860104a11e0e17c8f54893313fc2c98a7a841309044f682090932282a382c2f905cb1ea48944209821e08243b285ab048228a4323857315ea0eb45dd85691466137c35290670d7e1d740cb827c841309044f6836b04120b94505470393da12661b582e58e720a3e62788ce841309044f6836b145e28a40878647041247ac61588d5119e32645b88c9510220b9414784990c8e1d7435f8b650c6a27f410b867d138d0a3e64a8b71193227b491089c7051e161c22e428f992a3264444828e85cb08243238241145227b41b58c2b11aa222405288cf102232545b88c9923d628bc17284998b0e20b422ec995124a191c33e89fd083e) (q (ReplayFast.packedGroup 6 0x37149398053252645f470cc0532526452c7988c9924ea0be470c529384020ccc946c5f9250b097412c82eb045549d693a8f3119323132798c39706d6207c46a88e3078a028c3a382df0d463cc293ac9a316ae2672939c549066a1cca832c28b024605fc5d39064a48b0cdc39950658ece1cac2a4904320ca27844f789cb0bbe2682832d06509e646bc918cf35189946be777899ea0cb273c4d280fd132d37163b385450e552e9e3b38f9916a62a3c93686e3174d0a2e1458dc5235d0a2e6e29065024617d492289e513de16441458ab71d2146ce8d98a029a4734d43b08d00869b0bcc90f8ecb1a460d3446a506582fe10cc6e29065246249144f289ef249316448988975120a2ddc47188e111ce216c5b88b010efa31e429687391efa124c212837d21211c163828b0ca48b048c6e285f5161a0be488d5231a38a152c19a8730a38b39ac4f050659b8a41948dbc9e513de330c90f50659b8a05fc11a90650a96472288dc8d5119e2b5414592010f5141967098ec1236e39e41b5876d13a53b064d48ec31365384e5018a0d139e26941cb8ec11c262d1279fc3351da905d60ba8191037539ae1c98afe9b8b1d843ad8123151e1b843718b53174f2e9c1d94c2f8ec21d6c54786e116a62e9e0cb856b0ae212742fb848895ff280c57f89a4961f0fd48f5499785f230ba497c2f906e23cfa1b6c41509b6116a129c9d7138626b46e289f88247094c922836d02fe24bc4f39131132e152419a83370246272c82189b72236277a4cbc9e90ece05fc4d08b0f13be151427789970bde3e64547926d03221b8c8424b0f87ea107c1df8c0d136e21941998add161e272a497d24506da2e9c1c982f909e63cd453889ad066a0cdc4974ba7a48a0db45d3839305f239ac19a833713aa27047ef92209cd713cc81589aa974f094c922924906da1d9c0bf84f31cd60cd419b90431162201c448812320ca4952091c76709de2e9c2f381231e96118c1ec91c49cd71d9c0bf8d35132e48c473549978ece13bc2f785e702da0eec0db8091011e265c388870f0d6e1bba924c253248a0db40bf87670a8a15247359273246348c492452739f320e4417c84f320550db64f09229140a278419a833706d939ae17c8e6aa4cb201c4058c99116229f447184fd09fe4a7c31b8d5514f5492690089ff13662dae20f8b6a9cd7268c2798e6b20c94916129817f245d48fe4cf923189e647f2917c7670e5948a64d2920787260be49198a708e0b236c3c28c1c84a71c143b0875b151e05fc39683910d7e2d4c903833304a5484e17c8f352441094e12989e9140e289451686a507e5094e8dd88d5119e326464a825309e622bc17c89b7188e19344f352078e0a1d843ad8a8f0dc61afc5a991bb20860ecc903819708ce15c2903c8d511ae1ea444f84f3140a2a445044c2f9f92326461751fd85f222c440380869bcf13cc4b18de711c147761558072a3ab13cc6fdcdfb12c5214642884e0a0cb13cc3d28a7307ea192c5b28aa70c1e1afc83251cb817e058c07851c9866e1cc28e3c64d014929e63898a79063946de76189b31dae27728d9d1b313c146d690f8b4917bd46ce7618a0c8e0b1c148d751b19436288c4df904d143d46be4f48a31221a3a4a382c7051406279414792a08e0b1c14482897513c227bc4f391a3a0c62de2382cec324021c128cbd08913c145d632989c0a2db0fd477b5169803a3a3c2b84e4593ce27545158a05143626ac1cb8e449a6727744ff89c9240234ca87ace6b16c902ce1c980b2a10727844e7892b13753f2e00a88769eff28343b689b29ef30224046808b0bb13dc62b9853b0a353a9e1fa89fe91730a94153832087e70be481743a9802a45d20bfc10f0cf219bc33d805502fe2d4c1d489e9138628c41f988b9221a08d462e9197074e0be44718c991fb124be4eb89e91f9648e21f9c10f0cde0ea4512867913f2281c1fa8c7916922d3a1d4c10f02fe2d4c1d489ef0cf227fc33d841f15e227221d4c17f021e2d4c1d488b90cf619bc33c892f136e277c4f2841f0b220fcc5bb492f80aa08d462e892f13ea39b475389a29ed32ca4910492f874e107c5ab899d137e0be44974f298b223a9a62ec0eb066a150c7bf461999360cb21d4c10f075219bc30c8a0513ce13cc62e89d51deb0bcc777c7a91f9131763378a0509e619e44fb841f0cf627043b383a7042e31745a889aa98bb303407e8f2910d9186608786790cde19ec323861918ba278489889df204a2f1262ec67b06da2e5e2798b91a0862dd63d488d5243d0db64dd836d139d186608783a90cf219ec02a86470c3226dc4f0913113be085c1df841f07ea3d3431b89a101ee224419a854902562b747774619821e19ec1d486790c3227c492a84f31bd2201a30cc767083e18645a88b57133a2dae17c8f7096a3152458e4ae5977220ea378c3f5063a0c6c06281db16a1186627990888baf107c5ba43a9821e19e41d485d713c2277c8b689e48baf19e42eb890912f227d44f88e6d20c6258a2ebc67b0bae26fc501841f09e6420a2ebc5d711c22e422ebc67b1bd23bd420f8b9107e7325c83c43a9821e19bc33c891912aa27dc4c489e7143644247bc886516e22c0443f88e31aae0ea2145d1db0d8247fa0bfc6f1021e19bc33d86790c8e175c0bf89e9138628944ac898d146228b44fc910d232e0be447188e10f52) (ReplayFast.packedGroup 6 0x2cdc4718c4313b94a5621186329caf1df47be4b3796e2216c81d82370e2e0a3c72b91e713a6277473180f718aa03142fb85f9166e22b2946ce770ec249b48ea8dd0a49339dc3b0926d23aa3faa8f3ce192075395e81d8717051e395c8f0ce770ec249b474f91d58b6a0ec43ad51b385e22f2a72bc4f31cad40ee11b8717051e40ec5034cbba4b232ea81dc9cf232e40ec2fa889aa077280c8cb903b1419465e73b876124da2fec96485b50eb540ee81d8bcca27f0ec484450d39f9642241d48bad9eaa05345d6508982960e2c8444fcb875e45341d880191f95422604785b508262a72841c54b1f2b19fc8e44413890a104a7aac60118f52fee1d78bfa9e631804301808c884f1ff47014237846e109c4b8890113ae273c4e989d523462772213c4271c3313cc96044279c3208de38b828f1cee1d8493684270b0e16d48f08e9f002a39ec964801710ee0bc4534823725864b32213c7611cee1d6c1d884271d3d3b7e9008dbb1d9b0bc481648e5940e281444d89f1073a192c4724ec1802a39ec9648019002e374443b881910a6468a70cca03141a2e7e6648b78884f1d8473b875b16a645341d88015259200641788877116a13cc21345538aa6272c09185ab1c3216a43b3866f173e49cc4ef85f500a63cc270cc12313c216a42c389e913ce2e7c53489de973f19e45cf45539d82154c09185ab0b521d9c33792731c322e7e3b3854509de1ccc806901c91bf151446f45538aa6048c2d58a310b0e3a4a2a9cec1173e048c2d5858709e647543b3929505f249cc458867b100e154a5cfc1230b5a16a496485ab141a161c89f90510ece1b64351911b173e465a760c1230b5627742c391d5139d379e100928c984b06bc6268c251c750a3e14787038e06282a3d1c4b31be10a3e3d1828f13d2281c50e81230b0e2e5a147c28f13c2279489881230b0e33044d08de713de0e742eb92489bcf161c2d985b50ec2421496786e3059a4b0c96b89df14d2279a147c7a3051e379a6bec3331af939ae63f89aa94f32b7458088b116fe29e25cbc4f3161a235446c885b16e21ea43be8b1318f231547738ecd06020bfc5bd85c90ed606bc3d580d68f074acc711428f82460a3c76f85870f062e5c706c3351adf19e46b74b9785f24b623c1d2c71d810a3e3b081230b6a16cc5cb8d45051e1e0c3b08d451a4619bc4e08b5713ed1e0e09186790b6616d43b087410b0e383496791e7002a005c1c98853006a20643c14e0d9f2a3d52147c761051e383436a875907660b341698e6b1d49383630391bb11aa326470690a324a90a3e3b08679051e1b543ac8f5587660b343848e6b8d460fca147c607051e46ea6f3c7a3139e46cc3b08d451cd64b0c84447a38166282c4f692bb145e0bcc4b08995124a161c1c98f5488eb1f9c3a440b3a57602cc2d5858708ea281c4f48de7146111d695d80b30b5616a42d68587210644c484289ef13c2155c1598975120a250495589df083e35948698b7310ca2dc417a82f715ba238c43587491ad20e843bd8a4110961dbc23a83e70f454aae1818b9f0d464aac52352db86721cca96cc4f30f9e22c43f788e11aca4b62841d2bb016616ac2d485ad0b0e420a8fbc0fd1345420e84184f305e61f3c45788b10fde233c4708d65014647dc35192d9173f1d9c33c84ef173d4b664b189fea2370bac88d52d78cde39246a5c70f1a961c2211bcfd31fd502ce05989e9046e281a96acdef10c94b4e20f92cca5a32f7c4d952c9802a006496452cf8ec21b8c3ac52cd802a006400b88b2a5970cdc6b152c9802e0082701ccaf061a078c70140b381664aea963c4f318fd4b16153870ca58719e42a58d34816702cc89892c185e23bba059c0b3046e161c841ce93141902ce05985b30b6a0c0c11b9082a23719ec38450838ec21b543ac8e6b07660b342fa8a05210619ec33c9196a1071c2438786a31a9635fc84140b381660bcc88d8f1d8606487a059c761016608dc337872d1cd6392419b9088888713f42118a5c81670bcc8dd88d5119e1ff464c8c950f5213cc4088761060625f44868a09140a24cc27e8443253235fc78e841f0c964adc31b86c301654afe5f4876b019a0c3295ec7c51d314aee0918a0b09e63bd44f6500189ea40026f8c0271be13ab63268eaca573193c5b24f3d809e3cf2533c2f114cd4ade3258b64a33f18048cf50ff89ea157a848c329020203fc87f4f678c9a3d9a800c027200137c66f890909ff737c47fd4ead8c2e3ab2228c4510a350d5e32883568d3b053434e4ff9813a3fe2941c06d25513be61798ef896e710945b9525f8c922e1a10ac64d042918960388624a477146491d4da78a7a369a643c57b190d30060368c0092cf259c042504589de4112872c34124bd123e2479282a007134c2164fb3891e3eca7cac75521c906360c6900287b70f6c7ca4061855e018295ac09b013a0f32959c593256306a42e4479b8fde1e6c296858f08e91d2e1cf86cd0e954abe362821d0c694ab62c88d68a5572354951d0430f514896912871ca53331344d2529593de26cc900927585f248c27bfcf7f13b9491e38884cb09e145f618690fb0ff137166e28a0ca0cb48844df4f3193d627bc4f49293136e0e743299247122d37164ee89ef1dae26ca619cf3904b52e9e27f8c3294cf034c533428b8a924912091c123051641945d3817f0ece))) (q (q (ReplayFast.packedGroup 6 0x1d9c337828b00a636fc2fa8c7515261c4c2478ceba582273a247c2f1133e275c24789d898eb28344ee8c7513652a4e675839d15262dda675c4f319d646ba7b7c66f02061d9c9638f6f012613a41dc8cf725d64bbc8c885750aee0eec97092f0a5d713a43378767051646442bb83bb16b20bb426551918bda3f442b54f6f82064b1c2fa92eb25de4bd45c58f6f0aea15dc1dd8ce725c13dbe3b38a751ede46440fd820325ed4be653a827704da4bde686808a9edf40541c384ed1edd2e2e96692c91cf63fac5c59288a5eb4bbc979c66f0ece4bc619c872ca5df19bc976c7670a921caa975c1030cde1d9c14580531b7e4b9c1758b4d25d215dc0a2856aa5d30bac3378b5900e6446c0ff8f3904ad4b9e9648fa51fd6177c74f52c78cde040c3b38091011e1cac2fa92c70dde15dc2ee8b590e0d4b965b890b6a5c71fe465752e18406496a96fc14b242d4b761788fcca5b3104c0a58cf707160222209c08f0122104a96bc20306414b1e0a5856aa51b0cdc43151f99136281a864c8b7116621d445a88830ca643228d1c92112ba26445305065923225544c48a609937326c5bb4249a0ca27920c3c187035e09228c8d22b028a441a18ac315220f441c1b042cf8e221c1c16782eea21f443c4fb4ad9943a26fc3298ad8a21f27e485e897f137142e62fb85f90041428e35289d8a1130bac12d507184164a1281ec9ab1d72275281dc85509c1402639a8fd3979a47e435289d49f1b268c4d790a313552a4e4d289cf06f62a4a760c2d105ae0d6a75cc2f11fa5398648b91f89b7f19dc9494dbd8ae240f42b54b3da322312a557c2af071d25de646835a8e4b192c378448f81fa10164bb8d68846f216c3d4850905fa0bec7c641038e2e0a3c2028103155e08dc5029197246a283211bcaaf080a040c38b828f046e39dc3b0926d23aa005400b8e7b00320ea49448dd1116a214c40c86a50c9a085c3928bf8846f2abc20282370206155c59e84f32362123c19a8dbd1b7e40bc39a88d5119e222442d8b7115aa31e46ee8c551dce0fbc0578b79133227244d980d11d5936fe3528dbb124226448d14dbd9456442478589aa955f101411b810318862abc5038a03140a283444d8a0919d3164465a4c438ec23512557c40502062abc59eca25146228b48868b178d4a4172557c23702060ccc2028557091e286c5118a1f073a1b043a8c6a52249123e2798751167a40bc53c873510ca21f447088d511ae3b9c444885b113e2c4c6ee8c7918aa0fbc06280af063e076c3088b17133228d495982fb0ee621242478a910d861b143d0448f88e2123c5574b3d89e64b1c6dd4b1790ce18b4621475189e6286c51590bb2576310a392c8d511b240bc64a877d05fa0bec87187830c6d0c6617e87728207101438b828f0c06040c5d691970ec22d4c36a860109e649b43ac85870b6a3f2c00a8dd11cf629a466088b325864922081c237080a1c5c1478dbd063216ec38b828f046e10140818dbd0ea242e418c814d077200548c48f2706ba132403082ef06ca1c343858e610e4a2c5c4914751863236747608eb88633053467487510ae1040e11b84050e2e0a3c1c18dbd029a040c2dd82790ae211fc66941038e2e0a3c11b84051b7a05341998103077233dc1ae858706ca398418c831f162f031459e46218202390a18cc319018603dc2798e4314f22192081c717051e08dc2028dbd029a0ccc33d83830122040c3108dbf221e4a1480b80c506ca011c23f85710b0e2cf45068d73134a0e7458b87b3022d2dbe2798b6e9d8303141b28b3d1cc3280c5068cbd16f12cf659e8c548c43053404881031b7e0c6404b8d9d0c4136fe0a680c31b7e1a72081c0dd0206030a6dec6011e6222dc04580891d8135ee5d68017229a4222691cc8d040e0aac04b475188fe4052310c14d219a33dc2b8835308fe41c2202c717051e08dc2ab84050cde465c73b87611a4649b458a8d45086649242fa85f70bf2188455a80150ea12ad62da8a9c8ea317e42fb84f30ec219bc30388b51176220c43a80fd1e16085c2c38a8f0eb61afc1c8832d100e2b743a88c790d4635ea310c5f9040618841778dbd09d61c42202c717051e08dc2fa8ab5080a17e4804814d1cc23c9c35d820320160e148aa91b9231140262fc85f7116e229c45d859100423c2e2798cc09cc340fc0a68dbf22160c540614dbda02a01cc0a2910a880b2ad411b85f50cde1c5c14785f91cc201c42fb87310a9e40ec20284eb040240246de903f0089398680a9017063a080c8e5910a956b08dc2fa866f0e2e0a3c59b85f90d722ad45038a03141a28245bc88e3192a398431482011e7e49644f8841f1655398624d83ff094e3c2a55ac717051e08dc59b86b90cde0cd42fc84f3156a28c453c88911cc218a41008f3f139247944ff4e6189360ffc2539039116d2ad611b866f066a1cc479f928d25ae287473089bf13ea0e7420f865315694b5e27992c796f24aee53c88e0a51b19bc1009293023e33ca8f3c4eb08bd40ee80b86b9080a34c259bc335202a405c18e820301ce01ca11bc2370e2e0a3c59b86bf207639845118e770ec22a3c93685b51ba140ee38b828f2076479c70c91e09b3f1ea46cf51e7a07608dc59b84f323ce4b044ee51e7973e17d48374b37966e238c8f38717051e2e049468a22a5573c9c13f51e7a3ce1c5c14791e123ce) (ReplayFast.packedGroup 6 0x40541aa8061093e15b2088c6030222180480a8097011507562528709202a334c04b806d0bc103d6081822906ca405427681d50b0e03d432385e312ef25dc50689ff14562c3c51a4977a25a443c47283f516ee47ac97288e281eb040c114901509da1d9c93980f484530d741ad8145029a323491540f5a296040c3b380f50e1e1c1c2c382c904520d6c1b28253a21e23941298bab081f45d45124253a25a0fd475d40f381e211d424780f30d7e1b64649910f11ca094c5d5905884a7094c4718b8081e703c423a848f01e6161c2078391059a0b4c64989770c8e1d244718c991516261c129910e930f180c300808b012e0d944c34a8b940e32ec4e74987997a1d224bbc1030ece3dba34ec7490d2f222c39b440f81e6161c07884750206123c3b3840f0baa1a5c395440f81e6161c07884750206123c3b3840f0d2f191c2f18c93221e23945bb825311c5178e13c8363029a3d52207c70f0e0e0b241148f51152508a66cd814506c503ce0788475091e03cc323840f07220b4c64985e3221e2394896825304521a9489a45e38c061804045809706ca3ce450389cf08273f7c65d440f81e6191c0788475091e33dc7aa8aa71925094e4448c952226447a0eac7671b320eec13682e90e1a0b7403081d481e703c423a80550206123c3b38c9301e60e4416687090d461a5c88788e5045341645d583f52246238c46a8a4721de1d1a079c10301ea13b4047876719ee042411485770bc61774079812725b508a697c856b028a01cc174870905ba2abc0eac1d5045103d63b3870f05d20eec6cc40f188ea123c0818767081e03c407a82530df2104c1dc8cf71b3215d42bb901512ee496a209c6f90122261c37781910c0604443008f73202a022489383ba84a7040c247847501ea103c078864704a613b427484130772005400c8017259a39ec7d28c27073a45fc45a4413a02a052c96f83610aee0eec646827519ce48aa129c76704a6104c1dc8cf721fa366438685750aee0eec2f0c2ad24b5104e3b38091082606447b985ef0aea15dc1dd85490e52339c92d81f72445104e0a590fd06ba3c9c1b1870d070e0eec545922c84a7180c0888697202a309c386860107720bbc893808881eb040c247840f01e21d9c2f082530df20ee404881910dde3dcc2f784130aee152407a86030d3a0222129c5e10206123c23a840f01e20ee40a5819104a63dcc69383bb054e0a741b0425388ea123c081840f01e2324c2f083b90322066c0a580910722191c02a84ed25be15dc1dd85dd218a339c88788e5225a03cc1fa81272246094c46a88e31cc1431613a919f06c203141b28f3925ba273a79ccf3920b20fd439c8df59bea235282cce1913a93ce670c89cc9a4f324c32381030ece17bc38685490d461a5c88788e5225a3c5c12945e18206123c23a840f01e2191c2f086bf130e324c69386d7154f443c472912d07ea444c4468ae918f11786081848f08ea103c07886470bc243f45534c93941a27fc51589dd13920dec5c7c2f119252a9e0818b8f09b613a41d492cd259239ec74f83f505e22a9a5c7c103081e1d9c38686971ea22abc5c7835a9b3346442a485e6971f3664545801f002e10bc5c74697a506366a2f0c475091e040c2078cf701e21d9c0a58697067204140d085e10e5d1a5e081814b0a9206cc8628f270775103e2c385a90b5a0ea496692c914d239ea078c475091e040c3b3911b01e20ee4048814b1e721bbc2098603081e45540448697077640548934f39a1c213b480a836120b20a8c79c40f182061d9c88d927308ea123c67b90fd235e261c5c584e909961b5c8c88f51077603c431251af894a1c2480a8c270d7a3d44156922aa23711d4081876725e24bb408150fd85de0a74153835a9a4f4a241d4897f1cf5261e04892d90ddd11d608187670cf60a2c02989870b0e16a42d6847505d6349c199873304b6175416c870e9a4f040c3b3867b0516261c2c385a90b5a11d417580531a4e3f747b7c70f0baa1caa693c2eb0cf61d9c39585d51a4e1c3a544c2ad041511d696692c91cf63e941ce8474930f040c3b3867b0516014c4c3808f05d62a24199825b04ba43f411081fd19ee022c1dd8d0c9513261c175808f02061d9c33d828b00a6123c5448fdd21fa446c2528257055a3ce61dd90cd0d792a264c382eb011e024c08187670cf60a2c029872b151205147e88f6f155e46bc79c86f304ae0ab41dd51af8e1e177497c835a9edf0bac08187670cf60a2c0298f6e951346bc2b583bb00c22a228d7c2eb0cf61d9c7b7d11b1a4f023c04982d51e720d8c1ad923d04ad261e08187671a8a040c3b3867b0516261c1dc92e709d246442bb83bb05da132c1518a93955e0d6a4c3c67b02061d9c048814b152606444c386ef1b4a349c2f687070e1e0aa41dd4d278bba485a5a6c2a3155e0d824c3c103169a1adc4c34b9d939e35cc6934b4d82061d9c33d872b169a0bb44c34b4d8206052c3b387110bba15aa549c14b0ece19ec1458cf7020a068439585e18bc2485a247c1030ece19bc7b785a90b5a123c5498b8b25e62e747ee82cd05a62d3438486bb19a52e768d7814523962d64312807309da2e745a651af86ba0d8c80a82c9169931d6166870e95274bbc081448f82063dbc2d685a90cde1d9c14580531b7e4b9c1758b4d25d205142478365220d123e0818f6f0b0e)) (q (ReplayFast.packedGroup 6 0x2eb455a88ad1d3e05345844e8197d2078c5d340ef8ec203ba730c3932109334606f8520884f0dac6688fc31faa23540ab84268503150c80f80eb066a0a042a18335147200a439848d193ca26a4626836b11a2201a6dac53f164936ce82188d511b61ff43c28e811f5d362e26f861f0d41185e3008693011503be077926d21961b545a987590b6a16ac1c88617188619ec69a8d4b0a860bac7f58dd11d3e341e0d780fd16530bc4594461781de1b543ac839116a616d4865926d00aa185c73b92cd1cf64a2420f82170ca6341c74f8fe1101629f431b4d07a51217d462e894f877e3faa30bc0ef16a616ac86585f50daa1d641c8926d0c2e0b4c1668ea50d461adc6cd90ad0c3e24ec28d8523018a150c6928dc7129e028c4db89df17830efc4d0494f91aa253c444899d1952267a077d26d01dd20f62a18f768fff0ccc58f40ef81de20f42a18f77163a34d43378bc123aa47846448e7b0032005c94483a905e20dec45a86a50ffd2f0641e85431a6a19bc3238b1d1eee432c077861702fe1afc2da8db31f923a7a41ed0cb01de341c41e91d5249239ec00c8015002e374496680fd1032214c0d7841f077e4a2462191e105e22ca41c8839b0eb6161c29a8d8b088629745b884ff10fe3f5c53d4b2986522ca47f443bf99721c4c1df483d81de341c30b883d1886410c5e0875b0b6a3fac6e89085072630be5388b291d452f061d98755032e15c41f18dbc907b03bc30b90cb178230bc3ad85b5107930be1d98755185d2f0607786170d7e432c68381d51b6a46ea41ece7b1fd64b34842928905f232e230bca8f0eb216d41d940ef9a0e0acc8658d3f0dc64b3c54782cd0b0e352c323866f0cf603bc2a18b1d08a215e427890e70d46185c4e189e913f228945e089d68c2f487c46a88d91112326441e8b71192a36cc3be861701e903be68390cb1a7e1b8c96782cd1a962a3c2c380ee9b8f286c4d58c2513cd34964d68a1d184a27a24a7c8d511b61edc64c878518ca3a8c12440ef8cf619bc32382b319123664077894f0af213c487386a32376235446c88db1112326441e8b71192a1df43c280f51b6a185c4d68d251439185e92a860f07d2185c20f82492356445431b8bd50d862e5427f85290a6a17243b9817b0f4136d646a88db192a423c3c291f1135a349660e89e8929f146c2918dad0e520f8c04584892282253a077cc89072203bc2bc84f121ce1a8c90f88d511b2236c4448c9916e232543be878524aa03d47d791371eba32a41248d431b8e2672077c5231b5a03bc1f18d249b671ff4847923913d1366630f80289a0f15cc7b885ab1a0d2aee33a8aba961316cc5844cb9883e085c07e8cb920f12fde3318cbc82cf15c42b4816717ed334e0218cd30ec24752693c14b19cf0ec45c54cd3808602cc33187611cee49b465ec6db216132ee19a8906992717f40454229875e41d2021c0b3008617fc2fd82290296067c5c5448f80c21c2a114c229016617ec2ff80430b0e123c0a68c92962f261c6da9276891f17cc2ff85fd1d6222dc58b8876845302cc02186630baa1d9c2d4848f045200545ad82c9176908a605980430cc617543b3848f0e56152439685a90be617fc2fe85871d6222dc0458877073a4b9c352869d066608a2649c5bb18eb0ee42ed4b8b811e176a091d20102452ba6432852c911b32f43a245dba5560d8a2eac5d50bb61caa021c0b3111a1d9c331872b0a8a17ec2f985ff0bfa2ba41c6842d1d62010c45b88770c8a1afc5f38b0f91c22e02574c091012602341dc8cf695cf2754553cbb313552a5e4ee8bb313652a4e4448615060e1ea2545d2d1141908a61b28228911b02cc33185ff0bf606f40a68a75071a15c4805809308ee22321c6c14d071a29d24c3c06f1b6525de76f89dc911b161413f8173012d13461388360871b0e3467341bd8bfa17fc2f98eb1116e22ec021804510ee164432286bf1969041608281bd0341103e17889d4824728344ff89dd139226cc5738a2a816702cc0818763165a040c05985ab02461d8c3ab86bf1f320ec41d7840f232e49b45a992cd229a00641d480151cf6411c45a440f820602cc2d581231f321d8c268926d0cde103c2a48d3489a302cc08185ab02463e641d883af0ec61d5c47280531b7e2e2c268888c91cb0cd454b488d8ae20534078440f87620ebc1c88e9f17f6103c7f54841883e3f8a392d0bd13f11bfe3b3867b0515178e266845a8bc3453c1ad8363054e45822b6c1910bdd02ce08180b30aa7151433c8aa0891f3f7463a83b888eb0a8c04b440f86f6299a129c5f70bf2022a078c5f70bf20232059c1030e2e03c4059855283ab2eac20789f68223097c16e40f593ee28948f289c081e747cc51340f182061d9c247847501e203cc07a86d905aa0b6c1ad8365202a13b42ba8d990b0e0444323897682231d9c9398253229503d60818767091e11d407980f1056603d41c882cd05a6075432381110ada13b437f901519a60a148dc81db0bc644b488788e5153222144468a7315aa2db4574884111ae1d2459084f30b4a249c7738b130a5221ac530456d820603c4079848f08ea1d9c07a82d3059a0754088864721ce1a8c7a8856d0b0e25dc2f083650bc728c4506920113fe28ac8a583350e491786896910f11ca0fd490691c08adb0b4c2b68097220e48ac15683bb0bce17b42a48fd08adb) (ReplayFast.packedGroup 6 0x3d42bc84f1215a15ec07780670b6a043c0b2895b13fa28bc37182e90242107c6a5870b13da0dac3a986a316b20a8c39d8a2905ba23543258ad282cb019c077810f0b5616cc07a857909e242b4142857b02ca1b8c17481210e162d64148d17b0e3905962d585b50b66161c7aa8e7b002a4b3400b8dd10c9e107c45a8819006a214c22841218b5616cc37183af06bd03d607a85ab0b6a16cc2c3806701de043c0b2895b13da0dac090861f21f2102409884f111061a8c7ea4121945e27f451481210c9649ac1f291d882cb019c077810f01ea16ac1a78459247643e420084090b5616d42d981651cf600549668017210a374420f864f116a20644298719117e231445e8a7d0522403a0b2c5ab0b6613c444186a316b2189c41a8165064120d641a871c91071b8c38582e900e6050c1294459a4d6148c28d855501be17dc2fc8871049622b21a7c0f501de16ac2c3806708b20f9487c8131110628944fb8a2713ce107c327836b0e3222fc45e8b0110262db480780a317aa1a1c389834e9107220c516892112ba26444fd89eb1882192420f88c5117a20fc5288b6d201e10ec76c84b710b1220e352888318822a1e54390ae910727e44f4836b0caa47aa22cd26b244903d62d5858700ce03bc07a84590b6a03bc2d980f512b616ac2fc861f1c62100481c808a8c3f148c28d855501be429a22cca3313fa28a4889812113fa28bc325841f132a24949358be707ca219444890491db21162090ca2f1452192c889841f1466265449289db24c2291c8ec88d5119e0fa45b88c9508b2403a07ac5ab0b0e019c0908e3121f240e40a280f5080210242fc885300e622d445d88b3103200d444182850c9e107c228cd590e3a040445e8b27201e2fcc36190b281eb019c077810f08a240cc30f86e309421c2c17581d50e32231453e88bf01ea2f9c6cc4bff97fe28b2090c06701de16ac93581210bf2148c28d80c50aaa037c2fb848f9166220c456864f05e2123a090c5ab01de49ac033810f0b6a16cc291851b0aaa03a4090811f1c2213c40398c21200a0bb46198f8298433844278871d118a29f445f8b0118ae30847c1c2ed04ba0ab43854e118e3a231453e88bf160201c44c38d6d20e207546104d99945a27ec8f289c49adb005c13b914d06b5308631e80f48dd70dc44eb44518b6a16cc7aa80170c090d560a48dbc80cf17ec36d806708a20d5461085fd0ebe0ecc37582d7085a1912610c09120e92a362fe85ff0111019e32e80668dfb15a4049808f190a09f2033c45106aa03bc36d80670eae1bf40148209215a0a1454683b301224162546c6db0eae1d9403383910c8e2a348cc8a331452444c4f68bf905f223548168c990a4e0ca2228c5f30db603bc2d585b50b66161c1aa845121622c6461090ad050a2a348bd871d13fa28a432c89c6984316d42d986db08a242c407785ab0bfe17f42168645059644542068fb509421c2a228c0ef0b5616cc2da85ff0b0e0d543238451215a0a145468cdb1eaa3082546c2b322f61c644928961132a27f45108a292376235446c88890efa30dc2e485c7256606b470844518cce16cc2da85ff0b560d54077845119b63d5400a8d9924d61dc2228cd6d08a23ed401444518bfe35b404580ef0b560d5454684509adb03bc2d586670b6a0d5400e8d9924d635b48e94d99805243e47a8814e9adb191c38c88bf16020d548dd4d3d8146279c4db8f8313952c6637686f5844a411c32243558bf603bc69e86470db619743338d990452019c3ab83b10eca1bd485685790bfa17fc1aa85650e462c648408fe6963303948474701a2be18f66b68bf913b10d5631e87010cba191c2b884d9029a0d541ac83a912b63ac486786a516311bd637e80290cba199c2b48a7524d6483c2ff90a91d621bd443b88ad0d4a3e0a6cccd3d0cba191c07785b30b6a17fc6cc85fd224e336c610c0150752308445a5127875e493a6ccc5b50b6617fc2d58d3d0cce197407785fd224e336c00a83a9251222d46cc86a51f0649ac456512781de34fc04586fd029a40e40149107091249ac4c35123974e2fca79bcd571e6d34f669e85f309be448c2d985b50bfe1b6c85885fd2066022c0a69086a24717f48e74d3d9a7a08a436d875f076242c42fe912314ea4472891d0b1215a11d62ff84749adb2fe46b64fe793fa28cc51489c722262fe432c8fe711a911d6046814d0ae213142668645044e0bb438582af08e944762ff8a4a9a7b03bc2d985b50b5617fc36d8d3d21621d4c1af9114a23713c438551158a46146c2aa80df1925444e51986a5145143ce8af911ca17b195432b89b8891f0dec542435fa15a15e42b1826d05d213c4247835e9b933a7c1bd8dc89fcf222459386110e4207a44ed40efa19603ba7b9d067091236f40378fe681df03bc85e87610cc61b6c7b950c5844a19127b9c7570eb216d41d982d71ee542f6077876124da198c36d91d51a7b34f4858508f910e0e1414f8360a0eb1d7c82cc1970bfa36f2375c6eb03cd411e2fe842c9f331d846ff4f738c8a17f48014f6f8db62a3a54ec01d029a2a740838a750a2a030a082c3b1029604127aac5b30b6a006279cc37b25b92d2e1bd8a4705e22d2a79bcba717d13aee07e8f0f1d753b7e2a1928c9d7703f479b8a7b17913a962d984830ae218048794ea3802a006401f4b09837205a40b6851e956b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c04686a101ca3b94150443b852e03bc033810f08b210ec46a83a9118239ea2aac08523f50e0605285f5052e0e0439d925088b30a5c03380ef021e029430185510877029436a80b708761d7a228c085239e09f221dc967059a473c104857b0af2366c88d4381852e019c4fc89d713d2289432a8ff10e310a5e03380ef021e029405b86d522b6047c03886b709e21c2c15382a505da1d7c8609104823f180c75240f5872a15aa05bc0ef014a16cc2d586d500ce043c05b8cdb145e0e0428389ed0c3603d493583e5023e18042fa84df081a1a84250845081eb28bc1c089fd083e0a5c07a438193fa192c2fa8a28852f0f944f689fd021e047c14b88d723510a5e539883f0876136c86b85f51a41047e35186b322a228a4539860e81eb180422c40b780ce02942d9838107ca16d42c386fd0b4e03d438c88c5016e20fc00a92cd002e14a414b40f58bea1cea05bc5a701ea193c05b40f5917a294405285b301de019c2d5838107ca047c37e86d5021e186c30f86031166039428f855501ea495205bc5ab01de161c463877d239a231441f88bf160202942d9806707020f9408f85a70dfa1b54087861b0c3e02dc3518603011603942c3841f1ab210ec07b84db01861c2c2b38e24816f028c48280b68b4f029403389f90b4e1c6432a85f51449169e03380a501de16ac2d986d5021e186c1c083e50c3e16d473d8a1d0dfa047c2c386830aae22fc45e88c9164e2c044098a510f0a355c301808b0152039428f855501ea270c4f4836b07260be46e9820f0b4e0a343f583488dfb1804052461f8b6a16cc2c38bad1af646247aa92cd1cf6214c14bc819016d047e05285b30b56019c2da8587023e180430f82968dd7005c353c71d117e2c042a8461f8c3e1c7445f8b0114b5187e3279250852f155c48e8959131a27e450e89d713d21bac73d88350e3a22fc45e88c7164e355c3018b3510262db43be808b153e3b6470b80a9052e2fa43df91590ed5047e2d585b50b66161c5d68f55023d0e0605285b30b561b5403380ef021e186c2da85870c0249ac08f83808c3715ec85685790ac2366c27885ed8d420a7438543818c020e0496684598c0617b21c0c45908621cec38c88c5107e14a4463877d117a2db445f8b351602180430185ed1ba2421400a8e9f07522eec6c88e17103200d45ea83811d0117b65eb808a88a30b24385443193ae092c4f4411f975a35ec6e88015259a39ec74f82f110a6206401a864f083e1c741bd88bf118a22f45938b3514fa2db41858bd51b5618dc14b81c1224503d6075917119e64504100840c816f193c38c88bd16da231453e883f083e356476c8bd50876403c05b8101096e10c2052c0f5014a15cc2b4811f09da13a41a7c3e309110a161cd8a7a83e70ebc30d411f8eca2bd42b98d790bda14f47e840b184061aec31440a580ce03bc08f810f13fa28bc20f8a21016227b40f9834f0af642b414280a516b2080c314923b063e187c40f8af1183a114230fc9ed193213765fa8c4d08a31a9c4e340a5860627f45178a33144226544b080a514510d3e07a80ef0ad249ac37e8c8501220d361d98e9483e703bc08f80b113da019c51789fd13b60bcc8d48b7511aa13f464c89ed13b60bcc5108995124a0e4c1a684dd212102c608f80ef00ce043c5178a21146627f44ca896101ea07cc8568579050a02c418180a51452498c85340a5883e192c5fc88d511b2222464a877d014a4adc31b92b30d8a1b0c83687d3148102c65198995124a276c9308bcd05e24b7446a87a90162326464a84fd03ca0d3c5148a83012e429a1a7c41f0c964adc31b86c314f507ce1a0811f01de019c5198a2f13fa26544b080f50ad215ac53a8467029607cc30f926b1452444c4ed81650c96291c4ad85cb11aa235c2578a4b1932325444f81bf16ca1a34362826903ca38da08fc45101ea0d3c08f8bd1091d131617681fd04b9123e2bc90ad0af646ec39c82030bf217dc1b28cad1ef11146912834f823e15e4856857b01de0d3c289851908a24054312908f110e0c741d8819503fa06e402a925288a3047c1a780ef0af242b407a8067021e114438e8a83080222fc2fc8b011ec2025e0a6838d22d215c4262870b053a0a9c04b434f81de047c2bc90ad0af603d4033810f069e0e441d783b1091e40544418a83105a18a2441c71d050a22fc46288c7160229f43be88ad0e7625744fd8a27083e36644418d5092bb1ce45fc873506fe27dc50d83a90d524acc5b284af0d8a4192456ca2d17f22892441c20d05da393c0fe82570662014a247c06701de043c07a8451150618a42fb863f03fe0a7c04b85f908150d3e03380ef021e03d467b834f202a18941ad80eb04da0a7c14e827100a640dc860434f869e1c72228d0190e390d3e45f8b010ebe1afc1a785f90bee3d821a7c8c514fa22fc5808bff202627ec95b8a26823f047c07a8569069e321489d8e94869f03bc08f84590521047e07a8569023e07ce26f85f92319047e07a8569069e15ac0a5920f14ea019c077926b023e148c06285f9091d047e077926b01ea15a41a7856b0296483c0a28a7500ce043c1af8477149601cc22882ed03e6047a39dc6490c4f193c4fb411f8a46146c75981d7023e095a228c1d521010d7e00b8dc8869f03d42b48093190a023c13e81658dc60ebc3af412185d2446a07ac5ab0b66) (q (ReplayFast.packedGroup 6 0x3bc03382a1150603d42f98629215a15e414f81ff055607e42fb809706b60e442054105818202c40778067054204a40b3857b040a0a8c37081050bc50a8e0778067054202c40b382050252030431e82a2840b019c2b3820485470cf4856857b0542178c273834f054643a21a7c05108be10ac1a789db1452444c9308a2f22c6271a1a7c71d117e2c04802870117c50a8e27382ed1f061c2c2268aaf0546445c26c4129816203bc03382a10a820814094814b076218f42b8875b07be1bec22d4205871a05341028570825302c403380ef054203042a0834f0af604a231ec3b10ebd04a62a081b90bc6139c232845b009e10ac31e833b018a0424094463d83261c7445f8b01166a0a5c802863c8bc700641af434f8ad215ac53a814b241e081400b8489008a3a8c2758956840b139c2f140c181de02c403382a10126023c0b3857b040a0d3c00e80c11b7a04c48ae856314b62d6431481db1b66487a2b1c1b90a8225721a7c20502ce15e4047809301620d3c81040b792ce02da102c0b102c9064e4ed91131695059e05886b2816f444c10240b181de019c05885b30b6a00540b386e31c6202dc2b19127080e064c2184563880643e481c9243028601cc17488b31b95064e05880b701ca03bc0338167080e16cc2da80150dc6161c1508e89215a449c174882d154e1c2a05bc0ef00ce02c42d985b5002a059c05b9127080e064c218445585461c2a0c9c0b70af6064c05885b30b6a005489381670a32144c03380ef12ba03dc91289db132e27b2227c225009e095a150c665021d08164ed89ed145228bc49589c6816f16cc2da80b1002a019c0b3840321f2050c03982e9026202dc07784071c621b8c921844f08aa372c38786a305461d4c16e8c89044a08144ed89ed072643c2102c71d054222fa0b3c0b100ce059c33882050d260394856882d15e9081607780670162059c33885b30b6a00543718587040a15ec856912716b20ba438584db244a2302102c0670ce21b8c00e801b016e148c0718dad16b21224314807109d6435410241678162019c0b3869301ca460c2b19028918328844ed8ecb13d9059e2d985b5016200540b3912700ce03bc37e843082cf16cc05885b5002a02dc07780670162059c29180c5149502de00e814d20720ebc1ae8987091102c62da85b300ce03bc05883e5080e0ff405b8cdb1c72005c8ca83a9008a19245688e7a816f019c058840307fa101c05b85b50b6603bc371808b08b248ec460857b215a0ba441680290e16064c4a984531f2e10c2460c5b30b6a019c20183fd0116116491d80ef21f23a247c98fa711820c72058c0b70b6a16cc03380ef12762a747aa8e39002e011475188b515a2043c22f84eb00e602c45764af5840618a2576c5b30b6a39ec0778cdb07522b4e9408c4095a31b6c3328644953b094c05b8067230603bc54e912708612a9e26d917b0e3a28842e38cb123752a7605b8a878a46019c8c180ef0441292e6e3861f0e3a22fc4638b010f762bbc5688c648443031411085e19466288451489b119c62f9c3da42218e3a22fc46387bb20f62f9c57740b78b6a16cc03380ef016e0f94203822119b646541d486470c9232f473d422180ce02dc1fe840701de022c110857b215a158c28c8a4b03261784218d149100e22fc38e843113d9292e1d7924c844302dc87c813100ce0ff4045840701de08845258a5b852227b48898fd4949743e475986e300ce16d42d98d6d028a2abc1c782e9131b372c28f4221816e43e403383fd011638c42a08221248517862a0895304ef04a47cb804f0675088603385410dc616d42d980ef075e35b40a28277155e0e3c0c985e100520ba4110870b0676114c05e40b78b6a16cc2c3806701de02dc66d8f551ba2005c45a80451d4626341d4867108be136c38e88c70efa171a4c6ce9f084f1a9444740b784a603bc28280b7052224944b08a3313b627b4514911317f20bcc5ba84fd09fe235464c82f3189a109a4b3d0052331257679e833b025102de89380b6886331344d84297881e43ca0b1c9711dd225b205bc5b300ce02dc14b852302c60d3c2b7424b8862092c3248dc6918307d419f48b3855e0ab46564883867a096221dc43b13a920d65438718905b018485247d3823e44fc00a46fd8a823342359c0f500cd186e821861b188a3192125c24b0c3f28844f68c251361092e38c88c70f763194125861b93a6338c4cf43df899a0f7c6de414f80de11ec044814e81eb425407a45a7875e3c7a2b3c0670a82006c54e451d8762052c7934459a02a35b2228c4930b8d10ee8998aa685432c0469e429780de100c05b42558bfa45aa0b3c0df0243150428e40b78a363eac29140a58cda0952033c067014a1b5405b8aec80cf02942fa80ef052e029405b86d5087627b4033817f145204840488555054215ec856857913b646a46cd84f111aa1c2c3fe82ed1266271a090c0ef052e029405b86d5087627b4033817f08a215ec85685791b36048424181670d42276c12f817d07223be2090c12112b5114605280b708a210ee14b80a501de2eb408f8381a27e256a14bc0b7014a0a5c36a8aec852f02dc052806701de1b540878381054217d414b42a1812215542bd90ad0af2366c30184f10e160a9c1528601195a022214bc381052e029436a80b708a215ec8568d9b0876059e30180930906) (ReplayFast.packedGroup 6 0x4143018601016e20dc89f87d300823a8c02285190a2a118207ac0c1012e1b543018601016e02c40778067054203d408e8089244a1d7c1c8819120460a8c2a080df04ed047604b80ef00ce0a8405880b7018203d436a90ad0af6366c08286030d4e256a082c4e7090617b207ad0ad0daa15ec6cd860301de047c89f8275216238e475186a10ebe1594882836105da18fc12b40c1812e02c42aa80b7149a005c077895b0e3a22fc580855100ce03d47448097016202dc52680850ad620dc8ad81450182031402040f5812e293405b80b10aaa3a7c077895b0ad604c438e88bf102603d48428e6116c503d604b8a4d01de02dc05886d50aaa256c74f837b127e021400b82f1001e1c7445f8b35061a031418581db007e38e403382a1216215ac0a285630ebe220c88240b7816203bc03380970daa023c5d685fb016e15ec8568d9b03721804600826f05d2180c2fa856501161d7c1c880f501ca030c0839183186242641f2810513da48cc26e41058e3a401445f8b331602459430981db16fe32b207ac3890562076c07a8e6901ee041438e89db100627b2082d04314a503d615181070e3a030c45f88c7018a2cd43dd861a816f019c05b80b10ad6025c04286d5175a023c8ae88370a3e04140a18c7a816f025c5d6808f04fa02c62da85b30b0e03bc03380b1016e336c0078dd1002e3a8c3c08feb01d615045848126816f025c07a80b100ce3a2404b88370daa180c05b83fd0116039428f8105028640a2082cd9b00e60ba46e540b78c06185a058c097016202dc07ad0ad0ac23002058c06701620ff420383e501de16d42d985870542025c36a8cdb1d3e42c400a8dd1002e39ec1d482f11ed6206401a88530e3a20d456788bf164e1ab435781e31e6e22c205bc0b70712019c05883fd0b6a025c077810502ce06ec0f38a2113da07e407a811c83f3019c1fe816701de26c436a8d9b1b96147c0628c2483cf16d4033809701620ff40b381bb016e0e2408281e701ea31ea0f3c067012e02c41fe8167016e0e2420383e5106e1b546cd80731b9609bc28f82b10bf603140ed8dc71a4a19245674167a16a31ea082c83705d2180c039808b190e06ec07a40b780ce02c41fe840707ca16d42d9858701de0a8404b86d50d06155c2838bad1af61f4c8698ab52162374473d8819006a214c6208f6b05e20dec45e88c7106a2a145518b6d0efa1ab43578b7b1d16078c5f488450ed62e9c211879a816316d42d980ef00ce0a8404b86d5016202dc2bd90ad0c0617d42b08d9b0c0230043508cdb1c723a8c772829d04ae1dc205bc0b1012e03bc05b85fb0bea148c062824b0c3d03d60a183aa816f425403340b18b6a16cc2c380ef00ce0a8404b8507175a35ec3e98f551ba23a8c022871d08be118446384db0a821df45f88fea812f025c05b857b215a15e403380f507fa146402080ef080e10c40588097016e15ec856857900ce03d41fe8519008203bc2038513020a1b6c22386e30dc215c483388cb128630c424788d519322c9c0b38193a00a1c6a0b3c4dd13d904160588097016e15ec856857900ce03d41fe85190082079c0588097016e15ec856857900ce03d41fe8519008203bc1508105231e1d7a082c3fd1ee614642bc90ad0af606e42ec8f97105a0ba4229870a8083019c0779015110e423c28e831d03fa07dc0a681b9067e00fc0208f9681eb02dc856857b012e03bc03382a101ea2d6457a40f581de03d40338097230610c207ac067012e460c05b8579215a02c407782a1202a14742d3820502ce03d4370810482cf2a0c57a4105a02a169c07a84e7020a221c41682a50e150416062851508ca0144176870b0d462f8438e85e081eb116400c895b075222d4940871c816f02c42b480b7190a0244049834d01de025c0338e89016202dc2038403231a46fc80a81f704420c8205bc09700ce3a24058856b0ad203bc3498523018a02dc37186e10182292c2fc85f7029e1c8a060c0ef02963fac4ad8dd119c62cc438e40b7816202dc104875e816f025c0338693016215ac2b480ef0542052c05b80f10be617e42fb825320363a8c8f38722816f2a1c04bc0670182101c05880ef012e48ec07a86db088e1b8c370857120ce232c05b81f9009e3e5a07ac09700ce030420381f9018203d42bd80972476019c1fe80b101de1d7c8c7913b1ee6158a07ac0ef00ce02c4060856b0262025c2038a5a812f019c06083fd080e02c40778097088e1b8c3708571071a052c1af409780ce030420183fd080e0f9407780b1054203d42bd90ad0a3218f404b85630ebe0e441d7816708ea42c204bc19502122d3404b40f58162019c060840707ca03bc15085690ad629d464284cd223a052c0a284e7032a03d475981050722059e0b38a2113b6341c4d841678e3a22fc45e88c716662c0452887bb15ce2ffc3248c23159e276457783071a2504168df918d04e2019c1ad82af054e263207ac5410ac6118c062804f0326401438d88bf16662cd47ae8296818303d406080b101de019c15081670af642b42bc810516b217e431485f7054a3de415586e109ce1c2a155c3550bb1041608280f503f10a8e51089db13da26c48d480311d7d07e60778430820b059c2bc857b01ea02c403381050bf21bf42fb8f78820b019c2a0810482530f7c2b8410581de03d429080c50522064a07ac0b1020a))) (q (q (ReplayFast.packedGroup 6 0x32ac4f241439d32050a104c2090c92088688089e6841313cc38c88bf160208248b28719117e2b7463c83ef07ee0fd462a84f3117a2db477385930b1e2c4c463877d14a2231453e8b01161a3d644ba85eb0ef61e84065884b02c322840b082be841337a44f24205a20227820fcc06f02c9079e38e88c70efa22fc5808add01b237ac2c7859305fa0bec520876f0e72249c1f5837d0bd506ee5e888ac83732f9c50d416b864a18da0b4c5931f51059e020806f045217cc2fd917b0e3a282c4f6911307e505862c984f30a5603fc31b8a7b07de1e6a05dc4f30e3222f45b68ee7117e2b745898a51118a29f450e898513ca02ec2968fb7157211720a1c369078a0a1c1a3406f808216cc2da806f02862fdc05941438b6a16cc0378f551ba2161c66d814300824b2473d8017002a011401f871d117e22f44638add16da1df463c8d650b8e0f9496684db021e117a0a1c06f19b601042d985b52592005c7aa8015008a38e42fd8ad10db64b3485886470be60ea41fa919481b313cc3c08be50e3a2f4c45f88bd118e2c9c56e8b0116da1df46ab8c790e723a2c2e380d709260df46f940a58bf602ca037c041014a161c0378bad051e155c06c411f8ee6229206cc68301b2047a09ecbd1169d04764f2894112ea27a438e88bf118e047456e877d084a107c63c92b30b8e1dec228903a823f27841b583930e3a0be494888bf117a2324580881314a22db43c2828d06920d2c6e981c71cfe1faa05dc03d143a10942118858814b17ec037c5b300821b8c03780b3259e1d8433182d7059a2cec3228d4b08962ed2037c06f0082029414785870aae02ec06cc71d117e231c08e8b010efa2d3c8e6842515ba2c4c01e8b0105664a8463c873908a22dec9598cdc817724344be89491406282450389e10e3a0dac45f88bd164e2c044098b6d1aae028c35586a917d202ec458852d06020bfc08240bb8f7e1c4c27f8ba704ce04f2052c0a5086601bc08780410566161c06c8961132a28cc5108a2f141613cc08f89db017628a45fc88d511b2216c5b8877d1bba3b1c2e392b3084a359a08fca2f132a24945e688d511b22dc471f877d023e3b1a06cc041014a10cc037810f0b0e036405d871d022213cc15988bf117a231c5998add16022db43be8b131d8e3b9c8e688ad084a050c50f8a2716f619249458f59254d050e5808add17ce286c4938c790e724acc228837d20c904465048a0715a6281205dc0bb04a5036638e80410b0e01bc06c84f3014a10cc15988bf117a231c56e8b6d0efa2c4c7638e431dce47340888c790b8e172422884b309c205ec527411f85ee0bd43c14111960213cc50e8a1f13a6108c52388b11b2e1aac35482f705ea296206cc90d12fa25245018a09140e273c1bd871d1b5622fc45e88c9164e1aac3548b3516da1e146ab87790f322fa43d887f701b222bc29682f705ea0416211876a81b31c4c27f8ba706160c340ee80d9035e2faa052c06f0566161c0528105124a25845108a2f13fa35944328b71160221fc39c92b306fa3fea082c0a5008201bc2c3871d117e22f44638add16022db43be90b7012e3b1c63c87350b8e31542288d430d561e8a079c73b13f203be32a8a24814b01040378587141624344be8a09140e27c4327841f0e3a231445e8a7d14a22db4807863717aa3b6436180ee80df17cc020858700de029415085ff192602ec0798291145103ce0798303020a28845cb89ec820b0c0c37181050221047645e8b6d1d8d04468dd88d5164e1c6432b89bf172e26da082c0b7082a03d65358ec681771b8c1d7814d16b60d74164901509d61c2c030849f2071029602085b30222029405d8a29138227dc32d9198817703cc07a89fd138e196405d40f5a17a4662079ca0b14122784502836b1b5102ee4fe911307ea305451940a5875e16cc08880410b0e029405d8a29143627044fb84f30cb61c7c42f88bd118e2db43be8d431d8d02ee02085870b6604441d780a5017628cc4fd90bd227902ee02085870b6604441d780a5017627f41fa8df517f102ee85e84f30b0e1c6445f88bd16022db472180f704aa0534061835d018a0d945c483f521bd0296505890d12fa25245018a09140a27c44dd871d217a1a9445f88bd118e2c9c6d58c5316662db46ab8365052a077c61b8ed906ba2fcc7648131174e3a2c07f82fd017501be2d98587008201bc15085ff192603cc05281050dc6410c08e84f301e9047682181051bd627b2052c5ff05d6089408e844f067a029208ec6e31186082c16e82ad0ea61c22079c01d0082053458b910680df01042da85b3022203cc0208105023a161c821833b00de13cc6f58c7f136101be02a80410a9a16d42d980bd037205840b4806f02da3e1c2b783f112a504764f689e713be409463441059416278450289cf1c0a26ea079c3af020a0cec08e80f3207a1a946308fe6823b01542a680bd037205840b5835c8223199c58c4105941628245028427139d03d61c98a5d0e2a10544078b930c8903be27f8713050a4242060c2df022102de33690c4816310543224097943a280c6b289f480cf3154501404180ce01042d587650759010604b86d50c06180405880f50082022471380e50186066c3af40418082019c04b86d501de0a8406090ad0af6366c08280b70dd6256a020c0f500ce025c36a80ef05420304856857b1b36) (ReplayFast.packedGroup 6 0x22841508423064a3ee20ddc019002a005c45a41b983620f2a0b5c06f0b5634220b2c04102ca1c0c2ab804100de16ac05d816502fa05fc08281b90dc61d74166870f09de1c7427988bf118a22f44588a7d16da0be44ef864f083e05ac3c941b993d21b8c3ae82cd00230dac008870882fb1bb43ab4165817601bc2d581f281771d94037c041017602cc0378f6e829f00546de9021002a053c2444143a4ea26a208ec7c301ad03c60a58dbc81b31aec38540cb8492287205dc0cb01b2010405d85fb051d02ee05d80cb01b244ec0be40bb819617d402080d901961a0c08e87410aae059409e82050176081407884f30e3a22fc45e88c915ba204c5288b6d0f0a2c4c13b827102d20be41c98d47253a3e74194821d0436290407f87c10286396205dca1b0c9202ea078c9e5120a25044ba908513ce1c740bb8649117e22f4463879116022db43be83f71eb209c47c480f10732290452f820916f505962fd80ca81e313cc482894112ea279c38e88bf117a23245e98add14a21e140b08c7881771c6445e8a51143a27940b280bb05f2087419340d98196047403780d904a20e0206cc0cb00de03642418571029a3cc206cc0d9023a032c1d8804117f61c7445f8add18f20e4446487851f3a22f452884f317a6005400b801910a600d440c8f89057e17d486940d980de3394065c0410372032c505806f144203644328a2f04e20a3c2ab8e1913b606ec02080f1214d06ee51984f312c2249451481f917f21b1446a88d710b608dc44f8c7910923ecc54841b980de010406580d9100e28cc5058ff7072206e418181bb13da0dac58688d5119e216c4088c5512c2249462682f906960d247238157015a099c70041bb80de3fdc1c8804101962884505811d01b221f4959881d0aae0ec44ad84af0be628cc279899512c22494514911317f2235446b823710b6227c42487a118f23e746ee8fb30f2a098434641b98082032c5058e1913b503660208a0b15ba2c0462a8bcd0e721cd458680c513b60d9488989ed064207ec101903f214d032e020855701960364088d10113d5036608282290e3a036445f8eab128104164f08393049503c62fc9152819709bc0878111019613cc3a085570e3a22fc45e88c715ba2db43be827701e231e40b48bd307ca031470380d9145a09c40828651138a3e244ec82010c521ae4443410589e62f4c062871d117e2b7458988c90f0a22f452888c514fa3e244ec81b9073208747ce832d064e03f407f82fb01ae18dc08287aa8373181c52087a10ef620bc45586d1252a35ac450877301fe4ae419583fb042e122c4e28201110d036638e88c70efa381c2798bd3117a2db40b488bf15ba31e458988c90f0a2c0439c892717ca1cd41be86a901b21e5402f8a5f0b1e1ebc4258a411f660e6415a40f18e3a22fc5808add052e06e4037804100ce1ce40628365064207ec101903f01e106e608e8dd10bf2349a065c1bb0aae1c7445f88c5117a2b745808a7d14a22db458982770196193c3248a271436262439c81e7124e1cd41be82aa81971c7445f8add162623243c288c70efa22f45b68a51118a29f458084f3157206e40b48c7917a60abc4c88a271f1237747ac83f51be2032c0b0cf9d057d032e38e88bf15ba31e41f78b011eb213cc6ee899117a622f45b6816914a2231453e88c707323a5c8d187a11056032c0b042af96022b7445892af17f21ce4011892705f626241be8e58837306e450f4111821e01040378a070e3a22fc5808111056e194432789bb13e20abc27386e100822f9439a89cf0d461c2c07885f905da40fa15bc041140e0abc2578a090e3a231453e92af118e1df445f8b01140625244be890d25221ce439a92b306fa3412157c04100de2fec67b90b88223010408842ab8d521e5410e83990d8a0a82137c26f0e3a17cc8bd426f855609bc2f9811d0db601bc3af83b10c8e42c41c882af144e1c7440286570caa22fc4d789c513f62b74027842b09ce2e8c22f42af8db60474037875f0762191c85884af09e60e4438e8805252222fc45e88c915ba2c045288b6d0f0a2c4c94e82af17f205a439c8c5517ca1cd41be86a90ef241943d880d701fe0bf4788426f80820aac03786db0ebe0e4438c826f117e22f44648add14a21e1458982b71322482c62a8f891f3a0afc2f98a26857f2c0456e84f31bba3d641f787790f2a1ec4450832914e249a215bc2ab0be61c6445f8add162623243c288c70efa2c0403786db0ebe0e442ab81b918f2249c5fc873918aa4acc39a8be51f9626241be86a9095e017c3bc906510961ec47d982b5856e23243c288bf0f3e008c34780d7056a23c215bcdeb05760bf477e83ca855f2fe450d42ab8e3a22fc58085f300820a965048bf914090a8e14f827e854318ec1938423114109c62128270852f492c4e94277807a00e415b42718b1e3b1a137c03d00723eda129ca03148a286a08ec041023a02cc376806f151d059e0b389e4849724344be89e114120dac38e82f9117e22f49488dab1026294435486ab1d360d2a0b3ca1f14361a947ea41658726279208ec06f0082059c08e8165051d07e651984f3132a25844928a2922262fe481788d505fa0bec5b8823702d21e847118d76823b059c02081f9040a08a488082b3120a25044ba811d0b1e164c3d0871d117e2b7463c84f303ce22c41f388a08453)) (q (ReplayFast.packedGroup 6 0x17f412ac5ff151a095404690b08493092450c91bf0a4514ae07e8a231216283c62689e50a2729d43ff8d0d0bfe22ea24fc0fd073a21b45b8880f11c6313419688f50e8e2ddc4f2820d141e1afc2c38a750c8a17f42ff8044891f010450784fb16da31642c38f6e88bb375450c89a7073a1d244718c9916e21172222c6630be6111222ecd83010d0a9656a896a82c306bc2c68c6d12d5050e5fc85fb143d04960e785f30286334c6ea845d024a288c4d48a0319762ddc1298e14824b050c66981cf1baa117409285f3139226cc65d8bb100de17ec8eb41258be6114c1818b79073a238c47088e910b632643c28125126a25a447c89a5135631e40b0850a824b239c3be88e11602238c5b8885b0be6114c19a8cbb00aa14c42e480f7034617ec09280c5093e01ac152445d8286334c0e784531baa33040e7814319a6114c6ea8a23141e0e7462c8b7111c623d20a1c1cf091e117465d81430a2626cc76189a08287073c247845d1976050c4f245138a3a144c4f78c1d05f23e02289c5911cb5123e247850789e6280a247d1311d860b4222ec1cf0be6117408583130a3a123c4a8898513ca0dac17c8507102a207c471834906960f1c8ff8b2105820442283cdf913c9123e28e8b4511c22c0423ac5fb237511760e785f30cc6153c222851d08ba10542fd854d0b222d144718b710a5645e222ed1c50a3a0c4c1d9c591168a2adc763431380de27bc7a28b4916190bfe2cd8ec6839f17f40e742d1a402010422941cf8bfe198c2f9876718de1cac2a282ff05a2073c36d86bf0e5a0c5c1898c8d03b617ec29d9273040e01c445c82ad1d1e1c442ea85dd0ad2114c1d9842d0a0e12941b589e713be26dc32c8bc4885b0d841ad81971fb90ece1c8835b0a39073e32285ff044e073c16582ad0e110bfe21690db01261172168c6630ece1cac29d854518de49cc2f985fb0bfe0ecc669847505a21afc36e86df091e176c63a83910336022406180c5094a127c035885715aa1d1c4ff89c9145636ec32c82fe893f137424f44a5941a35cc500890b156e1d1a247d1cb1fa20c8424780610de606642e042d18c8a089c16582d705a2129488c44758cc61b6c73b82270c890ece331876708ea1b6c54787590c8a16c416b83b288eb198c3b38c6f0bfe17ec395853b0a8a17cc2838365064203141b589e713be27844db89eb22621a9423a45078be6198c3b3872b0a7617ec2a28c6f0a26279c4ef89e1136e27ac28386a50cb20fd491b45138be6198c3b38c6f0e56151429d85fb0a9a49cc28981310a561544322822701260b2c5da85d51b7a114a2a8c6bf09e628248948a048a57147417c87150f52203c47184e5041a344432245138a3a144c10686450d7e14ac2a6c9ff00de272490089ef145636ec32c91428a572c3c58088131ab6141a28ec39d1e59144e27288071602204c70d850793ce30ac4f544e59ba6466c19644dd94221a9450a449f88a6284450089bd08ea27ca247c321110e0e14244c4ed059d11d61fa86591549117636e90e088b31a5c5bb445389e63582222c5fd0e561d9c69a8a23073a286c22286bf0da61d4450f44458e561d9c3988adb1a6a403419a84590bfe22ec072851f0a42129c206844508a511664d480fd14460e743c788d511c62ddc6ea8cd32541111622284030bf617fc22c80450d461af40728f2311a1116650d85fb0bfe190450f80450e161a9407288b911a2081c4434453943617ec7a4846308c2287c20186fb0d4a191446885ff044e4054760444f8cf62b6a213c2f1084d11361bd8fc2888f3c9c7c7835c88633cac4ee442786ce2ce45f6440ba20e0ee21f5c9d3073a300a1efca2b164e0f7c1788a2b0ffa0fac1bd830b03d227241f9c67b0e610fc62a18cd087d728ac3fe833711ee27221efca370caa1c6a1d5c85b141a10cc03792010a110e06101807286bf1ff48d98a0c869f150c797434d88321074521434786f63f3219ec66b0e590cee20a8f40861b0674180430798aa282a180c5b9008216fa17fca2b240228340378aa485cb02bc0af8a58855717cc15542bf84a226ca155c2e505560afc4d942e58a7e101c4a342bf821628c44ff8053056f36fc15ac3bf1391094650c84fb04a10abe38289ee85573b7c02a812f81da0cd42a190ab025d0a5e27a8a18851f09bc7ed80b284df0ccc4ee82f1066e0dec7bf42698e260bf417d853302d2388a128c5c31baa3302125c0c50492045477f88ee8493286402180e50bfe17f445b4229952e26cc64c881f1b6d08265bb888b243d07e61bd839d179a3f243e588da83cf01044f141659fbe021a082c2fb07a902ee134868c80df28347538a2a8083010405d80b300de16ac7b740bb820a02ec8f7806e82ab13946b84105817649b4082411182f2055475a4105820a05944ad80bb23aa27b417c8041141613cc172410584120414088416b934246cc4e54105841202ec0b5806f0b561d6c0208557020a08a435f839109e61c7445f88c5117a232456e8b0114fa29445b6878516263b9c94e81f90492079c458424996022d3a114d1df00dd05ae05d816a8413082405d816523aa49b40dd420982ca02ec0b591d524da010473d92c90032005400b84f310a6206401a871d1bd622fc17882fd15ba2c0449381f90f5e22842118fb901fa081606b8c5483f3249c39a81f38d521aac3ca41e789e6) (ReplayFast.packedGroup 6 0xefc9444161855e3fac2ea9289077e39ec07e814f0bf606ec7d281610d4a346474f45d58cf6053c7d281251a5e37443b3853b0e660ccc74f85bf85e20592157c607029e3e940928543055e1d9c6e88b790b7e170633d91c88b7f005400b8019024a053c7d2803f251231747508e9e855f04942a18b3b1cf6107c0a78fa5073a20f458e92891d3e085c83c8a7f1fc1053e0208983024a13ec0a783a90cde34d429d85431ba23fac120c5891981053e020898317ee39ec00a80170032049420f84fb0ec2181c0a78875107a310c7f58e9f25aa30320a7cbf71cf6005400b8019024a107c020898309f600fc11683bf20f23fac4488c5d0c3a22c2092c019002e005440c8035004216fc43b83f5024a191c331867b1cf602cc944898309ea053c5e388090a1245b435286ad038a215c17e81bb153620945a990790b0e107420c8ddb0ab5053e00b8019002a008409286630166260c2df88771cf619ec9448fa509ea0fd400c8017002a214c40c803512fe2f1c284916d0d961ab442b885d10b60bf456a8a9b14e61f8c46a8b7720f2249c2d084191ecd049600b8019002a00842df887707ea011471c81250ece1d846e88fa5029e21bc05980430c8a0abc4388241167d053e27a8c9112d50496092814f1306006400b80150b7e21dc01083f509ea351474f872d05e20cdc4578feb10ae3b8a0a7c0170032005401080451c72010405980431f4a19142fd88711cc2351435f82f91d3e1cb40a78367066e161c7f5874d15fa2f2a092c019002e00542df887700424a242e0886f008202cc021812510e23a7c82191568b83006400b80150b7e21dc944865900420fd421984f50b82374422286bf0a12215c56a8a9b12d63e945fb8c471cf5170600b8019002a008427a85bf10ee4a2432c83f50a12217453985c1194e3a7a2e0c85d107e215c54d8019002e00542df88772512196401083f5039e49cc73d8feb042e18d471a86bf09b643822dfc017003200540108433007e17cc3378e7b0166260c27a85bf1d3e4a4c94485f5037617042ea9273129d175694486530866006400b801510a6206401a84450d7e311c4488add1602008c4588509124e1cd417d83e70ee607ca2e0c019002e00543b387611ba23e942c690c88b7f005c00c8015004217cc059898309ea4b022dcc2f1197116ce2a285b28b6b3ce474f45b38cf23cea2d5c019002e00547b545a7837a04922c9c5431f2911166a5844521c1163e8008744837b0ccc0de4567a12637322b2c4e5193236ba2b1d01d0122373c0dbc5e70bde05b40db455588da1b0c344454d930201044cc452d96022b7427a87390e6a142414c815f092e1de43d8852d01ae0c14458452d815e22c2004c009015a43fc781848f897611ca165c4a70b01092e29d8ef2828706f419a81cf0be605841258a1b144626a40a1848f119d092e0b081bd066a0ccc0e785f30596161c7b789b3035e03f46ea8475049617fc2fd85fd116e348c81f8071110d11d64f782f90aa91116278807105dd0b2e0b081bd066a0ccc3318445136601043b086db134e13ec23a88d511b22dc43be852d0b8e105426d864521c20b2c3874475837a0cd42f989ab17f217ec4d7444582c217cc0d785c910fa2c0443f8b7119c21cd42fd83139b76010426e4161837a0cd42f981610b220c4c69689aa862706f40b08335039e416c5fc8b7711ce1df42fd831284ab01b42c04161837a0ccc3a0812502c214fc2224161837a0ccc3a08125039e17cc33182af04aa058450d8143119e2b5486141618cc617cc0de83330e8204941578255066a073c2fd81610e8211d426e8dd520b911d62c6896b11c2239c580877d17f20c4e67f85c882c326ac0b08a1084ab17fc2fe825511c22c0439c836506263ac45fc88768627348c65642558bfe0e742fe87490e8e161c35f91cf04aa039469192570d250abe0de8335039e0abc66185f308e90abe95088d504a732642a842498b1a3a4a0decf99055e073c0de85f30492094c2a68cbb0b220c4a2a6cf99039e06f42f98249055e094c2c889ef161a2c0440385f3039e3e6412481bd055e094c2c8849f936631344f7425394064a8446a885b193231e41298cbb0aa10abe0de82491f32073c6698dd4837b0abc65d85f304923e640de8a0d00de31e442d88d50e6a17ec6dd41bd8be6073c7cc8249055e32ec24f8cc3037914ae5dc8864837b198c39c8365039e3e64157831d01ba06f2289c8dd10ad127e48a8951130a286c5118a030a0e094c7498c7913ca215c42d8cd315aa209418788d5141e1d242ad87351eb2124448142af84923e640e782af093e26cc7858a0c893f34b45bc89a511c213cc53c42af944626a4283889516ed09263318f99039e17cc4cd891300a6153426282491436288c4d4839d01fa0abc82e8b770d4a238c50f86d30f1d0abe4d48a230b0e3754856849f0a2614ac76992a08493266c48980530cc615342628f99039e158c6ea8557215a161c2c889b304920aba2b1c99b1f32158c4d981af0b9221fc43e87b71602338c39c80c51749158e33181cf1336244c029854d044617cc44085c916ee2384580873906ca06bc4d58bf9063a33fc0728601114d158615f8a228aa326a462689e48a9b198c7cc81cf0be6153435f85fd0aa1155628e8a23136630bc4f74551926217fc75888b710ee33a445d454d9262)))) (q (q (ReplayFast.packedGroup 6 0x27944f189df0b1221021dbc9d3076e31fc4cf474d802a0c043718a8e8e47067c3ac4297852e2832390c59b14211c0e63f89e08e03271435289c0806b00d44d246fd876e164402089dc81cf039c74e45b18cee31ba070c0e1011116be2d785b089af135c18046fb87221d62379c7630e5516c62d880148dd70b4433390e5037a277435983670dd61bb619b899a8dd708a451146b38a762a82018c03107991a9e33c873081b7046408d80ab01b51a5e36b86d900291a4e07e83a88d1b27444ee859b20b90fb63b783ed14bd0f7e1ef88d48cdb0be460c46619e86238232ec7570eb234fc0cf80148c83129c290463f81d205cc28f412b8a860cd4075812a874b222442d87a9074a2a6231ec36106b6065c1dc46399cde378a30fd04112d518764e98c711351186e1d883af0029185e21b85108c2715ec05940e381c602222f6c08514ea02222f5cb7110b6114c62a91d08bcf029c39a45e39df61cd222dc42907fa116a2bfc0ed0afe147a2f0c69d13650ab61568206811728ac50d858d14210226044808a811b2db456a88f5129614ca045c08d0116005209fc13f0add17765f289dc8bb3230c12b45b58a0a3d1442d8f068b57152402e44bf8dbe1b7400a44bb93d231344d643cf917a2b5445f88290cc10abe2a3804f055d0ea647a8ab712150d5e2cd8da2858f00e401d8bc883771d141638748824b25a44b689951afe25e2088c9bd12662842022ce6b13cd00fe89d875909ae1d6a01ac3f51345006627d8cc0802f024c2434015824a256c08892891c7200d47d2801700320054022803f1cf62b44966865b0be621dc38f88bf160217ec5fc81ba806b00fc73d80151d6204944ad871d117a2b5400a8e39002e006401f8e7b073a1d245c086bf0b4a0114322864702224a2494888c90f0a028445f8b3310a6206401a8fc117d219743328877186e4b321a1c6a90e6907b62288508823f0124271403f824a256c08892890ca2003c7d28721117a294456a88c514fa085c1ce832d23422dda010cb5d0d9612fc31c400f82224a24092895b0ca201044c1871f117e13ec092895b02224a243288aa90032005c00a812512b6003c43b88b116661d040889289103200d43f18a7d0042471c73a8651042e311c17e82fb1e6618dc26083cf023e1b42010c019002e0054092895b001e21dc020898311620bc474f8b3302224a247548b0115ba19444298819006a076c0ef803f126e008201fc06b251614241f7860d05ca1cf2007c12512b604449448651002e006400a800f00421c6445e8a51117e20a45808add0082260c27a8853103200d403587390e6a217c0af8299092e297c01f8871042e374c1a183a321fe12ec2ae403f802e006400a800f004201044c1812512b6044494486510e3222fc580873915ba01ac0af87350532206442984f510be125c5f487bf0f2a20a401a83410bb1003e007803e831b194447d403f8032005400b8871024a256c38e811106ae4a22007c5f502224a2410b812512b61c744628a7d0082194431b81ed06ca04440928019002e005401f800f06f63a7c8608203221606347fa831d067e3e5c96941ed824a23ec4ad4111824a256c38e8f8b02220ea42f98e7b024a256c38e867311921e1445e8a5102220ea474f8201002e006400a85b510a600fc40c8e3904b2095c19882df1fd60f2c0d280fd0bc608741964111824a256c38e88bf16021cd42da812512b61c740888fa50082260c9488015002e00645f288c90f0a22f452888c514fa22fc1168853103200d435680650d4a1e545f481bb0bf616ac73d81ed05f6427a0f6c8a30faa20a40f68e29159e22c417e876b079e0f4431b86330ab6087426186d08bb33eec1e888a1116116d6730812512b61c7445f8b0102223e94020839107320e6c2da8bcd002e005474f85db02a201b41c38d748b6b04944ad81111f4a1c7445e8b6d117e20a45808041130613ec00b8019002a214c40c80350bf639ec558879d0b6a0d941be837f06ba2fa409885d58abe124439a45b5824a2f8c4ad4111873a16d42ee8e7b0d9a176445e8ad5164223243c28a51117e204c2ea8019002e00544298819006a178443882f906d63efc1e3834b0bc604422f0c5d9164e006400b80151f923a7c45e8ad50e92161c2f081bb0baa37441c188f5255221ba2f1cb6d14a229c407e871305fa0bec71185328bc3176445e8ad5073a245c73d85dd8bb222f456a8017003200540228e390cce2f6432245d9824a1c744ad45d5824a02544ad45b5824a2b244ad42af89de19f4231416185e62c2a092c01700320054022803f024a4b342d98dd10cf20c04157853f219611847d283b9080605844378b090baa16d48c545d58032005c00a803f001e14647cb8d2f1fd516d62b5851f018a457461385b482c3006400b8015055e04949668679007e011429f85b31ba2432c7d2846309b60582157c01700320054022803f024a4b342d98dd1004213cc157854b1fd6053c7d280410482260a157c01700320054022803f024a4b342d98dd10cf23d2423185f309b602cc69a89831f4a05865a0896a829f03f43bf8e62824b006400b8015024a05841d482af1fd6053c76f8874829f04941578feb0a86005400b801902c20ea42f98e7b083e053c7d2839d042e2bc483c88711132203c7f08e9f1472102459b42af82c20ea42f98e7b0baa) (q (ReplayFast.packedGroup 6 0x34d42cd89ee8e4b03445e946f5818a1dc2375c71d117e2c0472e8ba08dbf249c1a18be912063f043a343ad93c6161c1d646dda50e497c53046c58b2e01a42e446a78b2e020a296cadd0a5a01aa335c5af0eb5188669a8b2d0a7615244ef89e11342176462181cf136e0efc4f445d9a36a272a10fc7dd043d0fb6308860f03c60fb228cc53d0a3e39f406f4355804e0d520d5c0d1035513fe3a0910e85cb009c17244378b2233e2147c659086d0946697825082a3010414740e5828e2e2a044c0e5011105060a08088828f051c04440df81be022206ec0dd011105360a68088817f02fc04440a98152022200ec01d02a1006e00d815088ef1674310445985e20ad2226d1ed0a622f548fb444993ca31fc4d4443b95fe27821f8c4f3061d063e28c92d7215904ae2cd87e711e903a6074857b0a3d0426075833500aa04bc0848c5d08123d4c8ee831e821304ac19a8543197e063c1f8810888231fd45f543df9fbe3f821dac08f0c790e3647a902711c60bec17e8c99192a0cb48c3863686233d9418843558aba156c0ab83d114b10d461ce892c869f0bc40f488af25c50cbe2a1872e86170dec1788cc6856f2d5418542b5998a2f32142d0ad0a36147c87c84031e2909a60758f6c848f01044ff8a35146202cc140805304d228ac325828502ca091c1a84285808227fc51880b305020ad44d94269808202cc14089b3056e28c2123c0b30502014c02089b313fe28c415b8041144627fc0598281136628c406182b4829314fc35340c38c56010485d80b3050a150c29f87250c96091c4d980c3008228d42ab854d0c5642ec13480b2818718ac0598041050a14fc85d87250c96091c2a189b31252155c2a6841f21de030c1bd88d502921ff464c8b7107363c3475d42e787363f92142c62b01660b9c14082850d82082a142c62b01660a0402090bb0aae153451a89b304d32fe407e8a350d861b14494862b11aa32645b88db504d21c943d48a7106563c3c27f828485cf010431590bb21de0b9c84187250c96091c1ef80c285cf0104173820b14690b9e315804121de42ec116855704b21b1436186a50a9a25940a480c313660e6c46d81af05e20dec040878512e61fdc1e681eb05cd096e12d8a1c82cb19ec021853b0ece1ccc02183370666059212dce5f1445096633d803100861b0412c8a1d0a76092c3b380c50e660ccc79c906e84b300c436080412176010c2c886a504b2275c1408d2f135909661bd8458848f010401887250b221b04365841f13222484123906f073a0bc422192652121091e36080430502082e69789ae816f2fcc6aa879c806306f402186ed016e14fc029853b0cd6010412d85ff04b21c9c105825705be091c4d989dd1446030c1bd81af0061091e029825705d617fc176827f215a010412389870c7a0cbc26f90dd0b0e0822197c5fd0ad23adc80182dd897e1912123d0ad00e620dc8198db08417091c544820b00e2491a12cc66b04b1096e05b80430dda083429d804104b605c44ee425b80823f7c1788bc91f220d3a12cc25b04b217fc176820a848b0e744ee4171933e34bc4e9414993ba288c1bd8228816f02dc36f86dd0291030e4ee8dbb148d02de7ed866b018602dc0a4842b0c8a09140b3c4e708c505260a48014816f030c021866b20221bb40208093044a02dc41b81710b760bac1c683b502ce0b7422485d882e3092c7b885731d6643da061c66b0186010c80886ed008205942fe883702920ee40b384df081a15e481c924282cf14840628eb3088e487c82188d5119e236c3fe8c9915aa1e14218843b23b63ebc352844c829320dc2ff8041202205241aa8587033e176c821820916ea1bac4f7416584963dc42b9916682530cdc7ed40438166059419b890701662164021866b0187024c37a40438166010402181bd0186161c20889768187010402180b30cd605944378015108206f482185ff0a3a21642fe808902ce04c42b8856b025211dc3228585041a05c443880c311c603dc64c832e90830cdc420486f808202cc02181bd12ee21bc2c3841188222dda438c977208614745bb91bb16ea23542838c991fc21bf20b3c9770a3a059c8a488e1168921be1aa883690b302cc02080430d7e06f44bb8411170121062a48fda82cb2104020804310b2410c4378a0d134a05944e7486f90de277491f89ca90df21bc4f789b300de24ba437d04310de05944d2486fa086177c4d789a313563f241a386a507ea13cc54948599082214c05980410086216442ec54500b9216672291bb11aa233c56a91db0d4a216442e8e1313c1217656a885b09e61ea473c8bdf0b222f6a42cc9a51342267c179902e90a701040218dc486ab00740488354908306f405948378bfa17fc044433d866e0cf20bec75b168605f441ac3b1002917362e68cd718b120663378d3490130bc40fc40a7814e2f32402c9b3179a2d245ee47ff85e22b8a3f5c7670dd106ae0d58a650f691ba63958fcf0e5d1b9e37386e900291f4e2c68d688f97267c54f89a08f87107c6818bd48f830e4c33647ab942213d450247a38f6a04623cdc71309f627cc4de89a71972284a3c9c9b917aa270a21bc80b14fa1f8c4038b33042e41e40f48eeb086e39d20b0c9f7139a277c0b089b88ea313ec3a8478f93a213d44e746ef8122023c3774783938a43444dc4771818602223a8c9cb13d2) (ReplayFast.packedGroup 6 0x13ec26e46fba226226405987ab108d022e88986fb11c2444c0e48a25144e226405982a10dfe3ddc3b08dbb011635a237dc891100e289419b833503aa3e7c42086bf21763f843b086fa908f21640e48a25144e107c4238891165618dc6dd864703aa1d849224847908e218444c83351141211e085898912321414059852d09b907265128a270d521aac4c489550a92150c2a5887510c202cc42c888309e6107c26e884710de2dbc4328869015e2b744148a7d18f2156c1aa8685039218ea150d113113202cc3d58a250e02085c1508dbb0ec21cbc2a4854b1bda21640ea87c29143103c45842a1a2562894380821722262264430898912322554513839d122e28fc47188e106fe326464a82a103e522664cd832f0fce1d84323867b225a36ea44ac0410166169c6698043111708d400548838b2237b40208dba90eb21d450d488190f2289c35791a290f31aac352906490ef164488488758d4a287a438c5a510f121be2298ef70f9e0fd43f7884690c328243528a0490b327ec35289f6908f37b461f4841a14627523fac9af0d4a26aa3eec5af0eb91d461769068892b171c2e484951821197e253840c8c432d743658fee8bb31b2c56545a18b420e843a44179882a303a094c0d3014d002e00585f3001604a40a189ca8253002c2ec89a113ce05e41858129136d05e60bc854b0c4105e600589df02f217cc4f3417982f227841fa8c7910b623540058143243d18864d085d982f2278400581430bb105e632f89a10c42272c3a889e5035e3c7446c877d0b9216442c481788ea316e4005474f818a3b7232fc00b0dda26dc31089cb0a860c2c40489e713de197c69a472799760422310c143001517c630180888b7314ec02e457f87ca01242bf851f0be2031426d8e2d022d15961b283c882d7143443081168017002c2b280b313c6278448289750e4e05ac08592c313de2ddc0c3c52d11c105ae2b289e1134205ac4f280b313c6002c3938f0a82d7154c005c56513c202cc4f184f51722002c4f781870cde1d8458a816a801716e44f2856513c202cc4f1858d12d6238c42d800a8b73277c2b280b313c627844f4816b0b7223944f7851d025516e64f4816b0dfe26dc10b8187139619bc3b386210e9d05ae4d089df0aca278402989e90166278c27a81872336107c1df8533136e21944368dbf166a1ef440789cb02d62ecc06983bd1c75164e3378aa08acb164c4db818713d219bc2b28761219634d43ee89df0a86272c2dc89a08acb164c4db875113961f743b389e50a3a27bc0c389e9042e1fd447683350ac91fd62c989b70ea2272c3ee876713ca14744f789e9042e04242b247dd830e27a42c989b71576277c0848bc08ea327a42c989b7042e1d3e28e83de8b27164c19989cb066e27a40c38677134216fc4f786b30082432c4f289e313be06bc30c4593830e27a447689df0b261d843b389ef0a3a279469785d7134213ec3a789e28b27358c0c343ad8bee02220c3c593075a01044f181870ec2310c865867b0c421d422c9c59313420eb44db818713d2432c1df89de8b270eb42c989e513ce26dc472830b139518662c48b2f1b09164e4f483ad030e279c4db90cb13be01044f1864d09f6162410b87c2875b27bc0c3859313ca14ec3b383ad0cf61bfc39989a1066616fc4e543ad8b2627943b381870a7627a44f789b7042e186433c83ad0e6614744718ea11932272c19a84e48c3327a40c3853b13de277c20f9079112e1fbc47989e31de63dc42b99240875b164c4f28767030e27bc28e8b7711ea0eb22c9c9e713de061c3fa89df0b2626dc3ee89e9042e19344f78591120a25d464c8c95042a186485f810101fe388c31b45938b2634bc4d047f593de16444f489e7120a25d4325841f1da233343eecc7313dd02de2c888e3016d18664f4821713de147430c8b76830f27a405989e3030e27bc4f389e109ea24144ba89410fba1cd44938f590d5a1e5452f823711c63c245bb8b810b422bca0c3c7f5030e1d8433c872c830f1fd40c389e5106f1d8c59641878fea02cc4f189e113ce27a441b8333030e26da41bc0b313c61f7490f418793ce19342e184f5120a25d44a083351342085c41b887f11aa1c9c0c3483790b61f8411b8ddd0a162ebc06887948feb279c05989e313c2277c1fa84f513d22f1c28486a510ae27ac5b68b530b0e3a423f3c5430e611d3e020874f0dfe46da3a7c2810165130e27781e78cfa34ea0bcc1e713dd01fe26182bb0f39002e28284f50a1624144ba81430016277c4358e9109ea21945b88b01105221fc6ab87390e6a15742e48299015a05e4876400b8b8613d421989e5120a25d40a189e90016215c56e885b104a21f446a8d570ab6171c39c8735092212c414c874e801713d44f28509086601fc00588cf11b220943be855b0b8e11441e884b102bf0fec6c084e08017279c27a89e50a1201ac219890512ea250439c87350532057c24b805f106617e42fb83fb1e7e02a400581871d8a0d5203fc4f513ca14240358505086624144ba8ddd07de1f745fc89271eb22fa43df8845001220a443e88e1030e37c49618f0913dd002627a855d0ab6002409d807f08e51f764f084f511aa233c46c885b16e220943be806b0a120f941fa83f713be1c9c2ae855b015a055c3ee89e52562171c09d84b1108d1f7662890448e4f19e42c489e50a8a))) (q (q (ReplayFast.packedGroup 6 0xb444fc8a0707ea0be477b43ed8626002c3a0853b06df0b446f4431385120ec41d780150ec616bc835428985720a22152c9f3139a27c457089a28513002c14482f9054a14ec2a4874105a23cd425d42898a7615142a4876305110aee4d380d314010a26315874105a2010415d836f115e1f3c38a831310ae1fe43d987ef101e205c394844d004a161c3ae86e30dc200540bb8289133a33bc4dc42899dce002c63792990f820e4c6268c39043a086c4cf8969134e1f2c07f8e1f1c7a2ac41448e5886df0be400543138c561f3c3f7844d0b0e1d7435f872d0c8e19ec87a89b88577002c3a082d124250ae63b18e770cd50a963b190c70cd50a461b2863c849f1b8411cc8350eb502ee1bd81af0b96291c46a88d711b622243fe8f21113e1e143078f0d03c636dc5f583cd0fe21fcc15c87e50ed60fb41e8836f017507163b3853b0e65053e4fb89b91892273203ec07d0117444c0e4814f0fea022c3b68859038a210418590830e01071603e9113029e1fd43b68e0d10b1053e03e9113029e21840e2876710ea1db442c90cb1a5e36ea0e2c07d22261db442c90cb1b76042c0e486a3047234bc43a414f838a36ec03e9113049e1d9c0a7424f838a36ec03e91130392042c3b688590d4608e40a7c14f10e908e633c84ef0a8a1c44399824f0ac5071603e91130ec2072428280b309ba13d43b68859165a21d41898cc080fb1db415281c9171a21dc03e8dbb0082137415d87510e0240140c988bf118a2c0441487e314fa46ac148823910c213d439c8b0d10be2f4c458829917d2017c3df88a310663eec1e882e507f607142e286a51e6612f43684239847201f46dd81c90ea2064c45e8b6d118a29f43f188bf1602401438082bb0082137438b82a510ee23ec5e6836510822ac407d88811e66076c86040fb89f6167407d853084730aec14881c90ea2064c45f807d1b76010426e8b8d0fea14b411c8860852321dc03a807700f2220211cc1c90ea2064c45f8b011fa603ac03e8dbb052221d43b2876d10b213bc0e487510326231453e87e3200a1c0415286a311f60d9419081db188e085c35f823905be1c323a8c07d1b76010426e875110ea2e3443b817b0e391d463b688590cfa01f46dd804109ba1a8c27787651a761d4438385af0dc213a400a886109ea2f94420871d17a622fc0628b010e7246ec1b283b106b636e419048a1866209a23b6c76d08660724061911301de0a9444cc719083e231445e8a7d16da41fc67648838c6e0b14319476d88660724061911301de0a945c6871909f622fc46288bd09ba2c0441f8a7d15aa01045df91ab16ca36ec85d85d91aaa1abc49386dc82cb323c39c402980523dc2061c433054a072420f876d09ba01046dd839d1106238c64a90790e02059443a8d2f01861fd495b808a910701046dd81c901662de43a488750b0e3dc42b991768edb0a9420f84fb0eda21d43b388830e0241e41df88910fea22c41788b511081220e3b6887509f60a9420f86ff0fea30344328b7111c61eac6dd8c431bde21023d5c39d11e91db6152841f0626303c423886916e2210453e88e320f22ddc3808c431b750c4e2c88589062505ee2c488bf117a231c5808b6d0efa1ce414c882909f614c468e85c91c0e22c42ae817b016a2fa41a290ea8ddb1aac6b489171e32312a274d08b1ff90a963d581c983921b6c6dd86bf073a1d1c4708b011fa613a40a19112839313a488981c90ece21d43b68dbb054a34bc3fa4371829a1dc2152c4e922260a940e4876710ea1db46dd86630dda1f9c380833524ce2102152c4e9222607243b388750eda36ec2d388952012137415288ce83931db427491130cc61a8c38384db03920dc42749113074e21843318b151c3221021d3c54316750dc66dd84e92226220c3fa887509d2444c181837109ba00c419c8dfe86e3342c43f8b7119c1072627491130392002c2dc81cf10c2334c42084dd06e204a43fa437189d216ac88941c989d2444c3b68dbb074e072443a83710b561fd21b8c4e92226073c42083710b72299c43041c989d2444c0e48883828621023b6c4e92226198c35187610e0e1db443a817d001607244208b150e0a1fd20bec76102fa132432e476d89d2444c2dc81cf0f4e2184420904300160dc42d5876d0fe913a6148887500fa36ec36d87a709d2452440e44e990ea1e9c8ce84e88f4f1d9431ccd3f0b5e1d5a274c7650d461c2438382df09d2373432e888280fb01f415dd2910e3901f6563839d10ee2c8403e807500ee220203ec39d0e3a01f4464878500c901f643b8291171a297c3e4839d0e8e1c7445e88c914a21e1431c807d058a0aec19683cb01fa06c231cc39d164221dc6aa888085231c7445e8ad505222de46dd429185220d0438e88c70efa22f45b688bf10522c0443b804109ba1ce4703829906fe162427d88ef0b9215743d38638910727ac35289e690ef1ab43548a26899b134c266856890df1c7456b8fac908f13ec7f140ef8e7603ba3d5ca250d4a28b20e4c7ab039236ea3d5c37105e6010426e87390543235427d87a88393170c43b8e92830f34d411a408b8e2e042c4c489190392022c37f83371eee21d444c876110c202cc6dd84dd030e25aa045c701222628941508217066a022c42086fb258636ea37dc39d07bd022e889808b0df60cdc19a81d5081e44b44588dbb0082) (ReplayFast.packedGroup 6 0x63e0a6836081b317cc0c780d8839b0534793418f8082043c1f6812281b317cc02085f9031e048c30980b316b242b42bc85731dbe07fc1768d31080e014c12b822b01260b6427880d8831f010451b871d117a29444628a7d117e2c0402085f3146217d451a8a370c0e24a44b285570a9a1cd439c86ab0d520d940c783bb215a288c5068305057227bc17c8375116207cc5f48a5f09ee1f5471982670436073419381f1074619443618c46831f2c04020873906ca347c038806d08c616148978203031e18a2231cb0115ba01042b98a0d08c6080c314832108eb0f9468a4463808244ba22ac65113910c16020830487db19dc08742b98082170c58087351b7617e42fb814d0572402c8854305946e1c7445f8041141a2b74580873907da0c1483943ed85a222c21f4c5210c0210320b7c7790f2a1f143b983d11f7504fe0b9816f027e12143b8436d8ae64b7a1afc0df0a410c4635486ec85eb1c8463e89aa842b0854366839f11250aae63c83e50b8e0db4763426d8c3a280a091c52904da19d417a89dd024614fc20388ed055640345ac84651a6213ac1c0412384da0bd44ee85291e7e048c13685f305ef02cc2b042f584da14a41bd83e9179a23541af89b305e20b441f642b783d20dec5e68c49056e235435782f705ea1ff41888ffe84db09b44ee8a2b06162722136c1430a5238344e48a31042e14a40918a2300a226cc0d780fd0ac202cc29f847508aa136c27584e7202a09b41c8832d101a1df42e7426d91fa0d6c1ae828504da052c00a44558cf202cc29f8f4b203a118c20180932222133426a901521fa18f422a90ac8a53158c4ee8143139214c44d9852913fd158e29889b313fe048c2c185b100fa27240248a23148e23543db85628b63272429889b313fe0efc2f98a308b0727fc4e48531136617ec294456d8bf628c22b1c0fd023114c64e48531021227741858531021227744e48a2b13fe17cc5188653042e2fbc7c488908a63042c4ff8123144614ac2d389dd1f9227fc2f983aa8a5728344cc8929146202cc50c8d850a5a2192147c0eb051d11664ee81db08b108ce2d380b2823306bc08c41239392154c4ff81230b7228c41198109077e26ca119c55313fe272409185b91462194c4ee86b30cde28ac0f4841f12be224459a8d3682471d9c0918b3b02461d9c2a98a310a5614c41198a2a8a6327fc4e486531a662832295c767141a02cc14b855313fe27245188653077e107c4d992730cde01bc64f895e8247154c4ff89c90a9226cc0918529877e28c2091c5530a92169c2f9812289c7037c28f401b832e006a20ac07109560b3a1f6c54b0cea34d47778f3f13b90fa63a78f3887cf0ccc43143d7905e0fea1d6c52b1d8d09a650789d304d226a21bbc089063900662c4801886df04c43b8434f9aaa2adc2c143138bfa17fc04442db874206947f4426989f60bc4815412f866a150c097826885730ae4883856b0ade133c00a42b9829629da152c5a10f3a3f04782428f863e080c588831c8513076c73a426b984e180c23f8579048315bc300814c847317e41d641c38b5e08e20c4c339038606220f2c23519a6002a0e1c99f0386273c7cc899f13ba34bc2dc89d2838703f428284f31f32277412283a913a2334c8fe800a83130ce44cf81c3016627443c7818903ca273446f824113a507964eb899f077e26d20c4c9b513ae267c0c489d7136a275432681c301661e3c4e889cf042e01444cf80fd1e9a10542d989d30b123c2a0e1c339029226d44eb899f03130efc4e6405d80ba06242c94163877e26ba02ec05d03121d8c37981630eb60b6c37086f90ada00520b1c05d02c31b8c2d7413785b646b202ec83700ba1d8c0c4872f0666239431c8041026e073c00582f90082284c4d6813989f648c209bc00b05f20e4c09b89bd0222267209bc62b0f36484a088c4fb205501760c486f30cf6010402e8111142613ec3b186390016275c1b38137069e270a088c8370ec606243798639001604444e6867b16ae26d2088c1890de619ec09b88370ec6062437981390c72010408880410ec618e400584fb13e626f414792208223191c00587a90f4a22c44578161102a29cc3f18a7d100e1fe420f90f516d230dc0b191ab02222a7c44181e303d60e4c0f28b63026a37dc52f83e91bc20f5a09cc7630c72410a02ec18900b904de09b82b90f4e1b847e54137a266002c144915f13aa103c0208a11123225544c481890ec6170c37986e900ba19ec0858a25138231dc4038c9916022cd44098e1d103e34dc1bb8e1f16c6070c6fb8135026e04e43b787730e7a1f243f486a9036209ac17183c285131d8c0c4872f0666270447289ab00ba2cb451283bf13ed06260c481cf054a0c4c821828907221d0429d82d106de410c815436f8e8214ec16885450a9226944d580351ded0a962f981898626002c14483910e8214ec16885450a921d8c020818907da1ed44038865089a0be41b785b109764a646268025054a25a44d3859921220f9c77b436f8e820b441b789b9133a33bc4e1436f983e002a0c4c31300161d0429d82d10a8a15240c489f7144a2dac4d541898b8614ec2a485450626002c29881890e820dba0c4c74105a2201c41d88651122062462689a283133b9c226841f0c9614cc4418529157206243d084e30f1a107c17c9077181a012a298c00b0e82)) (q (ReplayFast.packedGroup 6 0x164401c803d0a690276315803b007200f4323809d12c2027c4aa86371122225c59987ef04ee2524089894d008232844b28f7112a2164429a4113813a258433c8945007a00ec3238637112e1fbc01c84fb1b0a14dc4a8859b00ba011a04fc09d0cde258204ec62b0e2e043c4a684fb0c8e026204dc5f90bee0d7a04cc71f19063b9a03cc2fb063101de1e8882f10560fec352847280eb19945da82cd160d016e37e89d280b3212c239405781fa0cac196871303163162019c03312da02744ca815103fa2604059828500ae25e433f822880af07f44c0809d132a054405982851ee20f9412580c5024a01d403b805900f2015c02d88cd0132026c04f841f087a210c3de80fd02250a160fe854d024a34bc4c241fd824a026c04f84fb050a26140fe85cc845302744ca805d133200cc4b681c5066608a2142c125013a265402e899904e703f4135c39d0751049604e8995006625b44b481250dfe2612092c09d132a05444b4826b0166260409289990b3625f403a807700b201e402b805b119a00cc4b6809b013e40d430c887f12f2216c5b8867f0a96013c63c833b1d8d04964b4826b013a26540a880b3130200cc03a807700b201e402b805b119a026c02e89850c321d84092426b813a2654019896d04670cdc33d87e6845308a44b84151806625b404e899502a206f44b8415182a208a604d839d1fda3fa20a8c999013a26547cc809d132a00cc4b6833302a225c204ec71d013a08cc2a688c70efa08a2119c39d046502765e7809c83871d943d38d3f0dc2070a04ec09d01360f2c6e68391073a25d44cc87651a7e19aa12ec2390a45091e100831a84672f3c94e4229930a16248e641fd8b1216442a641f181d633d40fe90d8806707c44ca807500ee016403c805700b600cc4668651013a026410b8aab047907c60f892b5253a0d941b5839112ea0e744cc805d0ec21d6c3ac8d9d09ad07c603a807700b201e402b805b0066233440f88210efa07c432989790aa6381c4c241f18fc201d403b805900f2015c02d8033119a027404c929682a30dec7f692b482370ff428d40338be600cc4ca811b03b6016402d807500ee01e402b815120c900ce2fd805900b601d403b807900ae17cc8d18879028600cc4b841518cae39543f188c51875046e08d85fb12e2016403c805b00ee015c03a91a302a200ce1bd80332569054603c807700ea016c02b85f310f1046e08d81431329046e02c805b00ea01dc03c80570be641940f88c3b117e231c4648add0f761e1406280990136046c4b4929d01d625f4035815083e31c7446487851e9e4ad20a8c39d0a99048e32b8cf08027004c2e440e98e721cd41bf86ad0f31011e09180e9008e15140a84123808e1d9c0f881231ac607c409180470cee0a2c4d980e901fa28344ff833313ba0bc41bd8c1283e3048c074806f141a011c3b386ff1a8a26cc4ee82f11ee9054602381230ece0972074c0470a76369409140d98cf61caa05dcdd50555011e05d8123008e054406c8560808f048c05d85c1008d018e19b80eb1ea6407c14085210c7e0b2a023c063024602ec51189b3008e40441998561048e1c141428b1f13dd011e05d80630ac2011c8b740639446018c15f80d9824602ec2e04063824602ec51180470a3e031403189ef248611fc24280d9136606bc21389dd01da01cc19981f10399036614080e901be0e246cd807305da09ca031c0bb0246018c2e089b280c7011c05d851f024602ec08580c5008e288c227860313ba3acc2f6837b0ade10c459a881d00c6343a05dca23024608cc2a189b3045209ac4ee80d901760942135c123037a08a6119854304d608a44ee426b824619ec119853f0a86014c19984c5144627fc4d981af1462186450c8047048e1c144f790cd04d616ec5914233941a08cc2a582d1100a27742d382f6846708cc7e489ff060a0eaa119c9dd13fe288c119810b0b4e14aa119c9dd13fe014c119812313ba0ccc5068a19052e19ec2d38a311bce28ac537864b10b61bc446a8b7e845328c44d98a231252266429f89ff05b221ec40d87f90f6634dc4d98a230606048c1168965133206bc6718c071fae0c2411483cd07320b9a16cc41f01fa29445b68bc9181a3c3c5668c0909310366182854305b227fc511830306f608a41cd89b304a2036438289ef060624a44cc85f314620dd421880c50a4617d420090f90bf205321bac41f0ff220045288b6d0f763aec0638ce2860b0b644ff8a230a9e042c2f9852a85b314fc2a58a0d05a226cc76b8a8b13de215c6698b6d1baa37f215cc961124a290a137c05d0ec22d4c36a87590722067c70f825f0d42133c3a6425d8cf609bc399422b8e0a269a0ebc0411299011e020812301b2011c50680b30b4e334c0a889dd13de214c2a5806f0b69011e020812301b2011c05dc5fb0061011e2bd80bb0a7e010409190ad0ae607c419b8333045627741bd8a23136606bc176867b01b228ac07e8705045227bc1c88f27029a180c0e981d7146a095c5f380470f4508ae1fe8abf0a4107c602081230a7e0fca05dc04101b228ac51889ff0c9602ea0e6c67b0502014c26240bb808215cc09180d9144642b411685570a9a07c419b83331366277438280fd035e2ca44f783910176180c30081cc817728ac4948965146a36ec05d41f18082048c176867b0fce014c262845904b9) (ReplayFast.packedGroup 6 0x269a1c6c2d9134e08ac0238abd1a5e283c29d8a01028614b216cc2d90be6284a16cd2cb137a08ac023839d042e0f7c4e8866f162908ae16c824f00ba283c1c6822a849f002c73b824f0ead0e363378d35162a150c1c689d085b317cc509858705b11a661668d4a85b30174507866f1a6a244434c89f30d6626f462192cb13a2269c16c81af18d51ace10b83bf0ca61f0c4d3854308a51ac66318a008d33283c55d8e4914023c2c4d3467f8126023c18045338e262a6c5b68532836706cc82f81268cd720a443244c793461c144fa4461880e118423284c7203511163b08a8f088a1324870463f8c0640547c24639842e29b47c88391123e011a147c543066a0a3a2f6c5ed08e518661458e2e84ab01c412a46138112147a1f5c9a901fa0faa2fec301002a464c3ad45ed90560aaa2efc0eb0662080418f43b588120ed22e6c53b0b25172e2f98dbe8b8b26b400c8a128b8327d43298a1c8b7719c474245b58bee17e406e43b58d7218a21b6d015220d0396047814b01ca007c1b685db033e0f8c2b8438b960203c21b6c60101c904fe5e880f0821f401467840f180fa1cd2072c14b01e215ac1b69279008204fc3b480e504ea0ed415380610ae217ec34c810f0e1104fe0a580f124f2010479380e504ea0ed41c2836506da066c02386030ee2031439c88cf15aa3ce45bc89d281e303940cf819d249e04fc75b40e582960244078819f06c60764072413f82960d74793847f071604fc03945b38c06405413a818e8b6300dc457458f8d561aa40eb45859442480c2c48041142d160e7ac892703ad14ce83f853284e709cc128c251141d158e266886480b3017c02c456194262f544f9454d85ce1f12298c2bf03ad14be6b983a88a5b0e7407e85df07522742295c39d11ea133447045298516075a095c38d13a204ac4e7438d88a64b020e2c9d111e62732074c67b0666071203cc39d042a0e32000c00100f100ce01980e885b300cc16c42b980660ae228dc0330d6105be000803302dd0c460198310892b00040198494854b000401982a4856f00cc00082b680ff00cc000807e816f00cc00080b689e300cc00086dc86ab00040198354899b00cc296438d80660e3224cc00100661b7a1a6c00100660d32172c00100660b92231c0010066163a22cc00100663d8a08fc0010066047a0f9c03303e5113e0008ba6887f000401992be887b00047014237800208da218c0011c65109e019800114ad103e000803319b10fee000803325490fce000803312050fb60198001251d04ce019800102650f360199062877700040198bc28757000471443a380023fe21bac00100663b2219dc0011e250c6601980011d590c260198e22860b000471542f780021dda173c0010ee90b2e000876e84c700cc0008262858f00043b942bf80021daa155c0010066290214bc00100661e82145c03300021e72142c00100661dea13bc00100661e5a040c00100660202125c0330ef108a6019879880bf00cc02f41fd80661e520fcc03314bd075e0198be8839300cc53d418b9a5e267a0b5cc97256d054669789a2824b32545b88acd256e26aa08cc9cd101226e2089c9d5081e07e44e040d393ae0c2c4e1409f911239d204ed0bd1c42270204cc1c918c101ee733803d8e1a439c1774039807228ba01dc75906c6066426b403993da484c4e3403785f227b2002ca371bf627b2001c6a308ce1a82000c001007600e4196839d12ca0104002894c8003203c46480010005001600280018002254401b8b6d0079000600089590b7200dc5b68277129100de3d9807b128a00044ac803b007202644a88037126a32ec49e82f1065620343f7803d807200f429a88ef0b22027201bc0370072046204cc00112b202640e7893c8133233c5e6407b80f600044ac8037007200f42dc8951013225940208761129a0e9c27d8113126a14bc43687bd0231026603d800112b216e44a88039007a16443bf853480f700dc01e8949013224d403d895507ea027c4a8827710d220fc21f86590dfe24e204fc94900f625541fa84f3007200f463c885716da14bc7318113013b075c4b240998002256404c85f312a902664a484f30002256401b803907ea05ac069893d013206f449c409992920fd401b803d0cb22b9421f407b800217cc4ac400d8c5217e42fb8b5901c20c82000c00112ca00343b0809f129a13ec01c803d001a044c29b886d101e1ef4000896500ba254404c809d006e01ec49c8653128a4b0c08c893480f731bc163893c801b027c4a6800589f63b9c3f788c700071c744b04001807a00ec04f894d09f600e42cd853710d229f4595886510522c0403d800500060004475855b0aba049439a87390d5e1ab40ac800c824b027c4a684fb007200f42cd853710d229f401d8b2b10ca20a458088eb0249026604f894d09f600ec01c803d013225840898d030a6d049601987350e72156c2ae82990922056435841138b361624023805d12a1026604f894d09f6026204fc09f12c2044c4a8804112ca00f401c859114d614d2089c09f12c200e401e8125128a044c4a484f31f71049601d803d0c9e353a089c09f12c200ec01e8ee11aa2255204fc62b013e02cc12580c50ae6044c908893d058e2bec79541138166092c062803b006e00e401e89351f8e045c3898cfb0f65027e020896512a21dfc020896512a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b744718c790a160fbc23141cd87ee31e2096caf90c31021602e86db1ede19fc2224031806237543b0818e80630104023803100160794042814300b639c44708a490bf617cc12c82ba810b01040f2867b0062002c02380b3025a021402d8e71100e09ba042c1e50cf602cc09680310016161c1998db5039a014c8568dbf046a180c0429279239e3bb413e42358082011c15d807d04b241520f2c0310016010402382f7046a050c913910c806301040238cd303ca093c886814307ce17cc01843e780b6011c17b85f306164422127c041008e0e7466981e50576039448b88e117ce442433785f9049e0a3c08385f704720dc2127c05b07d63a843f3833705ed07962c3915b0c0601c430085b3029a016c7938bcd0722235464c8c031e7203dc37a418f8b0e093c0f282bb16a637541f3800b19a61cac29f818e87cf079415d858716a6011c1a083e70d7e3abc8ff43e78b0e079415d8b53008e37541f382f71a8a016c73885fb100e02cc41e826e87cf161c0f282bb16a60dac023824f0bf64434469922105be201c38486a3209d07962c381e51baa0a4c00582f906d610ac05b83e705ee3dbc1c69221100e204c1a58559242510ae1c8875a83cb0f9c17b824f0082011c1ce81e500b61cac0a1910d122e238c64a80b31a3614fc3298e6c83cb0104023839d07ce0bdc12783031d42079448b910d0e5a0e9c19c41e5808207921f3c3e70d0610ac08185f3112910ae1f38041008e117400583971a8a1a0c41e842a88bb0f9c02080471a8a1a0c669883d073a10ae1f58747122e09642f9910c87d7238c64c826f84de0faa1f3c5871baa0f9c149800a87cf351412783410e5a0cdc13789d31fe615421c6c26f14390bde13789be843f0bdc10f42bb943e09be2c88589008e010405b424f84de011c2c8824e84df093c0208589016d093e2c3824f0cc619e433d866f04de0a4e3ad875707621b842fe426f943a161c6ea8cd32362063e072915b0c061a5c35b82750c021a840c790612589093e0058663143a19e433d89f516ae26fa115d2af0611086645f88bd1c3a2944207409b880e026a073c04f0662039c45041e984521fda0b3c42b02cd05261be82931b5502ee33286db00ea438205bc219017626f405b8a11045627440a484dd1891052605d89bd0456274405b8a1103d205243b082190daa2d4c127800b1a7e197426490e105e234dc33187f91426294431c424f926631243fc86a3102209ba115c24f001608ac33c89f30286284c05d8b571379093e115867913e6050c50981490ec202ec4de8341049e161c1df86b3163a269a115c143142605243b0805d141e02ec4de8717162a1cac4d3822b049e161c3598f0b0d6108ae7b48c1c843302ec4de80b71422193450982190286274210cc0b7017605244de8a110cb227cc96189a72196114c50081e90ffd052610c80bb0456052450789bd0576269c2fd86b914250aee0a48a0f04a31d9c5a8422b84a2274450a8149141e011c11581cf1425094605b84dd142a052450780bb137a28441288fb124fd094605d89bd016e284432c864d13e621745094149829208664e880b7142202ec18589bc8293011c0748a010432052419a8d2f134d08660748a010176086408489a6845702ec4de80b7209a284210ccd2f008d03a602380bb137a03a440489d081d3170c6ea8505008e02dc50889110b4e284c1e68b7681b31d9c29d80d8817702ec5008219107a269c07489d10cf61cac29d837b04a2283c0d78705049e161c659421981d2274405d8a010cf61d843b38047141e0dec5e688db0f0a04b44d3839d1b6d04b619b87e681d3351405d8a01066619ec07487610fce117205dc0bb025a35144e8412d8432011c05b8a11025a269c05d8d7f13e60fd4282845318f2215c42d8b6d11aa291c3c384dd049e17ec2c38560843302dc508812d134e02ec6bf89f307ea0864507851318f102ee10c8a0f025a269c33d87610456284c0de89d1179a235446c885b16e21df415d89f30a9602ea15dc22b142606f44e88bcd11aa216c05b86f7142108ae3b08219016e284411589f31baa29a2115c12d2106269a10cc12d0dfe269a096ceb913a2310c75c89d1025a27cc59285451baa14142298a0f066629e443e8c9c825b3ae44e880b7142224446a28c43037a1d9c0238a13141e3c5c3258c670d5e04b443f887d10f632545808ad50c42160c1f98d930e8e1b34145412d9e2e1abc3258c67035e0fd43538c9d131604b428885090192034427b81d7057e0a2c1cf86cd043225ea096c85710b62b5446a83ed07e604b205bc22b016e1d8402340b78be6284c1f382bb016e26f4147838c87cf08ac3a082bb0ece283c1ce8b4511c22c044718b711baa114c5e685611e7e274215dc22b0ece0aec4d3438d93a20e7493742bb8e820942123d0e3062102de3a08677048e0aec2fc838d13a20ccc10080b700a6169c94240b7871a27441f382bb1402091c4f98741122217cc2a484531426283c6ea841f17aa175c5b985f510ce2dc41cf8a150d5602da1c6c38d251a15245cf8a0e871b0aec5008eb9134d0aee1238edf00a616fc2e589d0848f420c12389d11e72031476e82ba848f420c4d387410666237c1238a0f1baa0d9416cc1af196508ae1c68a1305b2269c11580470cde1cb42df89d1066626f412886b9877e154c4f945bf8b7e) (q (ReplayFast.packedGroup 6 0x2f1c8298a2c8077141400d805d008e010c01d801b0ece01b403380210a0a017402385490b563ddc05981d5022602dc27a837b0e72046446a83f5074901b600d805d008e091401089cd0a0a01b42d580b30256275a036c01b0086141402e8047007700ec05280b68087019c00d805d008e010c2a4806d13aa1d9c2d58f7713ae43bc4bf89b480db006c021854900ce01f4010850500ba011c3b385ab1eee02cc27f81d5022602dc1788a948087019c282801b00ba011c01d80b70166010c19c8663245d019e03380b709ea008400d805d008e17cc2c985490b3611344328b71160220a4471873903061cd2033c505012d00ee2ab83510a5a267a010c5530035007e01580270a1d006e042808300ce1d84621801b258619e40288021052634fc0368d9d033e40541c28759007613ac16786d504fe12a400f8c0a80430214018830300422e5c005407b96a61b543b0803f0e461d32036c7611a7e0a4c33c874d09ae139c870401b80ce1d840428505003620643378d008037020c0188067010a310c02080b703aa03a4070806d0036002a036c07d09ea0be452e8443115e1f3c20f888510ae1fbc41389f713724a2c62a8e8b1d7a0c6200dc0e100ce1d841498d3f003600ec3ac84d7033207642ed401b80ce1d84149808518860104070807d010603a42828031016e13d43aa865d099204a40df81d900da01ec35e8f510916006c1b083650e7a2354467888910b62dc42f587a9104a142461f879305fa3aa41aa406d80da0e1400d84d08253019c3b082930eaa1974264808501c200c46218083008204a40388159018a221c45c82ad0e19056628285eb11aa03c2094c0670ec20a4c3aa865d0992067c04280e100fa03a40188c4301060104282803d1ea204a406285eb11aa181439e801d06ca442a094c207010a01f401880211f0a0c7c1b283350e7a23643be8c9d1f19038603380850ec22d4c36a8759033e1d3409486b71b361ad4301860101c218fc89d412996a6132426787610daa1d6462186a119fa0a7401e40e98106019c0428c4303aa00c43b08041016e13d451289f914de414c42b8a2d16da20945a986d5089a156c3ac833508ce067c3a680e90d461a8467e8603053a41f41a986f081d328944fc80a796fa29ba042c0850216020c0338041016e008407480210062019c02080b709ea2f341bd80a7108e235446788d91966216c412877d035231e42ad855d206a350c22884b909c23bd442687bf02ad03a64eb890101d24b0c4e640e98ac63612042c03100423c2c0338041016e13d4960899e8107019c02080b7010602142f98143031240f4094830b133902162f981bd00ce17ec0418031008202dc27a8021207a03c446a88d910b61ff43be850b0a1232744cf84271a6d020e0338761067a19a404280678a0a008403380e919a602cc02385a700620822033c1ab11ce1df4471885b11c213d403380210a12011c58087350b1a13d4414855b09221ce414c855d02b21a8c01583e503ae34c43df81d30bee1ea405483450276020c26641ab844e00820abc0ad02ae04ea0c1c2990aba05642ad84910e921d140dd81830d0a12f42fa91a280cf0084023850500ce08d40748cd30a3a06ac11ec0310e9108d60d5822792d6011a0d5c8e11602089c0d580b6844f141439c80b319a6169c90e41ab8a0a011c4708b0101e21a0c39c8735053220a4471885b09ea16342ad855d092205641138a6f06f627342d381aa844f246428d41ab808e238c42d8a6f12120f344fc411f846e0a5a033c02100ce011c28280b3016e1634066cb7711c62384473885b0efa2ab405dc5c9035e1332033c5f300ce10cc01080310c56011c28287170b4e044c10484f319a602dc0f282ff11de1fec2fd807d01e2178c34685e711aa033478d83d480cf019c28280470042420c05d80b30b4e062a05dc0b72106008402380bb0b1a187c4cf40bb8042011c05b833309ea4aec4b540978be602ca033c1ab008d008605d8a23012e00c401092c31352141405980b70a0e245430e80fd18fa31fc621886510da427456e8829101e34e40338c790ab61574195839b019203441e882fb0a9a04ea05dc021017635bc8418335137e20244e940bb812e141405989a90e8209ca04bc505012e141c0188021023e288c3b08b3b0cd2089c22580bb188609b2113c7610db619a456887590bfe0e4416b82691afa089a08fc0970a0a1d042d3811f13a5025e28280310082334c02385a7001639cc4e940218a0a00844e98235012e26a2053c0a7016d08d601089d313ea08d40208761016e13d411e85f3259628744df841f05e241da11ec02113a608d43b0837b13ea286c1278a1d067a286c4e989bf171e27d2042c663010908d6023802113a606ae2828031023e334c739800a823f0d4405b4097812e334c09480b6812f274c4d48ed70015008611a85f3046a141433780210ec2340440c4021846a011c50e809700a614144d480b3016e13d430389f5122a36fc84e89bf0b8201240d582590fbe201c41d889111c208f47c890bf0042168417182fd069a047a12cc39d09ea2b74580882910d601ac28487350e722c34064829902de146c17d8dde812f141405980b7122a042c2b18096846b08d450e89f51436093e0188a68846b141411a87611f322cec19a854e846b14142d340978062025a0f2c86516e2) (ReplayFast.packedGroup 6 0x45c20dbc6070321067e05b8a170c0e066638e88bf160206462fd80f0822b02dc50b81150c9217fc50941158c0e180c0de4035806a11c207cc44f0fa103863548cf081271aac1b98daa811b0664673407f834a03e408a401780fa028a007c017073a02dc50b800f0e3a22f45288ad5117e2c042e18911124e1d1c5bb8b210e720df46aa86eb033e01fc1628d38802f286405b8a17002e1c7203ac0b717ca285a007c0b7142e003c38e40178b7a01d2007c8bf1602003c58689e2801f003c0e18a188023012406d400f816e285c00789f30022195432781d48023280400789f3002206ac45f8b01073a4a4459988bd14a22b544888b271f9227443a3808d0e6a1a8c1be83651642005c50881bd0d5a075c0fe80930642076c6aa890f051600046ca4093a11603b4039860309da022423e83dd0959005e05b823906420c7410091f4802302dc50b8741001e27cc5008017011a0d941bd89d10126284432a81bd002209d4216409380e2080c11c8886811b02dc5f18a16802f02dc50b800f13e628044f181b906d62c344e888fb119e19540ec80e11422177c4de40118d6e01c413a86a10bf617d4300848701de024c14888fa801f28040468a13001e28641ce81ab117e22f45938b0115aa3f245fe874713a2285435f80110afa422c39c8b0d0d6e0d944f182750c7a1a843008016802314e4301811a801f004427785390eca3ff427485ef03221b8c3708f5b001d064600887650bde068c3ae8391032205940db837b13a203ac45c882d0e1906f605b8a1701631c6c1c588be811b1994500801109de02c40468a190eca1b6c38384e905521c3a058c5f3142202c4091c5fb00f902c605b8a17024626f2046c39d035622f45938ad514a23f243a389d10d7e07c44d3894b010e0cb4389820d016202320cfc0b7142e244427989270329046e08d86128023004450c8587016e316c50b41618ca21c7a060c04b0e39004605b8a170b5e00440b0871d009601d60e189e2809723243c288bd14a222fc409839305f20dac6a48dcd069208340604011833e0e4405b8a17044e1d4c1d789e305f200444f984ef03ce01d44de8a551425004605b8a1702c2067c1138753002228441d789e305f20b3415983910b0e244421986550e3e22fc46288bd166620fc53e8a5116da35246268c391db2040407f804b037a26f43338a130ac24adc20f840f0436113c25b8838837b02dc50b89e3117a294461c80ff020231346a485c31222083c15f87c706d64a440d88f7a80973b64384870f0d46136c0de82bf058e1e2414b841b0882012c1188610802302dc50b83af13c60b342f98a13049e27cc20f8af1137a19cc008424f89de19c43874227816e285c50c858707222c6a0cfc19f0b5e0ee20b0c22702c108d61bd83df05e21f62113c0b7142e1afc2c38ca282c3058450c4209816e1c7c50b41d9816e285c328865703ab284c2f98a1083a71ab40fc40e194a203820e7c62109e1039e2a080e71d11034e10080d2837f0e6c15541bd972a0bec19341b9868202dc50b871d1fe2278a0d5c0b71bc906a605b8a170e3a22fc5808fbd0a0a114c05b8a1712220a541bf81fd0e3a22f445f8add06f60d940ed81a90a1a48244e841a987de000445741958e3a22f4187828b0dd6075a0c4c8d5119e326456a8749152d060e45f8b0102f61cd2028c0510cea14fc230409b8a82026a001c7150f9e1ea440b882711aa0d242ad873d04be000a0acc7a904c504ae39a8739124e04a614c84970a35046643988d50ba9044e10e8399064d01fe4648785117a2b5445f8b0107e6075c0fc874700fe1f240dc40e98ca2085c13d871a81c3269c90d89e281a716d418f40ab8036281a052ca250036281c197883d066a034a04bc671080e14e4277808308ca07fc02840838a72422c741406d918e1df445e8ad50d89019e0d68cb2808700ec02183030a761fac03380b700ba0d4402340678a761d9c39580291b4e366a021c03b0a763694033805d008e010c03e8a4711aa3254444855303aa447c654878280cf010c03e8a4711aa289403389c31e4a154c0ea4067807614ec18186ff0fd5010e2e6803b80ba011c00d8a0708260174023830300361bfc5ce4035858e2122010c0ab0651006e01d801b0ece0084337872d0a0a17e42c98b511a8a073c02e85f50bee00d4021806700da020c18a87708107472c0a08b5901060e04443406d802a0ee463a90fd02822d642654067811e1bbc87084ed2206405431e8147001a0a7c88540438036017401d81cf0a0a02cc05b8097008d00d601085f50036017401d81cf0ece14142fc80b3016e2d4402380f7032a041c047819b0bb614741d440218036017402380210076073c3b38d4516a2141405980b700ce1a8c27a80430c0201b401a80930db2020c38484871c4901b600d805d0076073c28280b3016e13d43b38b511a8a0084023804300ce1a8c01a808300da025e00580858b363a4a041c071091101b66a28047202a18f46468275110e0bbc062870900d61afc6948856806b006c02e803b039e1d9c28280b3016e2d44023803511c61eaa01ac0b709ea0084282801b00ba011c444885b16e22da4285850905ea00d435780c901a21ea417d845880cf13d428287350bce2354444885b16e2142417a803507de0fdc1fa80c901a226e418c89f88087075403e84ff225a))) (q (q (ReplayFast.packedGroup 6 0x26c4da927114d901461ce807911c62dc40728107007601f401e828f01c636d402840e38076039403e803d073a01e44718b71020e0a3c0298dbf0b9a08e40a080e3073a01e44718c95007a2dc40728107007601f42e68ad9051e001c2e28c95007a173401d8ad902a32dc46c2414182a227d2083c03b00fa006c1ce8741007a334c229889d2582273c8e8803b007a47e46698f3f094903961ce8a6300f1038e07285f9020e17dc1b8407980361d0401e803b0e8e46945bb90bb0b9a00c201ec5f3007a00ec03e403d807a01e40a0403d8b72006c01e80798cc61b6c7b787611cee19740be90e11f321c3c26982430c8900f66698007008e00f4501896b11c22c042d38bcd139d00f6023839d0076334c003803d0b4e164c4e7807d06f6227434e403d80ba011c1ce801b032d00ee2fa80e3003600f403c85fb00761d9c6a289ce832f15242974079803600f403c85fb140d01e6071801b007a26ec502890d00ba011c669800724b2193403c40e3803600f4669845319d600f400d8cd308a6280c0188cc1134a180c19a80e306ca1ce446a8b710c0203740cd89232106065a0cdced5032f17ec8e840e3807a006c6698453140600c466089a5066a180c18e860101b900f60718603007a18040a38696807b038c01e8ca482e741740234141808e00c482e40e3807a180c300814101c607543b840e3807a180c0718197000e18040b981bd01ee041c0ce875f04d6011a0b9c03d02820d741b286030c02038c0cb800704ea422c0b9819b0ee203dc186875f008e06dc39c419b807a050430081d482e700f430180e304ea05041ae817300e61804048819b03ab17c4223419b841e1dc20a0c0e3007a180c2fd869f0c02065c13c8275028202fc0a38073002a075484584a70946148429f819a83ab00f430185fb0c0202fc0718275028201cc13c8147002a1a7c0cb851f0a4614ec29f84a1033710bc26c85b70ec21d620cbc27904ea03948ad90ad002a133c12040e3807a180c0718601029a0d8a071c03d0c06038c30080bf06c5038e0cb80e30956127435040e3807a065c7e280e2832f147c291853f0bea362a071c03d00e6189430186010bea038c118858081c7147c291853f1b1500f601e83590c02180c0a680bf0282065c1048d9b0d42038c0c4c48707b6127429140e3a222133c547403d8c06180410281d9007a1a7c1b08189130e121c2678b52807b06243b0803c80c333044cf403d83120ec41d78015044e08143ab84c900c20d8413a869501c6066c3b881070a863ddc01e419b81be145437440e3837a041c3b880e300e612b428b86e880c306241d88227040a0d4c3508aaf00c2038c0de81070ee106262fa820503b20e44118819b008e00c41348189179a062a0cdc0df037a1dc412a819b03aa102a118c53b0fd6154c0de8ef106bd089e1c886bf0d3608241b083b106ca28fc023420f820e150c32081bc840b180430185f50be21dc40cd82050412083c13a83531f09083e1b086a121424052104c6e71fb9081634f8361202a127424d852283b3010407283b903b20b4c1b0901508fe421a0ecc60301ca01041c89111077207642b5856f090a06f4102853b0fd50816072830083b301040238573220e0d9439c88cf15aa08f20eac173071d06f62a184e2836f23545b8890a83570d5c47a41a98c021a540a0836082bb002c4f640b7808e28da057c46f08d214c203ac2ed056101360fc8690801f264c39a4007816e285c003800f012a283a010c0af0041001e05b8a17000e284403a89d1122217cc2fa85f90bee284c50a80a9035622fc46288bd15ba2c043f18a7d14a205745008927161a1ce439a89e306ca07cc2c7878d0f5e013406285b5239641cc5e9835d060a0e4484f404d816e285c4e8831d0642076c10089bd067e194410b810b0c6e08ec06b8617009905762f98a13035622fc58080b70472057439c836519bd067e11c8623228d057605b8a170bbe26f40ec921513e61504767401187ae0aaa003c011140202dc50b800f141e001c4d3871d11921e14463877d117e2c0459981af1222249c0a487390e6a1ab402f8855002606a432a8a98800f057400380b71b56285a0aec011140202dc50b815d0c122e820aec01108a6004405b8a17001e283c500871911921e14463877d117e001c48888b100460bec0cf83990d5e05740d68b7b10be173c1f782cb0675067e1e38065035a057622c885e800f01d4008810b016e285c50089110e3a0df41bf88bf15ba2c0439a86ad03fa1ebc003850909f21442003c10b016e285c38e88bf16021cd41be891106fe1ab40fe87af03ae2b741f7815d000e08120aecb010e6a1ab418288b105ca2f4a08ace53002601341e0823e802302dc50b860700ea27440078115033e26f461d88bf16662c0400880eb02ba0d940db83211426076c1038e7504aa30b20aec0b7142e067c4de865711f5004605b8a17033e26f432b89a711f602dc50b800f141e067c4de8c3b117e2c0403a850512220dfc0db8a13187623243c281af0292231c3be87bb1b8205742e781fd00be12d43d78855002213820cfc505016e285c03a89d1001e283c488819f1426192410488bf118a231c5808a7d0f761df45fc87350e723d64356836506fe07f40eb805f0f5e228c42a81b9134e06bc37280db0b9e004c25a843911061b4431941b981d6) (ReplayFast.packedGroup 6 0xbe41928ced13bd015636a87651ab901461b28be2808f04ac63c40438016010400384fb0b0a156a01dc041000e1c7445e8b6d1bad00c6284850b01a21162014c71d016d006e17c8f46801700c403d8f990036015401d800b0052273c7388803100e20740308d491b9a0cdc11789ba805300a4018807b0ec20e9c86585fb0082001c02a803b243a002c82184c70be6030c150873c8063018c021804700a208cc02a805d005200ec00580311ce6062a028c0290086015401d888a8087018c02a805d005200ec0058041000e432c0288543098e031c27d841f00860eda028c041000e015401d921d1032014403e873d11aa13ec95140638036015402e80290076002c38b89cf01662c3400388d50ffa092405b80610076002c73888650166006c031854b08a637648e840638ec2006c01d800b10323ddc7d08a0480ab017401d800b028601e419a8d6f00aa006c0598a0713e22c34046800680ab01e4014812f0a86018c02a40798076002c02e8143018e029403c80ab00a636fc03e8029098e00c420f82f907260dac3828a5d0bc2038e27d80d98082001a063c705135901e60148143015600ec0058079008200c43cd8c4f089901e60a180788157031c003801b0155031e0a1802901b2040a055c557005200ec0558db5134a114c6ec87028157050c0638060814b029403081430156029406ccdb5018f432c03cc029006201e2055c051018e351405540c78076002c3b08047028600a401880a500a602ac6df8b7711ce1df447088131602238c64c805d072e131c17c80871c2e364414688f903f212ec5b8841f024a14d436586cd02020aaa055c0290062050c0528079808e00ec28e8c9b00f10296014803b066a029409787e70a8603ac14780ab00aa0934191914107d102ae0758543066a1f9c014812f0076115c7a9831f212e1492052c3351ade01ec01d800b0082001c0a1805d0036281c4f88b0d011b054446a407b8076002c023802900623a4a030c01b005200ec00583930875017601480610082001c27d805d021600ec018844880c300a402e810b0076002c023803112c6094c471405d805226a400d8a0300c2017450e87270036280c2a1803b0016198c0c34061805226a400d823314050176014862b0076017440380ca80bb00a44d4801b1406150c01d800b1ce2274c19a812f0e6219e402a40438082001c27d80290076002c3b0818f1ce22ba2014c01b00ba011c01d800b00520e5c021807b139e050c00d805d008e02cc50380071b4a151403089f080f700ec005805d008e3e2440e88070086006c01486ff134a382c79c810d17d9010e00d802900f6273c021808d0b562692046c01b005200ec00589bb00f6273c02e80471f1220742a989f1072e0dac1e282e3078e238443282f3121a0b6c59082b5068e0a5c0ee80c7021a3c3c163407b8052006c01d800b04a248a2014c03b00ba011c29d85b90ece0364395872f00520cd428e80791932238c5bb858702fe166c00340798076002c17c8fd91c82382a014c53b0ece2cb439585b900860174023803b001648744eb83970052028c34e88d50b0e2dc40bf81c4805300ec005805d008e16e4021839713ae1d9c59689cd0a761cac3518029000e018620f81aa80a3017401d807a807b0744151403b803600ec028860700fa01e401e8a0900c2334c046804723f2227465a408d99a6114c6218ecd139d018603c8cd3000e0184046805d0036280c4f8801925862692046c079007600f4046805080c301e4028803d00760184046c047003648d2030c07900ba018400d8a0280c301e4669800700a2181c01d80611b0a01f456f4079811a00ec028860700fa01e405282330156192c20f80e3008e0e7459e820b143d038e0188041000e13ec39a88cf0a662972055c0a504660234018803b00a2181c03e803d0e2e02ac05b8041000e432c27d87351b0e1132055c233011a00c401d80510c0e01f41ce81410d3a36d41bd8170814b0234018803b00a2181c03e8079014a05cc018803b0c0e01f401e8041000e432c27d8ba9029e306c084886508990296046803b00a201e401e864b083e02940208007015621944488d85213a18da055c6070715029603c841f00a2192c219808d007600f4303804723620e745bc8b3d11c632546cc408d80f20144303803d0076017429d80430ece36942a98047175213fc1ce841f167a27644e28b1d02c501e601e80510c0e00ec03c805d0a76010c3b38da5008e275c5968bab13860e7458e84ff135a03f41d480070ae615fc7b84079807600f451680510d4a0e3450e8061008e0e744b7869d1a5e001c1bd89ad0502275a030c03d00a2181c0208761014a1712028c03d0e2e014405b804100ba01e40308a25143a20642a185c480c301e438b8051016e017402080070076432c030807d143627dc60d88651b09018638b8051016e01743b0818f00f2432c0208007007a20642a1805309f611344328b01011a36fc5e6806113a502363b0866f1cee017414990cb0076111426b85f9011901e601e871700a202dc055804108a601740038761031e006c5028a03103200644d292cb0a9626ec92c89f10ca61f0a028c39d00f2238c47487fd19322dc464a878501ca041c02880e305e23a847f08ac11a6e1f6c11a821b258203e40f740e3807601f41ce803d13ae17344e9818b1dbe)) (q (ReplayFast.packedGroup 6 0x4962b48006821b15c4003410984360c12005c00b1d0d041e00585848207002c2d84037801600da07dc00b05710016005800481f3002c92e40f780162fd2077c00b23010396005926081c7002c86040df80160cfa066c00b138d031e0058a208183002c49240bb801628ca04fc00b0ed1022600589fc80bb002c50540558016276a025c00b1361011e0058a2e8077002c514403980161a0200dc00b1442282c00180b7124a1a0c2c284f300ce3a4c0ae801b000e00ec1be80390916075c2fd8a2f16e6010447188e1079a216c58080468083364c0dd828a8077416c39c403980162494930837d184e0e443a483b311c6239c42d877d18f211442e384350966013200dc003019a02da001c00b0d061d0402080070daa17d400180550bf600ec168801b00ba24945108a29145e1614505804b14d2019c05983e5007231e202ec74105a20104003805d0056246448e890d0c921e4202ec05d140e376450180c11409017602e8a1b143a192462088fb0f2228ec45f88c5117a0dac1bf837d07de0fdc4148a7d16da075c55c87bf108a11cc02d405d8b121e0402cc4cd15d5012e005874105a201040038925144228a45178585141602cc0338a6913fa19f401c8c7907de012c43f887d16e22c044148ab11eb20164021404b801624942e38c9d09b626c4266804f10ca05e422f403990ae2b7442d8b6d10fa235455885c71eb2013200dc00b0e820b4402080070d06006c4928a21145228bc2c286011416271c059806714d2193415b929b03ae07f45cb87bf108a1ebc30180a90072215c56e8a9b16da21f455c804a8073002c505858514420c1c63c80d707de32747628008803701040038741200a1c6445f8b3316ce231c3be8b0115ba1a0c01c801b143a281c2c480ba8073011c502401ba00a23ec1be837f06ca1c6445f8b3316ce00e45808b0d0e6a20a416886ad03ae28ec3df805b08ce1a843018601191a0c8406e801a80b7156c2af818520ad00ee300800b0bf6000c2fa8089007639440208007200a1c7445f8b3316ce00e645f8b010e6a1ce45e6915f0072274a01dc0890082001c2fa80030bf602943a0803b0036002c510858524c20b644d8403b801608b40448041000e17d4001803b144228a4930873911b61e1402e403b8e3a22f45b680890082001c2fa80030bf6029404f860301be150402780410a3e1484201858102da049c07b8be500b600ea04fcbe513a636144e640898082001c2fa80030bf6029402a86d50112027c06380e703721cec47f40c78082001c36a80030bea01542fd80a50112027c3a0801a8187108c18481c907320cb200dc6830186245450d89a90c92310427d88fb117e231445e85d119e20dfc1be882914fa2db435681d7157203ec30187bf108a228c054813b003611cc2af40c389f616243c088f91356030662080b30305027e0058a21013e00644d8409f8016288407381b913fa0d946c48d848113002c0208007014a14140448a21145216144e3800b124a027c30180a8813f13ec059929b00ce075c3df809f0846303c4328b71160220a443f8b0d0aba4acc09d409f83fa20c432684fb06ea0b1c10887c307f2027c73a90311561019e1bf806681671ab460d85e310fa123204fc37503fa013441885c707f2027c43f40ab9bae13ec05a8e7f0f9e209c2ae401b8846006c94a40898016401402088fb06ca02ac301808923850236044808c815703ac62f8c8d0d42180c0c4820708f209542918e89081902960058a1d145e2474512858917ca1e044eb89ad014a270c8028c3b007233c2052c00b145e039c0dc89f906ca03bc47d408d8c26197c290405d8016498439c88d50ffa276c49282f1195e1ea40f181eb00ba0eac0d6841080ab01543518041000e318403dc00b006e018e27d902c80ab3354071805480bb002c280850309ea1c4c492926113b60c2c69b843d03c607ac0d783ab0821015600586a3205a180c6cd86b505e2276c80a81a8809701342e340398d5a05ea00dc8830da1000e025800b0daa17d43b2800303862c1c02a87dd0082001c4f684fb0726006c261803880971b542fa87650006070c58380550d061d943ee82b30082001c3a08063117e23140258b33160229f448289e709f6192402e84ef03ce26dc10b8c471d52354426086d1006622a2031c1930e3e0bac3238d5f0e75015600587650fba28bc06089e88007070c36a87650006161c3ab400380aa1b542fd89e906d6010400384fb05f20e44001405580160e442fa8041000e18ac02a861b003613bc031803713da13ec4588039100e313402289b080c71b542fa87650722015430d801b09de018c32386490e0e1c3c4f380798d460b7c2b340638daa17d43b2839100aa186c00d84ef0082001c2e8890513ce13ec38f9291117e231445e8b01116229f417d82fd0e6a3d6435186ad03ae1c1c15f867d084626dc83f80e8808b19f402785472039006e341800b0082001c022810b0b86018c492803713fa27b451484fb0c960dac336801b116222bc3d4821d0436040407f881d110a205461b8349069604d403c87c703ae06c414383c280f31f9415f8f01121d018e39d806189f6017644c89df1bd22e62022c4fb00160174022862714510116005805d1452246402289e70e3e166417c821880bb002c02e88bd188200dc81589b080bb29445b688af09ca) (ReplayFast.packedGroup 6 0x31451f80f906fe1c4c2c78109182d035e03a805d09e61a8c009803f00b6022c09a80d7018a0c840f08203026600f209ac05b0116036407780b706ca17cc0058a3e81af1a8c009803f00b6022c07c80d706c217e4099c145029a01cc0c384ed07fe12b206bc08b04be17cc02d80d901de02ec05b807500ba030406b40f98d4600fc02d80d9011603bc05d80b700ea017406080a904060ac42f9825f01af011c0058ddf122e28fc17d82fd11c623841bf885b0f3e163c287868f108a0afc2358fb281530a74174863c80b702a405b807500ba02ec03e803f0682016c2f9800a80b713d405b86ab018203bc51f874706fe23842c787bf00b502a601f81c3002500fe01f805502ba0e4c03a805d0176022c3038e71103a238405480d909ea39c440386ab0c0e0d9c1c980c11fc217cc02380f7043643ec0d587f901aa03e469b40a9816e3f2448b87fd046900fe045815d072600dc03a805d002602ec06086a301ae17cc05480cd0ce617e431485f707ca0dac09980d90eca00fc27a815902061ea42c38857102a1d6c3ab850f069604dc0dc41338176011c1c99173016d035e10080cd02ba01d402e80bb0be602a61c9804701ee484c64c84f511c6036448b80b680eb022c2f980750116035c04480130d46011c0548037039203340998203211648441df804a8267072407190150afa102412e40a98176011c03a86a30026022c35486ab01ae0224060815b02ba0dac1c981b50ce6177c10085f7076a17e40258053026a02a4099820d04ae0bb403981530b1e113c815413387263524403880b102629f41a583490d0e099431d841d083204ca0dac393008e033407b8653042e201c54088132309056e02380890392033432982170386011c05b80ef00162a0209ac3930436099c1a488151932352203ac0bb0d46004c04586a90d56181c060805501ca0bc40ad80b701b21d940e1815d07120e4c7388807026a34dc0ed85f3008e03dc6a480cd043619cc03a81ef076a01cc3eb8153045104d60ae80c10ff220441a58349026a099c0f983ab0205056e17886ab0c0e03041ce86fb1e720ad47e481c1193217cc023882314da056c07cc1ef0faa07ca06bc08b0106004e07c8047002602dc06c80d7036a00ec06386a3038a041c27d88af0f9e233c3f78827161a1ce46c2855d02ba0d940448131007a16ea0eac31d0642080406f41c581f2004c05b80d901ae06d4063805d09ea011c0838e3f1dee110c43f8a5d206a107c212815481f306d42f9803a802706d401d85f301ae004c05d804700ba036e0838e08819f085c6024013817606d401d80d70026012c0678055179a233c56a8bfd0be6011a067c09b01121d042ef85f3019a011c005865301de3502009c74101761aa435581b50076141406b80c701821a8c0d780cf060617cc023800b038a0d941bf80f900be215400980db019a072633981d4802702ec04480130b7621ec2fc85f7007a2b543e9814c81b71aac35481fd0f5e012432980db0f721ecc53e8ad5048d07162f98047018e06bc1ce8822819f06bc060805501ca32cc0b28fcd0b2e16541cf80cf0a51035e0da803b0be6035c02581c5019a072405b80c7035e02ec060804703b2208c48b829911c2239c4748b010efa1e144c983cb05c60fb464e41d9839203ba0e2c1c9016e035c0258713036a00ec06380bb01821a8c35586a90ce6071402e8eb900aa17cc10080470c520f94284885715ba216c56a887d11aa39341f98916838b06d401d86730d4600dc0e281d58402067c31441d1863a0c6c8e5803c8393035c0dec0c70096006406c40d781ae01740da803b01760bec17e86ab0d52026c04481bd016e031c060810716f2019c47181fd16e23b6416341bd8112031c06080d9020e019c0fe80af058e06f4021404195aa0c3c02040d7820e031c05d80c10d561aa4033805f049607f442a87b105e2019c08580c105fa000406b8c5516de2b7420b842110fa383a0e2c2f100a906f63358ed8807b0d84883803c837303141b74133858e04ca0b5c0bb008e002c0b592ac836f19fc0cb41b58c0e022a089c42307de0eb203cc113036a274c0e189cb0eca1b6c0db866509de1c1c03c870e836f273408981b513a6070c4e5800300aa17cc4ea807d0146195458141b58b8606dc00189d9036a03620dbc71d00a9044e08981b6812f193c47d40758ce60bb42fc8709012e07fc03a409785aa0a0a041c09b012e020c35d85ba836f489402a411393ae000c4ec8055120203641a081b70d521aac0e189d30e3a22fc45e88c7160229443be873906fe163c0f981f90f7e016c38983ab0226086c193839b077a0aac2c585c880b720a432188b105fa02bc02d41b798c201520dac9d31202060e45f81830d52306a0d8c4f51b3d06ae179917c835306d40be85e882c7166c0b1405b8e26016a0cec41f23d100762ab801c8337155c24340078ade001a0cbc56b000d05360a68006831f1204003418b8af2001a0c4c57b000d05160a280068297052c003418788f6001a0c2c5ad000d05fe2d4800682fb15dc00341798aea001a0b9c573000d05c6241800682df1214003416d88fe001a0b3c02702dd058e27d81e482bf049c4af41558926057a03bc49700ed05462518414829f151c0aa414380e2423a0a0d145016d04be332816681a70cc4069412b97060302093cdc3016d)))) (q (q (ReplayFast.packedGroup 6 0x5c42e889e882e3024c06c84fb0e3e3e8c04b40cb8022044406980930006036438d88bf118a22f4580882914fa29445b68b4f01961ce439a84fb0b1223bc6a688b10ab60c943428634812f22fc56e8b4709f6025a09ec183135d04ae0b889e48223024c001807d016204443248ccf13d1044666789e6812f22f45b689eb13c211dc0f340938022024c0c68097146227bc1b5851d05f229544e481b1141a177c08889b2812f440404981ed0409024e0c68097012624a44f78a0d0a3a17d451a871d05f20dac45f88bd25222c0440988b114a2028c1a484f71ba6163c0e384308127025c09589e9140e07b45168d170e3a1bac0ec86c70d924a4404988cc825707b40f481ed012e04ac09e41ed8bea06320f4cac315aa29445c0862f1a9249ea0f1c2770f9a052209ec71b117a2b544628a7d117e1e7c5808add012e46f4890891b0d8230f448b85a524324a54161828506863e6c425831108e21a2204bc011027a05cc908871d117a294424f8011027a05cc908818d0e3a22f45288ad50bea147425d8b81122e49ec04b89ae827b00440c6813d146227bc511851d05f2478c52a89b30bbe272209ec18d027a14742fa871d117a2b5448b91da839f07cc4fc865b138505be008817303d205bc0b685f1211906360c68a3113de28ac32485d0831b08840c6891d13d248141b5871d1ef636ac45e88c92522074c56a878507460f120c6c6490e3622f456a88c514fa22fc5998b01041e2d9c6aa81ce8237004429c811a82b7056c51840f587da1722072c30300210026247800881ab09d401740958296035400a4011812a03940f18010812b07b40084065836206344dd405596b23684039402d990228b2008c02d0be60194008805509f64b02008c06500222f944ee821d13ad00460328095005a181c219808309f62f944ee89d7139e166c375909b174203d41cf83a10021089e1be851a843b08744e6421f93d2193c4ef401196e6108c008421d8c9e2e144794205a4f621ba032c02d0be601920cac225211102a615380a8812f1c7445e8a512435019604b82050bba025c5f28901139e275c732871d117e22f44648add16022b545b687851f3621c40d3819506fa36ac1228064808b13bc0224097805a025c05b80e50bea004c0058d2b0e6d07462fa800a812f0254016808303a228c44ee89ff06f6025a0e8c095005a489438e88bd15aa05cc5bb85f90b0e14640cb81d100e907ce328864f1371025604a81f28437163c39a42118026002c0779124812b177404a8be513a501e60c4818b00e500b603c80e5005a078e001801300aa036427d8c8b119e1cfa016c02d00f2015407280b701de0bc42fd8fc900261ea468c85270d3900b603c8047005a02dc02a803b05e203bc37d82b50c5e182c3308746805b01e407280b700aa00ec06082110c5603bc18582f10df63ce47e482b5111232640f180210bf6004c05d860f17ce4b0440e83d30059084603c80b700aa030402380ef05e24b047e484fd1932325494f840e833718040cd420b91e602220f9c055199202dc06380ef1689074e35781d283d305cc092407980f22f944ea41dd8d5a33c20dcc18b037101e60ee8079000607ca0eec20b0422192438d88bf16662c045b3912f045a01a6324871b117a2b544628a7d170e22fc9438b331602083c4648785043201a41d0929103d2077210cc649039f08340e7421195d606647c489d6841f1abc39b82950c21082e10581991f16064a105c199200a082c4eb420d86fe23ea105c9dd0e36231453e88bd15aa18844da88bf16663aa44808d55252213c2104c2fd05f60c220e0cbd1041106ee5b68ad509f6166c7d6830f10e206ec0e04209800603c2103c1f90e31081602e84f3258201520ffc71d117a2db456a8871032907e626688be83e701f444741ef8caa27c20f6cbe500f107ae07e890a83a310041ca41cb8c9e27c20b4c0df03a103fe5048a030e3a23243c288c70efa22f45b688bf10522c9c48682d10c8616240b48c0f11de07145b085c70ab603fc259846f015e0b2c17382ab026a01943d682610f8a0b8414d8369027501b62c684f5117e22f4463806d15ba20a456a83bb0efa07b4284855b03763c241e885ec80031c4c582800082af13d456e815681b725ac50140b5812a280a01ac0c70182041c06d8405255a2dcc05a88e311c2216c5b8879f1bba3b1c34586890846072c01a41e7917e22c44628a7d117a14cc01186430455055e414850b02ae3c0a0c2c0ef0e8d052e0a58185032d07962cf84b90ab507761e5898f078d016e2cd805a83b316940808ac4805b00b410f41c5835a2aca0e0c0810d9d06fe50d865513e906e60b68109000d06d638e81ab917a2b543d5418f9f5a1d0c5bb417d873a469a0bcc52309be001a0b8cce11341056e3248a2a82b30ec400e408b831e022a0a9c58d18b504860758120828b031c697804a826f327402541218806048206bc5a301ad04d61cc81be8267180c300837682131804301814c81f33ef451e8c3681af106c29a40d582e2022e0bf812480eb05340cb405b83760a9201fc59b111900be0bc817d00e5004e009805b01b202ec05b807500ba015417880c10d561aa40728fc90df63ce43fe8e47005e035421f401380b6036407780bb016e00fc03a805d0026030404580d702f205f480a8073040617cc19080470016) (q (ReplayFast.packedGroup 6 0x42046c1fb002101be1008010805f07d400840238662004200fc1c1000300042f9801f004627fc000817102561c6c0a089c8804700040b8801f004617cc0e74023816a00042f9801f000205c408580230b86019438c88bf117a2b745808ad5168e17d4016802f122e46940ec803880b300e42798870805f1c6445f8add168e2c0445e83a1005e00e656a8a07145a13cc1878f57093100be1d0839f0e3222fc56e8b4711921e144628a7d160222f40178927007100be4f8889b16c9008e0008719117a17d40be401f8022000408580d30136008c2f9801f13922834518865102f5007e00880010be6008c04d80d30c0e0164085806d073a1c7407284f500c20d0445f88bd164e2b74580882915aa007c39a8739124e168414c802e80db26ec3288a0680b302d4011402f9642126428d8119092e12442878fbb015a0472011c0110002026c06985f300460b4451889291392283432881610bea28d40f3839b020203a2011c01100c2000401184ef0a8e034c338871d117a2b541ce87470e921afc2c381a916b217dc2fc870b029a02a417782cd05920d8a003c02f000d00e61f881e3025d008e00080610136042c011803912520164506403980c20004011809b02161c7445f88bd15ba2b545a384cd01b500ce4df86511439008e2fa8011013e19c406985f70bf216d40a681430ee2442c82f901518ea05440db4001800200cc04e871b117e2ccc5808039031e28ac4e489ff00de28346148927186e008c2b6403980220004019809d0e3622fc580803900c203ac29e92110022422c0788385105a22e413a91390c7a02341f18c0080cb00440b99210806700040858153006601944948127036501960cc806c8067004400081530072151c03080eb00ca40140c9816d117e23144948a2b139228c45998b010fc629f47548c4702be00cc26088a9019615f45fc88870da2076c79940cb802203ac0908525110e0f941444065802203ac000803909de151c03086650196116c06a908b0afa20b444385fb0e161c440fb807d097e17942e98065028e417c1c881a081ab4844008406da00a01b204cc1090132001e0088109000d026606a8360807300040858115013a026401c8cf102f601f40d58a0c8073000408a809d0e3222fc5808191007105060ce8a308073004400081150072027c0308be306ca317c646835b0c7a10b488886988133000408a8097038e026208ac00102160184219818f125228ac09389c90282288c45f88c5118e07745998b0110521f8c3be8115005216247ac903509f607142ad84b10099045651181dd1252283439a8f5911f6249c0e981d70f16213c08a860d03be0c1442f418f836a054a0b6c193117a2b540c7909a82a700040cc8097a00a043409f4029802203ac2a08e890a4206240c583fd00e6221c0fb814d028500060088001021600a40f8809702a624a451589ff141a19541034153802207c408580b502da13d438e8bd3117e009c2664097802200a40f880010216025c0a989290367081c5064097802219f42778547009e11941f2809703e206345cd8eda82a700440f8809700db042c38c88bf118a22f45998b0114fa2b545b384cd140a281c2d08f59043100a600880010662042c014806d145627fc32a88fb02f60d947a98a0c80db00a40008153036606fc0b6806d18c106ce014800102a6042c058817b035717ec0d9415380220cc40288f52816b06ac38c40298022000408580e7016a24a450681f9005102d608580b502a6245429541ed82a6286a0f4c64902a628720bdc4f502f500060008061012a04fa0b6c1ef140902560088383021200bc003c007012a05b41b64001800204fc0e3c10d0bf603ca086c061021223fc08641b381e61c6445f8b3316ce22f456a88c514fa2c0450289f11406281c7ac8fbd0bb2364c5c384f107da019a000c01101ce06cc4948a2b141a00a445f8add16021cd44938f590d5a07f40008378836719f404f813f0363018408481b1021b0d84883835d16461a7c08640b58022039c05a41b1802201841b2901509d6018408486b502da1c1c08686bf0b0e2232011c3f51666085c73a8d51004610641ba418d940e1924502417b90be00ac10340978022199c5af80971b3604420b3c4e70dae1c2a036c4f50b1a1c741e7806c81c3092c95e406180c217cc070412f89e607fa095c9c90cb627fa070c0e1027d044600884ef0a8e034c198804f098a119425486bc812f004427786650a8e0cc402782af044604bc214809701ba06ca070c5fb00c1019627786650be6032c38586bf00c9032e00880eb1172436204bc4bf21aa0052049c0110a7205cc189851e80cb33c4892812680c3024c06c806100ca025c10f80cb15ee12ea065c64f134613ec93a40978126025c088808301b21c7445f8b01161a1c7445f882916022b7427d89e10c86249c5d0850b0e72008c39a849702cd025e032809301b21c7445f88bd16022db4586812a80cb0184088809301b21c7445f8b01169e0194586821e80cb0044069809b0ca226dc1b582f900c9018604980d90196025c38f88bd14a2018425d40978126000c06580e102220364041871f117a294425d85d1012d038604980d90e36231c3dd80250ba21c6c45f8b0113d6279439a80e102f5059e14c81668197044406583e102e3034c00840cb8222024c00180cb0106) (ReplayFast.packedGroup 6 0xaac46a88cf03a6216c41280d10a1e156c7258076804b1a84888819a8023298c48b400580020034008805d016e05741cb836b007613cc01b8103000a38fc46785a50b46205447180a3124e0d245c081d305820aaa008c001016e004427d859b00090046000815d004a004405b8e930b0e05ba008c00102ba0094023801b00220004066815d016e031c1cb8b4511c6326407b4025800202dc009800b20a9004600080b7018e0044000804b1e520572008c001001a057405b80c704920e5c1b5803b01ce022432580f9020e2d1420f85d720a2019c47084370e261abc0708e8c801f000405b80bb001632d2006c0c1000300342f98000801b04fc2fd80008013441c1ae8b23032d0006030800d00020024001802500a20042004c00d01b2002427a800f0002016a004c061001a000c0078099000201bc004864700aa00e438e80cb117e472c580835d0c361b8427387350d4617e438582ed22150036012800f0c0e0024019806d001a13d42fa802b0e3a2f4c5f188bf117a009c1bf8add16022b5402c402b805a0022006c033004a003c2fa8061001201b4007871d117e2b74580873906ca17dc01580090c8e000403080c52396144401e83e50019016e38e8bd3117e03145808b7f02bd015600481cb140d00e6004864700c202d405680548067009400785f500de0024323871d117e22f456e8b0115aa02c439c8365019611d4006402d88aa28c2015c1470196053404e910a804b00ac00780090002018404c81cf080e020c019871d118e1eec0128141005a16243c0813c805717d4007c1c10012003c0c6800100561c7445f88bd118e2c0456a8b6d0f76009402d806900fa36ac27983f110e200e43248a2706fa126201cc71d117a2b540158009001e063402d88bf160201a400084f316da21c446387bb004a00e2034c0010e3a231c3dd8025117e2c0456e800900c21a0c00384cd1db61ce439a8069092e1824113405b8e3a22fc58080f1005600240798647013e06c40f481ec8057056c004400f838204fc00480f3200a018408c802b001e422c00ec6030235003e004871d014a22f43248ad50f5628aa004c081000201840078079003a0364004871f117e231446388c915ba2c0453e87bb0f0a009447f815f018a472c035835d140e2694504861b255e083403f84af0516086a00ec07900c2002404c88ff00c20024007800101be01c406c815f01c60394046801d007a056405f401d81b20d6c1ae827f017e023c00e405980b60164504405b80b6086a040c5f30011003e00485f3001d016639c873502523b6a02bc18b030e0492007c71b11921e1446387bb117e2b740048001001e1414589807900ae28c44d98a3505a201fc0f340578e3622fc56e8b130a0a22f45b68ad51602015c02c871b117a294456a839d010e03f43a385330c620cb203fc001034a0e6c03f83c706ca03140af4057800226b45fe89ae801f1c6c45e8ad500f202c403c871b117a2db452888c514fa002400080610132037c038800f125228c44d989c9146a438c10b80cf0c6e015c104400f8e3622f456a800900c22ddc2c3800f0b36422c2fc85f700e9003e38d88bd15aa0204007910c810300047d680971aa6096a007c71b117a2b540618001118e1eec012806111921e143be88c514fa22fc3cf8b010682069c0078a1f04b6355448d8c3d252a306c04082850d561fb442582bc818700044d689af255a26a2038c071013a03a2058ca0d073a4692007c1a7035e0524007409980de19cc0b083b516b203940764097935a26bc3e989a880f317d4004407382a20504016c02d0a4501a627a8724800f001c05a809880633ecc3444009816217ec004402b80c201cc01840098012000c03e802b021d002600480b0801f003c07a40098d0601a403c80010e32002445e89a5141a2db40f540798056025a018c1b9021203ac018836080d300ac00080df11f60d940994031991a038a015c0310161002627a806106821c6447d885f117e0dfc1be802b15ba2c04414806b0e6a125c02f824b10961f147dd83d1001100c600180b10d0601e4116810d0e3e22fc5998add16022d9c03484f50e721cd414c84cd00d63b6c49380c9092e146c321803080d328345028069140d01e603c8cf0812b0d94069407980fa000c03c807d0d06000438d88bf117a2ccc56a8a5116da2d9c04a87ab1366332c07e84fb0b32167451d8fb905f60bf40614095837628c203cc07d00e701840008095023206e408480eb00e60d74072818902e900b60c5818901da0274039401f824e01e40bc400180c200040e18001000603643a0810b0e3a22fc56e801f168e133407f401f803e17cc00f809b0002000c0b8871d01b200b40a9891d030628720a9c01f013605c40e78153137e48544fa41538002036403080030e3a22fc4148b010e720d940a9803d02622d82008c169002105860e48010826704cc008415f83aa00420a9cc5f002105460cf8010828f078400840e781ce00420a1c1f1002100360068010828308e400840dd81ba0042097ccf5002104ae4168010824f050c008412196be004208ed27d002104661c18010822b18940084101a2e20042076c8870021038e071801081d7405400840e9a02e0042072c0ed0021036e075801081a70c6c00840cb8642004205ac385002102b61c3801081530c5c008409d8406))) (q (q (ReplayFast.packedGroup 5 0x1406c80c7008e000c05d801300761cd446a88d711b2216c44f877d0aaa002c02e84f51e2e073481a823710a1002e0068001000a000c00980d9008e02ec063873511ae227c2aa88d90efa233c41288d5192a2dc401d81070086018c00c8d8508d211bc17d82fd0096022416580e707f6033432690e2800b000405b8005001e166c2fa8013001632da007c001016e003c0088029042100460028073001f000405b815d177a000405b81d1000b000400680b7008e00ec00884fb0b36007402e800f0d060014066864d25360854633802b0f56238c4708b71160220a439a89271e06156c0e9805f0556212c0c08473084614da002c00d0002007401d80b70022166c02e800f0036011c534808909de00141a0867d003e00fc7d68cb706ca0df41bf88e311c21a8c356824b1c7e20a486b87c51e0604c405c835d027605dc1dc401f800200ec05b80110b36007402e800f0d0613ec0028341008e1b2c366801f00960d3c0b1811304ee0a146c787c5109618b40ab8c6711c211cc47a85e30d5e009a00fc001016e00442cd80470076007402e8a69011219f4007801b00460114157804f0242151c0778091029e0f646cd860316ee02f40b380dd11d2068c16f81010f0a159200ec001016e00442cd8005008e00ec0078001016e00ec00e80cd12fe000401d801d003e02dc2cd84fb0d7e0094017908b016a09d41b0835b02620e442ae900711e9009606d80d5211615f40958275004a045200fc001007602dc0668215018e166c033801e803b000405b8119005a050c845802f1f5a238c64a92b7003a0222017c03109f61b2c36687350e720dfc0174031800223545b886030236082a017c001001a012c0e9834f055500b6000800d0b3613ec06380b316e6019c00f839f0d9a1d2c51f85d711ce0df40268e56803f13ec5b9859b0166007c60d886510fa23846c292b3025a3df200fc00d0d5e12540eb804110f500460008005008e00ec05b801f0052002c00880cd042a003c2d285a3005e0aaa008c001008e02dc00f8005005202ec009800b00ba13cc016804b069e2dcc0178011055500be000805d09e62dcc00980bb105603c446a88d710b6227c0188c7880230e7c008402d8002011c002801f0052004c01d805d016e002c82580890cfa02ec01684ef00460114157804f0a8e053c08880ef030a02440bf84d507b22edc38588e9017a01d416f8785034600bc04a83c8805b000402e84f3006900a600080070035007e0008005016e007c0038210803f000405b8005028a000401d806501b600a4063801f011204240b5402b9e121b2c47188e1192a20a40f28632804f00341d084f507e6) (ReplayFast.packedGroup 4 0x1b2436385a5023d002e0ae80371ebe005a004c5fb0009001e00285f30002001c06c800b009600240e1815d006e04e2004c001001606f4003c0010016012c05b800701de1a4a003c0010022003c05b800b009600ec0028007017603bc07e80930112014c00480cd01be012432c811d0f6a201c41d886511c2045c19690bf186a035c6aa8021042603ea004c001000a05cc0a58007002600542ff800101de02dc00c814d00110056002866702e6022c00a82eb044a065412b82dd01520f64291401986ca03ac34e858700ae01d2008c001016e002c0a2400f8002002c025920702b9002e000800d0016036400180bb0026003c0e180c70e6a233c46d88250f0a0044066806300860bf417d846d08de0b2c09a80a1015e0dfc0d6816480230004063873511b21df446a8b71111200ec073812f0112076c08386151a863632007c00100160364001801300f5002e00080b7001601943d588e1160203c4007800b00ca00143698024801f00040058065016e02140ae400b800202dc0028123020e4172002c001000a036427d800b0006004c0e1810302ba233c051400b8002001400180130176036402380c70016181c08384fb1836219443e8d850112003c04d805d0e6a178c81a827111aa11bc42d815518f1003e0008107026e031a005c001001a)) (q (ReplayFast.packedGroup 2 0x3400780030386002a006c001001a001c02e80090076001431580c70036004c39a801112de235446780b716e220940838063008602ac0828ec680230004053805c801f001c00285fb000203bc05b8013001d0026000800701b202dc002812301de0024007c001001a02ec02e84f3007603c4892905d11aa) (ReplayFast.packedGroup 0 0x285f30002001c02e800909ea)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  intro h27 h28 h32 h43 h44 h46 h56 h58 h59 h61 h62 h64 h91 h107 h113 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z886,Z4114,Z886,Z886⟩,Z1727,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3762,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1055 u69 69),Z1889,Z2697⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3907,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u57 Z1235 57),(R u57 Z2081 57),(R u120 Z2902 120)⟩,⟨⟨(R u7 Z697 7),Z3997,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u62 Z1499 62),(R Z2379 u126 126),Z3335⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3618,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z4144,Z925,Z925⟩,(R u43 Z1757 43),(R u113 Z2574 113)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3817,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1091 70),(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨Z569,Z3929,Z569,Z569⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z735,Z4018,Z735,Z735⟩,(R u32 Z1544 32),Z2398,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3658,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z981,(R Z1824 u44 44),(R u113 Z2632 113)⟩,⟨⟨(R u65 Z405 65),Z3860,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),(R u7 Z1977 7),Z2817⟩,⟨⟨Z612,Z3951,Z612,Z612⟩,Z1428,Z2264,Z3211⟩,⟨⟨(R u1 Z795 1),Z4041,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1601 32),(R Z2434 u107 107),Z3443⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3715,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1008,Z1849,Z2676⟩,⟨⟨Z453,Z3882,Z453,Z453⟩,(R u32 Z1165 32),(R Z2034 u56 56),(R u120 Z2840 120)⟩,⟨⟨(R u70 Z661 70),Z3973,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1479 u89 89) u125 125),Z2304,(R u120 Z3295 120)⟩,⟨⟨Z850,Z4079,Z850,Z850⟩,(R u113 (R u65 Z1682 65) 113),Z2474,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z4118,Z895,Z895⟩,Z1736,Z2553⟩,⟨⟨(R u71 Z308 71),Z3778,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1063 6),(R Z1901 u69 69),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3915,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1286,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2907 120)⟩,⟨⟨(R u7 Z704 7),Z4001,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1529 u96 96) u126 126),(R u43 Z2383 43),Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3627,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z948 u91 91),Z4150,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1775,(R Z2593 u122 122)⟩,⟨⟨Z368,Z3824,Z368,Z368⟩,(R u70 Z1099 70),(R u70 Z1950 70),(R u62 Z2761 62)⟩,⟨⟨Z576,Z3937,Z576,Z576⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u43 Z2185 43),Z3098⟩,⟨⟨(R u32 Z749 32),Z4024,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1549,Z2410,Z3408⟩⟩,⟨⟨⟨Z161,Z3665,Z161,Z161⟩,Z990,Z1829,Z2649⟩,⟨⟨Z425,Z3864,Z425,Z425⟩,(R u71 Z1139 71),(R u71 Z1993 71),Z2821⟩,⟨⟨Z619,Z3957,Z619,Z619⟩,(R Z1450 u61 61),Z2268,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4047,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 Z1611 32) u64 64),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3470⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3721,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1025 u5 5),Z1860,Z2681⟩,⟨⟨Z460,Z3886,Z460,Z460⟩,(R u120 Z1193 120),(R u120 Z2045 120),Z2847⟩,⟨⟨(R u70 Z670 70),Z3979,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1483 32),(R (R Z2323 u105 105) u125 125),(R (R Z3313 u96 96) u126 126)⟩,⟨⟨Z860,Z4084,Z860,Z860⟩,Z1696,Z2483,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z4133,Z902,Z902⟩,Z1744,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u71 Z312 71),Z3786,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1071 6),(R u6 Z1915 6),(R u113 Z2727 113)⟩,⟨⟨Z538,Z3921,Z538,Z538⟩,(R (R Z1295 u28 28) u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2911 120)⟩,⟨⟨(R u71 Z720 71),Z4005,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,(R u43 Z2388 43),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3635,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z954,Z4157,Z954,Z954⟩,(R Z1798 u107 107),Z2613⟩,⟨⟨(R u1 Z377 1),Z3835,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1105,(R u7 Z1962 7),(R Z2776 u56 56)⟩,⟨⟨Z580,Z3941,Z580,Z580⟩,Z1415,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z761,Z4029,Z761,Z761⟩,Z1576,Z2418,Z3417⟩⟩,⟨⟨⟨Z188,Z3691,Z188,Z188⟩,Z995,Z1837,Z2656⟩,⟨⟨Z434,Z3874,Z434,Z434⟩,(R u71 Z1148 71),(R u71 Z2000 71),(R Z2830 u56 56)⟩,⟨⟨(R Z628 u69 69),Z3963,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u61 61),(R Z2272 u107 107),Z3246⟩,⟨⟨(R u65 Z824 65),Z4054,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1647 1),Z2462,Z3488⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3735,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1035,(R Z1874 u5 5),(R u120 Z2685 120)⟩,⟨⟨Z469,Z3898,Z469,Z469⟩,(R u57 (R u27 Z1220 27) 57),Z2059,(R u120 Z2886 120)⟩,⟨⟨(R u70 Z677 70),Z3983,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u62 Z1488 62),(R (R Z2328 u105 105) u125 125),Z3320⟩,⟨⟨Z871,Z4102,Z871,Z871⟩,Z1704,Z2487,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z4139,Z911,Z911⟩,Z1749,(R u113 Z2568 113)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3792,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1077 6),(R u70 Z1935 70),(R u113 Z2738 113)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3925,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1312,Z2161,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4013,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 (R u27 Z1539 27) 32),(R u43 Z2393 43),Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3652,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z973 u28 28),Z1806,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z385 1),Z3841,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1118 7),(R u7 Z1971 7),(R u120 Z2791 120)⟩,⟨⟨Z599,Z3945,Z599,Z599⟩,(R (R Z1422 u91 91) u96 96),Z2260,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z789 u96 96),Z4036,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1585 u91 91) u96 96),(R Z2430 u107 107),Z3436⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3708,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1001,Z1842,Z2663⟩,⟨⟨Z443,Z3878,Z443,Z443⟩,(R u71 Z1155 71),Z2005,(R u120 Z2836 120)⟩,⟨⟨(R u6 Z641 6),Z3967,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1468,Z2289,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4058,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R u65 Z1670 65),Z2468,Z3498⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3757,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1045,Z1881,(R u120 Z2690 120)⟩,⟨⟨(R u27 Z480 27),Z3903,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2074 57),(R u120 Z2891 120)⟩,⟨⟨(R u7 Z688 7),Z3991,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1493 32),Z2360,Z3327⟩,⟨⟨Z878,Z4107,Z878,Z878⟩,Z1715,(R u121 (R u113 Z2523 113) 121),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z889,Z4115,Z889,Z889⟩,Z1730,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u71 Z301 71),Z3763,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1056 u69 69),Z1892,Z2700⟩,⟨⟨Z501,Z3908,Z501,Z501⟩,Z1269,(R u57 Z2083 57),(R u120 Z2903 120)⟩,⟨⟨(R u7 Z700 7),Z3998,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u62 Z1500 62),(R Z2380 u126 126),Z3337⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z928,Z4146,Z928,Z928⟩,(R u43 Z1760 43),(R u113 Z2577 113)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3818,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1093 70),(R u70 Z1946 70),Z2753⟩,⟨⟨Z570,Z3930,Z570,Z570⟩,(R Z1321 u122 122),(R (R Z2168 u105 105) u122 122),Z3095⟩,⟨⟨Z739,Z4020,Z739,Z739⟩,(R u27 Z1545 27),(R u43 Z2399 43),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3660,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z982,(R Z1825 u44 44),(R u113 Z2633 113)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3861,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1127 7),(R u7 Z1978 7),Z2818⟩,⟨⟨Z613,Z3952,Z613,Z613⟩,Z1431,Z2265,Z3231⟩,⟨⟨(R u1 Z798 1),Z4042,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R Z1608 u28 28) 32),Z2435,Z3445⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3716,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1013,Z1850,(R u120 Z2678 120)⟩,⟨⟨Z454,Z3883,Z454,Z454⟩,(R u32 Z1168 32),(R Z2035 u56 56),(R u120 Z2841 120)⟩,⟨⟨(R u70 Z664 70),Z3974,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1480 u89 89) u125 125),Z2306,Z3296⟩,⟨⟨Z854,Z4081,Z854,Z854⟩,(R u113 (R u65 Z1685 65) 113),Z2476,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3577,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z4120,Z896,Z896⟩,Z1741,Z2554⟩,⟨⟨(R u71 Z309 71),Z3780,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1065 6),Z1905,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z527,Z3916,Z527,Z527⟩,(R (R Z1291 u28 28) u58 58),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z706 7),Z4002,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1530 u96 96) u126 126),Z2384,Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3629,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z950 u91 91),Z4152,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1778,Z2594⟩,⟨⟨(R u1 Z370 1),Z3825,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),(R u70 Z1951 70),(R u62 Z2762 62)⟩,⟨⟨Z577,Z3938,Z577,Z577⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u43 Z2188 43),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u32 Z751 32),Z4025,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1550,Z2411,Z3412⟩⟩,⟨⟨⟨Z162,Z3670,Z162,Z162⟩,Z992,Z1830,Z2650⟩,⟨⟨Z428,Z3866,Z428,Z428⟩,(R u71 Z1142 71),(R u71 Z1994 71),Z2823⟩,⟨⟨Z622,Z3958,Z622,Z622⟩,(R Z1451 u61 61),Z2269,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z809 1),Z4049,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R Z2459 u46 46) u64 64),Z3471⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3722,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1027 u5 5),Z1864,Z2682⟩,⟨⟨Z463,Z3895,Z463,Z463⟩,(R u120 Z1196 120),(R u120 Z2049 120),Z2849⟩,⟨⟨(R u70 Z673 70),Z3980,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u62 (R u32 Z1485 32) 62),(R (R Z2325 u105 105) u125 125),Z3317⟩,⟨⟨Z863,Z4085,Z863,Z863⟩,Z1698,Z2484,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z903 27),Z4134,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1745,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u71 Z313 71),Z3787,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1073 6),(R u6 Z1918 6),(R u113 Z2732 113)⟩,⟨⟨(R Z549 u44 44),Z3922,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1306,Z2154,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z721 71),Z4006,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 (R u27 Z1535 27) 32),(R u43 Z2389 43),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3641,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z958,Z4159,Z958,Z958⟩,Z1799,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3837,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1110,(R u7 Z1965 7),(R u120 Z2780 120)⟩,⟨⟨Z583,Z3942,Z583,Z583⟩,Z1416,(R (R (R u43 Z2194 43) u44 44) u59 59),(R Z3104 u122 122)⟩,⟨⟨Z772,Z4031,Z772,Z772⟩,(R (R Z1581 u91 91) u96 96),Z2422,Z3432⟩⟩,⟨⟨⟨Z189,Z3692,Z189,Z189⟩,Z998,Z1838,Z2657⟩,⟨⟨Z437,Z3875,Z437,Z437⟩,(R u71 Z1150 71),(R u71 Z2002 71),(R u120 Z2833 120)⟩,⟨⟨Z633,Z3964,Z633,Z633⟩,Z1456,(R Z2273 u107 107),Z3247⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4055,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R u1 Z1649 1),Z2464,Z3489⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3737,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1037,(R Z1875 u5 5),(R u120 Z2686 120)⟩,⟨⟨Z472,Z3900,Z472,Z472⟩,(R u57 Z1223 57),(R u57 (R u43 Z2067 43) 57),(R u120 Z2887 120)⟩,⟨⟨(R u70 Z679 70),Z3984,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u62 Z1490 62),Z2356,Z3321⟩,⟨⟨Z872,Z4104,Z872,Z872⟩,Z1705,(R u121 (R u113 Z2516 113) 121),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z913 27),Z4140,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u43 Z1751 43),(R u113 Z2570 113)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3801,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1079,(R u70 Z1938 70),(R u113 Z2739 113)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3926,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4014,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R u27 Z1540 27) 32),(R u43 Z2394 43),Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3653,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z975 u28 28),(R Z1820 u44 44),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z391,Z3854,Z391,Z391⟩,(R u7 Z1120 7),(R u7 Z1973 7),(R u120 Z2792 120)⟩,⟨⟨(R Z601 u5 5),Z3946,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1423 u91 91) u96 96),Z2261,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R Z790 u96 96),Z4037,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1586 u91 91),(R Z2431 u107 107),Z3437⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3710,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1002,Z1846,Z2667⟩,⟨⟨Z446,Z3879,Z446,Z446⟩,(R u71 Z1156 71),Z2011,(R u120 Z2837 120)⟩,⟨⟨(R u6 Z644 6),Z3968,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2297 u46 46) u61 61),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z845,Z4060,Z845,Z845⟩,(R u65 Z1673 65),Z2469,Z3501⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3758,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1048,Z1883,(R u120 Z2691 120)⟩,⟨⟨(R u43 Z481 43),Z3904,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 (R u27 Z1231 27) 57),(R u57 (R u43 Z2076 43) 57),(R u120 Z2893 120)⟩,⟨⟨(R u7 Z691 7),Z3992,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u62 (R u32 Z1494 32) 62),Z2362,Z3328⟩,⟨⟨Z880,Z4108,Z880,Z880⟩,Z1716,(R u121 (R u113 Z2525 113) 121),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z892,Z4116,Z892,Z892⟩,Z1731,(R u113 Z2537 113)⟩,⟨⟨(R u71 Z302 71),Z3775,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1057,Z1895,Z2703⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3911,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1275,Z2117,(R u120 Z2904 120)⟩,⟨⟨(R u7 Z701 7),Z3999,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1512,(R Z2381 u126 126),Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3620,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z4147,Z931,Z931⟩,(R u43 Z1763 43),Z2583⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3821,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1095 70),(R u70 Z1947 70),(R u62 Z2758 62)⟩,⟨⟨Z574,Z3933,Z574,Z574⟩,(R u27 Z1336 27),(R Z2169 u122 122),Z3096⟩,⟨⟨(R u32 Z745 32),Z4021,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u27 Z1546 27),(R u43 Z2401 43),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z985,Z1826,(R Z2645 u123 123)⟩,⟨⟨Z421,Z3862,Z421,Z421⟩,(R u7 Z1129 7),(R u71 Z1988 71),Z2819⟩,⟨⟨Z616,Z3955,Z616,Z616⟩,Z1434,Z2266,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4043,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2444,Z3446⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3718,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1019,Z1851,(R u120 Z2679 120)⟩,⟨⟨Z457,Z3884,Z457,Z457⟩,(R u32 Z1174 32),Z2042,Z2843⟩,⟨⟨(R u70 Z667 70),Z3977,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2311,(R u120 Z3298 120)⟩,⟨⟨Z856,Z4082,Z856,Z856⟩,Z1693,Z2477,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3578,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z4122,Z898,Z898⟩,Z1742,Z2560⟩,⟨⟨(R u71 Z310 71),Z3782,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1067 6),(R u6 Z1909 6),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z528,Z3917,Z528,Z528⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z714 71),Z4003,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1531 u96 96) u126 126),Z2385,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3632,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4153,Z951,Z951⟩,(R Z1794 u107 107),Z2600⟩,⟨⟨(R u1 Z373 1),Z3830,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),Z1952,(R u62 Z2770 62)⟩,⟨⟨Z578,Z3939,Z578,Z578⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u32 Z755 32),Z4026,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u27 Z1553 27),Z2412,Z3413⟩⟩,⟨⟨⟨Z163,Z3689,Z163,Z163⟩,Z993,Z1834,Z2651⟩,⟨⟨Z431,Z3868,Z431,Z431⟩,(R u71 Z1144 71),(R u71 Z1997 71),Z2824⟩,⟨⟨Z625,Z3961,Z625,Z625⟩,(R Z1452 u61 61),(R Z2270 u107 107),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z814 u49 49),Z4051,(R Z814 u49 49),(R Z814 u49 49)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2460 u44 44) u64 64),Z3472⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3724,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1032,Z1866,Z2683⟩,⟨⟨Z466,Z3896,Z466,Z466⟩,(R u120 Z1202 120),(R u120 Z2051 120),Z2850⟩,⟨⟨(R u70 Z674 70),Z3981,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,(R Z2326 u125 125),Z3318⟩,⟨⟨Z866,Z4087,Z866,Z866⟩,Z1699,Z2485,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z4135,Z905,Z905⟩,Z1746,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3789,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1074 6),(R u6 Z1921 6),(R u113 Z2733 113)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3923,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1307,Z2156,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z723 71),Z4009,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1536 32),Z2390,Z3375⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨Z963,Z4161,Z963,Z963⟩,Z1800,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u1 Z382 1),Z3839,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1113 7),(R u7 Z1967 7),(R u120 Z2782 120)⟩,⟨⟨Z590,Z3943,Z590,Z590⟩,Z1417,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z778,Z4032,Z778,Z778⟩,(R (R Z1582 u91 91) u96 96),Z2424,Z3433⟩⟩,⟨⟨⟨Z190,Z3696,Z190,Z190⟩,Z999,Z1839,Z2661⟩,⟨⟨Z440,Z3876,Z440,Z440⟩,(R u71 Z1152 71),(R u71 Z2003 71),(R u120 Z2834 120)⟩,⟨⟨(R u6 Z635 6),Z3965,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,(R Z2274 u107 107),Z3257⟩,⟨⟨(R u65 Z830 65),Z4056,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1653 1),Z2466,Z3491⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3739,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1039,(R Z1876 u5 5),Z2687⟩,⟨⟨Z473,Z3901,Z473,Z473⟩,(R u57 Z1225 57),(R u57 Z2070 57),(R u120 Z2888 120)⟩,⟨⟨Z682,Z3987,Z682,Z682⟩,(R u62 Z1491 62),Z2357,Z3323⟩,⟨⟨Z873,Z4105,Z873,Z873⟩,Z1707,(R u121 (R u113 Z2519 113) 121),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z916 27),Z4141,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1752,(R u113 Z2571 113)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3803,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1086 70),(R u70 Z1940 70),Z2742⟩,⟨⟨Z564,Z3927,Z564,Z564⟩,(R (R Z1318 u89 89) u122 122),(R Z2165 u105 105),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4015,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R u27 Z1541 27) 32),(R u43 Z2395 43),Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3654,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z976 u28 28),(R Z1821 u44 44),(R u113 Z2623 113)⟩,⟨⟨(R u65 Z396 65),Z3858,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),(R u7 Z1974 7),(R Z2804 u126 126)⟩,⟨⟨(R Z602 u5 5),Z3947,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1424 u91 91) u96 96),Z2262,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨(R Z791 u96 96),Z4039,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1590 32),Z2432,Z3439⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3712,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1003,Z1847,(R u120 Z2674 120)⟩,⟨⟨Z450,Z3880,Z450,Z450⟩,Z1158,Z2016,(R u120 Z2838 120)⟩,⟨⟨(R u6 Z647 6),Z3969,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2299 u46 46) u61 61),(R Z3261 u125 125)⟩,⟨⟨Z847,Z4062,Z847,Z847⟩,(R u113 (R u65 Z1676 65) 113),Z2472,Z3505⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3759,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1051 u69 69),Z1884,(R u120 Z2692 120)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3905,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u57 (R u27 Z1232 27) 57),(R u57 (R u43 Z2078 43) 57),(R u120 Z2896 120)⟩,⟨⟨(R u7 Z694 7),Z3993,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u62 (R u32 Z1496 32) 62),Z2366,Z3331⟩,⟨⟨Z882,Z4110,Z882,Z882⟩,Z1721,(R u121 (R u113 Z2528 113) 121),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z4117,Z894,Z894⟩,Z1733,Z2541⟩,⟨⟨(R u71 Z303 71),Z3776,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1060 6),(R Z1900 u69 69),Z2704⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3912,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1277,Z2126,(R u120 Z2906 120)⟩,⟨⟨(R u7 Z703 7),Z4000,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1513,Z2382,Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3623,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z945 u91 91),Z4148,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1769,Z2586⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3823,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1097 70),(R u70 Z1949 70),Z2760⟩,⟨⟨Z575,Z3934,Z575,Z575⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u43 Z2183 43),Z3097⟩,⟨⟨Z746,Z4023,Z746,Z746⟩,(R u27 Z1547 27),Z2406,Z3390⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,Z988,Z1828,Z2647⟩,⟨⟨Z424,Z3863,Z424,Z424⟩,(R u7 Z1130 7),(R u71 Z1991 71),Z2820⟩,⟨⟨Z618,Z3956,Z618,Z618⟩,Z1449,Z2267,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4045,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3469⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3719,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1022,Z1852,(R u120 Z2680 120)⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,(R Z1186 u56 56),(R u120 Z2043 120),Z2846⟩,⟨⟨(R u70 Z668 70),Z3978,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1482 32),Z2317,(R u120 Z3307 120)⟩,⟨⟨Z858,Z4083,Z858,Z858⟩,Z1695,Z2482,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z900 27),Z4132,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1743,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3784,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1069 6),(R u6 Z1912 6),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z532,Z3918,Z532,Z532⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2142 u46 46) u58 58),(R u120 Z2910 120)⟩,⟨⟨(R u71 Z717 71),Z4004,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1533 u96 96) u126 126),(R u43 Z2387 43),Z3355⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3633,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z4155,Z952,Z952⟩,(R Z1796 u107 107),Z2601⟩,⟨⟨(R u1 Z376 1),Z3833,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1103 70),Z1958,(R u62 Z2771 62)⟩,⟨⟨Z579,Z3940,Z579,Z579⟩,(R (R u27 Z1348 27) u59 59),(R (R u43 Z2192 43) u44 44),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u32 Z758 32),Z4027,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1575,Z2416,Z3415⟩⟩,⟨⟨⟨Z187,Z3690,Z187,Z187⟩,Z994,Z1836,Z2655⟩,⟨⟨Z433,Z3873,Z433,Z433⟩,(R u71 Z1146 71),(R u71 Z1999 71),(R Z2829 u56 56)⟩,⟨⟨(R Z627 u69 69),Z3962,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),(R Z2271 u107 107),Z3245⟩,⟨⟨(R u65 Z821 65),Z4052,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1644 1),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3483⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3733,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1034,Z1869,(R u120 Z2684 120)⟩,⟨⟨Z468,Z3897,Z468,Z468⟩,(R Z1210 u96 96),(R u120 Z2054 120),Z2858⟩,⟨⟨(R u70 Z676 70),Z3982,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,(R (R Z2327 u105 105) u125 125),Z3319⟩,⟨⟨Z868,Z4089,Z868,Z868⟩,Z1701,Z2486,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z907 27),Z4137,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u43 Z1748 43),(R Z2567 u58 58)⟩,⟨⟨Z315,Z3791,Z315,Z315⟩,(R u6 Z1076 6),(R u6 Z1924 6),Z2736⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3924,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1309,Z2158,Z3052⟩,⟨⟨(R u71 Z726 71),Z4010,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1538 32),Z2392,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z4166,Z964,Z964⟩,Z1803,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u1 Z383 1),Z3840,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),(R u7 Z1968 7),(R u120 Z2783 120)⟩,⟨⟨Z596,Z3944,Z596,Z596⟩,Z1421,(R (R u43 Z2196 43) u59 59),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z786 u96 96),Z4034,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1583 u91 91) u96 96),(R Z2429 u107 107),Z3434⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3707,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1000,Z1841,Z2662⟩,⟨⟨Z442,Z3877,Z442,Z442⟩,(R u71 Z1153 71),(R u71 Z2004 71),(R u120 Z2835 120)⟩,⟨⟨(R u6 Z638 6),Z3966,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1462,Z2276,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4057,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R Z1661 u49 49),Z2467,Z3495⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3756,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1041,Z1880,Z2688⟩,⟨⟨Z474,Z3902,Z474,Z474⟩,(R u57 Z1226 57),(R u57 Z2072 57),(R u120 Z2890 120)⟩,⟨⟨Z686,Z3988,Z686,Z686⟩,(R u32 Z1492 32),Z2359,Z3325⟩,⟨⟨Z876,Z4106,Z876,Z876⟩,Z1710,(R u121 (R u113 Z2522 113) 121),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3616,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z4142,Z921,Z921⟩,(R u43 Z1754 43),(R u113 Z2573 113)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3806,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1089 70),(R u70 Z1941 70),(R u113 Z2745 113)⟩,⟨⟨Z568,Z3928,Z568,Z568⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z732 71),Z4016,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1543 32),Z2396,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3656,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z977 u28 28),(R Z1823 u44 44),(R u113 Z2624 113)⟩,⟨⟨(R u65 Z399 65),Z3859,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),(R u7 Z1976 7),Z2806⟩,⟨⟨Z610,Z3948,Z610,Z610⟩,(R (R Z1426 u91 91) u96 96),Z2263,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z792,Z4040,Z792,Z792⟩,(R u32 Z1595 32),(R Z2433 u107 107),Z3441⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3713,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1004,Z1848,Z2675⟩,⟨⟨Z451,Z3881,Z451,Z451⟩,Z1163,Z2022,(R u120 Z2839 120)⟩,⟨⟨(R u6 Z650 6),Z3970,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),(R (R Z2301 u46 46) u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z849,Z4078,Z849,Z849⟩,(R u65 Z1679 65),Z2473,Z3509⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3760,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1053 u69 69),Z1886,Z2693⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3906,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u57 Z1234 57),(R u57 (R u43 Z2080 43) 57),(R u120 Z2897 120)⟩,⟨⟨(R u7 Z695 7),Z3994,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u62 (R u32 Z1497 32) 62),Z2368,Z3333⟩,⟨⟨Z884,Z4112,Z884,Z884⟩,Z1725,(R u121 (R u113 Z2529 113) 121),Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
