import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2313064 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1376296) (lf 286739) (lf 286739)) (lf 12819226795) (lf 5839151171) (lf 811091)) (node (lf 118207768879251) (lf 16711622809) (lf 51133398294605) (lf 3227907)) (node (lf 4228112411) (lf 1441185969377509408) (lf 6913024035) (lf 3178801)) (node (lf 15503532199) (lf 1044949476048404616) (lf 68727060930661) (lf 3457381))) (node (node (node (lf 1417373) (lf 119860995244116) (lf 1417373) (lf 1417373)) (lf 132503030849705) (lf 118761551593620) (lf 140754200363224)) (node (lf 101715094446217) (lf 855787295844221082) (lf 1135028616763703500) (lf 3178765)) (node (lf 2214846489) (lf 1017924579749298371) (lf 128108474425541) (lf 3350935)) (node (lf 8560118009301034123428) (lf 7315529805) (lf 139104127590573) (lf 3359091))) (node (node (node (lf 3422740499) (lf 125358956118106) (lf 3422740499) (lf 3422740499)) (lf 4094058517) (lf 999917878962077846) (lf 140754468831452)) (node (lf 102815008776339) (lf 8389107741) (lf 69825364451415) (lf 3277077)) (node (lf 15235063971) (lf 1630279) (lf 131407277777063) (lf 3244363)) (node (lf 3020251173) (lf 5436465227) (lf 132507192058063) (lf 3375485))) (node (node (node (lf 5704491029) (lf 138553901154406) (lf 5704491029) (lf 5704491029)) (lf 104465954128022) (lf 12765570287955625000986) (lf 140754603065566)) (node (lf 6241624093) (lf 69823216705567) (lf 1144036915530023070) (lf 3359011)) (node (lf 125905424130211) (lf 1035945575865442498) (lf 132506789404841) (lf 3490135)) (node (lf 15906349229) (lf 14966972615) (lf 1657386792662171696) (lf 116558433779736)))) (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 1744981) (lf 1859763)) (node (lf 10671546515) (lf 94902964506261946789871642) (lf 8389369941) (lf 3326211)) (node (lf 86441664369572614550798358) (lf 5033730115) (lf 15369789603) (lf 3375413)) (node (lf 15503581351) (lf 1663051) (lf 68727060930605) (lf 3457383))) (node (node (node (lf 385055) (lf 131955623329876) (lf 385055) (lf 385055)) (lf 131953275011240) (lf 52232641470535) (lf 1153058409375531192)) (node (lf 7969822190145161576584) (lf 1548349) (lf 1135028616360984732) (lf 3293453)) (node (lf 270365) (lf 55531042086981) (lf 1062977070778040516) (lf 3506497)) (node (lf 1342097980676988962) (lf 100344827939109294114947140) (lf 1135039063399170220) (lf 3506547))) (node (node (node (lf 10134659219) (lf 136354072559706) (lf 10134659219) (lf 10134659219)) (lf 1387141674337452052) (lf 119311441764505) (lf 2089087)) (node (lf 837756402579759250) (lf 139100906021021) (lf 69825364418639) (lf 3277079)) (node (lf 15235113123) (lf 1468220762757849154) (lf 131407143297191) (lf 3211601)) (node (lf 7315267629) (lf 5302214727) (lf 140203773452495) (lf 3473789))) (node (node (node (lf 117108525703317) (lf 2064508) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 122610379350171) (lf 141304359002361)) (node (lf 14832345243) (lf 17114325179) (lf 6376005665) (lf 3211559)) (node (lf 125355601207458) (lf 13356277897) (lf 136905372803301) (lf 3490139)) (node (lf 3288719399) (lf 1712209) (lf 132507192107217) (lf 126454038577176)))) (node (node (node (node (lf 17716936713) (lf 125356808634426) (lf 17716936713) (lf 17716936713)) (lf 7583703087) (lf 1531274456545771588) (lf 25233924152)) (node (lf 1253401) (lf 11584825526706189451290) (lf 68725718556701) (lf 3482023)) (node (lf 12819095707) (lf 6644359235) (lf 1876069) (lf 3506485)) (node (lf 10920724719606218129416) (lf 120410282221763) (lf 13429788193594314162220) (lf 3342701))) (node (node (node (lf 1695903) (lf 119861129461846) (lf 1695903) (lf 1695903)) (lf 417811) (lf 1540278906820018198) (lf 208915598770268)) (node (lf 50031738740763) (lf 4094124061) (lf 8523604059) (lf 3244303)) (node (lf 2617548835) (lf 15369543875) (lf 1062977070777794724) (lf 3195205)) (node (lf 102815948431523) (lf 15906480331) (lf 62129856897103) (lf 3408249))) (node (node (node (lf 12013756563) (lf 1867876) (lf 12013756563) (lf 12013756563)) (lf 12819308723) (lf 16711885013) (lf 210015244501054)) (node (lf 2214830107) (lf 138551150084252) (lf 122610245099679) (lf 3490073)) (node (lf 55528088969251) (lf 15503777987) (lf 1071984270166769830) (lf 3424597)) (node (lf 11879686315) (lf 7449862223) (lf 1080995317645164718) (lf 3383707))) (node (node (node (lf 1237015) (lf 139654083887216) (lf 1237015) (lf 1237015)) (lf 3825541145) (lf 999920078253801626) (lf 141304291885304)) (node (lf 14832345237) (lf 17114325151) (lf 1585318752055590944) (lf 3408169)) (node (lf 56627600613411) (lf 14564253833) (lf 136904835899561) (lf 3440993)) (node (lf 4228243495) (lf 16174948559) (lf 141303419347177) (lf 138548666662936)))) (node (node (node (node (lf 368669) (lf 136351925076026) (lf 368669) (lf 368669)) (lf 7583703081) (lf 121510599237829) (lf 141303956185305)) (node (lf 101715094462613) (lf 103916399583387) (lf 139103053766861) (lf 3178761)) (node (lf 14966841503) (lf 15235326147) (lf 1603336999258325028) (lf 3440955)) (node (lf 128105521160359) (lf 5436448843) (lf 132507057823917) (lf 3408241))) (node (node (node (lf 1543675923) (lf 131955757547606) (lf 1543675923) (lf 1543675923)) (lf 1466515) (lf 122609976533143) (lf 141304224653533)) (node (lf 10404369013426501156891) (lf 499757) (lf 6376054815) (lf 3522835)) (node (lf 87650737709102135901454371) (lf 15369609413) (lf 1612349146651181094) (lf 3211591)) (node (lf 102266125508770) (lf 14832738501) (lf 69826438291535) (lf 3506553))) (node (node (node (lf 46731190509587) (lf 139653278580836) (lf 46731190509587) (lf 46731190509587)) (lf 12416508055) (lf 1794139) (lf 141304358887647)) (node (lf 4093911069) (lf 8523341883) (lf 140202699579551) (lf 3244315)) (node (lf 6778331173) (lf 118211393151171) (lf 15638257893) (lf 3359063)) (node (lf 11879686309) (lf 16040730831) (lf 62129856946257) (lf 3506559))) (node (node (lf 1252017190694215698) (lf 8120639529) (lf 6241869909) (lf 3162371)) (node (lf 2214846487) (lf 4094042145) (lf 6913040483) (lf 3195179)) (node (lf 1324114368627269666) (lf 15638143173) (lf 16175145129) (lf 3309923)) (node (lf 11879702695) (lf 6107603027) (lf 8892402629997261095088) (lf 117659019165736))))) (node (node (node (node (node (lf 548883) (lf 131952670539816) (lf 548883) (lf 548883)) (lf 16040452267) (lf 5839151123) (lf 811059)) (node (lf 10671562903) (lf 136901614182553) (lf 68725718605909) (lf 3260675)) (node (lf 6375596059) (lf 1441184869865881632) (lf 13060754226330580041762) (lf 3244337)) (node (lf 11745419427) (lf 1044953874094915720) (lf 62129722662989) (lf 3506533))) (node (node (node (lf 1679517) (lf 125358553464916) (lf 1679517) (lf 1679517)) (lf 132503030833321) (lf 120960574849172) (lf 140754200363192)) (node (lf 119309428007061) (lf 855787295844155546) (lf 995415378645057692) (lf 3195149)) (node (lf 270367) (lf 1613893) (lf 128108474425509) (lf 3375425)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 1135039063399366860) (lf 3391859))) (node (node (node (lf 5570224147) (lf 126458467762266) (lf 5570224147) (lf 5570224147)) (lf 3422855189) (lf 122060220711062) (lf 140754468831420)) (node (lf 120407194820755) (lf 8389107757) (lf 52232909938719) (lf 3293461)) (node (lf 11476983971) (lf 47834057990211) (lf 131407143526599) (lf 3260747)) (node (lf 4094009387) (lf 5436465223) (lf 132507192058031) (lf 3391869))) (node (node (node (lf 10182981046451145187346) (lf 139653412798566) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 101167016493206) (lf 12765561280206010400794) (lf 140754603065534)) (node (lf 85837127663781805736280084) (lf 11732696719070832476190) (lf 1144036915261587614) (lf 3178789)) (node (lf 125905692565667) (lf 14027382981) (lf 16712016103) (lf 3539287)) (node (lf 8707709976289488486564) (lf 16040714439) (lf 1657386792661942320) (lf 117657945423896)))) (node (node (node (node (lf 1597603) (lf 116560715481146) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 51132995624981) (lf 1851570)) (node (lf 14429642899) (lf 11584834534455804051498) (lf 6241820701) (lf 3350935)) (node (lf 12819112095) (lf 6644342851) (lf 15504007363) (lf 3391797)) (node (lf 1035923583082487970) (lf 43435877294147) (lf 68726792429645) (lf 3506535))) (node (node (node (lf 647215) (lf 136353669906516) (lf 647215) (lf 647215)) (lf 1466419) (lf 1540282755446358086) (lf 1153058409375531192)) (node (lf 7969822190145161560200) (lf 499771) (lf 1826911) (lf 3326221)) (node (lf 270361) (lf 1459212463857246274) (lf 1062977070778040484) (lf 3522881)) (node (lf 1342104577880981547) (lf 14027432139) (lf 1135037413527748780) (lf 3539315))) (node (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 1387139474911428628) (lf 16711885015) (lf 69826438225983)) (node (lf 981871590655615122) (lf 103916332482716) (lf 69825364418591) (lf 3326231)) (node (lf 8338730055520019054755) (lf 1468229558850871362) (lf 1071984270166999238) (lf 3342673)) (node (lf 4094009381) (lf 7449731147) (lf 140203773452463) (lf 3506557))) (node (node (node (lf 85772108734610) (lf 2080894) (lf 85772108734610) (lf 85772108734610)) (lf 466985) (lf 122610245001371) (lf 141304359002353)) (node (lf 10805813397) (lf 140200551866543) (lf 6241787937) (lf 3227943)) (node (lf 125355869642914) (lf 14564335815) (lf 16175145189) (lf 3318163)) (node (lf 4228259887) (lf 7583965263) (lf 132507192107185) (lf 1245208)))) (node (node (node (node (lf 17717067785) (lf 126456320278586) (lf 17717067785) (lf 17717067785)) (lf 3288703017) (lf 1531274456545771540) (lf 25233924152)) (node (lf 18143619768341) (lf 11584834533905444192282) (lf 121510733455565) (lf 3514795)) (node (lf 14966579355) (lf 6644392003) (lf 55531981545509) (lf 3522869)) (node (lf 101716168335525) (lf 120410416439491) (lf 13429788191944442740780) (lf 3285391))) (node (node (node (lf 1695919) (lf 125358687682646) (lf 1695919) (lf 1695919)) (lf 3959840787) (lf 1540282755446259734) (lf 208915598770236)) (node (lf 50031738707987) (lf 8389107771) (lf 6376087583) (lf 3260687)) (node (lf 2885984291) (lf 125907840311491) (lf 1892455) (lf 3227973)) (node (lf 102816082649251) (lf 14027432133) (lf 62129856897071) (lf 3424633))) (node (node (node (lf 801725406134829203) (lf 131956697071716) (lf 801725406134829203) (lf 801725406134829203)) (lf 12416606375) (lf 14564368537) (lf 1720444884026638398)) (node (lf 1946378261) (lf 1564735) (lf 140202699612367) (lf 3522841)) (node (lf 6778298403) (lf 14430101703) (lf 1071983720075411622) (lf 3473749)) (node (lf 11611234469) (lf 14027448523) (lf 1144046262788145326) (lf 3408255))) (node (node (node (lf 47830433718291) (lf 138555109113976) (lf 47830433718291) (lf 47830433718291)) (lf 8120639529) (lf 120960977551514) (lf 141304291885296)) (node (lf 14832607389) (lf 1144019321196232862) (lf 193520355377184) (lf 3424553)) (node (lf 56628003282983) (lf 15637995657) (lf 15638241449) (lf 3490145)) (node (lf 7449468967) (lf 16174948557) (lf 141303419314353) (lf 139648178307096)))) (node (node (node (node (lf 630813) (lf 138550948364346) (lf 630813) (lf 630813)) (lf 11216124826914795126824) (lf 121510330671253) (lf 141303956185273)) (node (lf 119307280507029) (lf 105015911276699) (lf 139103053766813) (lf 3211529)) (node (lf 8191210140627843104918) (lf 13624729795) (lf 13134568224772871192612) (lf 3522875)) (node (lf 101716705222821) (lf 5167996997) (lf 139104396091597) (lf 3441009))) (node (node (node (lf 1812111379) (lf 136353804124246) (lf 1812111379) (lf 1812111379)) (lf 12550824099) (lf 122060287959238) (lf 141304224653501)) (node (lf 120407194837147) (lf 499741) (lf 8523604047) (lf 3178773)) (node (lf 11208532131) (lf 15369674949) (lf 1612345298024710182) (lf 3227975)) (node (lf 102266259726498) (lf 15906480325) (lf 69826438291503) (lf 3539321))) (node (node (node (lf 5704425491) (lf 1884262) (lf 5704425491) (lf 5704425491)) (lf 12819259543) (lf 52233044189211) (lf 141304358887615)) (node (lf 6241394717) (lf 8523341871) (lf 1144036915530088654) (lf 3277083)) (node (lf 6778363941) (lf 127007486173379) (lf 128108608659625) (lf 3408215)) (node (lf 12685025453) (lf 13893198023) (lf 62129856946225) (lf 3539327))) (node (node (lf 1252047977422454807) (lf 8120639513) (lf 6241869901) (lf 3187075)) (node (lf 4228128799) (lf 1441185969646010416) (lf 6778806339) (lf 3244331)) (node (lf 11342766243) (lf 15637979273) (lf 16712016041) (lf 3375461)) (node (lf 12819243183) (lf 5704933443) (lf 9445818464107209818288) (lf 119858042454056))))) (node (node (node (node (node (lf 141841429446674) (lf 136350717116456) (lf 141841429446674) (lf 141841429446674)) (lf 12819226791) (lf 6107586627) (lf 679987)) (node (lf 118208171548823) (lf 136351858360472) (lf 51133398294557) (lf 3285391)) (node (lf 4228112407) (lf 1597507) (lf 15504023779) (lf 3260721)) (node (lf 127005338427555) (lf 1044953874766020744) (lf 62129722662957) (lf 3359079))) (node (node (node (lf 1679533) (lf 126458065109076) (lf 1679533) (lf 1679533)) (lf 97318457409704) (lf 990910679573102740) (lf 140754200232120)) (node (lf 7969714099905612644488) (lf 846779546229620890) (lf 1135028616763703452) (lf 3244301)) (node (lf 2214830105) (lf 46734412128323) (lf 130307766132933) (lf 3408193)) (node (lf 8560118009301034123400) (lf 7315497029) (lf 1135039063399366828) (lf 3424627))) (node (node (node (lf 3422773267) (lf 1785946) (lf 3422773267) (lf 3422773267)) (lf 4093943829) (lf 14564384981) (lf 140754468700348)) (node (lf 120409073901723) (lf 8389107741) (lf 69825364451407) (lf 3211543)) (node (lf 12013854883) (lf 56630687883331) (lf 131407143526567) (lf 3391821)) (node (lf 7315234859) (lf 6376005711) (lf 140203907735759) (lf 3416479))) (node (node (node (lf 117108257235091) (lf 1966192) (lf 117108257235091) (lf 117108257235091)) (lf 104465954029718) (lf 12765570287405265141786) (lf 140754602934462)) (node (lf 10537361557) (lf 12819325103) (lf 6376104017) (lf 3227941)) (node (lf 125905692598437) (lf 14564253893) (lf 136904835915945) (lf 3359067)) (node (lf 1433647) (lf 16040845519) (lf 1657386792527724592) (lf 119856968712216)))) (node (node (node (node (lf 13020446866) (lf 117660227125306) (lf 13020446866) (lf 13020446866)) (lf 1450033) (lf 46734814781461) (lf 2039929)) (node (lf 14429708439) (lf 11584834534455804051482) (lf 8389369933) (lf 3416479)) (node (lf 14966595743) (lf 5033746499) (lf 15504007331) (lf 3424565)) (node (lf 1384489) (lf 1486230763086635074) (lf 68726792429613) (lf 3178861))) (node (node (node (lf 148439304618014) (lf 138552693194836) (lf 148439304618014) (lf 148439304618014)) (lf 483379) (lf 12617996332616565440534) (lf 2072701)) (node (lf 1269787) (lf 8389107771) (lf 6376087639) (lf 3162383)) (node (lf 10805821596) (lf 1459221259950268482) (lf 1044961022799544484) (lf 3547567)) (node (lf 96218878664867) (lf 13758980293) (lf 1957999) (lf 3252619))) (node (node (node (lf 12013707411) (lf 139652607492186) (lf 12013707411) (lf 12013707411)) (lf 1387141673934684180) (lf 14564384921) (lf 210015244632158)) (node (lf 981886983818403986) (lf 138551150198956) (lf 122610245099727) (lf 3408153)) (node (lf 1351717) (lf 13893165251) (lf 1071984270166999206) (lf 3375445)) (node (lf 7315234853) (lf 6375989319) (lf 1144046262788341966) (lf 3539325))) (node (node (node (lf 116558702747794) (lf 136355548954736) (lf 116558702747794) (lf 116558702747794)) (lf 466969) (lf 122060556427466) (lf 141304358969585)) (node (lf 14832378013) (lf 140200551866527) (lf 193520355475536) (lf 3309863)) (node (lf 125355869667493) (lf 14027382921) (lf 132506789388457) (lf 3375457)) (node (lf 7449485359) (lf 7583965261) (lf 141303419363561) (lf 131951596797976)))) (node (node (node (node (lf 11342651529) (lf 1523770) (lf 11342651529) (lf 11342651529)) (lf 62125695672361) (lf 1531270608053633044) (lf 25233924152)) (node (lf 10330428900450345598996) (lf 105016045559963) (lf 139103053766869) (lf 3547567)) (node (lf 12819095703) (lf 13356277955) (lf 1603340847750594628) (lf 3359035)) (node (lf 128104447402149) (lf 113263389532354) (lf 139104396091621) (lf 3309935))) (node (node (node (lf 13825851550) (lf 126458199326806) (lf 13825851550) (lf 13825851550)) (lf 1532083) (lf 122610110881991) (lf 208915598639164)) (node (lf 10404224882845128286226) (lf 68723570860077) (lf 6376054863) (lf 3293455)) (node (lf 3422871587) (lf 125908377182403) (lf 61029808365639) (lf 3342661)) (node (lf 95669055742114) (lf 14832771277) (lf 69826572574799) (lf 3449251))) (node (node (node (lf 1220629) (lf 136354743648356) (lf 1220629) (lf 1220629)) (lf 12819308711) (lf 136903762026649) (lf 1720444884026638398)) (node (lf 6241361947) (lf 4228341807) (lf 140202699612319) (lf 3162395)) (node (lf 3020234789) (lf 15503843527) (lf 132506789404901) (lf 3490133)) (node (lf 12684992683) (lf 14027448519) (lf 1144045712428351662) (lf 3441023))) (node (node (node (lf 47830836387863) (lf 139654620758136) (lf 47830836387863) (lf 47830836387863)) (lf 8120639513) (lf 122060489179290) (lf 141304291852528)) (node (lf 1302559) (lf 4228325409) (lf 193520221159456) (lf 3457321)) (node (lf 56628003266595) (lf 14564335813) (lf 16712081641) (lf 3514795)) (node (lf 7449600047) (lf 131955422773452) (lf 9445818464107210014928) (lf 102265856147496)))) (node (node (node (node (lf 630829) (lf 139650460008506) (lf 630829) (lf 630829)) (lf 97318524526761) (lf 120960776315076) (lf 141303956054201)) (node (lf 101715094462601) (lf 105015911211163) (lf 139103053717709) (lf 3227913)) (node (lf 1318945) (lf 15235342531) (lf 1603340847750348836) (lf 3277119)) (node (lf 97318121808009) (lf 5436448837) (lf 139104396091565) (lf 3457393))) (node (node (node (lf 5570207763) (lf 138552827412566) (lf 5570207763) (lf 5570207763)) (lf 12550824083) (lf 122060287959190) (lf 141304224522429)) (node (lf 120407060603027) (lf 1024061) (lf 8523603999) (lf 3195157)) (node (lf 11476967587) (lf 125908377247941) (lf 128108608643239) (lf 3342663)) (node (lf 1417261) (lf 15906611405) (lf 13503521126143398363182) (lf 3187075))) (node (node (node (lf 1946361877) (lf 131956831289446) (lf 1946361877) (lf 1946361877)) (lf 12819161239) (lf 12765570287955625001034) (lf 141304358756543)) (node (lf 4093878293) (lf 8523341855) (lf 1004422578034032798) (lf 3522845)) (node (lf 10773348923201055662114) (lf 127008023044291) (lf 136905372803303) (lf 3424599)) (node (lf 12684992677) (lf 14966972619) (lf 62129856716849) (lf 92369177608216))) (node (node (lf 1252047977422446610) (lf 12416524441) (lf 8389369947) (lf 3195139)) (node (lf 6375612447) (lf 1441185969646010400) (lf 6778806307) (lf 3260715)) (node (lf 11745435815) (lf 1044953874766020804) (lf 9150666052579048063144) (lf 3391845)) (node (lf 16040468655) (lf 5704933395) (lf 9445818464106941382832) (lf 125355600674856))))) (node (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 6107586579) (lf 203416228479026)) (node (lf 14429659287) (lf 1531963) (lf 6241820749) (lf 3293443)) (node (lf 6375858207) (lf 4765294659) (lf 15369789635) (lf 3309873)) (node (lf 15503515811) (lf 1044953874766004360) (lf 68727060930637) (lf 3424615))) (node (node (node (lf 13691617436) (lf 1736788) (lf 13691617436) (lf 13691617436)) (lf 131953275027624) (lf 1761367) (lf 136904768684216)) (node (lf 7969822186296669536392) (lf 855786745484361882) (lf 1135028616763637916) (lf 3260685)) (node (lf 2214830105) (lf 55531042021443) (lf 128108474179749) (lf 3440961)) (node (lf 1400875) (lf 7315628109) (lf 1080994217999302828) (lf 3473779))) (node (node (node (lf 82814444134824463330082835) (lf 131956025983066) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674337452068) (lf 136903762043093) (lf 139104060407996)) (node (lf 120409073868947) (lf 139100906021037) (lf 69825364451359) (lf 3227927)) (node (lf 15235080355) (lf 56630687948871) (lf 127008828350631) (lf 3178833)) (node (lf 3288703013) (lf 7449747535) (lf 140203907735727) (lf 3441021))) (node (node (node (lf 117108525670547) (lf 2031736) (lf 117108525670547) (lf 117108525670547)) (lf 104465551376534) (lf 122610379350219) (lf 140203706269886)) (node (lf 12684861595) (lf 12819325087) (lf 6376103969) (lf 3309861)) (node (lf 94569275629730) (lf 15637995717) (lf 15638257833) (lf 3391835)) (node (lf 3288719403) (lf 8781650092566125297862) (lf 141303419363565) (lf 125354526933016)))) (node (node (node (node (lf 1122313) (lf 119859250413626) (lf 1122313) (lf 1122313)) (lf 3288719401) (lf 51132995510293) (lf 3080313)) (node (lf 963857191877664914) (lf 11584834534455803985946) (lf 8389369885) (lf 3449251)) (node (lf 10671579287) (lf 5570617411) (lf 1035953273856082082) (lf 3473717)) (node (lf 10920724719606218145828) (lf 120410416455883) (lf 13429734148748914294828) (lf 3309933))) (node (node (node (lf 1433759) (lf 139652204838996) (lf 1433759) (lf 1433759)) (lf 417827) (lf 1540282755446358038) (lf 68726792364093)) (node (lf 50031738724379) (lf 4094124077) (lf 6376087631) (lf 3211535)) (node (lf 1335331) (lf 14295802051) (lf 1062975421309026468) (lf 3178821)) (node (lf 102816082665643) (lf 14832738507) (lf 69826572574823) (lf 3375481))) (node (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 1387141674337337364) (lf 136903762043033) (lf 210015244632126)) (node (lf 1286173) (lf 138551150198940) (lf 140202699612375) (lf 3424537)) (node (lf 2751766563) (lf 14430036163) (lf 1044962122311188646) (lf 3391829)) (node (lf 7315365933) (lf 7449731143) (lf 1144046262788341934) (lf 3359103))) (node (node (node (lf 116558702772373) (lf 138554572243056) (lf 116558702772373) (lf 116558702772373)) (lf 991289) (lf 122060556427418) (lf 141304224751857)) (node (lf 12684861589) (lf 17114325167) (lf 193520355475488) (lf 3375401)) (node (lf 1368103) (lf 15638143175) (lf 16712016101) (lf 3408225)) (node (lf 7449468971) (lf 1513271052884099148) (lf 141303419363537) (lf 136349643374616)))) (node (node (node (node (lf 11275534473) (lf 131953878499386) (lf 11275534473) (lf 11275534473)) (lf 7583703085) (lf 12544200348022960848916) (lf 25233924152)) (node (lf 10330428900450345582600) (lf 103916399648923) (lf 121510733455517) (lf 3383707)) (node (lf 14966579351) (lf 13624713411) (lf 1603340847750594596) (lf 3391803)) (node (lf 101716705222823) (lf 119860593524939) (lf 132507057823949) (lf 3375473))) (node (node (node (lf 1204243) (lf 1753174) (lf 1204243) (lf 1204243)) (lf 1466531) (lf 122610110881943) (lf 1711436585126035516)) (node (lf 10404368998033204142098) (lf 68723570860061) (lf 8523604055) (lf 3326223)) (node (lf 6644129827) (lf 14295867589) (lf 1612349146651181126) (lf 3162439)) (node (lf 102266259734699) (lf 15906513101) (lf 69826572574767) (lf 3473785))) (node (node (node (lf 1677893651) (lf 138553766936676) (lf 1677893651) (lf 1677893651)) (lf 12819308695) (lf 16711884953) (lf 1720444884026638398)) (node (lf 2214830101) (lf 4228341791) (lf 140202699579599) (lf 3195163)) (node (lf 55528357437477) (lf 15503909063) (lf 136904835916005) (lf 3539285)) (node (lf 15906218155) (lf 14966989007) (lf 1974385) (lf 3473791))) (node (node (node (lf 47830836371475) (lf 139654889193596) (lf 47830836371475) (lf 47830836371475)) (lf 3825541145) (lf 1810525) (lf 141304157634800)) (node (lf 2214846491) (lf 4228259873) (lf 1859683) (lf 3162411)) (node (lf 1324083581899038754) (lf 15638077637) (lf 136905372803241) (lf 3539297)) (node (lf 11879702699) (lf 5839167571) (lf 9445818464107210014896) (lf 116559507521576)))) (node (node (node (node (lf 147339658756124) (lf 117661971955796) (lf 147339658756124) (lf 147339658756124)) (lf 132503030849709) (lf 120960776315028) (lf 136904835801273)) (node (lf 119309428007063) (lf 855787295844221098) (lf 139103053717661) (lf 3326217)) (node (lf 2214846489) (lf 15235375299) (lf 130307766132963) (lf 3309887)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 139104127590605) (lf 3482023))) (node (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 4094058533) (lf 118761685827734) (lf 139104127525053)) (node (lf 120409073885339) (lf 8389107757) (lf 52232909938767) (lf 3227925)) (node (lf 12013838499) (lf 1026937276964839618) (lf 131407277777095) (lf 3195211)) (node (lf 3288703019) (lf 1695823) (lf 140203907735783) (lf 3219847))) (node (node (node (lf 5704458261) (lf 136354877866086) (lf 5704458261) (lf 5704458261)) (lf 104465954128038) (lf 104575551798932480008470554) (lf 140203773386943)) (node (lf 6241361941) (lf 69823216705583) (lf 1144036915530088606) (lf 3408159)) (node (lf 95119098552483) (lf 127008023109831) (lf 16175145191) (lf 3473751)) (node (lf 15906218149) (lf 16040714443) (lf 1657386792662171728) (lf 102264782405656))) (node (node (lf 10268893331) (lf 16711622825) (lf 6241869853) (lf 3219847)) (node (lf 2080595991) (lf 1441185969645944864) (lf 6913024067) (lf 3309867)) (node (lf 127005338443943) (lf 972891882010476680) (lf 1941613) (lf 3424613)) (node (lf 11745452199) (lf 6107619411) (lf 9445818463007429755056) (lf 126455112319016))))))
set_option maxRecDepth 524288 in
private def p2313064 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3642774a358012013c4de4a3384720322518c611145f1ec4516c7c50f86266a515c2350c1528a633585bf0cc1289e21585370f121d7a46fc8df0f0928962b18620933b254c4ce86509447158c3134a218b02220250fc25b0c151e7e13c86168f3b1e7c3ce4a1d8c1e25d42084a1b8ad6256247dc4b113d11d563aa88fb0491286616c864e942f148c3054a158ab614a2358c6b100592206440860e91db23b4307439b87360e32509c5550a51284601686b30f261b2403c49b98b2a26e2507c2f50c2d1dce3ba8772941b002406389bc92ff25fc3e14a0b88ee266a504c2bd0c6d281e1748662940b23443e047978fa21e5a501c9710c69280631889ff92e21932492c9250f8d27f62d789e893f7189c31285750ce527e615e89f789de18d44fac90f0edd27ce14080a893e308dc30549ef85a6198a4c4c087131127b64ee860a93d7056446749e9928619324f3c5ad0c991a3e34787d50c9927962bf851493c7112c31349e180be092a4cec7d50f0f1ed43c34615933a18524efc27b0c25027e051809f00a5277600380090a1d26063ad87c50f451d3e4c0874e93b71414305493784f604ac30984ef126e1eca4ecc2d30ca1275e0ac88e28d1b017c4e2874f0d1a1dbc4eac12b09dd029605282570155274e0a4860a93a308642f049cf87ee10424e6c1410c15272e1a08380939309fc13149c78552191a4e2c3f70825260e4c18516938722dc28b49c1830e154a4dfc1870a9d26f61ca847493770b6448249b98cd6190a4dbc12b05f926d633586408e57143c30546958d2a1caa4d9c4b70c9926c60958094935f0c8c21149ad87f60ff444b48a38aba19bc3114125824a017404a46e9800a1ba433ec7bf0cf919fe33f83271145226644c802c9357017412446f580be1bd24d4c16f0a71269e13789a5845a0aac12346a18d42007a440c8810f65268e1fb89a180be104a33dc2310cf319ec33c499f8c1e017c4cec7b90d26104a4cdc2bd0c691e5602f82488b7b00b42de86b50ed61e52329c2d90ca50b3e18b83ad067d0b361678021059926663228643093e24aa4cbc5c3030a15324bcc35f12f126561dc833e9327170c2fe49918a0a14b24c7c43d06d6110a44ec49b113926362e283f10bf9262e1aa854a9313112421f49878abe15324c2c26f0c25260e45b860e8f9f03ac3e7843c93031a343b784ee92ff1a344bec7b10c1d25ee491860e92f317042a54977895a13ba4bac8f90f610da6053842106d210fa4b9c2810c4925c647787c092df113c313496d8502115c31247cf821a04b234bc6970f9e251a4b5c2bd11c925a646b842a8ebb1ed43ae47598fa21d6238ec4570c4d1ade468877a878f1acc3c9871c878b0f141e3468b805a1a2c35b496785660a324b2c74f0f8a1dba4b1c2bd05f9258606382a692bf165c013495d8b721932379c7b50de5256e43f863492b30cec294492b8b3624aa43fc87f0e19255e27b860a92ab21fc3a849538b5e254627c8536929f13e429d494d8af6188a4a5c4f90b5e14e24a4c1810a9922ae11a88aa928f12dc32849458c9e250e3e7869712831ebc307493f89ae24f62e4866092770d5c2a546cd8e161b3249cc205006924de3478770926b15743104933868214da498c70b0e490f1e1e3864c8e171f14385492f91e21932496c7c50ef924ae2ce80268da31dd436848f38c2216bc47949298aea1882493c3370839249630889238d1e1eca36ac7bd0da924863d987b50e4d247e32883d10c9d1abe01680b70d5e1b5e3df86d6923b1604467491992321c2248dc42b079e193248cc6970f9e194237ac3f708291a4634886f4922f168401349158b7e198a489c35d0885244630a86350f62243e3e287c2921b111c313490b888e1892484c4ab0ca1241e2258620920b12c4328490389a2110a389c6950e2524063d8861291e323c430948ff8c2a1ec43e2870b04951a4e34987548f031e043cf875291fb1d5447dc7750e2123e63e2874e91ef146447ac8a90e1d23ce32788f18f5e23be3e887ce91db14dc46887ae91d71ecc3da879a91d3133c22148e78d0a02da472c47d0c69238e27c85188dd719ec37b81a882f300b40bc86b10f5a1baa470c28b0e2b1a5c38a48df8d2e1ebc30a48dd8abe16fc2a848d586ae235246dc4510c4123661a3842b07a214da32bc42b0cae235e3ae87b50fa91cee3d6873a897f0ffc25f834708552356222843e916b185437ec8b50e151a1636d86850dfa06a2469c22d0566091a468c7d10f09233e27c851691870ebc46148cd888e10f2465c52d0a560eec2cc8026918f0f8c46348c98b960f8c01a48c7841200d2462c66d0cc1230e1d8864091830a5c23748bf835e0a8a45ec5090c1522ee2e288b98cd6198245bc77d116b1f143d847898f3e1e22459c247029a14ba458c2ed09b2199a457c0f3054122b6063846e91570ba415048a98d221e02453c2e90ccd229611a82a0914719f400248a180b6104a44fc6970eb210aa44ac00502b6225244ec499004d226e174829e91331abc351c01f0cfe1a8a33cc6790009225e0028895803e19e43de86a08e8f1ab43de87469127134c23648918c1221e2447c581111b0af4319488b86ae10ea444c34d110f0e4c1904885800a00b433e87bf0d5d220e357802c910318c443fc68f0f8d21f630386110f421f443d7487b810e10fa43cc1810a9d) (q (ReplayFast.packedGroup 6 0x2b5c3cf4697850e1eac5718ad30d2e2c8a16fc2e105be2262594c60904c11a5e569869710ea2c9e4048b258ed61bf44c2469792322014137861305b21a5c3d74ae395a62b8c591c83f12321fe2578c09309dd2b8e5718af0964315743114b1f87320e3258ec45512e52b8e1ff822d15c6202458e874515f52c76116840909f613f416c82ab128e1f543e987db0e1a1c5c34a828d157202bc05987dd0cf2115435d862500c609a41244b1b8cfa1b1403c4b0788a22892571c91910d51eae571880b0fea2044407880d08f20fe425687ab103209cc3098a1d0f621ebc19388f90eb2104c030805b0e5a1184583845c8f57202c40783f908f21eac47c841300be25b43ef47ab901e2034256880b08f21dbc4b687aa8e871b6c3a1838c95c72b8c572cb1b15ca20c258dc4ad10892c66139822d07ee11e430987b10f5e1ee447c87450eb22c5e3b9842b162b2bf427649418d662502571cae310a12c4e1968b11800a1cd257ec3110786104c208805b073a2bf2571c827106e21145718800961f25b43ee4b0d845a1d12585c79f10912c2657080b4960f10ac2178aff01fe1d1405a822f160b1a0436c4b0381f200fc06880b496030a043114aff89f213f457a4afd865a1cbc39b86790a020d2a57dc7d315a92bde3a287d295c70fe423c8af70eb61dbc21584ed04d60f0c0ac83f915f613ec27e8af30e9a1d5c38d871308c2117452280af01660e645714af389fa13ec27c89c500b62bca57dc3f915f308b430387130ed52bde385876a95eb0f24579c34b000a1cf2578c84d12321fea577c57f08ee1902576c48715d70ca42084ae9871a1a043a04ae7904212b440f4ae5895a20da571c2af112d246616c89190ed52b8636b888295bf1cfc1c64add87fe10ba56dc26f15b3184c56bc7af11de2b5616c86508ed70aac3b54ad395a612c425b883095a720fc256884c95a311f44244acf89ae2b3626c803495970f5c1f083849593003418e843e958f0fb41f58898958b0dd41bc85f8958711f44264ac1830a154a55fc55f0a951f4623e88448f8b20043f5812b04ee0bf23dfc11301911eb63d6886489bf00bc27144db89be00c426d47bd822e023a3dac50b0a951eb62c088508f5727543ef47a988fa20c23d3c42101e210723d2c08b04c11e8e15986328f430acc2c0879310fe18ca3b0c13d0ec11e4e0ac88d28ef30a043f3477588a2288a3b5c22d04d60564123436988a6189c04387cf06d11da622887678ade189a3b2c12b04ee0c0a3b0c1d302cd1c860ab88ce803f1c8400f40058e420012365c7210d951a7e390869e805b1dac01646878ed61a1a361c76b0d851a9e3c986a68d131e4c34446838f261a0a3a1c7930e851c163c987048d031eb434046e58f5a1b92363c7ad0d8d1afe3d686be8d3b1eb434e473f8f7e1cfa37cc7bf0df11af63df86bc8def1ef437b46b58f6a1ad23a2c7c50f450ea63e283a88e5b1f143b347178f8a1c5a359c7d10d6504e63e881388e371f443b240e38e5a038a023c72d008d1b86396871a8da71cb436946df8eea1da236ec7750ec1181e3d586068d731ea430346b58f4a181a359c7a10c0d1aae3d386068a071de428143a98e8a0ea209cc6e10271042636f810881c71b7407140478d72011a016c6b500591a9e359802c803f1aac00f46a58d4a007a344c6a7003d001634480048d0f1a1c00246838d060012340c68100091ade27c86b693db01444f6412584da0492540c23715012a4e1418a92932f14344cb4a9983a62a62525c3ad14952af62b88626957708d45414ab9825609b417e4ab781e612a455ac02505a12ace1af8552956317dc1ec85fe955f1f0c3094aad91e226ca386c7b50e191f0e3e187b09557044c1504aa981be18d2356c6ad00592a9e0eb81b4954b123c1628634954712f432846a9803e1dac3544aa189820ffc2154a9f88fa208254ec4f910450f1e1e3802c8cfb19f40024a9b88ee11b2399c01f06561a943d687328e631efc3984a99827a05aa54bc14502860a7a54ac6090a1206d414f4a93802a115c0544a9188fa18c2547c47709dd1f0e3e287c30c6518a62bd844b0c512a361f787478e8e00b2545c4cf0ccd2a162b886228f2f160454247858f2e1e12544c57b13c52a1e2bd86268f670ffc410468f8d1e1eca542c5e10c66257e487879886730ce429445a58b32257a2d1c5a3004a169239bc7bd0e6d2a0e0c0825e9503061c1334a7f804600842d34a7d892a191453dc46f08da078453cc0e71186009a06cc7c70ee2123c06c8634937f14344df4a7785ce231a53ac203036929ce24f849d004d29c625a84f3078610aa537c023004a0b2a3e7c281010e1f3c0548a6d86e610fa535c2ad102929a6115860a8f471e8c3034a6782c214aa532c5c705d6198a531c57714c309fc3114a5f8b8e2976177866294b715a42984a5985e2199252bc1db059529563368a538aea241a528c447083d23d60ac88f513d5293e08a8442949b13e442d46ad8f7a1ab247ac8f5048d292e18b83948d6f14dc35b8514949303bc49549818c0e26042154a478cee1982517ca2f0c1d29161168246948710443c08518948319a43304a3f8cda188251ec16f0a75179610c85e48efb1df43e2879913a128ee11a82668ea31ed43a8477f8f6a1dfa367c7b50d9d28162c08953140a18c251cc445111528de23b8a3081b3) (ReplayFast.packedGroup 6 0xabe1168459100a0b6415582af0c26193c32887b1097a12ec385871716ee0924146828b00b62da2170c80104d6200457082e1045a2e1c25584b70c962e244d287190e4e0e2c32282a917170a34056846e87170a1c24c849b055624ac1c54b89850e16b43218641055229bc24d8a4505961c2c0ed872517120e2e55c82fb04320e2a5c4c5750bed2e1e40082e1134a1f5456a46e588962892170c2e102b22b5425584bd0dca2e1642885a1113a29ea372c2870c861904537849b0596190c0ed864109360aa432584b7095605642d68287170e1c2c3928ab905f61b9410c8b8507152e1e32181db0c82126c1548155029e05642d6822d08b20a1c5bb824900b6017c3728b85071608642db82fb0e4a1c5c14688e705150e2e3f6838b10712e162b485f68dcb20cc1c587e685c32e1417086e4970b11645c249a58e1a2692570ca19170e12ec25e87d50e1a2ddc22c8ae0970f19343ed8695170e0b841d446eb890e1bac3504b8788b220043268b858faa1f4c38b87db0d2a2e025c1c44b070d2e063868b77045a0b6415582fb148a0924146828b041e084c0a7805b11cd2dfe13687dc96fb017c55c893104910e2e227843d0876021404080c908ea0f6c18d8394855f1f6c34a87d30e2e1f5438682ab05b2116452283a9055e0e2a382c3f7085d1b963ed869507530aac09182fc855f0abc11681c105b20a2a1c5c7d50e1a2ddc3ed86950fa61c5c11682d905562b8417d828d05162914124802b007604cc05b86d90db61b9434087050d120574193821b090e0e2c2c183ed07512de62458b7896f70fdc35a4b79825213ba5bbc22d05622d9603082489647016c09988e695c31f6c34a87d30e2e1f54386822d05b20aac146828b04920bec01d80b703ce2b8253ec6c316ca29f4591887696c7201c5b1887296df0924069828c9647201c591887285231b5c37c81a9052200ec05b4b6384e60b64585864f0ca20f4425e8b6a94fb0a1c53e882f092a19143208a7b03c22d8c1654a7d94fa2dbc4154b758b060fb42ef4b5f82b213e44f585bb16bd2dbe3fb8b2384e62c8c25e84bb16d7184c5b3c7b10f761c2c38b8695045a0b641558b6694fb2dac13584950c822dbc56a84ab14f92dce0ac88b5148914760ac851c96df11645854b6b900a250c24a8a7b09562b525b2c6c308b22d94416880710ee09ac5b584b7107a111c5ab8b0b16de215c2b4855710de21845b8c5af14312dbe31282d90ed60aac385872515722db614087f096d7201c1358ad516171f6c34a87d30e2e1f54386822d05b20aac5854b6596ca209a5b4c1ef0d5d2d9e124828d05f62ae417e803b01a2083c03186bf0d6129ee3228a7b0c812c8e116845905b20aac1358b230ca12bee01d8afa96cb0a1c5ad4b6381ce03bc239842316c30f745254b5b892a191432081e114fa2bac0778027118611cc02587be95d7125456cc451083d12062408aea8d8711ec435469780be2d6a23dcad90d2e200423d8b510d852d7624584870d452d061398ad7845a2d02483c24b0c02103428c46c395ae200223dc47b15aa12c441088490d86241a5adc9a10eae1c4c59ec2ab049126b60a7815513591b0e25884ab045a1b0c4b987e48d870564138805f04961c3c3c4844b144a294c21d8843108e0d044a9447b90ce11ec25886c3120f210437dc56f120d1b0e3ea870d0ed511ee42287db0d2a1f4c39687170faa1c3411682d9055609ac55c828d148a092414582fb015e02cc0a78155041e06a437f86fb0d861aa4031847b07f2117435a83130d0125ce2278972964f101c3404ad9964e2cf434b8b5b16ba09cc592884109622b625afc51911060e943514b5d96ba210442a84b1088e2b5431287db0d2a0b641558ab90ef12d7648c84b11092111c31282d90ed60aac385872515720a043f24b5b964e1a5c3fd84b105b20aac32887d50fb6248c34a8ab90fba11245ad898510092d6e4b987dc96af111c3104b27967a1a5c4048859164e21d422386250ed60aac385872516ae2d6610c8a5310e12d5e3b282810fe52c9e593885896ab11245a9c08708792cf659e886b16a312c44224b4f82e605c44424b3d967a21aa5a6c14d134d2cf659e8ad516971f54491898510cd2d26296852903be059a5a3c805165621b25a2c21905f52d0e043826096830abc59fc155048d1cde39b872e967b2c5c34b4b1984321d9258bc44715b715bc31047c58432178a34bc69715b61f1258ac3f70faa1f643a8875d162e1ad23e2c51115a61f1458a8875101220fc4178b1910992c563e28ad3162a20ec56b87f8962b2b4c3e28b14913f227c3d74b3b8f721dcc2764b15908a08b42888ad507fe1f543ec87510eba248c35a87730856183c415847916291f1643588370ade188422b82d90556251c59787c4967303cc2514b378d061b2259ac8d70c992cce02f847908252b6e34b8b2d15b52cc64a38ab9165f1a543ed4b2d8ade236a595c21904d60bea591c7d50fa61f6c38687170d2a2c2e124828d15720bf4068803b01ee2bee05b80630d7e1b6256dc86b15a62bec56d880495f72b4c56a87d512462c2c3ed869515f61c5c385822d08120b6413582ab15720924146828b148a0bec05780b302660554571c20f0f57018c37586ba8d2f2b4c14387ab0d2e2164571885515aa1f6c34a82d905562ae43f384550ef21892571c7fd15af))) (q (q (ReplayFast.packedGroup 6 0xa3c11980b6936f114c5cc4973846e0982342c2ad136d11ee244899a8427084c342847b101225cc4178b69101225cc4178ac313361f2c3b987c712461c343c988590c2621d458b8b1d13aa1fca58bcb1715a511ee342847a953f122454f4b9188fa12c44cd89710ca1275e41285af10511a165c88685101220bc4eb8b6984e609c443a8b1d0fe5275e5c88685101208b410982b316d221d44eb87c70e1a09243c9885900aa20bc2288b7f867610824ebc82f10122da443a82b313362dfc38788a9105e11444eb4a25820e12d444149d788ee10741918b99144a21644eb886296ff11dc116824900aa2b625b4c925133611dc45a82b3105e2dcc42c822d1739242e386871891cf22d412446859722116410982d911ce1fdc3428269121619443ea89230c1e20145bf84550c49242e13484b70ff22da4485880496d309d4344cba70fb91a1611682b316de1a1432887d50fa61c344878717148a09244cd828d05160704099803b091a1aa434486ff0db62ebc05b468596de08b415984bd09761a143e387c10e1a1c544778249051a0a2c327803b16d11a1625b87f9097612f42558b6f0566266c3198477091a1a143098805088e2d5c20e8ba586ce10ea342c22d0f621ebc385871711de2914145864f039a1a12473c26b11cd2e565d287ee91cf2dbc47348e191c22dbe11682b316dd239e22c822d05662e543e387c10e1a1c544778a4515ae0924146828b0c9e19440a7803b03de12f44734b9588b2238611682b3133618cc24688e1175619443ea87d30e1a1c5c522828d05161a840a78b950dee2ebe01481a896df2a943e387c10e1a1c545b74bad80ae2da25d5c4bb097a08b4159899b0c66123447086a30d52220c3c78bab0c9e1f543e9870d0e2e2e541464bab845a0acc0f785b70516163c38c870d0f25238611688e0975304cc0e081a8974f12ac25b8b550ff100e601c8403085d2e9625584b716aa20ea5d1c44708aa1f8a5d0c7e1166e207a5cfc33b0a610a461488882973b092402a8b9b8676108a5ccc33b08392e5e0a78896807f100c01f842e972b08b456b82490d1200ec36d80b69723084c5c8880912e709ac244899b0f8e248c3868751045a0acc3098a4504921e4c43a814d00be21643f98973107e0fdc4e786b5064613dc2b7852c9723084c16c8b90972708b43e387c10e1a1ad438a828d051604dc0d4801902aa02dc02d824c91c32b5c0e288e10e112e46244899b0f8223bc32884bb097a193c159822d0e2a0a2c0f7828d0f8e1c343a8845911421a9c44186db016e0184126841302660fea5c7c06104992e361168b770492016c05b48a187fa228248dc4c912352e161e7842a94fb122451749a589762692192c6ad064a220a361c6450c86168444e40598d5a220c5ae83fb0c2a104419483270d42016433e43258d420c9433e42af896e1c12109c22d0d8629f4109880710ee0abc3f8827105b22d625c0cb5d13420fee1fd83fd0cf90abe403826b100e1164157887305b225cc41e89470faa1f4c3ed87170d2a0ea45c04b37889e2d4a157c6130f621c2c16c8245848a269a109ca7d0d860abc404826b045a084c59b87f316b30aac5be4a3d88ae2b6a4dec3f7107d084e40489bd10ea08b451e883f07ee2cdc3f9805f05560b5416b812b04921c24388870b0eb21a4c3b98725138a29c43b2848b090e1ab410986a0966f20244de896d10e92b863aa89c4947b08b415589730fe6017c124870b0e4a2d643b249bd845a116413986130f621eec47c870b0e2e1a545bb8ad70556269c124814f00b628f44de83a9016e0a324dec2730c261ec4385822d0556092402f805b134e053c56b8b770f5e1d6416a82d7137a140c41f84b507ee10bc215807906862cda51ec6d90db61a043448487064926f613986130f621c2c11682ab0492017c3f987b70f120b4c04389bd089a218c21f8341069e0b84305826709ee28f2170c23704720032157c2e1055e2b841378804968f021c4de4ae184d60aba4dec44d06ae10fa4d6c35f006907ce0f681f3031d1a160f788988a07184c3d888f90d09091630987af11de194425d84bd0c9e1ec43858b770e2e23e40a7822d137a1c5c47c8155029e0564116848716ba26b435488830e8a16ec0f7850306160a2c1228414937b0e2c4de83fb08220c2c3a249bd8d061a0436d86b1016e07bc14946858d5a1ac444186a116ba0c94340838b87fa016c30a432587f60c9420842af85c20abc57084b7095608b416c82ab16fa0e2c2bf8b8516e61dac47a87ef10761c24385885f010e1c543928443051a2d1c1ae835f015a166c4de438b845a0b641558b7d08b20b84157838b0c9e16b457084b709561a1452287130e161eec39282fb041a0864309886d0fde20ec2fd8087131d1a1622c82e1055e2b8425e84bb096e0b641c5864f02aa12ac14386430c82126c52b822d05b20aac5be8b8d0e261eec30986850fdd2e3611682d905562df422c8b770492016c34287ef0c261ec438b828d16d20a2a342c1590b5a0aac16c86850e261c2c3dd87250c2621545a3856b0bed1a160a782ab05b208b422c8b770492016c5c48719051a0a2c05b81ef0d092e264918613170f20ec591c087089a10f2570c45907162b524d2c3c509d90e2e3ea870d15ae2ddc11687db0d2a1f4c38b82d905560ea417d828d05162914124820f1645) (ReplayFast.packedGroup 6 0x2f961e68307096e0d225f1c58117c31f4c5efc90f11192f76223843a97b71a8c5e947858b5e16040f881eb12961e142f048fd8566120c12488fd08252f6626b85c90ccd2f5e2858bd58a1a00325e9c3cd020e220a02bc057046209225e8c3370dd51316262895c96e709cc5b94bcf87f211825e6c04900d52f2e5d4828a8dfb017c4ef86fd04912f26369876284271aa4109489f8c220fdc44f4bc793362f1637087cc8f2b09b43ca4bc383c20b2a5dfc64d0b5e216a5d5c8a90d55245e2cf891697431ab434c80109727007c3a54b918652160c28e41c38a0a070a58bc277162d0ade24782b70c692d6611b8b58856b0ad45c7c5890c65024e3ae87510e0a024c4e249c788ee271a180c27702560c025bbc5850bc12dbe28081710a712c6e237824508452c2e24a841c95f704ac03140af815e21aa4fac3ed074a177a06fc12901be13ba38ac33b0dd7111420e4369892a107a09bc1370351070622b8766815f200405782b3038208b41b482d917221bac244899b0f821c54477828d0ca2247c327810313e91bae3758b9104d62c2c3288ad7928e12ac5d049f5845a1f0438a828b03de0a343e3870d005a1a9c44186ff0db62e4c1fe83fb016e053c5c7499d8ade14aa375cb910dd5246643f899a91c315d431347fb90fe09221b4c0af056608b42048369096212f416c87fb04d62dbc47087c70f821c3438a824915f60a323fdc4b10dd709c447082710d0b1f3434a868486d3102416c8b9117561942188c40108550a464cd89f509d9084e3c7858e815f070410980af100e0b6414887f7062212ac25b87f9064a2cdc3ee432584da0c92188c66f10060b6432887db0d2a2ecc3ee822d05561f4c38b828b051a1f5418887f908ae0a040438b470ece10fc3ff87fd06822672188c75d045a0fdc215803f0e0a1ad418880ff026e2c6a148c1c1015e201c1438291095612c425b87fb0ff2125422388cd08de107c087804f048a01a40644291815e070440382d9045a19443e987db0d2a2ecc3ee82910ff6115414089f30ece0da43ff87fd0ff213e41ff874485231f6c34a8bb30fba115411682ab05b21f4c38b828d015a1254107c47308de2d8420e40af8382084c0578291105a19cc16c826b064a1fc45df826b05b20c943f882ab045a246432888570faa1f4c3ed85690e1a1c5c34a8ad716ee291414582fb029e083c3758b15107a0a044b74ae387ee10aa148c22d0cde219416c82ab04d6086417d87270e4a1c8c386871711de09245228ad7051a1944327891f01a6053c08184b10b6e0a42511c739069127ce22b8a2292e7021c22789f29117115c2b188058502189a3cfc44b111502be116840912e61e7c42584b105b20aac13586510faa1f4c3ed870d0e2e1a54522824915ae0a2c1468bb305f6053c05780b315c51eae38d876c8f3f10243cf88050faa1f4c3ed870d0d2a1eaa595c2ab16551eae38b822d05b20aac13582fd05f60924522828d05162b5c094820f00761eaa402c79f05b2194425584b110091e7e10981c1176a09c433782d9045a1944327891f096212f442382ab17661e7c2db87270d4e1c3436d82b10492015c05b4bad84a6182a4b9c40908b20b644b98bab0ca2251c255883d1786194425e891f0c9e1164116827105562ecc3cf87270e4a1c3438b82b104922eb4145497385b207045e2845908120a1c5d5897297471efc2394973892a19444a384ab174611b4237841f083a09140348065062e0a04064800d0222043c4b94bc5892a11642048bab0f3e194405684ab08dd2efe25584b7177d2f0e5aa87f0978311445cc4bbf966e20f25deca51048a11ba5c4cb8908d9070610981c10c5a19c2518c48914612eee2458061138907065a581c0977313dc29c4bb78472182a3d5c14f0f552e5623f8b94976b1f6c34a8bb385b22ec61558ab8975f0f842704bab84d62c2a5d3c23711792e5605784608383070456a4b8d8226014a5c4c11308e52e1e525847296cf13cc1cf84ee96c706242a94b598306097a122c0e5009601aa0e0c1c1095612c412288731092125423780ad05b22e543cfc22d05562ae414686898e2e1c92122c4b1038210245b1868904ea184c3d88717096212ac0e0822d048a1fec24a846f015a0b644d542458d1209d430984bb097a09140e0468983821e7c344480595a62d543f2479f84e61e7c25d84bd048b10245b341c38ab224ea0e0c1c115aa12c43fd882110920b6412241c183822b5423b822d09562d6440287f708de02b425d84bd05b2193c0e1829392f61c620e1c293051a070c0f78b5d11052dae1d386a296b3139c2558477045a11bc05682d905560a3438a872304d60bf24d5c2ab05190916139879f0f621c2c12241c1838226ac56a4b3d829e092a4d5c22d135620143fb827513be017c3d8870b167926ae25d84bd04e22d644158b6713bd0ac611682b113552d6613882d9064b08b45ac41c196d620143fb8ad5045a12f425d82d90c9e09bc155838b0c261ec447c870b0e2e269c5bb828b026607040f7832496d72b5425e84bb170e20ac1398b6a970f0b645c389230f3e1fbc25b84ab04d62e225c3c4b709562e345d38b870fdd2e363938719097612f422c822d055609ac17d828d041e220c36b80b7171a23f44504ba784e6184c37e8b76973b0ad431981c505152da62c68720962f0b64342428f8516)) (q (ReplayFast.packedGroup 6 0x18c431a8785065203741a3858d172533ee0618a81001933e60c4854c99ef077414f4cf58f4633ce4b88ad499e323bc38d86510c9a11740fa83cb0b7933be1d7839499db12b42764ceb97e618c2674c81102b21fd2673c47508da03a40644ce5804212a2671c8170b022042670c04f0191337e3328cc90cc1337627c851499b730dc3f44cd999ae11d423680e9076a12a266bc3d307560fd266ac2cf08ea11b407483b909511d3e095874f1341334e0be825e9363017c13689b099a303bc1684ccf84fe0a9c0a1818a999b08242e84ccb87060e141d9833e999304544634cc7906620e43fc82bd0b0209ac47a4cc5840e00d2637c08d0879311659f87e295fb2f943ff47a58c022bf22e7c2390f4917360728026894b173401985ce8943128401184a491fb08b447e49c384e6270a605c26b18892cfe1368c0a95ff09ac59f4af5861a2bd2189c31315fd2b062e18c6e9137143456041c5846a226a09bc1c5026d330e1c183d5070d262e4c58034989b013c6264cc18912244265fc1670a5d32f611d860a9977091c127823100c532e6525846c996f08d4174825e996b001c0354cb38f8e28223fdc2b30ff532c614081c08eb728b43ad4caf89762572656c2830c4d32ae11e860a995301c4616493392660dfa653c453083d2f7e5ef87b08f870af43e1860e929b0af45f287c70c6507ae17e830303d6086a28bc27f129913f627e81310a2d1ba63748176930f16fc4c341f18b76193c0f88c98994b24b428a4ca3801201aa650c4890c61327e16e8946993b07240e7830287430e9c1d084f499371a6c0084c9989f214e261bc26d186d325e258864c992b16143504491820a10ba160c2c1092218d2631c21118c516262c482170bc1324e1fb8a1c9923050c15344cb80ea132c2174b8587a22e1248dc75911de246a60cc955183121e62ad8878991f086418145db8bb60bfa1b0c31d06c132360e482fa8333099c0cc82609917183c45b85189553031c15242c58e16243c1628aa9049d3226045844281af035c5c9cb9307dd31fe2c08c7f0a29321e154824e990b115c228806e99070c6419f4c81818e11ca63fc8a90f9218c257bc3ff15ee30c259ec22f167931f61f784f297d30e145f4838698f71bb40bb4c7984c6309c13043cf896e193421583cf069531de223841c98eb0ef40798026964f101459341018962183c3d887af0f7223ec50e872d11de1dcc1948bcf0ca22694276810103ea2a32639c2c70c852c26232845d020203545844c718c8a1904164892a98df15840bf854c98db193c48f80fb03da220a5f8cbf108dd25960308b7912ca2712635c3ed090e1e12634c0ef00d5319e33287bd04cd319617e830303d6318e10b889886230c1c1884c498c8e0aa41814b8180be04ac6298c49012e2e0434d801298c303cc07482a297ef2fdc4e24c5f8982193262ec33718b71074211845300d52fe613d8bf898b3039c0644c5789960b7432a4785896e13b2390c329064e1e1220ac4f918aa10540f98c56882b233c390841498af2d3c441818f03921a8a0f9c17303e614e262ac157082b054444b40e187ee10540ac8c53064e092c12786030462038428b8681039e1a92629c153045e092a4bac9750829246613f85770c55234e48c88d298a319ac3314c4f85a62ae2626c10f011d312e2b0894898930ae40ad824e988f0ffc256842a878f0f1c1714c45855608b447a4c43811a099a620c2c500ba093a61fc649015d30e61ff8c38987b083417d4c3b85ca199a61cc4c1085d30de2448c0b0c0a268261ac2db18670b7444c4c3189821942617c66b0cc930b61ff84ad085d03f624489ce81f703ec07e86509857199c2f6866498531a543ab4c27840a062a612c2070315308e4878724984308c43a24c1f83e207a417d4c1d890618d260dc66f126930661fc848308252cfe15c8b3e982f0ae412381c7838e0bea023c05b008d305615482a0889311242104c13879a14da608c2bd05f5303e0da82a4972f05545cb4b6585762d92490c61312420bf2606c5650c4d302e15e805f0912302648c8248980f1f1c4cd475580be1d544d147fb8ff618ca602c3a30c612e3e01d80b485870b0c5c74c03892a108a600c4b10ca2118416980ad054123f61fc805f11f90ea616b83a88dfb09d437e439f873a0e7c4e74bff81c20bf406d80d71389038607080dd13890bde3dc87730f6e1e742f182f709e92ff62da84bb0c992fee0ad82b9048d270e0ac89c30c212fe609582fd0e4e248c4ef42538c12094c30f854e97ef22840ad815300c22fd61948327112d2fce35987c097e30f7423945ab804600842d54885868a0d1c4424bef858e0b245398027077619025f6cb5b092a191432082c705920eec0134b3387f22cca5f5c3f700be1d5420a4be9862a0d825f3c2a103aa0a9a475c5df11d618425f2c2bd04d605645f14799925a1e625f1c77f0e1a2eae28b8603048d28165d58514912b13f411786b48f0b054c44a473185861634319468b89fa08bc3a2423f8b0213e42d78be30c9a08fc29b8a050f0e1e6c27285de847f16bc5f1864d09f216041e6868b0f361e643bf8787121e233c28a894b0c6218cc18387310e720d24214823e8e630e8c09887310cfa0cac1fe823f847e1ad2345c5af17c619341e6864f0f0a041c27c85810bbe1a2c39e8be50a2a22a43e484e50c61) (ReplayFast.packedGroup 6 0xb3c2398367087e013c12d8db3801a0c643054a058a2a28144548db70f921e8a6d7c7ad0c65365601780331bb610dc2714cfd847e21b25f0c86704de18443d8892d1b5d0a7640d876b100d01b60368cfd006a0a745f085090a4e37625f0c29d00da33f401a82eb170e0a543238a4b08da12ac11d82d3064636546c58db30aee21a43d6886b17c219426cac29d00da292c2368cfd006a0bac6ca429d80da33f414e80349bb7095c3398624962f2cbc58b4ba38c660acc408429d805e0a740038b871b92365a14ec06d053a2e8c28485271bb200d40628119149611c26ecc23b040a06cc0a54dd785d6374e176803497470a7403682cf174611b269ac7ad10d12e8e08c8d34853b002c003829d0a420cfc1678023174611b214ec06d053a149c5258dd29bab19443278da50b5e369a6e9c46d023200d449c8201046e052a14ec00b067e0b3c6e880230539374608c811108e10a7600380c908e501b614e806d06f200c40038bf11b92107a6e7cc3f102937366de8dcb815e20744088813047e205a6e4c0e50191371e2b88dba9b7b02bc40d4d9786f2107a69ec22d12cd01b614e80330062365c28485271b7a0f7c1ee899d06f20dec2b9856b00da0bca4bac9750c1d01b600382d3148e191c11b8d3d0296097412a806d1b9220a44158dc7130901b605380a901d601b26e4cdc31b8e261440c83250fdd371e3dd869510022cac40a4dc590262ec43f44dc3902e0c943f64dc190520fdc41c4d8d904e12246c64dbf90521bd43f64dbd853a00cc018889305e536ee05788149b730fdc41b4db7901a0fdc4054ba586f22e926cbc29d006600c40058007067e0b3c01180c91b2e0bca6dac4891045365e2698470853b0a742ba8d969b6721ac32887d51b631dfc6d7c8511b5b29346d1c5191b4305644004d9797e20a541748647139b0b4c435886704de261449180db10d10a7611d88bd0476362c5f882950c8e0ba4191829d095621a452687ad10ca21ac6d08bbe853b08ec6cb8bf1052a02fc14e846d071e009c2bd89cd1b4536ae43b84b7107936a625b88329b4f12dc41a4da590e212dc41c4da38066089c0f14a4d949a21426d0c7d51b131dfc6c44d998a1228aa6cbc2e917e236641ed846b06f210ec11d8d8b10ce21943078d971b3f21ac6cec4b7106d366e25b883a9b330ba46ca846c9b2f1ebc4778bbf10d536562558b4b85a621ac5a586509b2719d43204d91896e21aa6c7c50d1979363650e88669b1714343054d898a2a21426c3c115021e0a9a46fc8df19312e1e5f88b869b0b108c02a88e69b0712543618641122e039c0778d8197e211cc52584229aff14142ad854c9afb09e45a24d5186ae35426b2c2cf0701357e5678a3895672f5c2a9498b8a0a262a3c8c07f0509164e00f87910b252aae28285591a0907560898235054e2aac0ea81b486b30d6426b8ab30cba196456684d909ae34340c48d650c1208dc6af4d658312099c6b284391135343611c80350312340a559cd0d06b2172c567435995660d646be4ab399122acc17782f113592ace64482390cce1524681435986b2199c6b38a811ad2110a1acc2ef05e2196c55989ad001a142c1ac825d0aa535f649f8d710cc92f1615987a3178a0a32624c57f189135ee2228d049af30a9c6bbc1ff04cd31462e38c509aeb015412486cd012933fe2228cfe9ae705f41334d7185de35be178803480d710843d3806a8137108c04d841c9ad7159c1a888909a9709f46b54d13991213646894359806a0d646a54d6d88f21d3a68fc5c91a3d35ae178808304c935a61ae800c9acf02346a64d139a2632226b2cc431a0635345eb8d5f9abe0032621c2f11885358e1af8d6185ca0b9c01a48798a0a21e26afc35d0aa535762e085c30069356e26c808d0a92110a559c1870a1a00d42e48ab29ab306246abc9ad0885355633b86649aa7243c5484d518ace15426a7c18905de097a6a6c5c90b9600d26a5cacf0885352611085f8827f051409f81a29823299433185c500692dae0c082628be317cc2f881e28c2b0fe423c861481b70af439387c70faa304417e888d1336072463680db16d524c617d8931048d351e140827f002d35162bd84511a8709fc313427b84f61faa6a0c4511a7f15d451f4d3d83aa06da69dc2ef11f505860b0852c860308641804d39802e0dfa69bc5cb0cc534d61728034931715644c54d338c8e34c616482c7004d34be32286410592245a696c66b191a26641638a72991b19ac63841cf839e32320e3c1cb038d34ae065802702220b1c694c1b1053d349e331866504060f9401a4d2580ca329a43ec3f710f9348e0ad88cf039e091a690c55f0b82347e1aa85509a3b125c24980269a3703b420f4d1984fa2d0a02bc26d00ad345e2698d1589aa00d2689c4d7006934463318cc504cd343e2b1838106fa115c00b4d0d8cc6198449f81191a170bbc01a4cc984c6153c664854c92bf257c2ef4d0987be11d4474846d1a0f03a46704aab82322aaa5bbc21716ed341619d8b990a5214b43d383bd03be009a5c6c609022e2e32681c08b04cd23ee2e58666820323ec23c83f90b5e0402670c10f19c133f608c8cfc9a0315642a64cff86a610ea67ec11108dd2e3e10b82fa88c7118c22e8103171d2e4e2e28660938b087c2fd40dd891212dc1fb87d50fa61f643a8875d121e1dcc4e789c50856)))) (q (q (q (ReplayFast.packedGroup 6 0x265444e81dd0a4226726d8ce6104b60c8c2bd8db11036215c73188609b63096c2bd8e651cc20c8c7208477133636c43e34e6f909e1dac3ff4e6b8c36198a732c25b064639841b383790aea15ec70785fb9cca39ac411882d104a17ec4144e6b9cd6215c4308807107a13e40ac8e6d87ee290a735c99b0f8e1d444e78833106a17ec41c4e659ca23994411882d104a20a4734c7f71ccf16046054e659cb6122442b8e63900e23de27c815911ee1daa730c56f04b5397e72d88249137226c41e4e5d891221ba72dc48910c133ce679899a9cb337ec434497f92fe37ea04cc25f0132099a660ccc110d1395e670846e9cab30fc40b4e53809e0032728c81b0912202a727c2d91025366e6cd88749c9b23bc719886a937b26f44174e4b81ce28ca724c46f08e6134c52541c98bc607242ef4e318fc22c643fb4de18ff2323c41c4d979136266a6c4c3231a17219c30787b111f221a441b80fd104d096e685825a9137122440f45f384321ff212dcd891bbe096c6cb8b8884b736246ef8e2304b60de4718833f059e008c705847284b7096c6c48ddf0be6364a12dcd891bbe388c2f9806d09a6292c2398e351bc20d9c19f8035004600942b385cb146608a444d825a9c8f20f441686f50fe13916061800c9c87377401a4e3d90d21e8c40a4ba39a6a183c3d8892d121e21a428a8ba29bbb05f412f826704fa3772716c6671c7611b26c6cd350646219c70d860f0f6224b44348db50a2a18046c64d898be634d41918e2d1c7a11dc2b38d8910d138f671e8e4186f2217a42aca4d10a938fe33b86629c7b34d41918567149a219c42a860f0f6224b443485151b6938b67168dba90bf217c5c38e2f083d38ee1ef8a4a9c5b17cc1bc806d064638b471d847710aa13dc4364e3b90be2e1c20f84d51b9138b62be8995067e0b3c011846d08e62e243df804f146638b271cc43f1c6f0124006479184ce097c3c8800c916f02bc40c881119d2204c1378611116e238a71ac46d1c5e11ca719c8371c3e251a718cb8706d238be0898dc89c5b182c29e826693cf23bc4f34e2b8312099a2f9c5f30af236ea714c8671c4f183c3d788ef1c4b387c3284e2388da217c1674e2185b2206a70fc2d91029377e24a899490bf11b442f8d978062292a2f9c06d0abe30ac26a84d310da143c0a48035028e171c33185f30415330666088268a4f08840be820a84b706e4105853d0c1501b612d8e1904b637bc03683b90a4e15d41bc825b08ee0c8c1b3833f092a158c1748d3505a6365c3e982e51bbe37546c488769c3b08040fd81e29b7f36fc41c4c0f85ca08d46074e1b904e20dc64988668a4f096c2938e19863228aa70bc3e70069381608c8e049beb08f411d800c939b1484305452780da149c6fa84951399385611d81689bbf0b9c6ef843a9c27133c70788c70cc1384669a86110f62329665288509c1f133c21d4df580da096c6f789949b2b227416386750d85287608a80348a4f0ba412d42f3905e1d3c3f9425b84b60cec179425b9b2a01b417985270a4211dc1918379133a0d9c2b98df504b62872706c82d07ee20f26ecc82d139e20f26cac06d1bb23652701c82d192620f2700c8670c1e1ec4487899b10d136561798d0b8a4221b250ecd0b015e202c6db8a1c97f3202c61f882e96970454088800d0472014a2fdc4f918fd0bce5fc82f3023238042fd82f3023201b45fc8e03092a10641b384cd087e00d46ca85750bf70bcc2558bf916950bce2fd8bf91c0a0bca2fdc06d1c060ddc1b3841917f210ec68e849508ee0c8c2fd85750af6158c52681fb04020b4c4358dd5059a372c3ea81e310ae1dfc0a685188bf707ec10282090ce217ec703885488831104670847497f337d45fc4e0789ee154c5264bf980da2fe46ecc009062e37e25fcce031c0a01b468e84950832106c24b837b05de381c5fc85750af6158c6ec4e0b93da03226ecc22705c2182c28781490282376242ac8551c1325f46cbcd351b2d2fe623b82d3025a21b40528bf9148e17241ef89dd1bf12fe62af85c50a1e19840a481410be6078c15488670c1e1ec4487863517f21fc2703c0351c0b00c40888a4b08e921b6170860a90ab21544398c7f10d9380e03683b9059e0d9c4ca8c8300120de467e8475023237d412d8e0189c600cc179425b8c16096c21f4dff9046324c42a4dfd8f0622a434987b70c1e20ac4e7883a9bf729ac31a4df999fa11d26fbc8691a6a362652686311b121f1a6fac4d31ae1365e487863110d133f607481110191217e6cb846e8537215443a887319fa217a036c29b1bde01b26f9c8ad1bc611b26f8c03507ba32026f7c521145537b6640800c9bd7216c2d788649bd318d46f3c489104d379661f881a9ba3204c2d788169a17206461f887499731ebc477864f10d50a3640c822d051901b6036829b1b8e32e4255806d169532e66e8806d19720bca036c06d1ba2134c6854dd18062292c6e849ab845a26aa6d9c0af103901b614d852100da182c237846d00a2378a14dcdb300da0a6c5c34de3862e00326f0c37906d1377e2668034962f2c5c56a4cb9806632e26eec04f011d36ce6d98b870222365e6e48d969bb30b340f14db39bb20b3c03684730537031c14d8db29bb337641678dd105e60b3c44980349bb731643234dd980da37626e4c04b1b913766177802f00660b3c23684e306f2) (ReplayFast.packedGroup 6 0x134c5c941518ad605446ca8d92914b0b4c444c86510ab35f440045fb84760a9c105885e888308f4554415190d615ac515815110ce18246f580cf075a0b4c4a24151895605421d6c0c7115a2f9c15084751a3a03cc1d784a886ef347462d43679112003219fccf702cd0cc62dd86ac859f3224067421d97ce34720b8c14f027308bc0b88138832b0e4c01a415f804a33920abca970ab5033e28385090019026603685630132055c24a80cf08ee0c8c1b383790876386a0abc099066211dc2fd855f00db033c0ab8099066201b45d2857b08ee0c8c19f406d82ae02641bc836708ee0c8c0368e0f1c3501b60ab8331059e0264067885509360de41b38477064601b42208e1a80db055c19882cf0132033c42a8475113a0ddc1b3806d058e03140af857d094a0f9c01a821d0329057e0ab8331059e0264067885508ea031444e82c706ee0d9c03685790c8617b40af83ac90ab055c19880cf19a9156e45b818a866337bc1988e60862b174433342979bd621aa0abc0990ab6055c24a8477064637da0abc5750132125423b832302ae0cec42a415f835e385a0abc55b17c1033e0ab809908d20ee4036815f099e133426880cf0af600d46dd8297117e227214bc4a901e6229212dc80310de214c40b87ed02b209c4469415f82ae026423b806d06460c540af84950cd227142b7857b067d057e036815702be026423483b908ee0c8c14b84a901e6096c2b18851149a34d428a878311521a4c3e488a51bf6376214bc315013234740368469052e0cbc4ce455b866a39d218ac157013211dc1918315092a096c2bd8563067f29344288827106e0fdc6d08a42862b057c0ab8099077201b412d84df019e0cfc254800b0af600840da8c611bb5033e04c8d1d065e0264234806d019d096e2b78156819f033c12d415f8aea055e46084cf02be36342ad8319062a219c0ab84ab0c1e1ebc477886b0c9a16b45b141578956055a4e2c4d309aa34dc01a48c18132273423b83231c3522de0ff88c08ab7156c2af8be08ab7219c2ad806d013211a444e88b71b1a22fc2558e27138a156c2b6806d013211a444e88b71b1a36cc45fc2c7117d22de4e280990ab622744e6846908ee01b445b49c58132156c44e84d309aa19ac1bb80350b8e271245bc4ab06460a5c433860f0f5e23bc712883f192620ba2adc9cd02be02642558477064622dc68584cf0bf60c644358a2b02ae156c6e748b781320ee44e684a901e611a40368323197a133c6c4855f0af2229445b4d89997a133c0af89cd063212ac2b68a2b1c3236ca65ecd89139b026424a84771c01220649b87f08bf734d4434888110cd14762348d1d052f08d45f3415f813201b412d83b902be0cfc6fa89cc82bf11a468e80cf819e2f9c11e800c819f08ec0d882a68133026400483170632057c067846c82bf191c2398b890c160a5c62c40cf997a0264067832302be14742678331065e15ec2b185fa8a3b057c65e80cf0646371c2bd8563095621ac28e819e9bb7371c43485631b95363626684d1006933061f285d28a3b34d43ea877f10a214744004cbd8aea033e04c8317019e11b2535c69510d21fac5358e1f157108ce1428260819f026418b800902be033c2398b891bb5055e435815190ce250c0cf40cf8132385426780cf197a0cbc6c640cf9c2a026418b84cf02be002423987bf019e0c141918331065e157c2bc8a4d1bfa377c660881b10e620b4403883d1c06055c0a88279090e1a8433c823310f933065358cc09c2b057c70a4e199c4e2064439882b091233ca70ac4ab1c5221aa6f9c1590fed37b6038860f1a531ee436885f1904e26c43f543ad875a17c265ec323066a342a460c1f903c50eb670a829e832b06bc0ca81e282bf386404cc25b00da0eb404c88ad08da37cc4608def059e0de420f8a2b197a31a204cc3ad02be096c0368b61190211cc14b80990c82186c305800d028e097a04cc25b075a2d842398297017e32040368e7b139a182c0a38099156a0cfa04cc379083e02646344a658cda29921d6c25b00da37b46f983ad047634a26f6cb611bda08ec14f8daf829228aa290c0bf05a1057e0af8e770a422f86191857917c132f60a3809882bf096c0368e770a4239f465e815f16c211cc05f8b891b2612ac11d832310d239246d782a9053e06c40d98027006a0cdc73f4e498f8223bc435819f9bd619320afc23b075a06c414f82c703b60a6c2be815f06f62934191860b028e067a65eccbd04b639f40368e81136a392405f823b1a2e171c0d9829f05a2087c6ff4e8180da38b265ec25b1c92031473e823b0a4239dc036857d06f20d9c7078e2d09a6390a290c25b0a4232f473e4e7f899a342a1d6c46d08de0eb405f80269cfb096c6f98e7b96c237b273cc0c5054d270628689c09cef096c5c380c71b1e003273acdef04b506560ca820a9c230564403419f833e09a47084e5d9cba20a2738c865191e20026ffc18304153306433880104f233026fecddf0a32322c6fe882b091221ca6efc857106636d46ff485f818a00d212dc25b1cc239c46ef86410c8e1864537885f067d39c612d856304b615d473844df8066137a739ce35083d39c612d857b133a39846e64e67847e2042732ce3718f1398e73388089c8338d45c38a4b1b7300c46e44db19b72209a4cec25b133a158c6d8499d84b619a45ad86410c86)) (q (ReplayFast.packedGroup 6 0x266a2f6c3af08e90e9653e897e837714240dd42c5913a1674639415182a2219a0f4c2e91821054650e85ed0af207a400d89850f621c2c47c892d02a229342eb885110b6209c4008837126605641fb89c30c5a32344718aed113a0c9c0de83a482a3133c0a841e9803617b44cc857913ca10244c287b10f5e1d640f484ab058907a600d81e914390876234821c8bdb006c335899f003617b426784ab0cd6102430787b10f5e1d642bc82c584de24b4526885110b621a440088371b462da44a681590622162c16245ed803617b44538a1c94fb379c4344a1d8af2183c3d8870b102a28744284a218ed61fda50ec80102b2269a0a8c15106de22dc61585c7143927a65fb89a693cb133c61589e5088a384a4f2c4cf022a0dba4cfc60f0f6224ce4878932930711dc30787b1121e3962499c86911d711ec41348df855609bc1168d8483e711bc6e4842283d30ba46154151899e198209cc7890f3a16cc64c81e90bc1006e435815110a2006c43340db8c0a2d9202cc4f9119e1c8428a401b90b6054409c857d00b2036c2bf818d10ca07cc204801b0c1d1cc620f87c30839006e3d887b70f721cc449687890da2006c3f58cdd12a609d4093805d060e025c19580130d3f1a7c39a41f38c1e063439881f30916209a461c245083d1f0e1228b868e6316bc3d887b7125a1e743c488cf19ba17844fa894b02a6056c0f486a918f5036e06d81391b2604e402c80db08ee125442d81f390ca183c3d8870b0f6e1ebc3c488ef12a61fac413827500be267c62983fb177e1ce40f9463f893234c432145df818e003202cc05910cd0a6e5bc872080b3216c09c86750bbe0aa40a8857d10ca37ac00a80db0e6215fc31f81e114fe0b2c01388c30776320420a837702a6056c4c2826f0f621edc3d787bb0536237c47588f90f1223bc34a844d183e254c41b83c3104e315c02c4731827219d42ef80db1bd626143d788ef1432190424c87308f0b114c20e47319a6220522efc85b02a204e42be886501b619d4321857f1bd600543228477092a22740de89850f5e1ee414d88ef0ee611344138837096e1e1462b8b790caa0b6c56345198932190220ac4f913050a6e2d787b10f6e24b43ce87890bbe0fa427c85af00da24ca06dc0db027221c40a8885910ee16043e1829a8397090c28c40db8272054414d81cb01b6214c42785af13d216bc42b860f0f621edc3d7890f0f3a23bc2c4864f05b61644160c58703e3123431840db81b6217443081f10c1e16043d887af121e23bc39886310c9a2ff4328848d091e16dc61941f190c2183c2c087b10f6e243c3ce87310c62139424685df0b6e164206dc0db10de16bc4c287b70f5e1e2447789530682279432640db84de18443d887b70f5e248c602890f082a1e2447780db12ba1cc455281f11865072e09c81510536072c42b8a7d1045072e0a8813905360b0439981cb10d10b0642e884f10c2209472d8a208397183c3d887af180a23bc4ae890f09f2193432885af0b7621bc0e582c096e321bc5b8881a8e93266c3f84733905208fc41642c5858a1cca33dc6a10d461ab43a481230cf5321e0b788de827304e4435420184020a82524c78113d506be0d7829e933312544cc8641125629240738d80920f24b438589070e8918ce4ee8caa86630aac13782fa85bf08b440641cb8b1a260c0e58632856f12ec25e82b705be1a84198864e827315e409c886698431d2461043ad847a0eb2610c88307de048c2784bdf97be1842602c7b10f6e1ebc48784150f1223bc39881f10b2127962558cb91b55035e23b889d082613bc27681bd01ad0b7e15b82de8583243c20a82c08f1f1ee43b987b1125a04ac1d084f5073a337233dc3ef09e9164625d84bd11062a94351417382e616ec64c4415921e24b42c58c0519b90f360578810869316ec187c2db0c9d01b619189e500d90b061608c3283e70f34214830f069104e60a88a4d0bae04e4316885110b620044e1815904e615fc30880990f621c2c64381f3104d0e9613985910f1a1e3c3548061167a19ec12541f382b209cc30887b1125a146419389c3074a1edc3c4869103e61eec34a87af11de1c2c61085b9082a0b7465e441584e61ab43c685910032348c1188414997b073c2c8878d0f1e1ab435480fb05760bf2610c15904e618443d8892d0a320c9c3db87890d2207cc13986110f6e1e245b785370a721ebc47787b1125e193c1e6810717a62d3c1fd8c20990f1254211864700aa321a5afc42308a6091209cc86902a2293409c840910a2216c40089c304e616342c586110f621ebc496890f0eb2368c5af8837096e2a9400f831118fb1cd41954b5f84e618443db87890f721dcc3d788ef0f62243c49689c30b1616342eb8cbd0b722a945af801f01f612f43a58c7c997b24bc29b8341095632e209cca4d10a2216c400882704e6270c0ac86110b1a162c3d887b70f5e24b4487870b0d221e246d1879303e60c9c1398489154a0e2c35486a50dfe1a040d5813896bf16e45af4cb9888a10ea644c08b069e00325d2c86513a220020a8c86b0ae62e940a88c3f103101fe03f800c97c313fc29b436f88860dbc21e4ba582a215ac40a860f1bd60b6465c4aa9817a11ba521c2b3045a0a2a4e6c0af10251496292806c938b37ac327415182a2147c515499d9a3a11ba4a2c395190123066f888ac916f) (ReplayFast.packedGroup 6 0x1bc4406480595f2006c4024af988ee1bbc22b8af9101a1bc440e4af988ee1bbc1b784f913c9285e3f989e9845a2cfa4f2c22d114a2792444c88913d2206c4cd87c70ea230dc59b87de93d309fc057488990162fe414188888ddf1bbc40549559336255461b49e5907a36ac34687f0914b266c3e386b507ee3112342c81310c2218c72787e90d0a266a444c82d105e1f844cd8c2317651e66406880b0de31f7c25b868c8ddf20b4417881f096e33ca30cc81310c22294431411d905a20bc3fb881f11121f82036c3bd076a17fa00dc01b00da04745ad84950c32107c720841c8ddb19a453d411d803615bc08e469d901a207c19287e2823b0474036801b148219a434e8665199a0f7c23684990a4637e2371c803102e0aac135822d142d148e4f685228d8f370c41443938726265234ec06d0036047452086690cca0824343c8bb1add148e004857d08e9047600d856f023910a634a8e30823b006c2bd811c86df204442c88230fce0b64192411d8852006c036852306de112c0dd843b06360f6c08e4523879a27342eb84f917f202bc6d9880d1b6e1fd467485af096e08645138345068e1a1c34e82a90c8e15fc291879913d51a7610c826b096e16bc363848b090e1a72363c21904d612dc2d784f91cda2594194869d8d3a23d4498858518691a76118822f0c9a1a043ea86a50b0a2f8a343c26b096e11dc44e8e6d0d1a25940de83290d4a1a74363801103221bc437788f911de1d644508c5700f20aba214c01b0af6006c2ba8b1682ef13e457c411d872a008c24c8e568157209c157883680db216c00d856f00da27944f4406d80361b8c2bd806d1036201c42b8d35181501b6371801b174201b44298811056608b42bd87fd08a230fc3e387cd04d60864386869504920c0c3b28055023a1f9c3bc842106f602aa036c01b0dc62e84228857b180a160403687f517ca1f1c447406d8036160427c857b08a210243d18c530f8e1f243bf8787027224740368515083a11dc11689eb02a61ad420084030d0e0014376873502ee0cac29d839d08520a42602c817100605641358c0b180a234a61fc81113361e8c602c4770afe026420e4ba193d2006c371870f13cb006c1b7844b0116023421d8353069e337c01a800d0c360bbc5ac470f8af6279440d886f10ae20b4403883d1c2213e41fb822d0ed609ac10c82ab0e1e1c2438589310d221e243ac872505ae0b540c888d90eca2e824f2c57b180a214c41188110ffa20cc6da899b055a08b41fb826b0f8e1f3435a8ae10eba1a5402d8b2b07520b544f24c058af62e946028581187e39443fa8be5196530fe2c0857b0f461f1c61f8c53845a331a61fc4f907ee08b435a4c05902e200c72e815904d6234a5d2c8291cd2202a4f4c01b0af627a245ecb171b7a22f461f8e6310b12c5e72a887094fb21bc2d78876946b21dc519c7f11c420c92499c9330fe1285e41c88290eaa1fb24f4c6e31b9925ee0748a3292bf257c31848bd903a399c40b48a59b4e33ca444c4b7162d1e5e09d800c8dc715d400d4525892a29ea0f9c66103e6199228cc59f0a31006e00d886683e7270c66641bb88da341c23a41a991a21c8a0a0c2110b661e5a00dc1510352282c00d81bb08da0f7c66281f3028229ec32d846f0dc614942d689850f6e1e7453e857f1749148e40b89d10fe9089e04385f0837707cc0a08525113a16844c287b10e1606ec297814d134e20520ddc6e303e605440a08525035222742d089850f761a5429181bb0412081c51a41bb8a12089c0c581bb146a0aa4452471984320cc237bc80b13621f7a371c573028115f61ef83948a3f245c323852f0513077416541a9835207cc2be846f003605440a0846d16d22fdc333819505a60b8445e860b0a3e191c62c804f18f209a430b87bb0d2a147c44486468353006c2be846f035205020f3c12b0fd506a60c680ad0a22199c169860f12f61ec440a87190e4e1c2c116826f0556269c19881c7051204cc0f3815d03521bdc371457d82a207cc00d81410a4a15f444e85a109362da45fb8661006a089c31e839303760b8450b457d913a168429281650cc2199c31e82d31c3a06ec106897b102a1c9c198414182a20504505857d03e627a4237846d07be33342e88c531bba392c6028a3298a7388c3758c5293d307cc23b849518f6386c30787b10e1623e440a8851104e27a441b4c7b892a314e1b78c33810e37b2608c82913621fb20a0c15103e6006c0a0846f16d227b462c80c9180b29fc323414183e6006c0a086390cc1050600d814117ef0bbc3334141803605045dfc03516d30bc4333414183e6126c0a08393806200241c980c908e905060f988150036199c16986610c7a2274170860b0a1e05240a081e3041a183c3dd869506612d7e5af841c96cb084428147c590ca1f144004a7d946a182c2978237146600840b34a358c12141c284879091130aa44444a1d87c60f7c190800c941700c401785d093870f8c68441f383e6267a4bfc04f146a11d41d7846e83e7270c0a88a0b0ba200bc0f9897e9417270c30787b110d2243c1ef8a0b08d907ce292898303e5279627f85010cfa2214512842a837714bc0dd81e293870544523801a92ff006c4bf86650cc208246b783df08ea11b44f68cfc8217042c08a80a892ff054433b4933905a268c41e41518ad60542471c8251cb6))) (q (q (ReplayFast.packedGroup 6 0x18420948cf8b0a056c46740cd800e03320eac11903a9011e1188046852f175c14b4a538472340a519c26d170128961368b7c8f9f115c3e740cd9a56033250ec5111b59285e24a8b5e93eb00bc6ee41d5805e07524b2c48b12c927a620d8e40939b11e467647fb845a1fea023c3fd008d0a5e299829682e314040b849ad8a0a3402139c2731679259e0c489ac9243078463a41758d461a8444181750cf12016116848905fd1e664fa832c8eab0b5c09189208e0f14c429689170a0e142424d8aa900191a7609184e91009195625c85f1824613ba0bac5b302ea14e228fc5b3183e14e21ecc5b111050e4e16d85bb0ca90d9e007886685ff2fcc4cd41958d8e205a007c00f0036259a007c39307b2003c3aa807110d637ac70f864f0faa1b3c2f8400f902a1e6400782d90d39003e1ec800f0f320e4c30c82ff0e0e006c3f589cd09ee2edc057827f08de11b430582371bc614a428f83670b3e02ec1ca808f032a05f413282d31baa1f6c34a8bb0939b387c6ea87d307ee2c323ccc39307b2273217fc707001e0f6417f846f08da1d2c0108ce10eab112c21e42ff8726003c526870707b236ec4e68deb04fe11bc23689ed0e96008467080c902220984115881505fe18623a5c74b0c8e039c165474b8762169a383c70719621c1c3aa800f0c72227423b83d90726006c3cc874b02c62796225843d191210ea3ccc9cd1bd61e644e68619045a02bc0b2852b09ee0bfa4e6c82f117a2072383c01b0e0e259e140871c8e0f0e4c6dd839308ee0f6400d827f0c4e112c3838619117a37ac526891d845a0bfe16c8a1905fe1a72363c2d90d8d22f641f87f3042e21c23a5c52b0a0e112c21e843b06a61d2a3aac3930036188c13f8dba8e0f202c4068db7103a1f7c25b874e87b3003c337801b0c421bb452983d88ddb19bc36185950c8222740ee81db14b60dd42ff43d98726003c337801b0c4609a45808a6307b211dc24c849b113a24ac32182a903b617dc55885d50a4600bc1048207011e099c11580af101620343aa87de87b319bc53d4393801e19a43328a4105e2231c00d86231a8e2c0431088bd08960b4c66683d907020c8c1c986c30dda0aa423b869d0e0e202c6db87df134230a455c47078cd2188c1348827045a1c1a1c9ca4107be11b424d8392917b003c52086690cca082445b8d6e9113213c444881b146620b2444c889104d1d2e0dd897f14960e54067874a909f213c4174889909e12244cd8a6b0f99213e43b8a1710391de659f87ec8e970ec42944733877214a2383cbeb0fd518ae141862a801f003c4344217855608b41fb812b00be09b4192879515c20b5c16a87090e221c2c3ac87730e4a29c41818883042e2d72378c80b1ca2203440e84b70ddf1a3465887de8dc3186424489cd1335186640f882f091f1f8416c814197662cbc4a3400f8282202c728800f196225543ef42438ea2301a0a0c00f104e32c41568de90f8e1c34156822d0f2a1faa09fc283038100ae1a083e906f9003e2478141105a003c437881b16da0aac11682690256017c124870b04fe1c946478806801f0504015848f0036189c22b87f110360aac116886f105a006c192805f025609b416982490cce1c4438586d10e4a26c404b830300e2003c106821904c209944038609027e08e40be8cd5143a17420a0c48f0282006c66a8cd90486186422586859a8e0e1a121c2691026217442782430f420a0c3ff46198c3209a42448685102220cc156822d0eaa1de2342c619050213e424482bd0c6a1f1c3a88c370fbe08b44524619904609fc5d241418036278c0a04243902620944f487e88283006c0a08813104a08b459f871d0fd10506247801b0282090c30184f9167e1c743f34243891e006c0a0848913361f1c3a8877f0c32181411688171022247412184128283202c411881f10520ab427c888f045a05043e387cb0f9a1c743bf870d0d6a1dcc34a87e1123a1004201826d15720ac4095815b02a619f41d48ac7144a13ca30cc4890e3a2292247c02b0cda199445b88c50b8e35ba1b7c8eb0f8e36c435a402b80561864342836f091d1a1613f88bc8c3300ac339801b0c450bfe5bd87d4856f1ccc411402b80560bfc15b836f84d2397c59b8684856f00ac15b881b105a21dc7108dbd064a0a0c3f842b785fe00ac37882b70912222215bc2b7105d0bfe01586f10bae123c1b782ff091209fc05780dc805700ac00d89e2856f202c411822d05b211bc0568967178a1c5c370858b0b1a1f4c3e682b715a900ae015848f9cbe1862015c02b06df206c416885710ee20f46d584f9023b0fdc56a8b0d0fa500ae2eb801b023a00ac31342ff823a202c40f822d055a0b644a387d30e2e2e2a08ec81d105e21644de822d0912266c27c8bf2805700ac244845706de13e44f280dc8057202c411881f0dde0ab425b848f091a33d42c6801f0e961aa4383882f113612dc56a87db0d2a1f643b982d908ae04743f0818d025613cc17f83ef0056086a4e6ce4d0f811bc6378801b08ee21844cd87c70ea2186441289cd19b62be62278cac881b08b44cd82ad19d61f1c3bf870d0a36103412646f18de211dc00d8af91112189a57cc44b0de10376377880d103a206c6db8811096e03744cd864d128e1f1c2dd82dd0ea21d7444a88a1100b221421546f195f211dc377801b100a189c13f80af1b66) (ReplayFast.packedGroup 6 0x1a7e4d186f5012e121c185869d80261a7c19643b78f0e1d743f9869d055d04fe30680d70056146441388a50a2204fc4038cb10f0e2dbc36787510fe224cc72389b1090e0c2c1db413f8d9e04fc45ec7f1136201c411a82e904fe0982452c6c70056209c3a88489114203f461b8511114a161c658878706161f7445bcb6f16250c2e1a2830b0a6d229630680d70f0e1df613f8cb7145605bc5dc46c7805632c4413875d0ea21b1c3be87870d9e00ac288879510d21bb43f68dbf1822369440189a300e60c445b7848716251b1e0158cb10c1a035c01588270a321b3c363886f0fe2299433689b1116e01c401a82e9018a19fa3bec02b1962209c3be802b0c1a035c45286ed0ea21e5443448a58f0e1b3c608869d945601c427b869c8f2b122461b87950fe51df6413802b0c1a035c28c877c9137135417686648efb04fc36388a510dd1b1e3a886c3986e1faa34ec9a91135146633486c30a3234c22c3c58707da12344af402b805621421fec21904d625941fb870d0eba1e1c5b7864d0fae1f643ed879d0ee61a542f185e118d6164c0e78c9d15fe0b6c118869c824f049c277402b906e00ac42d405989ee28aa015c02b104e016430680d70efa22f425b85af12ca1b1c3c3894b02de1d74157807112e20ff43ee82350502098a4b8c26b043225c245ec80904d6086445e897182b20fdc3bf87510de61c345c880e114e2064402f8c9a8efb209c01580590efa22f248ec2e7118123864d88bc90e0922f614b886b096e2594363477d831a183406b875d0ef21df415785af00e21e1c64c816f113708d44e4477d87fa1fca015c02b10c904e63be89ea80b3214402c860d01ae19a431f857f005604e227ac9dd176d04e609c883687fb1d44367870d146504e641388bd0e4e1dc43cd886510b619a41fe813909ea13ac23b864505521d4e400826b1ce104e64b6813889eb1794400413991c21d4c4548139119e1fac095889b09e923864d187ea917b1dfc3a886cf0e1a216c33489eb0a2e28cc587489b825619542778ac709560aec62786648c7f18fc3204795933625c44d9405990d22144015882700b2397c42e82bd0b0218dc3e3875119b6115c14086270af62bf202cc8650b0201643e38ca080b316043bf89eb0ea230dc02c87f90fc61de622b857b1959016624487510efe0fdc24588a100b11b1e27c83f7144e0d1c3b8879b0faa31ac1c98c570d5a2ddc35040598b020162015c60d01ae00ac162c66f058a31c233fc23504c2333c133402b90d2209c015889b13361f1c3a88c370e221f8a015c8270d8e1de41fb867f1b5236d43a7899b0fce1f1c3e587510eba1dcc07e842b09da0c8c2ba8457005519fe1fb85d70f2a397c4cd87c70f821d4444a88ef123622844a382db0cfd1e5625b848907ee266c3e387c10f961d443ae889511de1dcc450839309da1a742774779905e12244cd87c70ea230dc3f9871185021bbe22b88e08d8f183406b8a650cda22dc68a86c68cff12dc24483f713361f1c3e587510ee62bb407e867f18411b8601780c508de11d41d78ab702be0a941ca800b03691b1e3368a650c57374c33242b7856e20ba30cc3db08d90ff6334851681af035c43343cd8aee18aa1b3c7950fe50ad63ca87e681af0d9c06b82b510b50ede196807316210ad640a8837056a0f3405783b70dde22f43888194879b0ad427c83fd0dda19bc53183cc87fb0edc05786ef0dc228d21dbc80b015e1bbc30c42b5904e29ec15a8837102a27bc3348a3d14990ad653d882709aa134c25582b5101a0edc40d42b58d8e180c01a83fd03ca311428084ff09f2180c3bc848913f20a440918129056a2b1a06bc0d710b51c7617780dc8e1f268c3f946c78502115c658870f0c4d037633685c70cc5035e40a836701ae209c06e80af0d8e1bbe22b80150af62b2c2718117021a2a4a363c8bd0d8e16bc48e40dd81ae0374658811d05021c3c38e40dd86ce037406b8827045a0ff433486ef0d860aa44f787e3025609b43ca870b0a2e1c946f049ef8e222192377c8370cd2145c3778711842e1faa377c85310061b8c5778c0a87fb20f443782170fe10476334896c81af20541b383fd01ba12ac06b80af0aee1bbc08e866f1601047641e811d10ed1bbe3778a348de319bc53140d786ce0ff406e84d309aa19b406b85690dda188c14086f081af0d9c06e83fd081a035a349c2ef18a1035e33684d509a612ac378822d0556035c01a87e318a20b4c51240d78cda229442883f70bae23d438487110eb21a4c3b9842b068e27bc57680d693df19042bf8c0b100123d6155822d0f2a1dac3ee48a58cda298a378c22d0fe200d41558a250b8e27ba1fec0dd105a0ff437746ed8cde15a437686208ddf19bc53180ae87fb0ff42b486ed147d0ff6255882307fa10362ba8457147d0ff633782ab045a1f84136812b14c61fdc47a876b0afe1c44320829b8ee62a3a06ec0dd053620341dbc80b0c5a39442558965057a1bbc67188110c6a1f1c3bf87511142016214dc0dd0956209c4528cb1045a18b44028dc107ee0ff444d8d9710661f2c2c0840d140a1dcc14d436f876e0fd206ec62d0bae0dbc7288a7b0de2037253dc4d309aa19b452f8034914b08b4316880507ee226c452436f845a0dba15ac2b50f8e1d4400e83f711422c4c208448b80c2122c2094a7195da233c3518b5d14d7)) (q (ReplayFast.packedGroup 6 0x10fc313809d002d01be3be800f145614342858609075a174c1f0800d006a138c06384390402014c07783fd00dd174e0078a2b0a0a143428583ad0ba600cc1eb83e5001a23044ca875e8ba71b3c49c85d30aa11b3e36780350aa20034471c1ff0d991b3e66082030d9d2386017800d047a04fa3cdc99700691c3e501864c8ddb0f841f2854a827f04fc153469983fa07e42a64441905e1c3c41f43ad801e1a6416283ad0a1a2f5c06388ad0bda11d40af8033071e11022f6c0c70bda22b21d6c00f0d3215743cd86ed07590d0e1a18678917b2adc23748b780462ad23cdc00f0d3215741d685c10dea152c23a835b0bbd0eb634c83ad001e157417388a48953057c220c4a9036a03cc22046998d3228ac007850d0a160034063847507b60f7c66b8505115a26542b1875f8aa2060468741b183620a9234cc6990f361d7c06385ed8bda28323c5c37103451a6634c877d8ac6003a34cc77d075a003c452878b018a1a6423a831b1be922963a68939118e15322e9c2090ba5221e1aa8d0e8fe30d6c443479b97ae003a1d6c00f14561824285850d001a031c1d688ad17ce2272376c1870dd91e565eb8a2a8f17153c2a582070ba51df60078a2b0ebe12645068bd68ebf003c4568bd68eaf15340c281431cf200d23a9c27f15751d362a78cc50a951bd61ef83db0a951bb62a683e30a9d1b862828a2a8bb709fc2ed4521847617ec14f82a703b6148228cc519053d04e6430885710de04e440346cf801a1b3611e89608d8f099c62682a683a308940e881db053d1b0e0ef816a8d3f004c29483b1004d1a763f487ed047e1f9a34dc0fb05f9004e29681df0a51003e0098097099e003c2258e0f087a0d4c1a78cdf0cd219b466c869b006a0bac54583ad198a003411d8d9919aa112c1fe85e1196e005c30d8b828d37282c458469980621b8231bc6690c670ba4332460d877a16a21fec08705020ff45a141a5844205f40d245d991c621821d5c57715f1025e04b860c8403080415240978026112c04b85750c4e0b1411a8a2b1a8e17640d4863306a60d3c0068d6102920a7c31b8ab7087211b466a839507562e0a2ecc2350a0e142400685d913c918fe2ff85f503fa0892314c48912a90ece1c2838307660fd204bc0970c1b36ec00985978896178204bc0130896025a272c1b505450dfe13f8a84845311d4677846e812f025c33984a500262b6c15b837f045212ac4358d351bd621a42448a00845308d421d843d13ca0d4c0468d61006a06cc0c1829f0452082a1bfc27f0c51025e2cb80130c66112c2728597094a004c11a8a2b0bc218346c682e50c6e10e443580131b1a133400b8a2b012e06a430d863f06de0dfc1dd8c828c6f2b240a3826683530e0c18c8cca812f0b9411a8a4d012e05bc0ff829f055237ac42d81e70a7206a43a9460d945608d421d831d001a051c0a483531ac217ec14f822983b608a22f0c27f150d176e11a82e519a5139627280128b2f165c22580128b2f28ac28485070c12004c00680c70b2e176626684d1006a031c272808b05ca014c15080ef00dd16c636689b08b2f10ec21e897f07b611d228cc1e105a1139611a8b3705022d0c2668d6087fb24e413143b7866614a219cc6370f9a1a54185c1e71ce10c060a3860a856f0adc41242af8b2e0ce20c8c023004216a20abccb10fc5004e41b801310b500ae1178b128027183406b802b0026055c2d68827032221a415788a709a6135401a8a6510c90abe30680d709120fdc1808751186e2284180875d0b6216cc2d6830b055e10ba185c2bd1422048c32a81050ede1ddc48786950bb62822180c5ad0ee21f1c50485d909da0abe25588a683930ae45634191904e004c0c8886b0b7216ec25b848913361a343e387cb0ea21d743b988a1055e195450841918c1a035c015801310d2055e376851902ae37ac43841578a320a5a09fcbe70369004e0158157002604fc3e3879b0e4e209c30680d708f614644038cb10ade0ba43f8819110de19b433284d503d1064610c89d10eca15fc15488ab038a031c3b080cf0a55055e413813f02ae1f543e389b308f621da0abc013027e209c015860d01ae06443cd87271962072425b88090fe60c044e882190eca08d4169857f05520a8414f8647189a1d8444e815704cd07263cd87710e4e25943f5826d0256238434684f316ce01d423b83eb18c631242f041918dda2192098c27f1579004e30680d70056209c09f879b1962004a04bc23504bd004e0c6830b0fd6017c136812b03221d343ab88d10da61c4c0aa89b1012e01cc00986990cf214041178539026227820c8c7eb025609b402f818d0a2206443af87630f121b4c34f41918f2a0634288819100be09b409589a30dea11dc24383b707fa1e2c368809700261a7434d831116ba13940e48da487fb08d413f8a2b09ee14e40b7825f019e0b9448e43b78dda21a20c8c1910fe10c2e185874d11a21df2185c5190efa1e2c36886c3117906463f982af046a09fc515807104c2141c28482e505ce003446080c7093601bc029413f904e1b1c09f802b076e14441858cb107f905561a28be080231a64350801102aa0642185c7510f0e1b3c02f826d0256268c4d886f5012e121c039830b116e1a721fec7510f2a1fcc3ee84b707f90ede30680d70056209c09f8cb1031a1e1c36787510a220edc02f826d0256) (ReplayFast.packedGroup 6 0x125404a806b05d23552107c09508da22b423780bf18b638ec453409580d6219c107809504f712544c1420f812a05a6174851c812b05a419d8b9908a602541078869102a1fac11682b304ea3612107c1691a2e0254035867706760bac10782030cc502560b4833b0dd21354269803502d2360c32e833b041e108c02a8b9908a607fc13d87eb130a079c3dc86d1012a01c451d420f8d9a1d7a0b4c06b02d2219a090c121158d05a626a84d3006a05a432c865f114a204c28e820e914b05a410186591026197c45286cd041d22960b485cb149a196440988a5064625f469a8ca4914b05a432c8813041e05a4101865f0ebf10742118453048a1d7a409c4950c82191440981e10b4d05a60b4849508ee38223dfcbd706ed05a626a84d302d200d21d1c3a3073a13b21bbc351064105a61bb87bf1a4a05a45c38051099e313403582ef04c227d4142416980d6002400384d3084638d4026839507622294395867702d1229653786468f7f0ddc26a88a506460cbc4f48b87001a107c3df8c5906ca29fc4e08647149a2e8a452c06b0846316c0778a7f0c8e0bbc71f489b804631721bbc4d509a60ddc01a47fb8cee34423d1cbd70c150dde035837705d638fa1bbc7a305d6191c69882c705920cdc1bb87fb1806001c11e86cd1c6e35da0d0c56703411e8e2d18a7f05d6135426987fb10260e546988c810f460032409c3370762285c23947fb80120cbc1bb8a17117d1fc608886668d13099c0b7894e851b0a343448ab883e719dc0f9429385d208d44538be70b8e171442f4145828a18bc17d4139852604e20b1c50902c614aa3d1c23b006a06cc6eb829e8efb29fc5e1476790ce1ba646f88148d8f2fbc322469f9762206a342c0c30451064628286f5149614a40c8869e8c3719942df86768ab7219c14ec29d12f9146e2e58a46853b1c2c487899b053a215a254c7a3102225343fa44938cd62662107cd350c1e1ec44878e3c828b243c38b888d027326ac40d406b80d61dd42b181450272172468f82550ccd04e60a2806b0ac635043ba8493065e08a409c80c31a7600d209cc4510ac604e42ad414580d611442b186210cd23504107877509a61964249832f095200342868d8b028a1532254c4510ac61dd4555849313d2107c23b8323095609a45db8d45050213dc12d8d3510d2266c3e387cd0efe1a5428d82ad0c3608641818c7f0951186e3ee85ed825627e228dc81119d2146a249c451083a124c1fa8684841f114403585631a82363c10785ed0b92229a2f6c5ed0ab7156c197800c8ab71074249800d07ea0d441be420f80d6363c22885630c42134c26a865d006a137c11e80c7043a083a29dc1bb072a08a40118ce08133186c04c8bed0b45148e0bf855089fb04a417e44a982561f9a19cc66d16410bfe2df88c483c70bbc715416985de34da09cc2371b1501ae0f186690cda01ac2678b37088e23340468cff13ca35146b88035174e2a2c5ac82031a6a16b42918bbd04d2071409c847705520ce2035c1e30cda05a403542cd8be61f9c3b287fc82d311443b3856f0676351c66184a880d7351422881e30cda19a469a8169050201ac191832f059a27a420f847704b60bfc430880710ae302c40d42ff949a31fc42842cd85d228ac11a850f0292051c363425f989a099a0b4c1e30cda19a42d18d4508a2189c04c841d0efa134c26a865d08ce00d428e806b02d221a2035c4f508a201aa0b4cd3508a2189c6a285a30132107423b899b102a1f1c3c3870d0efe2d640f28d1d08422934032885102d20b34737800d0ab6314c182825f0c1208ac19082ff0682100c29d84fd13d61ba23bec01b114e28ac65b814718491d5e13587dc8c3f182419040eb825a03ac68d45238c3e0094505852319ce38ec035461f933a3474461452588ea27b467344e580ca1082254c45117820cec682849306c20fd41be41e383c6134c33282e903c6134c292866107be11b423a80ad08ee1994169881510d22f1c69e41e383c635bc68a866483c71c740f141fd9cde204a0f1ca5d163a1d5c305802f0b5a082466281fd040612a42728665099e1ef411a89f104ca0034166826904fe205430f8d350b4604e40b487a303c61f1c3fd88511a3a1dfc02a89af1439187e19a8b490c3e01aa3afcc6905451d5e0178209198a12a433284cf0c12319a272c4950c8a2fb4634842289532edc59689dc871f060413f8cc91505061e037818709aa0bb4062889b0cd20b1411d88bd05410b1606282ed09aa00bc23788bd02be13920c3c06f001e08d41748187058a0024063838f0d9a0a842698d270cd206a20c3c2e90a1a061c6a68cb71cd61532162c06f05d208d400782c50952134c01a8d4f0c3634da162c06f001e0b1426984df00691b3e286823b006a375c2e5875689bf172c00683510f6912a60078557071e2f5c1c7800f00de0eb401a806f001e172400687f1148233521c7c00f00de0eb400380c7115a00d423a85c9071e290425443ad85d623ea1adce3110510b16037800f17ae003416288a511f600d2162c5c906b6152a037c00f075a28ac285850d00de031408c88e080df01bc162800f0aba28ac286850b0c120eb426f84cd17ae00d41728d0c89bf138c26f800d07c20f5c1f280c71182154409f815f0302089460789210bf1174e0c48550835322dc55b8944813b14141ab844b0352))))) (q (q (q (ReplayFast.packedGroup 6 0x1642e380510aaa05a204ac489126d014602c84d300a2265c26f8163012a20544288867164a200204ac9970b8e08840bf814502d6068c1b682ef0a4e02542fc416b8b8e2a640b5820b03be19742fb41638012012417580c7047a31440d4820080b301640c2816310c90616024800f0b96155c0b4c50519f1058e0a8804900b2061c00784cf10a220dc40a81631002085c3bc87ea82c7086411682ab02b209ac3d0893110d20b4c3348d3682a30124413405990ce01644324139846a0542070cb5d0d460e7c2764059899e20dc02c80e10092209c255860f0f5e1d6457184ab0eb21c140f2885b102a09bc1558347045a085c3aa88e700b6284202cc0490956133c30787af0eb21ec40708077104e20dc382805900e2133c41b8049104e0bac09c822b02a3182c06788e304cd04e61fb874480ef0794432860f0f5e1d643d888f9125a209c41b885110b62eec1fb8ae30e0a233c1a38aed068a1a8444c80770d1619e2070c86701c2172c02484cf027206244d641398956209c30787bb0d2a1ebc3ac87b10e1623e40f2883710a220544d383f717762b8c13782ab045a054c0ad8aed0d421a8c1d488e71106016c1a140e182720384433413989aa134c2ac86cf09be08f44ed40e190ca012425584cf0c1e1ebc3ac87b70d221ec438588f9125a172c09c8827090e20dc42883f708560d040708801028b159c29140e184de056410c80e1031e103c0b78e07191504e602484ab099e183c3d7875905d6172c26a84d302721b3c26f86cd03fe15441a0882715c620da09cc5cb05d6198c33b84cf0092386c19181390ace1e8c3058007001214f43c841398c1208f411d800d06a21efc2a9846b072207fc69882a2814b19143be8640812b075c0dc406b913a11a445f404d8012083a024c04d065e0cec0248095092601ac0a880a51c76171c2e2846d037611dc01a855b041e381400682e102f6099a052c15100d602542498049027211dc052828d0ccd029602681390832125c23b815113d20cec024806b012a124c3338e05025a078c0524139809a05444f4809509260cbc19d806b00920144236846f149602b4018803307e233fc0b18c4d05c238b41698139030a05a430787b10f7608cc34a81d9004216ac05e85f9001a0834112817b04c609a40a241d98676382a0b4c33b043e107c13789850f621eec119890f0d2a12a42bf862f187a2b1209cc13910e5058e026815113d2329a0a8c04d009202540a88e3b0b8e171442f847482a30124453404d82a20124035809500a2013424b8d1d02d216940b180130a62141c0ec800d041e17141f885f8841f1a1401a4169841e013468e81bd08ee05a40a88049012a124c2eb806b0522199c2df85c5006a09d42228c6e84eb219c30787b10f7208cc487870b0ee61d244cd8857103620f4430893704ea0b543c784b5056219ea148c169009a11dc107806b012a124c146c2d30466183c40c88730fde266c6118bb084671ec43dd890f0d2a1d244cd869e843f060468f420f809a347424b806b012a014410f85a502c6004c10785070019087e229804d08ee05a40a8804900d60254028849316aa087c01a82f10cce19942df85ef059a156a10fc3f1070e078e00a855a835b0c6c23a4185857a0a343f74169809202540b4804c830706d40e24169852634720a8c095009203962e38bf6809b14bc024c06b012a014407284d309aa00d4024804d012a347410f833b0b8e0bbc27a81890aa2082c1b181d70bf101462af8150809b134c26a80e5006a01245c3804f00a201ac692804c809301ac0728049012a15ac26984d5006a171c255849302d211dc24b8d1d0b4a087c2fc83e903062cec4c24169812a15ac2e38009000e05a421180671c6a16941ca8531004a0fcc6a4816683070a444394049812a134c26a80e5006a012468e821f000e00242e3806b041e13d411c82ef009a157c6a7818911ba38dc142820b08422a643c5404d85de08ca024c0e509a6135401a8423009201340f184f482d3002404a8493018e320411e82eb054222dc1ca40e589aa134c01a80e5065e02542e3800d02d2347410f81ad05de37fa0b4c0e5065e003426781690f7a05f61778183046e099a0b4c0e5065e00345b084531ce602542e384d309260bac0d981830a41039668b84d3012a03942b580cf1a0a14b4157801308a63474211824518d211cc1ca800b02ce134c68e8423048a11cc1ca800b012a05a40dc85c705de149a0b4c2451155039604a80e508ce06140358151099e3474249816910ce087c23b85c7053a0bbc1bb817d0a4e1ef454c81ad03ae03240d1800d0bf218241b6832086ef09f400a81a4830b2f5c0c2416982d20392119c0c9046506161bb8987030a0032072c06b083a316c211845318d203944558766859b00545f4427b859a214a107c45309c905862b9816081930bbc6b9409580d6219c13d833b041e025403580c906f2291c27a8a0b1c76339a1bcc0c904f60cbc107809500d6146c52385c9006a08a429d8e0519f5032613d833b041e025424a846f08da292c3a58031004203244f6827b012a12542368e3b041e27a41b4837906ca154471682d3030209bc30988150f761a544328719100109ee035827b10cd0c6e1ed831b045109ee107827b012a14ba32cca0b0fe114be3c28b1a835f0bac0d7451d8a5e053447f420f841e) (q (ReplayFast.packedGroup 6 0x47e1d184108213120c4cd40c78162047c16b84c300ea031c084428d9872130459a42758b2a26d212ec82f091221da128c439022e1d3211ec4b10e9d057e53f815e834f095412887170e160b4c4d382ab045a05341458249034e01545a5850d029508ee01084a68467079c2774227896233ca10bc8770962212a107c7a91079082e4de801b02a90816241884482ab08140aa881e840b05543d941f393aa1f8a0f1cbe719a20a820efc4470bc107666988df5054106c611d81b08377160c64a41b9829a093a0d4c1590b022f8a093c47f024d068e54f884b08f220b20c8c84107f235b20c2c5650c4505fe37a839482d7045c0b14169869e0d340b1c4dd0036138a0afc3bd094505561fc83f71061053e19d87a6827304e4038881d055608b43f9800f105e0d9c3858725114609b40958871144a0c0c169821904ca06044044139903a0aac3f9826d025608b46ba881d045a0aac09c8aeb105d04e63f985b106cd02ee24a84b1101d01460ac885080931e741f485e4805b0dac2a8401b80a2006c024800f05fe04e40c3802d0aae14140c8860b08da11d44bd80490036003c09c802d0aae0644282805108da11d40af860d01761ccc013402d805a014452c814f0cb604e400d866d005a01240c3800f00a2335466c803102a2055429d8cfb045105562b183510a160e3c687415185c235ac1a88d0e829f00b40288b68805b053c00d8049001e00b4028893d0069053e09c801b0092003c01680510cda158c01a821f19aa3364443413980a2006c334866505e2012400d800f00a219a449e802d0069044636e8430818f1c5c4d5406b9ab6310a00dc01b10cd0166062822880370164028801b018e270c545806b06a623a41678a1e81f316642fc40cf8b8a19da061c5050aaa152a035c04900360164028803100d6031c29283db0185031e028801b00b2012445383e3018730cc474406b803601640168bd906be17244748d1304ba2aca00dc051005a016401a80c701f22a2c332806b003617442f3808d11d210f4067834f06ca08a4170853101861e5c13340cf80b201440168035011a23a41a080f9151601ac02480cf0b5a29341a782e104c209a430987b111da243c2ec406b80a20164016803501f2033c03540f9822a04440d688e8819f01440168059006a2a2c61785d11ace356c4748a8114a635a2063c059005a014401a80c508ea0c6c046890280b30164433406b8c36199a02cc05900d6031c02483a4818f0164434406b809201640168051114e0ba433286770b8a00d416280c5001608a202cc867005a014402c88650d0e30ba02cc837009201ac063885b00a200b400d80cf077e054440a860f0f6223e43dd86950f6e1e24385892d134e09bc155805917760ea40a680f90e0e0c8c70d848709ce319207cc5d7149a147c07c40cf8bae17445df40c7906e0124035802d0bae0144453885b0b5a183c3db878902aa17441df83df046a209c13780cf018e183c3d888f917760fdc3db8789125a293442888cf15da05d4118887c818f182c063847481c3074c0da40cf8c261ee43b9865508ee224a063c0c7019d035e1a380d680d70144514886510ce09bc070806b00a228a402486130f621edc3d787bb11f21c2c3ce87590d2a209c41b8815134e0fdc5dd821707521fac09c880116562d040a782d50a062b1c5c287c4827321e40c080e51a962322072c1811afd0386137804900d600b430987b10e16038401a8815104e20dc428876b042e20043f581811a950386024806b00a2172433382d3102a209c30987bb0d2a0efc3d8870b11f220dc42889a717fe054c11683a9182e2d9419840d7896a2b8a035c051009200b445382e9046a172401a80c5054e04fc0a18a81196e01c4041826910ce34a430b402d809200b4035800e805b219c02880e500a2035c01680e1106e146c0f940e1806600bc02880d701c20bbc5fb8cc514a6339c525806b0036183c3d887b70f721c2c3c486d1102a04e45a687068273216c5fb85ad0092293429b834111d201c411340e1805a20da06bc2eb00a200b401780330092229c11a8cc5196e099c13480710c261ee43688227106d00b602880e500a200b4035803317ee33346aa407791960594013402d80a200b42e388b8805b0124213806b005a035c03b80510036183c3d8870b102a2d340a8803300a21c1c1918a4b1536324a03bc06b0092109c0a8802d01ae216c1fb84270c1e1edc3c48a4d0f5e1d6446c87b111f224b40f280f900ed00b643380511876080c07088650c1e1eec34a82eb050e109c0f2802f0066192425c84b5005a1c7c11a81c505c60a9c1548e4310a903860a883f70c1e1ebc3ac80e105d610bc038813881c305441fb806b00920794526860f0f621edc3d7892d11f21e243ac80e110b6236407cc3f710ca214425c8a7111050386213807681bb335c6b2406b80a234ea02cc22d12ca261413782ab0f621ebc3dc87bb0eaa1bf447c870b0eb21dcc34a82490e0a2b8c02d8347142201e416a86c5182e0382028cd17009201642e38051001e0374336855d040a07ec49a855106d6264a028c04901f20144267806b133e035a07cc69300b101ae43384cf106e261402484ab00b2175c41381e50f621ebc3dc88f90eb21dcc571870500d6122407e84ed09de0e8c1e183ef01f21d1a035c05910d20bac0358c8c80a3) (ReplayFast.packedGroup 6 0x32004c0090195001e00380ca811f001c047437b8fda1f7459587de86ef11e42f843758c9a2b546e8436b8ce62cb219ec9fd10c1094624489a0817b02f400641b987ee246a096c6470a620aa40dc410b88aa189a054c087050208d443d80a906e625ba054c2610152029c0858069025902060408bd6848f256c12342398502113c5a9887b06be094408c82390c120ff2128c5cf04a108e6227887b06be2d4c08c83fd118e08dc11c837684a335a421c8a80813b027412842df9a3a107420f8b87066e1732166c45113f50a4e22882de850735742a8406f801e01bc14189f284a3094449d406f8272006c037888882730b34149801b02710a4e00d829300de205419e801b052601bc70f83698fd60c944134195832a21c219ec293003601bc3bc8dba85bf09fc60642cd8526006c165c06f1b750ac61ae87b485270a4c158428981de0a22149c29313d22baa149c495059a115420e8369170e01a4062812d0526021c1654293892a0b3422a841d06d201a4149885100ca0c8c00d886b005a20dc25b82df149a067c3ea877f0a2a15fc44d8d3285bf0b3422a836900ca1e52166c451092a1cc2165c2810c4e0dec0544293867a245c699425388a2209a0fbcd2f14e61684639404f846a0ba4319866307ca282c2e88d110406071415382c9009e032a0dbc569147d066e135888f057a06a43e3405f9336017c60c419184da1d5a0b9cbb116561f720afc4d7172503fe052815f01fd05b63a88151904e052e3f58b331089046e33483a4822308b435c40ff8c8629bc20740f189622082016c575005903b641f83ff1099027e419880d0ff205dc41a404d9046202c3fb8177104900b6337802d18e21bc46e7804c812f11e4346404d8de219bc0168623009a188422b844b013e09a4638859d0afe066c435801b14be089404b8a4d0235027e33788da80a7014c006402d809a1674337802d0bd6027c33181fb14c6089204fc66f14c603b4026859d113a03fc5698a7302aa00b42f5892b01e203a43378b21183608940fd81f903ee1a642a88c6109ee18242858bd50682014c04f807102220b7c21587630da602bc37b4111822220da07fc6f1005a01342ce8225006600bc0fd80ed1a1a2f5c34c402d8cde188c13f866f0c46066c026802d01fe2954206859d14e619245268269125603a444e89210afe22ac08dc85b02a2046c0a5880a82a3046c408414b82361fd440787df13d61e04599411b845a0b3207fc02d01db01340cd8a4d0cde18842ce8a73113a11dc2bf8b010896046c0768ad302aa052c07f87f90fba1a343fb414b904a1fa4346883481ff2b4c4f5877b0f0623443ac871b0d661dcc0b9822f046207cc215842f110a132c07f84610fc9046e404885910c6292422040ed86f20644411402d809a1674490892b01d219bc31182930c4203c40768a73113a066c2cd844b005a025e52f85bf1452263401a81190cc500b60aa816d15a6136c016809706a20dac1b285fd132635742a18549036e046c0a8814b01130224006409784a6025c55f85510f6a2f5412c8052812f17a46ae8d0f0236320c12c854e805b0b4c12a802d0b5a17a404b83411a1e320c2a74097812e21aa016c02d0bf90a4e11a82a105ce0a9460782551aba05242a640978cae20da026c04d0cde190432180f30c461884149802703b617fc228836b081e006c04b8bad0a9d013633786410c8603cc3108293004e076c2fb8ab108a23214207801b012e35742e18bd7171a0132149c66f01e6009424e83b50c7e0a4c165419b8cde15a42ca83750c46190432180f303b6009c1dc83b514b6066c31f43758b2a15a433785ff0c421904321806d01e6009c1ba81dd14b50946225856306ae1e7c1f2825084130824133412189de0484276440f8c822ce432141678a12059a1f7c50514250f060ea8162877b19a4332866314160ece1f281628223044435c41a784d2069a0d0c1810ac22a0c5b581151992357428681810ac215446908035044206940d0836d0d8617e2194c34f10f504e61d9827f08120ca4007806f13e604e2194c4091512082c569832887673514417432988120ca40078779109a11e420483b2865310244f982f308f221340378138826b13e419383290f0e0fe44a585af12a61ad432681350fa61cb45e7845d008a0f2457442938b2e061c25085170c7a19a4337847715a605543bc82f3077a208414987e0877b2b4c1de83db050e0fbc3ea875113460f043f643ef98be30c4169874f0fda09fc55d85af0fd10a4e09584ef046a0a4a1efc5af18bd0f064b287d50fa61f643a8875d0e5a1dcc4e788a106222f3c22e8c6b0caa13b405a83c10e850f6e3a787e2832306443f343bd8e9e1f921d9c84d07f20bca1d2c93f1bae24fc3328d371599019e033800c82c30cec0b0439f86a20df6197837c84a310fc128843a87231bb43a6438f8fe61f9414687e286f32164258884086ef35a42a9834d12710d9e1ab8442869b046452742ff87fe0bfa1a1c8730e1e21d2190c6271a8e2b2a18dcc3111ae30e217fc4c112d230c210fc2ef05e2087c01a42eb8c9a07d432842e38ae6256216bc27f10010b3610586b30e120ad61558247056a23d46f942b5856a208a162c21904ee063a158c45116150abe283860a8547111c1ab856314720a7656583b285271dbc3b6872d11de3002148c5811521))) (q (q (ReplayFast.packedGroup 6 0x7ee14b886283cb21942b78d350ac621a46f5857b10d6214442d88010036211414887c70efe27aa0d3ca7d10c1069612281e282a30cec2b78451070e0e0c1ea836e828b22d41274125895a2bc461640f5804a167c65f40e3904e0814400826b057a211460e891110ce1f1c3a8819b10a232c40a840898a0e022a037cca3196a38e202fc5b307b1017642288270fd6200413888fc80a3142c04540438b8a18aa00fc7ad028a219c00f87110fd5007e04887ad028a219c2ba805100be209c6a0845110d604ac00f8043024a01bc25584bd096212ec4668cff108a02345de8035057a11dc0f282291336125c05687cd00ba038a037c14510ce1eb46a0886b00de13bc23b847d14a231dc042c7c3108901be03780510ede1db448788ef05d603d2021c3e900be209c00f814510ce1eb46a0886b08a202440378051008612ac2588bdd108a0d8c0d682450841010e09584f30ede1db43bb890f11de1a545528115195e0f7a00fc62d028a219c3d6805f104e06940958d4110d601bc00f8a4d00a220dc0428d45100209e402183e909e621443b8876f0eda1ddc0ac870d0f0e243c477869508d6310464f83de8087051443387ad00be209c0d288371a8a15d422882bd0122005c40080850256007c2bf838517d20d041f180890bf22114106876500860a6c39441a5828a219c3d684511251017e0a28867003e102400788450906017a03ac3ff098601d42174145828a21ac04ac01b01290516037860f0f5e23bc1a487b1121e014407accaf022a03d2092c34f06f9045616e8aa281eb2a9424b40d985ba1a6a042c7ad0cda364203fc1130cfd01be00f885a80a3162c428404387c2186200fc7ad0afe01bc00f85c10926010c316886704f2184c3d8890f00a221ac00d896b1089014631686490ce1010e3d6801f07e20d54037855f11161fac00b862904a60e1200fc07f010a20dc03787ad0abe007c28583510f6a1d342d685bf10d6010c25b80af136620543e987d9046a0b9c487877304c20a043f5847b0256209c279845107d20e7a021c62d0f5a0d442af87b50b7e21ac4338085106e16b403782791559007e3d6855f003e010c6ae85d30069010e02187eb01b20144433862d00de09e440089df0f621c2c428879310290146028881481b31eb42af89bf05ce032a021c7ad00fe010c2af89bf05c203641308267050206244338035130a1ec4517890f08fa23ac42280651c8a014a06cc06f0f5a157c04182f11b75020e6ae89390aa1010e17080431ac20982021c55f137e0b8402182670312032c01a404384aa0b9c141401f8682007c04288370c5a01bc13c88011116024443386130f621ebc491870b11de1d646238845003621ac25b8947113e0364219842b0086041403c84010d8a1af433e806304e5007e1a08085106e18b4037827910021fac04188670c261ebc4918759188e211400d886b096e227c06c8433085621440218601080216342c58c55003e31f46454083810a20dc3d68051102a020c6a0886b096e02244228d8f0bbe0f04114408987fe11f43ad842a8107209c1fb84890486094203fc0850f5a157c044834106aa0d4403f8c4d00e220dc0b58229108a12b41ff847d0eb610b203fc0830f3601fa044c071010a20dc316806f04f21eb42af89bf01ea022428587b50a9e16b42df825910d612dc347828d0c2621144338775072103d63d6855f137e01bc2bf8d5d157e15443da818904b201fc7298035002e0fc41c083850bf208940128c830eea10644338bf1012b1f4451740858f5a157c1ab89bf012a0234042409586ae2d1c3f588d5088610fc41384ab08960254433406f8f5a15fc3168181018204540378837011a0d5c1a6826680df1eb40a285bf0c5a21ac2d6857f022a03d4037827f10ce09f43f582690c2628bc3d787b9074e23bc368864f0c9a0b4c16d84c9081e125c0388124828b18b42bf87ad022a01bc13f886704d203040c08c4b0a1a142c044861304ce1ec417381a710290456037827f030234842af80351aba08842fb8d510ce2058c69d406f83023484060855f15062dac08a80351aba07ec0d2814506da17e2028c62d00de09e440082b3045a0eac422847d00a2091a1d5c06f003602ba037c7ad0aee12a443584b5106e0eac42284a100dd12a600d8845056608b41d584b9106d0eae1d584a9098309b43f544b98036211447287c70f5a0ffc35a84f7149a16fc62544b5896e33cc24488270f5a15dc143827f02161fac5da8e2489531eb42bb83ab0fd623f441384a1888e350a1d5c3ab0f590e4600d82b1830e01bc6dd40859aba0ac40454081887e10ec04280810721125e428858d113109e6400819104d234d413c86ef10cd124e2af83f10be9043e249810f000d124e729810f001100f601e8afa88d725742dc8c1288cf131c16e865088830d4443644318aae114419d8383070e0d541b743f588aa328a1b7c33b06de0fd44ac8531004a059a1efc26d111a258c64e82db113108f623c823c826b12c423c83f907be1f543a8813508210ff60a983fd0d15103e0c080c104cd0f461e881ed0d5910362c282b902b62eaa187c5b7061d03ee25e80fb09dd0ff63008605120d0ef63348662809f006c02743b5805a0ef21d2c1130cb1032e00688e0818335ac170400d81820032045c08b00190196032800c8097012c0064037806e) (ReplayFast.packedGroup 6 0x1f1c3ae87511666055c57187a513990356158801b108a029c18183f909120de460e87c10e36118422e87cb0ee61f1c3ae875110ca035440286b3102a08ac174837b02e9035606a8ae3139a00fc18987a482eb098403883f9091230744fb87c70f821f2c3bf87510eba1e1c38d8773082222842458c2d08ba118410683a30612035441a883301ee233c0ba437b850209fc1bd43799a7e0ac2053c2b1089634fc22580a706f217841bdc1910912266c3e387cd0ea21a5443282bd186e09ec0d487dc814f0a044b7844f010e1f3c53680a686f332c41bb4089811228aa1bbc4890562006c0a5c99b0f8e1d440a542b1891221ac1588845096233cc1bb42b188120ac21bbc4b107f212244cd82bd0f8e1f04387875111de1c6c175846708ba11841e588830dae1cfc1b7841706120e6a1b7c03b01a602d21b6c04913fe01621b2c46705d6220a1b0c3c515190a8e00b82a286af046449c415f8cfa288a041c66d0aba16fc49a8355118a057c26c843501050d56336891486a3172c5ab8acf0a7e2f721a6c2bb0ccd0bb601782ed027d0c5e28383170a510cfe073810e865b016c0308896864312dc25680b710d50c0e6cf81b180362b92066c49d14e6125469880cd03610bce19d81e514350afe2bc83f3070d01fe15f8c9d155d010e336828700fe010a178c44718ee1e9c25342ef9a8e0a720f4c761067d01d62cb802d012e01d2050ccb10141010e40a8a650086198203fc2e90e3a07a408b807e8597187c6fa42bb806600bc0b14127972a1eac09342b3895611c4569429d86760e0c1c383d506c2341204bc1df005a054404b8016845315cc24f8228853715cc38a814f0453245c114423b89ae33fa012c0250475097e174825f11550a5e19a8df48523205416c8bb306f5025e04b815081cb16b4072425985c20964029427992f2357467c803484ef15ac5cf4271846a09c401a41ad9b1a06b45ee40238046002c0628273805e08d4138c2e7027d09964928059803e18c2011cdf50062016408c821d17120e5401180c5054e032c0a180c5170e10742118117023232d4051826484a720ec6cd84ad00362122128c7d50ea22bcc58a424d857613f2121ca9d1049035606a88348103159c1ab844d010108fe52f8ace847b11145bf4229973e059453941e58a12141c0f2422586122b7a0fdc479103d057601880e2829f11140a7413786ca110a086c029120103ae22a8b5512e6043407541338962067a084c32f0839035627c8832816f006c4224029921e0acc014886b0c6a006c3e84029921e22340148511003d00a6487899b111a00a42eb871705b234f406a83a7045a2e741094029921e266c38b82d91a7a035444683a7148608b45ce870b056607ec01d86a90d4a1a8437386ff0d7e1b54432888f0266291413680630212102c05b8029026e1d12099c13302ba266c06a82d9050e063472a8b2b17521c8c01485b711de02dc22d865283f70924126826b02662194354888f03f5087e23e8a2c84330cb439b834a842f0cbc6518420841b0fac25784ec802714a400985a8840b12cc1bb41fb8dce05720f3c609045622ca0f2c0650841063e1bc818f0962085c11f88428393317c41b418f8962211a03ac86b059632c403a816d0faa2d44326402b8fb21dcc3ea875d0ea2273c6358311114200ac58a40ed80ca107a071cd61053d028600b8150812f15bc19d890d01421122024c18f0092025c0f280dd843e09fc0608a8280930124400405d806600bc0b183ac80930724316809700ea0794024801b0ce62c1c310818708ae213a024c1c90c5a038c04b807503ca01240768ad3158619cc583862108ae0bca024c1c910ca18b404b81e50b5a222c00b805d05de0bc401a898b06aa347c69a82550eea188c47580dd0cba1f2402483e680bb025c2d681e51116005c07186630cce079c304850d03f605ac1908451006607240718c4d027e01720fdc60904ce2ca42a3861d0539079e2d684410a95072604b81e50b5a063c4348a41077a19a417781190c4600d412a83e10aa1017602e8814831f01d443540e3812e08e4432807510d6025c2d687eb031e21a41de811b01c60b4c5d88814831f1fac00d87d1031d038e03a886b0036211404b88650b5a1c9448780e310d20a440e1885081c701d443580970cd21b9204bc86500ea16b40fd80e310d219a4520809714ba2b3a04bc83710ca07243f5807503f6006c42285ad01c621a452084ab03ca19a43108451012e209a0e4c07510ca07ec07181e510d219a458040e390ca01d40fd801b0fa207940c787eb021601d443281fb00361f440c787eb0ef2038a0c7c99b04da1f2c3e687730d2a16b415e812b12c60c0c16985dd0cce12ac2784179905211e4371407590ca07940bc8627050201d20bcc45700e9056623083ff106d01d63f581591002192403a867310d2066c3148851165a209a0acc64900ea19cc0f28a6080eb08146a28139040a37ac10687eb03ce211425885b50b6e14cc4008017043209dc15188370862214403a87270ee21f543b284f3024e327c0e4407582b20ffc379875d112a063c03a8178841b0794102810b8502042a102cdeb111604e4422882707f208f43f541e583ca158c6f541e590d60794334896d03ca19a428b82050ade2142102c1e50b5a0ef4174881505a6064411688651002056410c82ab1261)) (q (ReplayFast.packedGroup 6 0x3b622a80ec81a301d4434802d0002012406a883714e606f423b886b108a0a1c06840d5800208d4049860b0152142c223808b119a10fc0ea8bae81a312c41ff8c5f0fb21b7c22e84610ee60a3427784ed01a22c0c1cc86d50d4102a603a88690126035400082350c16114408480210a1e056410b80a901ed035603a8869000208d43058505012e1da4228856f05dd024e6c780011a8a21ac42284b1012601d4434886b005a067c06a811b01e2200206ac7d70f3a035208dc23505920a54087826681e301d4434802d10d608d40cf87d70fb61e7434a80d5055236bc15382d304d62d1443240d5800208d4066815c812708d4180407580ea18b4422886b0002024c06a818f0ce611f458e85ed0d390356049886b108a1c442588845003e354c3b7847d0465024e316800106d618b403a80010ad20cec3b484511a8e0a745c183f305e101d6370884510d6007c3168a910f82000403a855d02160a4c04983030e3623bc0c8847d035236844284093800215740858235088e066c2ae8001121a0b9c1728255050600d203ac86b108a11f4258836c80870ba41aa80428003000443480a7104d0006413800100ea00b40248187108a11e4049804f10d62b4c326885b106e00ae09a802a812700040c382351b1e024c33482e90cc618dc14583b28127093c4354075805a2192022c02d0eda23bc024864c8003000408d804e800301d4213802d030e211404e8049149a013c43584b1000204bc413847910b60fe432687d50fa61e1c35a872d179e1174022885112a20f24186815e80030274027844b0002061c4f28a2b03aa143c0b484e1063221ec1eb8d388003000406a8187009e024a06ac27f030e211411a859703021d4c5b58cb705a601c4435831b049e207a000c27f046a03540b781a110d2029c0b78187034621141438043104a21ac0788000830b13141b24001857a266c38789f70f8216e409488ef00020bd4328416f90d2029c06a8823105216040c3827f034618c43e3875d0f0e05bc3398185056d05be43480a701aa208c1748753104a13e413f823505d209840388753104a32dc0b785db030e211429c85ad114e2b3c616881e81ab21a40538187108a09fc11a82bd034618d43e3875d01aa21ac174859704c232a440f40d590d2029c0c380f10c920dfc43480a7057a061c13f81a30ce627dc09586ef0fc1024e435802d094a024c09885970ae2366456984db02aa067c41387d90ee61f4c39687d50eba1d442ed884508f2118422e841109da02b41c4832307d21de413880d506e20f9a049c82710d62114258802d0092216c32687d50fb21dcc432886b08f212c413f87790af6278c27781f3012604d43f3424f814e21a40168049046a21141fc84091116158c04e8ad3049e09fc5b58071051a0e3c0fd874e849f029c434802d0092005c41b847918be1f543ec87510eba1dcc4e7832301a902762b185970139057601680490c8e15fc43289d11a8a20020acc60b063210741fa842281ef04e40278ad3005a21ac0ae819f0fb21dcc3eb879d0fa61cb426d84a5108a012411a84770c7a0334305850f063a0c7c0ac820104e20efc1f383e908a2178443285e3106e17cc1ff84f116ea118407b824e82b32114056815882bb04e411a830714e6127c06682c70c16190c28781d7054a05740044307805a2c7411a86410d8e29fc183404f805a19a4027430788a22c1c21282f9996a328c39542b99c3e2412084ca73021109661378bfa82072214118810280fb13e41378d2300c6056c118864b191619f4183895080af26c45ae807d0572015a051c2351456143428580cb01163564133400d810e08d45a9844306ba358c5a182671502028c12c800d12cd0a3e4d8807106cd07c62c883a103e106fe16c8c6d05f21b5c35181bf051d0de6300851312e90416091810505f90cae1d1832a86bf08c4340433f88ee10740d1428386be0a0a066c49f01990bb6615852a852f039c003428b82260bb2082c105020e1c120e5c1cb12e9093e0688c628213042414b41658ae60592032c0650509038e11a80e303df0cfc153410388061d1206fc33f053d034e06f824e80770aac11687270e4a1c3438b8249051626ac0f781030076034c3574377985e22ec6b841cf85d208d42e283b302d6044c0e74313953e18d2184c82d145e20aa060c505046e030430542f389562b4c68e852e846f1564282833b13b608dc5a441618a12058214bc41d083e0cdc033802683cf0a5c0f3424f958e13ca0d4c99b10fe0af412388d3049e1814117846108ba1c3c06983cb03510ac622982f2839f07546488266838f2094053811d10c104b62118055025903ee3dc87730f5e23bc07d4063839e071c20a400186ca1af44cd87cb0ee61f1c38682bd03520004117824913aa018a0d4c99b0f821c6c32882dd05d60af41b286b10dae2c9c230836f0351066e0d2841f033610820d4cc09046202d20b2c165173d066e1dc84a701d222ba0bac83303361fe20a5c8650fba06a43f340fd871a118a06ac4ed03e60fa44e58ae2814f029c4458376814f0ac4053801b0912052a053c457057a0ac40538303003621141fc8489183a1f1c3e087cb0ea21d7438d877308c203540ba86b3008a144418182b100362114599822f02ae03f418883a3162505d606a85110562029c00d8845183a1f2c3b983030912) (ReplayFast.packedGroup 6 0x1472000c001102a001c22585e1015e005c204802b001e029c4348007005a000433486fb01fd00ae00380170812027200bc0070056005c04e8824802f001c00b83590056216a00bc02b000e000443580431c9e011401680011b8a1c9c38681df002e05440fe4043800e00b411c8d45054500ae4138d45005614cc021800110d20af40168007088e372c00d884508fa23943e387cd0f0e1a5411d8d71008a09ec12d84f918fe0c8c3d38421042e01bc5e682e106821a22022c007021603ac1b98988808700b4003844702620282015c007012e001c0ef8043000e14cc223802d000219a458e8625014a127c10b82e105f210841918001102a0b5c47b8850800f00040038045001e0554024802b19621de4026402b800e01140248001102a00ac0e38779015d00ae0158049012200040038045001e05540ab8779013d00ae0538869000e01140078845005a01244328001102a0c84015811d10d500ae23c802b15a901260038001102a0114007884502aa08b4027886b15a6012456a805908f21f543ec86b50ee613e458a81f2809f001c022800f00e609fc041837f0cd2013a041c007008a003c0aa88450002205404187e3103e07ec13680928107000440a82ab000e0114007884502aa08b40168321010620a441287e10486208c095826d018e181c35586b50e261a5445487890ee2092428f88cf01a5020e0038045010501ce0398083814e21a40008815076a0b4c1b44073801e2114000802d02f220543f087f705562c640b68726808b001c000881511160114422801b10d60124053813910d10126247881e808b001c0228479104d0116003888b08b2158c0168001102a0114414881f15ce1f84155812b00e613bc435877701ba10a2022c88b000e0124434845902aa000440a822d005a020c334886b15a606541ed82d9008a194417f8af7041a0942041c88b000e11640aa8001102a145c0c88083012708b434b87e2810711640aa83210e9e1faa003cd45000d01ce16c8b3080b3000440a88350fd2393c0a0400780b2001c58e804300362114334885b10d20c0c0168865050201cc0e0817480e711f4000881513361f0438d87c90f3a1f1c1ff8b9508c202c4059822d0d6a13fc28086810cfa017c2c385890d49001e04183210322005c02c802d0002205411682ab0126006c422807307fe001c3ff87dd10061ff409580c709f2044435a8981024e1dcc393834716ce3192049c02d000220544358ad5165e0a42039c083002e01640168001102a006c42283ff000e024c039885d02ee214a049c7e902ee1f9a039c3ff00022054155832102562c6406381270e4e1ca4379870d0eba1dcc0fe84bf188e2d9c1a2842f00e62e5c5a782c48107005c02c802d000220543f187f910720aac58c8727000e1c343b5883280b3010c0168001102a006c422888b160e08dc334886910ca0c0c23e899b02ea1f041ff871b172a000415e802d102a266c3e6869504f61f2c3b987c7032208b4123814b02e6056c16a8120805b026402c8093067200b4434801b108a11f41408083009102666a0809380022054057886b005a21a40538001102a024c01482d90e4a1f4c5d98ad715a9024e149805980b235140218d4100b300b443480a70002205400781a3133608b442287c70e1a089c435866d00b21f841368093036e246415a4093805a21a400781a3000220544cd87c70e1a2114113886b00b2112c024405988ae19b40168869014e000440a81b7079a2884411404f8002205443481a3014e0ab44cd87cd0d2a012454489e30aea0d6a024c0a713361f2c3b987e102560c0c2774043800236ea011c13d01c1001e228856f053900060218d470502001c09c82350002182c22882df0042085c01185090a0a2dfc2b785df034a0a7417281ac80470004003845105be00840218281004632d4210804f009215d404c404f800e04e4434804300020a0422882df0042008c65a82350c16107c21083230292051c6c7801f054e0874133829f189a10ec0ed8cff068217ec2d6885b0d6e2142024c007027221a400d804300020a0422882df0042008c65a841f08ee01643e088ef1a8e21ac1698d6104ae2b2c21e83030ca1008e02182810002114400382df0042085c6a382350c16008c28785df0ac62f9c1728257006a014c5f8841b1985010e00381390002006c16640258042039c0c1400780920ba40008235009e001c01283bd0c6e29cc1f2828b058e06bc01a4025800e013c0248025011e0ba411a81c5115603a4087826703fe06d2003c04f0092010c0008235019a00946c7808f11560e940748006811f03cc168404f80920ba40008235011e182c027809301160c6463b40938126394c62683190135024e1538be7027e29d41a6404f8092000411a860b009e0ba41308281034a066c52884230c3a0c64319866301960eca047c04900860ba411a8d8f011e099c0be8a970cfe039c1d28006811f0124027804305d2000411a8075196e0a040d2809314a2023a049ca0b022e229a03ac14303de2a5a027c2e9000219a41de8637009e0d442e483b302d62a040ea4049800208d403a88690126182c054850b01a203b407882450092191c15282a103ae303a024c07510d20004054829301a2024c11a860b0a162114016804910d6035441b80ed0322317c3ed869505520c2a078cad90001)))) (q (q (q (ReplayFast.packedGroup 6 0x5845cd850700ce245c32382a90ae60cec298814d00aa051400b4009818203240078161001200545cd886b048a004c30485071c6e043400b886b1bd6184c3d788ef033e12ac0e480b2821b09a400b860f0f5e098447782d31389004e06080c9001e00545cd8245001221ac2b9833b05c6004c1d882b3033e1f54491860f002d005600480c101920cec00b801502ca183c43587af11de0bcc0cf401588ee005c2bf898510d61ec43d7890f11de18c46d5819e8013005c00a88690012043440a401581820324260800f8ae6030400a800e819311140b0823d0ae635ec2838e37087a12ac14d833b0dd611dc0648deb0c9a1f4c487899b00d700bc035892e819311140b0823d0ae635ec2838e37087a182443580c9159d042e2b682210bed03fe05480b2818715542828c4b018607441b185f881f314142aa827880030b840008e6481ef191c144842280e701cc05983af02fd028605080a90c8e141c1db8d3081e315b407480ed013e02a428383170a5201dc1dc807481db15b40598073014a026418b83950afa009c1e9822301f1038611a8a2b1b3203841008271006a0d4c16740eb9a5e190c04c8d3081d3142453340e78a0e0cd42944093814a024a071c66b06ee073c50340e1855e02a2049c099004d00d604b80930069037e03a8e2f017903765b08a4b1b7202ca06ac453124d034609f82bb016501e609587ec807f0f0c1ff834b0e721cf439f86cb00f200fc58f845e819f0e7409184eb09d2220c112845c819b04ac50840cb8cd608fc1bb40c789820c2a062c459094502fe22c8396817b11cc42240b388de2112058ce45108902a62ef8844814f02f442240a589362112050c4691089027e05f8844813b0314422409b892a211204cc4991089025e2688844812713344224089846a097a043c26f081901de2b68076810712745e840599a320d5c02c407588da2112039c475108901be158833b08a61e9c2d2406b84de00ba032c3e3198a08242ea4059810e09f4131404b8c1214340c4850b0095013e283850901150136437833d005d012e045826680030004032404980020c22022c00104a5010e0008342807300041424033800219d2018c0010ce100be0008872805b000441d402b800220aa012c0010fdd008e1fb84890c6a27dc3e387c10256048c3a8875d11de246c209842f00720bac508401b843e1ec2004c02305d208d400d8025005e00ac133817d03fe062414f82a70e56039c004402b804a00cc01182e90036038c0ff8203036632dc4538269095600ac0458087145610dc18c8017067e0994440402b804a006c01982e901c6080c0494025846a006c17480250056274c026402b827e013c06f402580460ba411a801b04ce00ac0c0817b027e00b41d2872b004a0022016c23505d2008c130826702f600c40cb8199005a075456781cf0096058a018c5ab006100b611a82e904c2099c0c082690046006c42288a7005a007c54887c71246184c00b402d90ae00b4430402b846a0ba41338023003600ac2d180450286010c1538113114e179c3194045804600ac2d5823505d200c65538518805708d417482670c16051c0c5853d0a16151406588a7006a0f5c01581d10bf1008e1748235008a099c0188a97038a07fc01189db0315008e0008045046a0ba41338031152e07140ff8aa7004621a40cc853110ce0cec024404b87ae17e2018c23505d201141338031028607fc14c813e806308d4174804504ce01cc01881e10b520eec0258a81030201ac0f489908097000400d823505d201cc15383a50086039c004804b006207842d483bb0c1a0aa4022826104d221a4211806e806301cc022803100b201ae11a82e904ce1504015405980020114039823505d200c40cc82a704ce006c1d28043031600cc3fd4031846a0ba415380e705520114130826910d200c416881650036016400b403180e608d417482a7008a099c035803100ea0e946628163114d01d611a82e9008a2a0428281e90a5500c61748235003600c401980430316172428286ed114d01ae11a82e9054e099c00d806b008601d40198bd9031501ae11a83a500d622c203ac001046a0ba43fd4073846a0ba415380e7008a099c43485a500ea022404b8083159e04ec61580730a61025e434804500ea039c2d2823505d2099c0be820703f207a42b585f90a622b141b1843e811308d417482670112020c10380938576229a044c23505d20a9c133801b0a1204ec021811305d9020e0c585bf0186229c1f081d5006901d607385a5015a0aa411a82e904c2099c0648199032614c4168832300ea059400d88450c922a7c10586350f8e1f043a8871b08222b9c2304075959e01ce09b843c808b0ba411a801b008a07bc14f4045808a0ba411a801b009e080c4538089057501be43380598c261ec44878312809f04fc0da8021021d01161748235003601340d98044809b361c021404980362a7c5174045800221a402288a70c66012404680cf0069012611a801b05d201d465b8269002e184c3d78759106e01c400d8c2d10890116000823500360ba403a8cb704d201c442284ab159e011441d8ad113361f1c3ae8adc808b006c42286130f5e1d6456e820f145d010e14f8297054d00b600085ad10e609841338269190d00ae0008e3e802f0004433400f88a60a72003c05500d2245c323841b03ca) (ReplayFast.packedGroup 6 0x216c1378613113e25943d887af0f721eec1a383450e1623bc3ac87730d2a0e4c023803311061ac440086f900a22bfc0d581710a05011e32a89c7020900ce2b5859501d200cc0ea80a102c60ecc1f883dd0bf202f411180928083001c00685950ada010430482e10a520ccc18b8077014a01d2020c007001a1654076856d008200dc5d3860b0a0e013c167898f014e02c403285f90446295c01380990c8d00de5d382351456141c02780a9006e03fc01a82e51af100de01b863d01c101064ed80f905c2025c046891280671654078400d801a005a012c86b05b20094057400d90d6003430740218e5a104c1b78bce801b21443d788ef0042119c00680070bae000441383f908f2040467840218c1e214402084270f5e23bc006803300022934413885b07261ee43b98b7915aa1edc3c487bb0f62045423586a70d62220c13786db0d9200841fe80b900f6140c023815b0d020c9c64540418f5e23bc00680330002001c2eb8a4d104e216c1c987b90ee61d643d888f9106e02ac1fb80d715da04543a283610082033427940338c1e003400480070f5e23bc56a8033102a08d40458097006a35740c482e504ce012c21c8b62806700343d78533000e175c41b88ef0c9a0bac08a81b90b7900863dc87730da21ec4385805713a900364288001001a09bc41386130f761a543d788ef0f6e1e243d880210066216a010c26f0c261eec34a87b10042216a006cd9d0956003413786130f5e23bc50c808b102900362998d9d097a12ec25580070bae0004325826f104e184c3dc87bb0da21a542de81ed051e0cc43f5800d102900961928024807b036c2454039890e0fb417b403389f223b438588f9125a0ff4327834917a60fec03e848b15da2f6a010c5bb0b7212f432583fd049a018c2814007802e183c3d788ef007221ac0038deb0066286409980371029001e4a1800710ca25f44358bfd022a0c3c44186f90e161c5c70f80211029001e01980391a5e141401e86431a620ee46cc8006807b00cc01c8d2f08ee000448b80a5104e0fe413786130f6223e420887b90ee61ebc477872d10d6219418784b1134a13bc06784ec807321ac000826f104e214430987af11de1ec4432892d0e16021c47c830f022a2ff41fe88830a060fec24540379a5e03ac0528916804308b41558bcb134d00561fc848514d500260008826800f005407a400387f21202000c017000609bc01b8001000e002419d86130f621eec3858695102a08b4155824900aa108422980c6800f09d44dc859514e6077413b40018072000c01b8d2d001203040fb80b704de1444316800108ee29cc24f849d0c7a06f4003885b106e184c3dc87730f5e1d643db879d095a008432a84bf09da21941f688011132164c2d989d0800f34b411e8445047604346eb822b000e0442000c00301820cec3238b9908460b242298cb51946000201cc003006e07dc31c863b0e2a2e642298088806f000c01b859500720cec158827701ee11dc1148db3015e02ec49b87de8073000c01b8595007a09bc0fb833b143615ac15882770c12141c28486130f621c2c0968a73045218f40e9803903d20a946138e5304c50146117835e807b03040014037800621ac01981f7102a0b6413788f100cd000e00b885100a209bc01b8003149a184c3d8881505562dcc11680b708121c2c3a28259134e0924203840502a62c9c34186c1007a184c38182ab0f721eec3b98695075207ac17e82d50d6212bc069403d825200f2028c00306b2214441b826f006e000c30987af0eb202dc623834107fe1ec43858815045a1dac4a0880112ae159c4484037800600dc0418d310476111469680b7019202fc0868df5065e0d3c1654037802e20dc428803700d2014400180b707fe09bc30987b10d1624b43d78759185a01c43dc8773081229343a2822b04620ba43058267028e143c18286790e5e0cac28a8021037500de137800300a2017442880b70c261ebc3ac8c2d00e20ffc21587b10e5a1a2c29980b7046a28ac1748a810a1604fc01b80ad15ea1192034c0031a5a2192028c1b100050086094847f12ed000e435801704de23c400182b90042000c04d844501b90086137861300061ebc4778e32800721ac00b826f11e201a4001890505a6020c6988445046a28ac14f814902120084028850f0652085a028c05111a9000e034826f0c261ebc4778905192e184c3d787b1050e20dc0fa864b0eb223bc39683ff154203bc48d86b10e76000c1e7853510a21a2c081400380060c345844069813601a404084450dd6021420f408184de020430987af11de08d44ec809e80d3114c06a841f1a6201a406f409f8136027c69882c9066e03542118245196a034204fc09b01be027c1504081813612ac059809f01be0b1c698833705e500960408024811728ac2868a2b0146142c17282e70116355a088c2451946076206ec0dd083d037e06f80330c89037e495864680cf019c43540dd81be037420e410f8f5e23bc15c4089811207141748a9703fe2a9a086c23b035e375c5678d5f062903be08384908193169c0138a73083e03bc3234067920a026c32480331212190432281e100ea29e405940158a0a2852009c0e701d203fa004c017002a00241148b9b00260cec2b9852d029a015430987b10e1629a4125401584de005a009c0c10192003c26080090452)) (q (ReplayFast.packedGroup 5 0x1ec43d7890f11de001c08a885b0bae0cec2b58caf06921ab43c6851113362234246857f0b1e06f40024013804e184c3d8870b121e01742b68031005a00a415e899b111a207423b847d0afe004c07480e703ce02a405e83dd02c605ac08c804f00a500c601386130f5e23bc3d8805d000e243c014888d102a15fc11a806f067600c450d816505e6193432885ad05a6042c02a8a9500ae2e6a013c05d006215b419d84450e2a053c2d28165173e009c15f819d00d9017600a801680030004035404d8002013202bc001011d0126000804880ab00040d240518002069a021c0010085013e00081e280970004706404780020972022c0011bc901060008b70807f00046d54031800200c2017c001005d00ee000882c806f0004437403380022182016c00110ed008e000883c803f0004403401d8002206a00dc00d016d0066000881b1c4208b4155894314322b5448f803b0662036417e81ed07a21c0410d8019003a305c48581be802b001c00f8bde801b006c3084009800221ac0178045004600b2003c00110d1001629481670a61000e25b889f0c260d043d789e70a95000600b80050006001c4dc827501e602dc00080cb018a038c5374005800e09bc30987b111f202dc00483f908f2104430a805b0f721dcc102800d0f6e1e74001851110ca00540028744802b00cc42d400d800e09bc30987bb0d2a1ee43b987b70f121ec438588f9006602dc3248603045a08bc004803d0c2a11e4102824110ca08340068211183e0bec0fa853910b5003628183c7171d000e00b800310a1001627f85010cfa001402f87350f31000e004826f000e02dc30987b111f200541fc87b90ee61c2c23c8615040a0e2c2088721134e000c12c8036800723e41fc847908220c9c00180150e5a014400686d90e8212bc07e403380120004003826f006500de30987b111f2005449680370d1625041188bf5039500ce01f80b70c261ec447c87b90ee61ebc3ac872d0a662ccc1028033106e2d1c3f5403f8c920d64105402188f2083420884ad188e0c440108218806f180c30987b10e1623e400182590d1613ec1968379049500ce23c8411082612b46238c2d139a0494188803e801b23e445088f907f21044193868b160a0032003c007002d0086243811e800f21ac0038033021e183a003c86b050e00cc004800710b6250c23c84b1120a061423386d7001a1dbc3d88a0f09dd00361fc88f90041001e01984b1046a001c00685950aaa14141f7826f0c261ebc47789050c9a0b4c2d68cf9018500ce4358033102a387c4a18e330ca212ac02080ae8067003401b82870002209c4358007001a165441b86e1096e) (ReplayFast.packedGroup 4 0xc43586110f621ebc48788ef0042004c11a8d1905a6193c028802588f6275a009c00300260104019402180062d544c484ab07c20dd411a8058803711dc4db4011802208543514019805a008405b400b85862a94004cbfd11060b043514005807e0132001c01704de005c003801b00ba0014001802f10d6002c23e84b1008e0af400480430b5a070a005c003005e001402e804700560af4004802500162052004c0090055000e00285d70006011c01884b1003200ec309861508f21ec43d787b901f6018402d872d11de1dcc5e789bb134a02d436b8364803314cc01386128017155428280f9012e002a001c05d000a000c2828a2b1b75000e0238031008e017400285550a0a012401d80190006008a00cc005008e01242eb818d0032017428280348093184c3d8801300ba184c3d8890f0aaa14144a4823510f2379c6ae8a770c6a027460a4035958200d40454013921e266c2448012808f0174060800480170274139800b00e5009e23e87b90ee61ebc47784b10c9a0bac07d89a50b79001600b8005004e00c60168047145d009e2eb805d000a14440138a31000d009e30987bb0d2a1ebc47787b10e16243c01d8825009222345528caf057a0d2408a848d0d5a084c35d807f039a04ac65d4013807600a44054005802e21ac009805d0c26))) (q (q (ReplayFast.packedGroup 3 0x24187800a801309bc00186130f721eec34a87730f5e23bc3d8890f10ba01e41a4807f03e100160018dea800321ac0008005001e0022002c003000a21aa007c26f0c261ec448780150036266a000c00f012209bc001886b00260084019803700a200ec00f861311e600043d887b700720b6c16e84bb11f21c2c34888830d5a00f4008402184de18443d8890f004224bc2558b228043000c012401380062d54255801300a20002009c015146e1c52007c26f002a000c4358013001e0014004c26f0006184c3d788ef001228bc4d9848913ad0026001883904de184c3d8890f05861ebc4778aa5061e0454004401384de) (ReplayFast.packedGroup 2 0x23bc003400b84de00540608000800f1b84003400986b200b2003c001003a01140728a18800b09bc006800104de005437080b7057a000c30887b10f5e1eec487802911de1a5440b881d061e03640054001802e001c04a8017000e09bc00086130f5e23bc43580050c9e24bc083826f0c261ebc47787b1121e)) (q (ReplayFast.packedGroup 1 0x2c01d826f0006002401186130f721dcc3d787590f6223e40258037002a14440008533000e0062004c00500020024003c005000209bc00a86110f5e) (ReplayFast.packedGroup 0 0x17000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313064 : (runProg 6 (evenMask 217) (s2313064,get4 s2313064 0) p2313064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  intro h26 h32 h44 h48 h52 h53 h58 h59 h61 h64 h90 h91 h96 h100 h105 h112 h117 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3929 u53 53) u117 117)
  have u66 := (R (R Z3930 u53 53) u117 117)
  have u3 := (R (R Z3969 u53 53) u117 117)
  have u67 := (R (R Z3970 u53 53) u117 117)
  have u8 := (R (R Z4005 u53 53) u117 117)
  have u72 := (R (R Z4006 u53 53) u117 117)
  have good : Claims4 f s2313064 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4043 u53 53) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1150 71),(R u57 Z2078 57),(R u57 Z2926 57)⟩,⟨Z504,(R u91 Z1411 91),Z2334,Z3321⟩,⟨(R u7 Z700 7),(R (R u32 Z1612 32) u64 64),(R u57 Z2503 57),Z3545⟩,⟨(R u91 Z933 91),(R u100 Z1848 100),Z2764,Z3780⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4114,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1196,(R (R Z2167 u105 105) u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨Z567,(R Z1477 u125 125),(R Z2376 u112 112),Z3372⟩,⟨(R u48 Z746 48),(R Z1687 u105 105),Z2570,Z3613⟩,⟨Z999,(R u6 Z1921 6),Z2797,Z3833⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4133,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u26 Z1275 26),(R Z2221 u123 123),(R (R Z3205 u122 122) u125 125)⟩,⟨Z618,(R u32 Z1497 32),Z2394,Z3417⟩,⟨(R u65 Z828 65),Z1746,Z2627,Z3665⟩,⟨(R u6 Z1063 6),(R u7 Z1962 7),Z2838,Z3873⟩⟩,⟨⟨⟨(R u26 Z440 26),Z4156,(R u26 Z440 26),(R u26 Z440 26)⟩,(R (R u91 Z1371 91) u123 123),(R Z2299 u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u6 Z653 6),Z1550,(R Z2432 u112 112),Z3477⟩,⟨Z875,(R Z1798 u67 67),Z2680,Z3722⟩,⟨(R u70 Z1103 70),(R u71 Z2002 71),(R (R Z2881 u52 52) u64 64),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4047,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),Z2117,(R u121 Z2943 121)⟩,⟨(R u91 Z512 91),Z1449,(R u48 Z2341 48),Z3327⟩,⟨Z709,(R u1 Z1647 1),(R u121 Z2523 121),Z3563⟩,⟨(R u91 Z942 91),Z1852,Z2768,Z3789⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4119,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1215 u72 72) u96 96),Z2181,(R Z3103 u123 123)⟩,⟨Z578,Z1481,(R Z2381 u112 112),Z3378⟩,⟨(R u48 (R u32 Z755 32) 48),Z1710,(R Z2588 u122 122),Z3618⟩,⟨(R (R Z1027 u5 5) u53 53),Z1926,(R Z2803 u117 117),Z3840⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4137,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u26 Z1292 26) u58 58),Z2253,Z3211⟩,⟨(R Z627 u69 69),Z1517,Z2399,Z3427⟩,⟨(R u65 Z837 65),(R (R Z1768 u3 3) u36 36),Z2639,Z3690⟩,⟨(R u6 Z1073 6),(R u7 Z1971 7),Z2849,Z3877⟩⟩,⟨⟨⟨Z460,(R (R Z4160 u53 53) u117 117),Z460,Z460⟩,Z1375,Z2306,Z3291⟩,⟨(R u70 Z668 70),(R u91 Z1573 91),(R u48 Z2444 48),Z3500⟩,⟨(R (R Z895 u66 66) u90 90),(R u100 Z1829 100),Z2684,Z3739⟩,⟨(R u7 Z1116 7),Z2011,Z2888,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4083,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u32 Z1172 32),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z527,(R Z1453 u61 61),Z2348,Z3335⟩,⟨(R u71 Z726 71),(R u1 Z1656 1),Z2541,Z3569⟩,⟨(R Z977 u52 52),Z1883,(R Z2777 u53 53),Z3817⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4123,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 (R u26 Z1226 26) 57),(R (R Z2194 u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z596,(R u26 Z1487 26),(R u48 Z2385 48),Z3385⟩,⟨(R u1 Z795 1),(R u100 Z1722 100),(R Z2593 u122 122),Z3633⟩,⟨Z1035,(R u70 Z1941 70),Z2812,Z3859⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4148 u53 53) u117 117),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u91 Z1349 91),(R u100 Z2263 100),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z635 6),(R (R Z1533 u90 90) u96 96),Z2421,Z3437⟩,⟨Z849,(R u100 Z1775 100),(R Z2645 u123 123),Z3710⟩,⟨(R u70 Z1086 70),(R u7 Z1978 7),(R Z2855 u117 117),Z3881⟩⟩,⟨⟨⟨Z474,Z4164,Z474,Z474⟩,(R u26 Z1389 26),(R Z2326 u125 125),(R (R Z3313 u96 96) u112 112)⟩,⟨(R u70 Z677 70),(R u91 Z1579 91),(R (R u48 Z2459 48) u64 64),Z3509⟩,⟨Z902,(R u100 Z1834 100),Z2688,Z3760⟩,⟨(R u7 Z1127 7),(R u100 Z2043 100),Z2896,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4087,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u32 Z1181 32),Z2154,Z3095⟩,⟨Z556,Z1462,Z2363,Z3351⟩,⟨(R u71 Z732 71),(R u65 Z1676 65),(R (R Z2565 u52 52) u58 58),Z3593⟩,⟨Z986,(R u6 Z1909 6),Z2792,Z3827⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4128,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 (R u91 Z1258 91) 121),Z2214,Z3198⟩,⟨(R Z604 u5 5),(R u32 (R u26 Z1492 26) 32),(R u48 Z2389 48),Z3410⟩,⟨Z814,(R u100 Z1731 100),(R (R Z2616 u52 52) u59 59),Z3644⟩,⟨(R (R Z1055 u69 69) u117 117),(R u70 Z1949 70),Z2823,Z3863⟩⟩,⟨⟨⟨Z428,Z4152,Z428,Z428⟩,(R u91 Z1356 91),Z2276,Z3245⟩,⟨(R u6 Z647 6),(R u32 Z1538 32),Z2427,Z3445⟩,⟨(R u26 Z860 26),Z1783,(R u100 Z2676 100),Z3716⟩,⟨(R u70 Z1095 70),(R u71 Z1994 71),Z2862,Z3885⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u32 Z1393 32),(R u48 Z2330 48),Z3317⟩,⟨(R u7 Z691 7),(R u32 Z1601 32),(R u57 Z2490 57),Z3519⟩,⟨(R (R Z924 u3 3) u27 27),(R u100 Z1839 100),(R u100 Z2692 100),Z3773⟩,⟨(R u71 Z1142 71),(R u57 Z2070 57),Z2908,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4044,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1152 71),(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨(R u91 Z506 91),Z1421,Z2335,Z3323⟩,⟨(R u7 Z701 7),(R (R u32 Z1613 32) u64 64),(R Z2511 u53 53),Z3547⟩,⟨(R u91 Z935 91),(R u100 Z1849 100),Z2765,Z3782⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4116,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1202,(R (R Z2168 u105 105) u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨Z569,(R Z1478 u125 125),(R Z2377 u112 112),Z3373⟩,⟨(R u48 (R u32 Z749 32) 48),Z1693,Z2571,Z3614⟩,⟨Z1000,(R u6 Z1923 6),(R Z2800 u117 117),Z3835⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4134,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u26 Z1277 26),(R (R Z2222 u105 105) u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨Z619,(R u26 Z1499 26),Z2395,Z3418⟩,⟨(R u65 Z830 65),Z1757,Z2632,Z3666⟩,⟨(R u6 Z1065 6),(R u7 Z1965 7),Z2839,Z3874⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4157,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R u91 Z1372 91) u123 123),(R Z2301 u61 61),(R (R Z3259 u123 123) u125 125)⟩,⟨Z656,(R Z1560 u27 27),(R Z2433 u112 112),Z3488⟩,⟨Z878,(R u100 Z1826 100),(R u100 Z2681 100),Z3724⟩,⟨Z1105,(R u71 Z2003 71),(R (R Z2884 u52 52) u64 64),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1158,Z2124,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u91 Z516 91),(R Z1450 u61 61),(R u48 Z2342 48),Z3328⟩,⟨(R u71 Z720 71),(R u1 Z1650 1),(R u121 Z2528 121),Z3564⟩,⟨(R Z947 u67 67),Z1853,Z2770,Z3791⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4120,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1216,(R (R Z2191 u44 44) u59 59),(R Z3104 u122 122)⟩,⟨Z579,(R u32 (R u26 Z1482 26) 32),Z2382,Z3380⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1715 u2 2) u36 36),(R Z2589 u122 122),Z3619⟩,⟨(R (R Z1028 u5 5) u53 53),(R u70 Z1935 70),(R Z2804 u117 117),Z3841⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4138,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u26 Z1293 26) u58 58),(R u100 Z2257 100),Z3231⟩,⟨(R Z628 u69 69),(R (R Z1528 u90 90) u96 96),Z2401,Z3430⟩,⟨Z840,(R (R Z1769 u3 3) u36 36),(R Z2641 u123 123),Z3696⟩,⟨(R u6 Z1074 6),(R u7 Z1974 7),Z2850,Z3878⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),(R (R Z4161 u53 53) u117 117),(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u32 (R u26 Z1386 26) 32),Z2317,Z3292⟩,⟨(R u70 Z670 70),Z1575,(R u48 Z2450 48),Z3501⟩,⟨(R (R Z896 u66 66) u90 90),(R u100 Z1830 100),(R u100 Z2685 100),Z3756⟩,⟨(R u7 Z1118 7),(R u48 Z2019 48),Z2889,(R (R Z4027 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4084,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u32 Z1174 32),(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z528,(R Z1454 u61 61),Z2360,Z3337⟩,⟨(R u71 Z727 71),(R u1 Z1659 1),Z2551,Z3570⟩,⟨Z979,Z1889,(R Z2778 u53 53),Z3823⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4125,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1235 57),(R (R Z2195 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z599,(R u26 Z1488 26),(R u48 Z2386 48),Z3386⟩,⟨(R u1 Z798 1),Z1725,Z2594,Z3635⟩,⟨Z1041,(R u70 Z1944 70),Z2813,Z3860⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4149,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u91 Z1350 91),(R u100 Z2264 100),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u6 Z638 6),Z1534,Z2422,Z3439⟩,⟨(R u26 Z854 26),(R u100 Z1777 100),(R Z2646 u123 123),Z3712⟩,⟨(R u70 Z1089 70),(R u71 Z1988 71),(R Z2856 u117 117),Z3882⟩⟩,⟨⟨⟨Z478,Z4165,Z478,Z478⟩,(R u26 Z1390 26),(R (R Z2327 u105 105) u125 125),(R (R Z3314 u96 96) u112 112)⟩,⟨(R u70 Z679 70),(R Z1584 u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3510⟩,⟨Z905,(R u100 Z1835 100),(R u100 Z2689 100),Z3762⟩,⟨(R u7 Z1129 7),(R u100 Z2049 100),Z2903,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4088,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1186 u8 8),Z2161,Z3096⟩,⟨Z557,Z1466,Z2365,Z3352⟩,⟨Z735,(R u65 Z1679 65),(R Z2566 u58 58),Z3596⟩,⟨Z988,(R u6 Z1912 6),Z2793,Z3828⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4129,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1260 121),(R (R Z2217 u105 105) u123 123),Z3199⟩,⟨Z610,(R u32 (R u26 Z1493 26) 32),(R u48 Z2390 48),Z3412⟩,⟨(R u65 Z821 65),(R u100 Z1733 100),(R (R Z2618 u52 52) u59 59),Z3645⟩,⟨(R (R Z1056 u69 69) u117 117),(R u70 Z1950 70),Z2824,Z3864⟩⟩,⟨⟨⟨(R u26 Z431 26),(R (R Z4153 u53 53) u117 117),(R u26 Z431 26),(R u26 Z431 26)⟩,(R u91 Z1360 91),Z2280,Z3246⟩,⟨(R u6 Z648 6),(R u32 Z1543 32),(R Z2429 u112 112),Z3446⟩,⟨(R u26 Z863 26),Z1784,Z2677,Z3718⟩,⟨(R u70 Z1097 70),(R u71 Z1997 71),Z2863,Z3886⟩⟩,⟨⟨(R (R Z499 u3 3) u27 27),(R u32 Z1394 32),(R u48 Z2331 48),Z3318⟩,⟨(R u7 Z694 7),(R (R u32 Z1609 32) u64 64),(R u57 Z2496 57),Z3521⟩,⟨(R u91 Z926 91),(R u100 Z1841 100),(R u100 Z2693 100),Z3775⟩,⟨(R u71 Z1144 71),(R u57 Z2072 57),Z2909,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4045,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1153 71),(R u57 Z2081 57),(R u57 Z2928 57)⟩,⟨Z507,(R (R Z1427 u90 90) u96 96),Z2336,Z3324⟩,⟨(R u7 Z703 7),Z1640,(R u121 Z2516 121),Z3548⟩,⟨Z937,(R u100 Z1850 100),Z2766,Z3784⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4117,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1210 u72 72) u96 96),(R Z2169 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨Z575,(R Z1479 u125 125),(R Z2378 u112 112),Z3375⟩,⟨(R u32 Z751 32),Z1698,Z2579,Z3615⟩,⟨Z1002,(R u6 Z1924 6),(R Z2801 u117 117),Z3837⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z4135 u53 53) u117 117),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u26 Z1286 26),(R u100 Z2251 100),(R (R Z3207 u122 122) u125 125)⟩,⟨Z622,(R u26 Z1500 26),Z2396,Z3424⟩,⟨(R u65 Z832 65),Z1760,Z2633,Z3672⟩,⟨(R u6 Z1067 6),(R u7 Z1967 7),Z2840,Z3875⟩⟩,⟨⟨⟨Z451,(R (R Z4158 u53 53) u117 117),Z451,Z451⟩,(R (R u91 Z1373 91) u123 123),(R Z2302 u61 61),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u70 Z664 70),(R u91 Z1571 91),(R u48 Z2437 48),Z3491⟩,⟨Z884,(R u100 Z1827 100),Z2682,Z3733⟩,⟨Z1110,(R u71 Z2004 71),(R (R Z2885 u52 52) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4080,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1163,Z2126,Z3052⟩,⟨(R u91 Z519 91),(R Z1451 u61 61),(R u48 Z2343 48),Z3331⟩,⟨(R u71 Z721 71),(R u1 Z1653 1),(R u121 Z2529 121),Z3566⟩,⟨Z951,(R (R Z1875 u5 5) u53 53),Z2771,Z3810⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4121,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 (R u26 Z1223 26) 57),(R Z2192 u44 44),Z3158⟩,⟨Z580,(R u32 Z1485 32),(R u48 Z2383 48),Z3382⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R Z1716 u2 2) u36 36),(R Z2591 u122 122),Z3620⟩,⟨Z1031,(R u70 Z1938 70),Z2806,Z3854⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4139,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R u26 Z1294 26) u58 58),(R u100 Z2258 100),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z631 u69 69),(R (R Z1529 u90 90) u96 96),Z2419,Z3433⟩,⟨Z845,(R u100 Z1773 100),(R Z2642 u123 123),Z3707⟩,⟨(R u6 Z1076 6),(R u7 Z1976 7),(R Z2853 u117 117),Z3879⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z4162,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u32 (R u26 Z1387 26) 32),(R (R Z2323 u105 105) u125 125),Z3295⟩,⟨(R u70 Z674 70),Z1576,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3505⟩,⟨(R (R Z897 u66 66) u90 90),(R u100 Z1832 100),Z2686,Z3758⟩,⟨(R u7 Z1120 7),(R u48 Z2025 48),Z2890,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R (R Z4085 u53 53) u117 117),(R u100 Z187 100),(R u100 Z187 100)⟩,Z1176,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R Z550 u44 44),Z1457,Z2361,Z3339⟩,⟨(R u71 Z729 71),(R u65 Z1670 65),(R (R Z2562 u52 52) u58 58),Z3589⟩,⟨Z981,(R (R Z1901 u69 69) u117 117),Z2790,Z3824⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4126,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 (R u91 Z1255 91) 121),Z2201,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z601 u5 5),Z1490,(R u48 Z2387 48),Z3388⟩,⟨(R u1 Z806 1),Z1727,Z2606,Z3641⟩,⟨(R (R Z1053 u69 69) u117 117),(R u70 Z1946 70),Z2814,Z3861⟩⟩,⟨⟨⟨Z421,Z4150,Z421,Z421⟩,(R u91 Z1353 91),Z2265,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u6 Z642 6),(R u32 Z1536 32),Z2424,Z3441⟩,⟨(R u26 Z856 26),(R u100 Z1778 100),Z2674,Z3713⟩,⟨(R u70 Z1091 70),(R u71 Z1991 71),(R Z2858 u117 117),Z3883⟩⟩,⟨⟨⟨Z481,Z4166,Z481,Z481⟩,(R u26 Z1391 26),(R (R Z2328 u105 105) u125 125),(R (R Z3315 u96 96) u112 112)⟩,⟨Z686,(R u32 Z1593 32),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3512⟩,⟨Z911,(R u100 Z1836 100),(R u100 Z2690 100),Z3763⟩,⟨(R u7 Z1130 7),(R (R Z2061 u72 72) u112 112),Z2906,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4089,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1190,(R (R Z2164 u105 105) u122 122),Z3097⟩,⟨Z561,Z1468,Z2372,Z3353⟩,⟨Z739,(R u65 Z1682 65),(R (R Z2567 u52 52) u58 58),Z3610⟩,⟨Z989,(R u6 Z1918 6),Z2794,Z3829⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4130,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1261 121),(R (R Z2219 u105 105) u123 123),Z3200⟩,⟨Z613,(R u32 (R u26 Z1494 26) 32),(R u48 Z2392 48),Z3413⟩,⟨(R u65 Z824 65),Z1736,Z2624,Z3651⟩,⟨Z1057,(R u70 Z1951 70),(R Z2829 u53 53),Z3866⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4154,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u91 Z1365 91),(R Z2297 u61 61),Z3247⟩,⟨(R u6 Z650 6),(R u32 Z1544 32),(R Z2430 u112 112),Z3458⟩,⟨(R Z868 u2 2),Z1786,Z2678,Z3719⟩,⟨(R u70 Z1100 70),(R u71 Z1999 71),Z2869,Z4015⟩⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u91 Z1409 91),(R u48 Z2332 48),Z3319⟩,⟨(R u7 Z695 7),(R (R u32 Z1610 32) u64 64),(R u57 Z2497 57),Z3522⟩,⟨(R u91 Z929 91),(R u100 Z1846 100),Z2695,Z3776⟩,⟨(R u71 Z1146 71),(R u57 Z2074 57),Z2910,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),(R u57 Z2083 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u91 Z510 91),Z1428,(R u48 Z2340 48),Z3325⟩,⟨(R u7 Z706 7),(R u1 Z1644 1),(R u121 Z2522 121),Z3550⟩,⟨(R u91 Z939 91),(R u100 Z1851 100),Z2767,Z3787⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4118 u53 53) u117 117),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1214 u72 72) u96 96),Z2170,(R (R Z3102 u122 122) u123 123)⟩,⟨Z577,(R Z1480 u125 125),(R Z2379 u112 112),Z3376⟩,⟨(R u48 Z752 48),Z1701,Z2583,Z3616⟩,⟨Z1004,(R u6 Z1925 6),(R Z2802 u117 117),Z3839⟩⟩,⟨⟨⟨Z391,Z4136,Z391,Z391⟩,(R (R u26 Z1291 26) u58 58),Z2252,(R (R Z3209 u122 122) u125 125)⟩,⟨Z625,Z1516,Z2398,Z3425⟩,⟨(R u65 Z834 65),Z1763,Z2636,Z3689⟩,⟨(R u6 Z1069 6),(R u7 Z1968 7),Z2841,Z3876⟩⟩,⟨⟨⟨Z454,(R (R Z4159 u53 53) u117 117),Z454,Z454⟩,(R (R u91 Z1374 91) u123 123),Z2304,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u70 Z667 70),(R u91 Z1572 91),(R u48 Z2439 48),Z3495⟩,⟨(R (R Z892 u66 66) u90 90),(R u100 Z1828 100),(R u100 Z2683 100),Z3735⟩,⟨(R u7 Z1113 7),Z2005,Z2887,Z4025⟩⟩⟩,⟨⟨⟨⟨Z141,Z4081,Z141,Z141⟩,(R u32 Z1168 32),Z2135,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z522 u67 67),(R Z1452 u61 61),(R u48 Z2345 48),Z3333⟩,⟨(R u71 Z723 71),(R u1 Z1655 1),(R Z2537 u117 117),Z3568⟩,⟨(R Z973 u52 52),Z1880,(R Z2776 u53 53),Z3816⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4122,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 (R u26 Z1225 26) 57),(R (R Z2193 u44 44) u59 59),Z3178⟩,⟨Z590,(R u26 Z1486 26),(R u48 Z2384 48),Z3384⟩,⟨Z792,(R u100 Z1721 100),(R Z2592 u122 122),Z3632⟩,⟨Z1032,(R u70 Z1940 70),Z2811,Z3858⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4147,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u26 Z1295 26) u58 58),Z2259,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z633,(R (R Z1530 u90 90) u96 96),Z2420,Z3434⟩,⟨(R u26 Z847 26),(R u100 Z1774 100),(R Z2644 u123 123),Z3708⟩,⟨(R u6 Z1077 6),(R u7 Z1977 7),(R Z2854 u117 117),Z3880⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z4163,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R u32 (R u26 Z1388 26) 32),(R (R Z2325 u105 105) u125 125),Z3301⟩,⟨(R u70 Z676 70),(R u91 Z1578 91),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3508⟩,⟨Z898,(R u100 Z1833 100),(R u100 Z2687 100),Z3759⟩,⟨(R u7 Z1126 7),(R (R Z2034 u8 8) u36 36),Z2893,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4086,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u32 Z1178 32),(R Z2142 u58 58),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R Z553 u44 44),Z1460,Z2362,Z3341⟩,⟨(R u71 Z730 71),(R u65 Z1673 65),(R (R Z2563 u52 52) u58 58),Z3591⟩,⟨Z982,(R (R Z1902 u69 69) u117 117),Z2791,Z3826⟩⟩,⟨⟨⟨Z368,(R (R Z4127 u53 53) u117 117),Z368,Z368⟩,(R u121 (R u91 Z1257 91) 121),Z2203,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z602 u5 5),Z1491,(R u48 Z2388 48),Z3390⟩,⟨(R u1 Z811 1),(R u100 Z1730 100),(R (R Z2615 u52 52) u59 59),Z3642⟩,⟨(R (R Z1054 u69 69) u117 117),(R u70 Z1947 70),Z2815,Z3862⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4151,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u91 Z1354 91),(R u100 Z2269 100),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u6 Z644 6),(R u32 Z1537 32),Z2425,Z3443⟩,⟨Z858,(R u100 Z1780 100),Z2675,Z3715⟩,⟨(R u70 Z1093 70),(R u71 Z1993 71),Z2859,Z3884⟩⟩,⟨⟨⟨Z487,Z4167,Z487,Z487⟩,(R u32 Z1392 32),Z2329,(R (R Z3316 u96 96) u112 112)⟩,⟨(R u7 Z688 7),(R u32 Z1595 32),Z2488,Z3517⟩,⟨(R (R Z919 u3 3) u27 27),(R u100 Z1837 100),Z2691,Z3764⟩,⟨(R u71 Z1139 71),(R u57 Z2067 57),Z2907,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4113,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1193,(R (R Z2166 u105 105) u122 122),Z3098⟩,⟨Z563,(R Z1476 u125 125),Z2374,Z3359⟩,⟨(R u32 Z745 32),(R u65 Z1685 65),Z2568,Z3611⟩,⟨Z998,(R u6 Z1920 6),Z2796,Z3830⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4131,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u26 Z1274 26),(R (R Z2220 u105 105) u123 123),Z3204⟩,⟨Z616,(R u32 Z1496 32),Z2393,Z3415⟩,⟨(R u65 Z826 65),(R Z1744 u66 66),Z2626,Z3663⟩,⟨(R u6 Z1060 6),Z1958,Z2837,Z3868⟩⟩,⟨⟨⟨(R u26 Z437 26),Z4155,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R u91 Z1370 91) u123 123),Z2298,Z3257⟩,⟨(R u6 Z651 6),Z1549,(R Z2431 u112 112),Z3462⟩,⟨Z872,Z1789,(R u100 Z2679 100),Z3721⟩,⟨(R u70 Z1102 70),(R u71 Z2000 71),(R (R Z2880 u52 52) u64 64),Z4018⟩⟩,⟨⟨(R u91 Z503 91),(R u91 Z1410 91),(R u48 Z2333 48),Z3320⟩,⟨(R u7 Z697 7),(R (R u32 Z1611 32) u64 64),(R u57 Z2502 57),Z3524⟩,⟨Z931,(R u100 Z1847 100),Z2753,Z3778⟩,⟨(R u71 Z1148 71),(R u57 Z2076 57),Z2911,Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313064 ok2313064)
