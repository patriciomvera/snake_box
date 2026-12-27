import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2115874 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375401) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 125356405981236) (lf 55528894341157) (lf 55528894341157)) (lf 55530236715075) (lf 7181459491)) (node (node (lf 1433745) (lf 3424597) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 128107668906181) (lf 1117020816129425576)) (node (node (lf 2080579607) (lf 3408255) (lf 2080579607) (lf 2080579607)) (lf 483379) (lf 5436465229) (lf 1144045712696983758)) (node (node (lf 12684861595) (lf 15704580202) (lf 12684861595) (lf 12684861595)) (lf 855786745484361882) (lf 136903761928345) (lf 141304291852512))) (node (node (node (lf 303109) (lf 3506485) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 117661166649416) (lf 1368103) (lf 1368103)) (lf 125908377215173) (lf 1603340847750594596)) (node (node (lf 1450129) (lf 3277151) (lf 1450129) (lf 1450129)) (lf 7315365933) (lf 120410416455883) (lf 131407411962059)) (node (node (lf 18143619751945) (lf 12080685108) (lf 18143619751945) (lf 18143619751945)) (lf 11363464594523139899412) (lf 51132995510293) (lf 811059)) (node (node (lf 10805829787) (lf 14228267092) (lf 10805829787) (lf 10805829787)) (lf 12685058205) (lf 1826911) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 3440961) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 14631485526) (lf 1384489) (lf 1384489)) (lf 98531217785703672605851654) (lf 1044961022799544484)) (node (node (lf 12013756563) (lf 3359083) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 6241755205) (lf 13429720636300764741676)) (node (node (lf 6789122479188201341064) (lf 15436128358) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 170428463464470) (lf 1540282755446358038) (lf 140754200363192)) (node (node (lf 123705863938201) (lf 17046839422) (lf 123705863938201) (lf 123705863938201)) (lf 8523341855) (lf 122610245099679) (lf 3391763))) (node (node (node (lf 9887797121271134814212) (lf 3375433) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289417) (lf 16644833400) (lf 128104984289417) (lf 128104984289417)) (lf 44535120453701) (lf 1071984270166999238)) (node (node (lf 117108257235091) (lf 3473779) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 5302214727) (lf 7449927727)) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455803985946) (lf 119311441764505) (lf 1720444884026638398)) (node (node (lf 12013838499) (lf 109962437656616) (lf 12013838499) (lf 12013838499)) (lf 1597507) (lf 141302345375905) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3506473) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 139650057355316) (lf 99517145063587) (lf 99517145063587)) (lf 55530505183301) (lf 15369789603)) (node (node (lf 1695879) (lf 3359063) (lf 1695879) (lf 1695879)) (lf 837765199746654370) (lf 128107132035209) (lf 1925227)) (node (node (lf 5838659603) (lf 57349) (lf 5838659603) (lf 5838659603)) (lf 3959840787) (lf 123709085573321) (lf 1144045712428351662)) (node (node (lf 846764701413228692) (lf 17046757502) (lf 846764701413228692) (lf 846764701413228692)) (lf 4094124061) (lf 9150562459341049888920) (lf 3219847))) (node (node (node (lf 1351813) (lf 3424567) (lf 1351813) (lf 1351813)) (node (lf 6912548903) (lf 126457259802696) (lf 6912548903) (lf 6912548903)) (lf 8412670170696942895236) (lf 130307766132963)) (node (node (lf 1812111379) (lf 3375461) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 129207314800843) (lf 1071986469458690218)) (node (node (lf 1261025489527668744) (lf 13422862408) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103915996995733) (lf 1531274456545656852) (lf 1851570)) (node (node (lf 10671579287) (lf 1786001) (lf 10671579287) (lf 10671579287)) (lf 4228341807) (lf 1576329145188204574) (lf 3178765))) (node (node (node (lf 6198790635083801870468) (lf 3391811) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333091880732508196) (lf 128657222615126) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 127007083520195) (lf 61029808136231)) (node (node (lf 46730922074131) (lf 3309933) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 14027432139) (lf 15906726093)) (node (node (lf 7969822190145161560200) (lf 16644087928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973658265) (lf 122610110881991) (lf 1153058409375531192)) (node (node (lf 1008894837687255184) (lf 109961363914776) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139650796044462) (lf 140202699579551) (lf 3195157))) (node (node (node (lf 1286277) (lf 3162443) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 136354743648356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12101424440460528091144) (lf 1071983720075411622)) (node (node (lf 99516339658901) (lf 3375481) (lf 99516339658901) (lf 99516339658901)) (lf 401455) (lf 7449862223) (lf 61030076833871)) (node (node (lf 1286173) (lf 14228185172) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 136903762043081) (lf 141304358887615)) (node (node (lf 15235080355) (lf 15033761832) (lf 15235080355) (lf 15235080355)) (lf 5033746499) (lf 1153045214564843680) (lf 3244321)))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 14631256122) (lf 125906229436579) (lf 125906229436579)) (lf 112713432342723) (lf 15772442819)) (node (node (lf 927837191354318982) (lf 3490135) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 8560226109437932765320) (lf 13355938164705535279146)) (node (node (lf 118208171548823) (lf 1187845) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 1008921229322158224) (lf 7315529777)) (node (node (lf 4228128799) (lf 11275477032) (lf 4228128799) (lf 4228128799)) (lf 4094074909) (lf 14899962058) (lf 3318163))) (node (node (node (lf 319495) (lf 3359035) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 117661971955796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 47833655337027) (lf 130307497681061)) (node (node (lf 5570224147) (lf 3506533) (lf 5570224147) (lf 5570224147)) (lf 12684992677) (lf 1053962173398221003) (lf 1941613)) (node (node (lf 101715631349911) (lf 14362386518) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163571364) (lf 118761551593620) (lf 3080313)) (node (node (lf 14966579351) (lf 15302008932) (lf 14966579351) (lf 14966579351)) (lf 516127) (lf 123710025195679) (lf 3293453))) (node (node (node (lf 368657) (lf 3227973) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 15302606948) (lf 101716168335525) (lf 101716168335525)) (lf 127007486173379) (lf 1612349146650951718)) (node (node (lf 46731190542357) (lf 3408241) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 15906513101) (lf 1067481769849749676)) (node (node (lf 1270031589472165906) (lf 1187975) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 101716906541208) (lf 999917878962077846) (lf 2097340)) (node (node (lf 3422855203) (lf 15033630744) (lf 3422855203) (lf 3422855203)) (lf 4228358193) (lf 9371950412022486253726) (lf 3162391))) (node (node (node (lf 1679517) (lf 3342667) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 139653412798566) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119310502125765) (lf 136904835915977)) (node (node (lf 6641530511650192507012) (lf 3473785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318524526761) (lf 16040730831) (lf 110621361574202983892762670)) (node (node (lf 2214830101) (lf 1785991) (lf 2214830101) (lf 2214830101)) (lf 103916399583387) (lf 136904298930389) (lf 140754603065534)) (node (node (lf 1351717) (lf 136350717116456) (lf 1351717) (lf 1351717)) (lf 13356277955) (lf 6913040483) (lf 3195173)))) (node (node (node (node (lf 873787397950718084) (lf 3375413) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 128655343566906) (lf 125906229502117) (lf 125906229502117)) (lf 125907840311491) (lf 59930162520101)) (node (node (lf 401425) (lf 3244381) (lf 401425) (lf 401425)) (lf 3288703013) (lf 1663051) (lf 131407546245323)) (node (node (lf 1253401) (lf 10201636888) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 5839151171) (lf 1657385143260282928)) (node (node (lf 6375596059) (lf 12483436602) (lf 6375596059) (lf 6375596059)) (lf 12685107381) (lf 122060489179290) (lf 3449251))) (node (node (node (lf 1368199) (lf 3277117) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 126458065109076) (lf 127005338427555) (lf 127005338427555)) (lf 56630687899719) (lf 128108474179749)) (node (node (lf 10403094675) (lf 3424615) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 7315497035) (lf 59930565189709)) (node (node (lf 101715631349909) (lf 1835141) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163456660) (lf 52232641470487) (lf 141303956185273)) (node (node (lf 2214846489) (lf 15704662122) (lf 2214846489) (lf 2214846489)) (lf 4228341791) (lf 140202833862863) (lf 3244303))) (node (node (node (lf 630789) (lf 3211591) (lf 630789) (lf 630789)) (node (lf 128104447402121) (lf 17047437438) (lf 128104447402121) (lf 128104447402121)) (lf 8486430125394151096454) (lf 131407277777095)) (node (node (lf 83418980732527781374738436) (lf 3539313) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226795) (lf 5436465227) (lf 7449960527)) (node (node (lf 120407060603027) (lf 11275395112) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 122060220711062) (lf 69826438225983)) (node (node (lf 3422904355) (lf 136349643374616) (lf 3422904355) (lf 3422904355)) (lf 175926021685280) (lf 141302345490641) (lf 3424537))) (node (node (node (lf 385041) (lf 3244369) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 128107132035271) (lf 136904835899561)) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 434227) (lf 14966972615) (lf 140203773485263)) (node (node (lf 6241361941) (lf 15301927012) (lf 6241361941) (lf 6241361941)) (lf 855787295844221098) (lf 136903762026649) (lf 17249067257)) (node (node (lf 55528894275619) (lf 116560312827956) (lf 55528894275619) (lf 55528894275619)) (lf 15235342531) (lf 7181492323) (lf 3162407))))) (node (node (node (node (node (lf 286739) (lf 3408169) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 126455917625396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55530505150531) (lf 15504023779)) (node (node (lf 1695889) (lf 3473749) (lf 1695889) (lf 1695889)) (lf 129204361715875) (lf 119310502109321) (lf 1049465172316979368)) (node (node (lf 47830836387863) (lf 3441023) (lf 47830836387863) (lf 47830836387863)) (lf 417827) (lf 5436465225) (lf 1144045712696983726)) (node (node (lf 10805813397) (lf 16643981319) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 9150593986187843240136) (lf 3162371))) (node (node (node (lf 565253) (lf 3522869) (lf 565253) (lf 565253)) (node (lf 2751782947) (lf 14631370824) (lf 2751782947) (lf 2751782947)) (lf 125908377247941) (lf 1603336999258325028)) (node (node (lf 1712273) (lf 3318163) (lf 1712273) (lf 1712273)) (lf 11879686315) (lf 120410282221763) (lf 131407411962027)) (node (node (lf 1261025489527685140) (lf 12482723845) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387141674136010772) (lf 1531274456545771588) (lf 679987)) (node (node (lf 10805829783) (lf 14362001425) (lf 10805829783) (lf 10805829783)) (lf 851282596235411612) (lf 69825364418639) (lf 3178761))) (node (node (node (lf 79791760533807327459983364) (lf 3473729) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 15034138710) (lf 26940786663461) (lf 26940786663461)) (lf 98531217821735768159698950) (lf 1062975421309026468)) (node (node (lf 801725406134829203) (lf 3391851) (lf 801725406134829203) (lf 801725406134829203)) (lf 3154468903) (lf 7315497029) (lf 15906726117)) (node (node (lf 7969714099905612644488) (lf 15704342533) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 170427658059798) (lf 1540278906820018198) (lf 140754200232120)) (node (node (lf 725166411895472272) (lf 92369177608216) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551866543) (lf 140202699612367) (lf 3490067))) (node (node (node (lf 1286289) (lf 3457353) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 17047486590) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 40136939708425) (lf 1071984270166999206)) (node (node (lf 99516339626131) (lf 3506547) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 6375989323) (lf 8523735119)) (node (node (lf 837756402579759250) (lf 13422362631) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 123709622509769) (lf 1720444884026638398)) (node (node (lf 15235063971) (lf 116559507521576) (lf 15235063971) (lf 15235063971)) (lf 4765294659) (lf 1153045214564909264) (lf 3277083)))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 109963645616186) (lf 125905424130211) (lf 125905424130211)) (lf 55531042054213) (lf 15772475619)) (node (node (lf 1433759) (lf 3408215) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 128107668906121) (lf 61030076801067)) (node (node (lf 5838725143) (lf 1089543) (lf 5838725143) (lf 5838725143)) (lf 12550840499) (lf 123709085556937) (lf 7449976913)) (node (node (lf 1302559) (lf 10200743953) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 9150593986187843141784) (lf 3227907))) (node (node (node (lf 1613957) (lf 3473719) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 128656283091016) (lf 56628003266595) (lf 56628003266595)) (lf 8412670172895966150788) (lf 128108474425541)) (node (node (lf 3422724115) (lf 3391845) (lf 3422724115) (lf 3422724115)) (lf 11879686309) (lf 129207314768067) (lf 1071986469458493610)) (node (node (lf 84122774184073) (lf 14227767301) (lf 84122774184073) (lf 84122774184073)) (lf 99517816152213) (lf 119311307415701) (lf 2039929)) (node (node (lf 12819095707) (lf 1835025) (lf 12819095707) (lf 12819095707)) (lf 4228341791) (lf 123710025195735) (lf 3195149))) (node (node (node (lf 7379382255801213173892) (lf 3490115) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333088032240467976) (lf 136353804124246) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 118211393167559) (lf 1612349146651181126)) (node (node (lf 46731190509587) (lf 3285391) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 13758980293) (lf 15906726061)) (node (node (lf 1269787) (lf 17046683653) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 122610110881943) (lf 17248919741)) (node (node (lf 1335331) (lf 116558433779736) (lf 1335331) (lf 1335331)) (lf 139650796044446) (lf 8265145767599913156766) (lf 3227925))) (node (node (node (lf 1417349) (lf 3195211) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 139653278580836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1477220814650114056) (lf 136904835916005)) (node (node (lf 117108525703317) (lf 3408249) (lf 117108525703317) (lf 117108525703317)) (lf 3288703017) (lf 14027448523) (lf 61030076833839)) (node (node (lf 2214830107) (lf 14362001415) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 119311441666201) (lf 141304358756543)) (node (node (lf 12013887651) (lf 125355600674856) (lf 12013887651) (lf 12013887651)) (lf 5570617411) (lf 9445746397715736690848) (lf 3277089)))) (node (node (node (node (lf 1335443) (lf 3260715) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 15033909306) (lf 99517413531813) (lf 99517413531813)) (lf 117111478853827) (lf 15772442787)) (node (node (lf 1187857) (lf 3539287) (lf 1187857) (lf 1187857)) (lf 3288703019) (lf 8560262138234951729288) (lf 13355929156955920744490)) (node (node (lf 711652314142883974) (lf 1089553) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824083) (lf 5839167571) (lf 202317522370640)) (node (node (lf 6375612447) (lf 12080021521) (lf 6375612447) (lf 6375612447)) (lf 11658617006051033448476) (lf 14899962010) (lf 3326211))) (node (node (node (lf 581639) (lf 3391803) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 14631469140) (lf 96218610196643) (lf 96218610196643)) (lf 56629748359235) (lf 125909316706469)) (node (node (lf 5570256915) (lf 3539301) (lf 5570256915) (lf 5570256915)) (lf 15906218149) (lf 1679437) (lf 7315742821)) (node (node (lf 101715094462601) (lf 1785861) (lf 101715094462601) (lf 101715094462601)) (lf 846777897163571348) (lf 14295793812) (lf 3080313)) (node (node (lf 14966841503) (lf 15435874321) (lf 14966841503) (lf 14966841503)) (lf 1040447) (lf 123710025162959) (lf 3326221))) (node (node (node (lf 630801) (lf 3293509) (lf 630801) (lf 630801)) (node (lf 92919941079177) (lf 15436824678) (lf 92919941079177) (lf 92919941079177)) (lf 127008023044291) (lf 131407277777123)) (node (node (lf 46732801155093) (lf 3441009) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 15906480325) (lf 1957999)) (node (node (lf 1270046982769180699) (lf 10200743943) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 136351858458792) (lf 122060287959190) (lf 1933500)) (node (node (lf 2886000675) (lf 125354526933016) (lf 2886000675) (lf 2886000675)) (lf 4094042145) (lf 123710025179345) (lf 3227927))) (node (node (node (lf 1679533) (lf 3457357) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 136355146301546) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128106595147973) (lf 136904835915945)) (node (node (lf 7822122132367603810436) (lf 3506553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318457409680) (lf 13893198023) (lf 140203773485287)) (node (node (lf 4093911069) (lf 1835015) (lf 4093911069) (lf 4093911069)) (lf 105015911276699) (lf 123709622493337) (lf 140754602934462)) (node (node (lf 29139809902627) (lf 139649252048936) (lf 29139809902627) (lf 29139809902627)) (lf 13624713411) (lf 7181475939) (lf 3227941)))) (node (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 136351925076026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377182403) (lf 55531981545509)) (node (node (lf 663569) (lf 3277149) (lf 663569) (lf 663569)) (lf 7315267629) (lf 1486230763086635074) (lf 130307900334283)) (node (node (lf 18143619768341) (lf 11274616837) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136125476) (lf 5839151123) (lf 202317522141232)) (node (node (lf 4228112407) (lf 13422362641) (lf 4228112407) (lf 4228112407)) (lf 12685107373) (lf 191321265045532) (lf 3482023))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 128657088397396) (lf 783718705347707014) (lf 783718705347707014)) (lf 56630687883331) (lf 130307497435301)) (node (node (lf 12013707411) (lf 3457383) (lf 12013707411) (lf 12013707411)) (lf 3288719403) (lf 5436448837) (lf 59930565189677)) (node (node (lf 101715094446217) (lf 15301640197) (lf 101715094446217) (lf 101715094446217)) (lf 4228276247) (lf 47834326425623) (lf 141303956054201)) (node (node (lf 2214830105) (lf 16643981329) (lf 2214830105) (lf 2214830105)) (lf 8523341883) (lf 140202833862815) (lf 3260687))) (node (node (node (lf 368669) (lf 3227975) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 15302656100) (lf 128104984289445) (lf 128104984289445)) (lf 8486466157489772093574) (lf 128108608413863)) (node (node (lf 83418980840616371454885892) (lf 3359091) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452267) (lf 5436465223) (lf 7449960495)) (node (node (lf 120409073885339) (lf 12080021511) (lf 120409073885339) (lf 120409073885339)) (lf 94902964506261946789871642) (lf 123709622509781) (lf 210015244632158)) (node (node (lf 87650737709102135901454371) (lf 139648178307096) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969645944864) (lf 123710025113761) (lf 3490073))) (node (node (node (lf 647185) (lf 3342673) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 128107668906183) (lf 128108474212521)) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 16040714439) (lf 140203773485231)) (node (node (lf 6241624093) (lf 15435874311) (lf 6241624093) (lf 6241624093)) (lf 855787295844221082) (lf 136904298930377) (lf 17249067233)) (node (node (lf 29140078370853) (lf 117659824472116) (lf 29140078370853) (lf 29140078370853)) (lf 1017924579749298371) (lf 6913024067) (lf 3211559))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 128654940913716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042021443) (lf 15772459235)) (node (node (lf 1302663) (lf 3490133) (lf 1302663) (lf 1302663)) (lf 129205167055019) (lf 128106595131529) (lf 1117020816129196200)) (node (node (lf 5838675991) (lf 3473791) (lf 5838675991) (lf 5838675991)) (lf 417811) (lf 5436448841) (lf 1076488969238724782)) (node (node (lf 12684894365) (lf 16644104312) (lf 12684894365) (lf 12684894365)) (lf 4094124085) (lf 8265118743802991411352) (lf 3187075))) (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 15034024008) (lf 3154452519) (lf 3154452519)) (lf 7822338331541218279556) (lf 13134568224772871192612)) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 129207314784459) (lf 129207851638955)) (node (node (lf 1261021641035644936) (lf 12483338298) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103916265447603) (lf 1531274456545771540) (lf 203416228479026)) (node (node (lf 12819112095) (lf 14362484822) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 69825364418591) (lf 3211529))) (node (node (node (lf 79791760605864921497911300) (lf 3522881) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 125358687682646) (lf 22542605918217) (lf 22542605918217)) (lf 113812943986883) (lf 1062977070777794724)) (node (node (lf 1220629) (lf 3441003) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 7315628109) (lf 130307900350669)) (node (node (lf 7969822186296669536392) (lf 15704563818) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 170428463366166) (lf 1540282755446259734) (lf 136904768684216)) (node (node (lf 1008894837821505680) (lf 98966247473176) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 140200551866527) (lf 140202699612319) (lf 3522835))) (node (node (node (lf 1417361) (lf 3490121) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 126459138850916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 44535120437257) (lf 1044962122311188646)) (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 6375989319) (lf 8523735087)) (node (node (lf 981871590655615122) (lf 13422878792) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834533905444192282) (lf 136904298930391) (lf 1720444884026638398)) (node (node (lf 11476983971) (lf 117659019165736) (lf 11476983971) (lf 11476983971)) (lf 5033730115) (lf 1013431976446263456) (lf 3178785)))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 116560715481146) (lf 99517413499043) (lf 99517413499043)) (lf 55531042086981) (lf 15504007363)) (node (node (lf 1695903) (lf 3424599) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 8560262142083443769540) (lf 13355938164705535475786)) (node (node (lf 84023517438318590189256710) (lf 1106053) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148170915) (lf 941365585509941392) (lf 7449976881)) (node (node (lf 2214846491) (lf 10201735192) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 9150593986187708924056) (lf 3285391))) (node (node (node (lf 73735) (lf 3506487) (lf 73735) (lf 73735)) (node (lf 6912532515) (lf 136352864600136) (lf 6912532515) (lf 6912532515)) (lf 8412670172896167501956) (lf 128108474425509)) (node (node (lf 5570207763) (lf 3424613) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 981897982156300482) (lf 1062978719843958954)) (node (node (lf 101715094462613) (lf 14228168788) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447573) (lf 14497259716) (lf 3080313)) (node (node (lf 14966579355) (lf 1835153) (lf 14966579355) (lf 14966579355)) (lf 8523341883) (lf 123710025195727) (lf 3244301))) (node (node (node (lf 7379454313395251101828) (lf 3178821) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1333091880732508168) (lf 139652339056726) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 127007486189767) (lf 1612349146651181094)) (node (node (lf 46732801122323) (lf 3342703) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 15906480331) (lf 15906676941)) (node (node (lf 32437673631771) (lf 17046741118) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280857) (lf 122609976533143) (lf 2097388)) (node (node (lf 2617548835) (lf 117657945423896) (lf 2617548835) (lf 2617548835)) (lf 1144019321196232862) (lf 9371954918371161129118) (lf 3277077))) (node (node (node (lf 1679493) (lf 3244363) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 128658296356966) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477224663142154248) (lf 128108608659657)) (node (node (lf 117110136316053) (lf 3424633) (lf 117110136316053) (lf 117110136316053)) (lf 401453) (lf 14027448519) (lf 69826438291535)) (node (node (lf 1946378261) (lf 14362402902) (lf 1946378261) (lf 1946378261)) (lf 103916399648939) (lf 136903762043033) (lf 140203773386943)) (node (node (lf 15235113123) (lf 126455112319016) (lf 15235113123) (lf 15235113123)) (lf 6644359235) (lf 1153045214162190496) (lf 3522851)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 125356808634426) (lf 125905692598437) (lf 125905692598437)) (lf 125907571876035) (lf 8634112179769926238370)) (node (node (lf 139273) (lf 3178845) (lf 139273) (lf 139273)) (lf 3020251173) (lf 8560262142083443769480) (lf 13355938164155175485482)) (node (node (lf 963857191877664902) (lf 1187973) (lf 963857191877664902) (lf 963857191877664902)) (lf 837768498751226002) (lf 5704933443) (lf 202317522370608)) (node (node (lf 2080595991) (lf 12080783412) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 122060489179290) (lf 3350935))) (node (node (node (lf 1122439) (lf 3440955) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 15034122324) (lf 127004935774371) (lf 127004935774371)) (lf 47834058006599) (lf 130307766132933)) (node (node (lf 82814444134824463330082835) (lf 3359079) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906349229) (lf 5436448843) (lf 7315742797)) (node (node (lf 119307280507017) (lf 1785989) (lf 119307280507017) (lf 119307280507017)) (lf 828761849185206420) (lf 118761551593620) (lf 3080313)) (node (node (lf 8191210140627843104918) (lf 15436226662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341871) (lf 140202833862871) (lf 3162383))) (node (node (node (lf 237573) (lf 3342661) (lf 237573) (lf 237573)) (node (lf 101716168335497) (lf 15705260138) (lf 101716168335497) (lf 101716168335497)) (lf 127008023109831) (lf 128108608643271)) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 1062963875027697860) (lf 7449960551)) (node (node (lf 102815008792731) (lf 10201653272) (lf 102815008792731) (lf 102815008792731)) (lf 136351858458776) (lf 118761685827734) (lf 17181802684)) (node (node (lf 3422871587) (lf 126454038577176) (lf 3422871587) (lf 3422871587)) (lf 1441185969645944864) (lf 141302345490649) (lf 3375385))) (node (node (node (lf 918828892453732484) (lf 3178833) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380318609451) (lf 139653681234026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 110514274869385) (lf 128108608430249)) (node (node (lf 7822230218758660702340) (lf 3539321) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97318323159184) (lf 14966972619) (lf 131407411994831)) (node (node (lf 6241394717) (lf 1835143) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 136903762026697) (lf 1153061708313116862)) (node (node (lf 55528088969251) (lf 102266661453876) (lf 55528088969251) (lf 55528088969251)) (lf 15235326147) (lf 6778806339) (lf 3309861)))) (node (node (node (node (lf 73733) (lf 3424565) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 139650460008506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 117111747322053) (lf 59930162274341)) (node (node (lf 1187977) (lf 3342685) (lf 1187977) (lf 1187977)) (lf 4094009381) (lf 1486246156383649867) (lf 130307900334251)) (node (node (lf 13745439023113) (lf 11275378728) (lf 13745439023113) (lf 13745439023113)) (lf 1387141674136125460) (lf 1744981) (lf 202317387923504)) (node (node (lf 6375596055) (lf 13422960712) (lf 6375596055) (lf 6375596055)) (lf 12685107357) (lf 191321264979996) (lf 3514795))) (node (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 136353669906516) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 56630687948871) (lf 1062977070778040516)) (node (node (lf 10403111059) (lf 3506535) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 6241787981) (lf 7315693645)) (node (node (lf 119307280490633) (lf 15301910628) (lf 119307280490633) (lf 119307280490633)) (lf 3422871575) (lf 52232641372183) (lf 136904835801273)) (node (node (lf 10625473221738958618640) (lf 16644186232) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 69823216705583) (lf 122610245099727) (lf 3293455))) (node (node (node (lf 630813) (lf 3293511) (lf 630813) (lf 630813)) (node (lf 128104447385737) (lf 15436873830) (lf 128104447385737) (lf 128104447385737)) (lf 8486466157489704943750) (lf 131407143526599)) (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 6376005711) (lf 8523735143)) (node (node (lf 120407194820755) (lf 12080701492) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 119311441764553) (lf 210015244632126)) (node (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (lf 175926021586976) (lf 141302345490593) (lf 3162395))) (node (node (node (lf 9961593105864873607174) (lf 3375445) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 119310502125705) (lf 136904835670185)) (node (node (lf 1677910035) (lf 3359103) (lf 1677910035) (lf 1677910035)) (lf 3557187619) (lf 16040845519) (lf 140203773452495)) (node (node (lf 10805813403) (lf 15436144742) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 123709622395033) (lf 141304358969569)) (node (node (lf 55528357437477) (lf 14631206964) (lf 55528357437477) (lf 55528357437477)) (lf 1613893) (lf 6913024035) (lf 3227943))))) (node (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 136351522422836) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 46734412161093) (lf 15369789635)) (node (node (lf 1433735) (lf 3539285) (lf 1433735) (lf 1433735)) (lf 129205167022243) (lf 128107668971721) (lf 1117020815994978472)) (node (node (lf 2080563219) (lf 3539327) (lf 2080563219) (lf 2080563219)) (lf 3959840803) (lf 12396576851988690042896) (lf 1144045712696787118)) (node (node (lf 12684861589) (lf 17046683655) (lf 12684861589) (lf 12684861589)) (lf 4094124077) (lf 9150593986187843240088) (lf 3195139))) (node (node (node (lf 1220741) (lf 3408183) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 125357748158536) (lf 56628003282983) (lf 56628003282983)) (lf 8412634141899923931268) (lf 1603340847750348836)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 120410416439491) (lf 1071986469458690250)) (node (node (lf 1261025489527685128) (lf 13422362629) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101716973740197) (lf 1531270608053633044) (lf 1859763)) (node (node (lf 14966595743) (lf 1785873) (lf 14966595743) (lf 14966595743)) (lf 516155) (lf 1576312102153994270) (lf 3227913))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 126458199326806) (lf 26940786647049) (lf 26940786647049)) (lf 118210990497987) (lf 1892455)) (node (node (lf 29138736029715) (lf 3457387) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 100344827939109294114947140) (lf 130307900350637)) (node (node (lf 7969822190145161576584) (lf 16643981317) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149972701069334) (lf 12617996332616565440534) (lf 1153058409375531192)) (node (node (lf 1008894837821472912) (lf 102264782405656) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 105015844126878) (lf 140202699579599) (lf 3178773))) (node (node (node (lf 1679505) (lf 3539273) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 128658162139236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1477224663142154308) (lf 1071984270166769830)) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (lf 3288719401) (lf 7449731143) (lf 69826438324327)) (node (node (lf 981886983818403986) (lf 14227767303) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559987) (lf 123709622509721) (lf 141304358887647)) (node (node (lf 12013854883) (lf 14631108648) (lf 12013854883) (lf 12013854883)) (lf 5570601027) (lf 1153045214564909216) (lf 3211553)))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 117660227125306) (lf 125905692565667) (lf 125905692565667)) (lf 97926090784102505085681668) (lf 15504007331)) (node (node (lf 1695919) (lf 3473751) (lf 1695919) (lf 1695919)) (lf 1053944578930204834) (lf 7969930299079227113608) (lf 13355938164705535475754)) (node (node (lf 118207768879251) (lf 139269) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 1008921229322190992) (lf 7449747505)) (node (node (lf 2214846487) (lf 11274616849) (lf 2214846487) (lf 2214846487)) (lf 4094074925) (lf 122610245001371) (lf 3293443))) (node (node (node (lf 188423) (lf 3522871) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 139651399532616) (lf 6912598055) (lf 6912598055)) (lf 1630279) (lf 130307497681093)) (node (node (lf 1812127763) (lf 3457381) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 1053955576194228418) (lf 1071985919098699946)) (node (node (lf 119307280507029) (lf 14362001413) (lf 119307280507029) (lf 119307280507029)) (lf 103915996881045) (lf 14497259668) (lf 3080313)) (node (node (lf 12819095703) (lf 15301640209) (lf 12819095703) (lf 12819095703)) (lf 516143) (lf 140202833862875) (lf 3260685))) (node (node (node (lf 237585) (lf 3195205) (lf 237585) (lf 237585)) (node (lf 1333091880732491784) (lf 1835226) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 127008023060679) (lf 1612345298024710182)) (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (lf 11879702699) (lf 14027432133) (lf 15906676909)) (node (node (lf 32437539397651) (lf 1187847) (lf 32437539397651) (lf 32437539397651)) (lf 136901614182553) (lf 122060287959238) (lf 17181802684)) (node (node (lf 2885984291) (lf 14630977560) (lf 2885984291) (lf 2885984291)) (lf 139650795946142) (lf 9371954918370892693662) (lf 3326229))) (node (node (node (lf 1417373) (lf 3293515) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (lf 1477224663142137864) (lf 128108608659625)) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 401449) (lf 14966989007) (lf 69826438291503)) (node (node (lf 4093878299) (lf 1785863) (lf 4093878299) (lf 4093878299)) (lf 103916399648923) (lf 123709622493385) (lf 140754603065566)) (node (node (lf 8338730055520019054755) (lf 128654135607336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 97322144410151951708749891) (lf 1859683) (lf 3178789)))) (node (node (node (node (lf 1597603) (lf 3326251) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 126456320278586) (lf 125906229469349) (lf 125906229469349)) (lf 117111747289283) (lf 1876069)) (node (node (lf 270353) (lf 3195229) (lf 270353) (lf 270353)) (lf 4094009387) (lf 8560262142083443753096) (lf 131407546245347)) (node (node (lf 963857191810515078) (lf 10200743941) (lf 963857191810515078) (lf 963857191810515078)) (lf 1482805) (lf 5704933395) (lf 1657385143260282928)) (node (node (lf 4228112411) (lf 12482723857) (lf 4228112411) (lf 4228112411)) (lf 103916399665309) (lf 14698496154) (lf 3416479))) (node (node (node (lf 1237127) (lf 3522875) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 125358553464916) (lf 127005338443943) (lf 127005338443943)) (lf 56630151028807) (lf 130307766132901)) (node (node (lf 10134659219) (lf 3408231) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 5167996997) (lf 7315742765)) (node (node (lf 119309428007063) (lf 1835013) (lf 119309428007063) (lf 119309428007063)) (lf 846776247694688404) (lf 1761367) (lf 141303956185305)) (node (node (lf 1318945) (lf 15704342545) (lf 1318945) (lf 1318945)) (lf 8523341855) (lf 123710025162911) (lf 3211535))) (node (node (node (lf 368645) (lf 3162439) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 16644784248) (lf 128105521160359) (lf 128105521160359)) (lf 7896134315035445444742) (lf 128108608643239)) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11745452199) (lf 1695823) (lf 8523735147)) (node (node (lf 120407194837147) (lf 11274616839) (lf 120407194837147) (lf 120407194837147)) (lf 136351858360472) (lf 999917878962077846) (lf 2089087)) (node (node (lf 6644097059) (lf 128653061865496) (lf 6644097059) (lf 6644097059)) (lf 175926021685296) (lf 123710025179297) (lf 3408153))) (node (node (node (lf 253969) (lf 3211601) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 139654620758136) (lf 102816082665643) (lf 102816082665643)) (lf 119311039013063) (lf 136904835899593)) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1466419) (lf 16040714443) (lf 131407411994799)) (node (node (lf 4093878293) (lf 15301640199) (lf 4093878293) (lf 4093878293)) (lf 102816351084699) (lf 119311307448473) (lf 140203706269886)) (node (node (lf 29140078338083) (lf 109963242962996) (lf 29140078338083) (lf 29140078338083)) (lf 13624729795) (lf 6778806307) (lf 3326245)))) (node (node (node (node (lf 172037) (lf 3473717) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 116561655005256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125907840344261) (lf 1603340847750594628)) (node (node (lf 1319057) (lf 3162463) (lf 1319057) (lf 1319057)) (lf 7315234853) (lf 1486246156383641666) (lf 130307900137643)) (node (node (lf 18143619768329) (lf 12080021509) (lf 18143619768329) (lf 18143619768329)) (lf 1387137825643986964) (lf 46734814781461) (lf 811091)) (node (node (lf 6375858207) (lf 14227767313) (lf 6375858207) (lf 6375858207)) (lf 12685058221) (lf 1567303803253391388) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583015338118) (lf 139652204838996) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 98530627489893313900199942) (lf 1062977070778040484)) (node (node (lf 12013723795) (lf 3539303) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 7315529805) (lf 7315693613)) (node (node (lf 119309428007061) (lf 15435874309) (lf 119309428007061) (lf 119309428007061)) (lf 170428463464486) (lf 1540282755446358086) (lf 140754200363224)) (node (node (lf 123705863954585) (lf 17046683665) (lf 123705863954585) (lf 123705863954585)) (lf 8523341871) (lf 140202699612375) (lf 3326223))) (node (node (node (lf 630829) (lf 3342663) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 15705309290) (lf 128105521225897) (lf 128105521225897)) (lf 1646665) (lf 127008828350631)) (node (node (lf 99516071190675) (lf 3424627) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 7449747535) (lf 7449927759)) (node (node (lf 120409073901723) (lf 12482723847) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051482) (lf 136903762043093) (lf 210015244501054)) (node (node (lf 11476967587) (lf 102265856147496) (lf 11476967587) (lf 11476967587)) (lf 175925887369248) (lf 141302345441441) (lf 3195163))) (node (node (node (lf 1302673) (lf 3391829) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 128107132035269) (lf 1117020816129425608)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (lf 3557187603) (lf 1712209) (lf 140203773452463)) (node (node (lf 10537361557) (lf 15704342535) (lf 10537361557) (lf 10537361557)) (lf 846779546229620890) (lf 136904298930329) (lf 17249018081)) (node (node (lf 55528894308389) (lf 15033860148) (lf 55528894308389) (lf 55528894308389)) (lf 46734143692867) (lf 7181459523) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p2115874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199260bc2390cc5305652d85651489304e6098a250aca2882609c5690af6290a608c6030c81303e01f8128981b29342af8a3e981711343304c098b422fb25fdcbfb1255301e1198268980b2d5c2934c0391ae218a5c7cb5f171e227c48f4c018d6218f25fec2210cd12e3e5c78b5f08d2245c5fe873111d61e5c43f8b83125615cc49b4bff84420cfa587c023003a2c3a5fec469122e24bc2b3893697f71cc45c18bf9968a23aa5c7cb5f08d2245c39888e911d61e843cb88fd10fe2e3c5c1892b17ef03b42974b8f81f62e3c4974bf587661d725f9c6dd121d2fc61a6874297770d343a04b938c1619825b4c7a1111214fa5afc94716be11a448b8bbb123e2da4010801f069e246c17c831f10361e5c4018b9296bf2d7c4a34bef91fe22a25c7c5530b422fb45c7894a97db0ecc3af4beb962a14fa446c8ef11192f8647f888897772d7c2348917069a2da63a1857f126d2d7e3bf893696a32c1c45448af915e1d743cd890488d304142344ab7956e225a59fc5f9121f10e432549098c0a1ca244fc021003e0be45a8489589ba2eea234c0fb17c2251c080889508d11efe47b889e88d324bc011801f003a1cc447888f30f361e7443187db025206dc49b87bf129616d459f8563124e15642f4842f09fe11a23dfc731126e23a43d088fd104a24bc1d98b5f0e461efa44acbe1128e040449780fb00b201544878023003e242439888e911d61e843cb88fd10fe24dc3bd894b07661d7c3ae84e90dca01f43da8b690f0a24ac44a859d0a511efe487890907661d743af833f09d2169c16588a50f2b01f43ca87be8f1b1eec3c688a10b4d2f860828be097d305842cc4be78e46149a5f2c3f108b1197e32f872897c70be418f4be1925e2f842b2893697c324bc07d8b3f126d2f7e1cc875297bb05841c0480b8f3e202a5edc6ed0eb52016477880497b32cd44544bd796962c125eac02300422c925e9c4210c792f4636e8bcf8be2192a5e6c5f10c9d2f2e2f886dd0c992f265d88802978f171c5e2c6fd0edd2f0e227866097830b740484bbf885e192a5decbb9107d2eee26f875a977323ec40d4bb78b422ed6590875a976716ac2a94bb191f622aa400caa110012ebe4798bad914e1f6a589cb130eb92eae2da87729753113c2ab4ba7883a14b25d2c82511fe20f25d1c79911d92e861e782d906fd1f7647b87dc973f1e64476872e973b19f45a14b9b83660f3a5ccc75f09d21d725cbc3830ea12e56185837a8fbf23e43ef4b93804200745c8c2ef049d2e3e2df8932971b12ac2cb4b8b8e622cdc3af4b898a7e139c3ad4b878dc61d6a5c2c39906f52e0e011801f1703144c29348078f36201a5bfc725103223fc46d4b7d8b7a12a42cc4b7b8b56164a5bcc6cf00e92dde2d0875a96eb2cd440c4b738abe1d0a5b2c56516c92dc62d0875e96c720943d08b6296df15a439f4b6d954220625b5c797116d2da649b875f0ab62d9e2d0855296cb16d42a94b239646201a5b1c80104952d862e0855896bf008c00f88e911d61e843cb88fd10fe149c495855b0aa616842da875f12952d7654c882496b71b4c3314b5996160c6a411c79f10452d5e5a9887e96ab1e8447e875c96a71e5c475873096a31ccc47588fb10360c7a5a7c79d11092d363bf87429697149c45788d711052d264428b47914e20825a2c8fb10fd2d0e1a5874496832b1440f4b3f8aa616ac4994b3d8ef61d3a59dc6dd16731cd43ae8b3791d22cd647f88fc96671cd43258b31960e23a2597c623165b2b743994b2b91da23bc4694b298b7e1562593c4370c952c962f886229647235c4784b21953223f23fec8e70ff920c63d08830963f008400f831e963b113c586480990ca202258bc07d162e1eda58dc66b0e7d21963ce8864963310f429f84e90c952c5e3c487df02a12c564468b1391de240a588c44f0cc9216e473885a961f10e42354b0d8aba1552585c73315b72b6c40d4b09889e15a42aa48138fc6232c4094b0791fe22d2582c40b0c452c0e2f8862096031df42bf874295ff157c2a94afd85f223f448187a10f32206441e8829063a0f6408d834095f70aec1384af98c8218fc269842495df13ec5774af78dfe13ec0484af5850e1aba579c5f30d661a3a578c2350ce61992460c8ff11812bbe170809095db1334154807495d71b5452e4ae98c9a092445a88ff10012b9e266874c95cb0dbc2c94ae384ee0df2570c60f0e512b7e304872895bb22ac56dc8fb11d52b66085810915a52b5e19f864d15ab20ac45dc8d711752b4e116822f15072a0c0024ad183e2190a567c0bf0e512b361e285c90eed2b2e1bd8ac98366164a563c1610b252b163cd88ae958704141a04ac18f2e206c18e4abf8c161ca255ec6430c7a19e410d4aa9800a08045544abb873a2a4255cc6a90d5e0ad42668074956f23e43f34ab58f6e2ace03087890f552ac636a864c955f1e0c0024aad8c2212ac3564aab800a2aa60308783154f23dc3d44aa58e660cfc551c8e9154323fc4124a9f8ef21dba549ca930f692a763bc87709537222454cc7a1152f23a43964a9590d22a4e47b887495231b2c3648074951f12a4546c5c30b212a2e1dd875c9513113c2a74a8788162892222c445150b129c1fd4a8380fa1e1c47c87b695031edc03e4a7f91b623fc4744a7d87ea0fcc3534a7b842e190253cc027017205fc0b1807f00e9) (ReplayFast.packedGroup 6 0x31ac431479987ce26f406d8797104e1e644ca834d131a1e744cc83a706020d0408288638fb626923cec3e7137a036c3cb88270f3226541a6898d069626443eb81f10616218c4d281050f3a2d4e092803f18d9218e1f389bd0fb715944d6479d818a1e6e1cc83368f331cf439d81f1014202740ff8991069e099c4c6822105f20d0c19f8105074a0ecc4d289c118721dca3c4c2290c991e16050809d04c609b41108673156226d21f3cb5301b5091e373864c81b726e446e83e7132230fc4de878501b60d5c39988ed0f32210447487a1104a07fc4ca85f3064a0e0c0f88c6907321c8c4cc83a7048b0cfc12183d681b730fc4de8c3b07ce264439988f10f36218c47487a1104a091c0ff899511ba07c44dc85f301b626340768577066e267417b830b0f1226641d38341067e14ec1228c7d08d5036e61f89bd18760f9c4c8873311e61e743ed88e90f422094123851d03fe26540fa88dd03e226e42f9894f1222320c19b82f70f12146428d81050686001463f824501b61e0a641cc3f137a30ec1f389910e6623cc3ce87db048e03140828c7e990316842c84c7f824a00fc4ce8c6f8ade26b23c2c247187e26f461d853707ce26440ff899503e21e144c6873311d223cc3d0879d104a1f6c637833106720bdc0628105068609140924c6f848e30ec61f89bd07ce26440f881ff132a14dc3c2898d0e6623cc3ce87db11d21e844128399133226b42b7899d007e31ac19a80c5020a0492635c2f710ff04143d4c3a706811e1604f809d00fe2544076833502820c3c08b4247987e26f461d83e7132207fc4ca88dd115621fc0f889b90be6018c48a89a10a261ae43c489ad0f0a31bc19a8331081603141c1899d0a4a15f44c680f3014a1ccc47688f30f321e7442087db048d1e164dc887f11ba0f9c4c881fd03ea07fc4ca8c3b115626842f985130f1207c4041806700c62454634898d0f521e1419b8c5781e6005405c84af0b2e26a23d4c6b918ae14942028c6a8f0b26e40f888ab07ce26440ff8995187e26f461d85f311ba268428987890d720e644cc872506120e0c634898d0e6623cc3ce87db11da1e644208c59048f07d40fe894f1222024c2028521000a1e0c3c287a900c206ec1234c69827e31a419b4c3b9876269263ec3fd0a6531ee358875298f308a43274c778e662a8c1a04c3b915626e461d855b135930ee2f989a1135a158c61d4c75861a0c3c00c46b98be61ae4639c40d0c3d091e1ef82470251315e2f9861f0a52148c35c8c72987f22ac4dc85f3187e315a639c51518d531c641288ff0fa931be2f985130f12149c0628334987f30fc636c99d0af626b2635c94f1222024c06480d1155531a61cc899918cb0c04392478985ee1c92230c7790e990f9e46e81f1137217cc4a78911014202740498789136a11844de867304ce09b4110834b069e26544c681f904020be43598c6518ce2694082872506860f9c289851b104a268400287a10aea1e0c3ea899d0f0a314c2048c3698cf15a42af899d08162682632c8ab0c3d318e1d98c61867e317e589882888c311844dc88ab18b131763a5837898b70ecc1a24c598be6315e359861e88c31e2423089b898ab150c231812498a706ec067812288c311844d6478791f21e1a55acab500f930ae1c18752954f0f4418e429d853a1ede14c83d68f2310bc2a144618e5a23cc3ce87db11da1e6446988e90f422224412861d136a090446188ab0be6253c48887b70cea26746178409080226842b9855b131a2694082879106861c8c17c85431856118414c871c8f2304144a78911012607343c8854308c2118c38e8713024a049c14c82c102e208c40308aa70ff11e464a789110e46146c1a0800505921e3c11887910ffd1ede1fe81f10146028404e826704421edc205899d0afa158c248898d134a10bc2898c41820a150a615c1d106020c1410187ef0f0a1e0c406800507ca1a34615869290a70a7414c83de8f6f26844a789110ade15cc2ad899d131a2694200810506861c8c0e8830505f2150c00284630f06049406dc1270f0a06ec3e380da8f5704141a14789937217cc35986d5048222ac0f8894f1222028404e80930c3e1edc4de872d11d223b447987a10f321e7445a88d30fb6193432587130e2a08840e683e30976118426d829904c61eac4ca820306921fbc3f887f5131a1e143c4879118821e0c3d28853000a011420780c902491ede1fe86470f6e267461fc40b1342213e2b889ac8f6f028c050809d010602044a885690cfa099c61f84908f5721fc40d894f1222024c39688e911da1e843cc8825116a234c326864b0e261c541f184bb08c2136c3db87890f0e1eac427800500c2103c17f80cb0a2e0c740bd85248f6f0af44a780930f6e216403e843f18a30ec40858c4f85f20d02626c6e717e9312e358874c9893144c4d24b8181a62e02623c64d15332a6445a4c45870a0f62621c3990ea131064a78911012603f40808ad2987f08fc00b845c987b0bec1c2831a987726743598c2e987316fc4d44c378f52018261ac5a10bd130ce00b84ae9863144c0698524985f102c30f4c2d88162cb430f4c2b858e09c2614cb4b0c3d2abe3c28aae984f10e429f4c2591e62d3c2924c2381a60c723b0c3ad0ec121a647b886898430fcc265842a983f1e8447e8a8a983b02fc0894c1b89a2133c31e4c198472)) (q (ReplayFast.packedGroup 6 0x132c69c4c21805630826eac6790e89374e1a2834104421c8c3c886669ba30824109828a8f0717c42fd85fd000a08143c188f70fdd373e390830304061882151c2a305e5373625485909b9723f43ae4dc98cca08846304dc78952182c37a86a69b8b0fc433248c791ae231a6e1c44f0ac612326e0c5a10bc936fe1df875c9b7b011c0a44dbb844210bc3324db98d3e165a6dbc31b103b23bc40e4db586260dea6d9c8eb118723ec4614db1883e19126d7c6c50d4e132c31e4dad835a0dea6d5c27f06f11ed63da807c9b530aa41454da7859a0b2c19f478d8f1a01f23d8c06111461ec26d2c71f0c3d368e38a8da1973e234a6cfc2f9020a0d0c63285448f0f1e1c002485191ce21426cec2bf057a0cfa6cdc7231035366633e87409b2f1acc51d47478cfa16043a34d95817205fc07b4d9383be087a6c8c8fd0e29363e0238581028d363658a881a9b171b7451c4d898b021d126c3c6f30eed361633282210685360e11685fd0c99360628585e495272a4c03e4d7f850e0de26bec30b06f135ee223854e9aef188438a864d03e235da6bcc5bf0eed35de172822104c535ce6b9864a91ff19e43a048b591fe22d26bac67d197135ce38f85429ae3107c31e4ab987020de40c08ab89adf1ac438e485791ee215a6b6c30107760d7a6b5c07100de1b426b4c7511acf164c2c882b503022b9c03a43cb835e06cc57f43c98796022c1e44d6588721cb464b85449ac70f042d2875e9ac3333c5454b138e4234743ae48b9962622e26afc9e914c6284c6aec2ef075a0f5a6adc4db0a7d3566038807307452cc63978b310c9d2be657c802b0c81355e1808d55874e0cfa6a9c3a10ea1237646e87249aa3082c31f4d4f8356164a5e0c039178135361e187708a63009c01585309a9725c40484d498abe14ba6a3c2f91a7707fc69d8bee9a8b26140484d43802a350600b8d009a7f17c42f98a6c9a7b06042cb4b6b88721c945b5864a8f6b23dc3da4d3b96820c6a69cc3f3095d2d463258b510c3d32763928c9d0a7d34de013802b0a6534d617d831a9a670bbc38e4d3185de1c6a697c3c70eed34b6185872898eb24544a88c74910323bc4404d2b8de61dba456c8ef115934a617b87288fb323bc3ec4d1d9a3a2412352c6a50b31349e17783dc9a4b15745444d238da62fd266cc3a519b134862fc86e70f1120be423882e9a3f1b4c4764d1d9176192a68dc6a50701346636e86d7136a182c4dc4d178182058a66bc6c319ad345600a845302261562689c6d30d51344636e88ed8e5a23b44778d0f92062fd2686c6dd17e9342e1d2875c9a13192c36a89b89a0f14fc3258d059176223a681cb370eb5340618a872899ff2f44656875e994f1b4c6534cfd8766313a67dc30b121133e6335866291ab235c46a4cf78efe17aa67ac30f0e512d1e30182170cde1902442c885168e0c725abcb570a4533ce21c8bce99e31acc61d4cef8dba10e4676cbeb0eb533ae082881b076631941a04ce9954221f2673c3830e9d0f9e4dc86b307ce30ea672c66f0c79338e390833e99c30d0456c833e8f731ee403e4cdf820a337621c854299b732bc1a04cd981f60d0266bc4ab155a0ddc2cc4cd58b421e82669ccad0ca133463ad8ccf8e2623f647e88ff91fe233a666c7090d4d332e36a85f90c95332617c831a998f039c19b4cc586a603b41ab4bef83fe2c0a412cbef1049330e2b68bf099830ecc3b14cbf9642322a65ec6b10c3d32ee22786710ad2125265cc5690e8932de069831e996b17c43c44cb384521c943268b6b96d62372658c3b317da0cfc657c903105323bc4144cad920632ae47788b8995307fc18d8b41160930966128732994f1b7436b89b51372182c35347a18e6223a43d088fd17d932961c2835e9947019448a81e10435319644888a7105929fe53f8c649943319419f88dd11f6209a46dc7a111b61c9264fc013002a185264ec88b11f6237264dc0a3013a020c4a88067122a1174215849097f31cc45fc8c7c99330bbc1264a9b8a262a6c2a04c9797c223a2646cc8d063932561cc83c699270bbc38a488981b626e42f980a3013e26b42bf857b0ae226344ce89a10a262c1445487a11112206c2d0877f0bd132462d785e8991f144c2914c8d97c22062645c6d70eb532264548c878f42222440dc1050a811e1606d89b90be603143c2898d10362684455856d0b0226944ce851308162f5a642cb2d160922ae4de89b901b61e5e2f9872d11d61e5c4558c838d66188240dc0c50be615e407689bd132a1cb44758797103622ac31086b118560c8a63fc34b0e8131f6289852498d7144c634c72514ff29fc3994c578ef21d4261dc5f30c411e164dc86b30f0a26f406d8c3a987f2c2c1914c3b937217cc61ccb2d0c412d4e617840b16951e1608c808300ce018c48a8785134a157c62b478593721acc3c248458026005430a87288f0b031406d89b90be61e144d647d7920e0f643cfc79f10891e7625785968f331b9c32547858af615c44ce89a10a26102c5a5862481b726e42f981f101b61e5c3eb8827116e0f9c4de87990f0a26440ff89950f3a0c2c1cc83308f3b17cc0f88785132207fc4ca89990f3a03143ed89a516a626342bc858113422674289840b0a4e21f43d088db18c92d4e4c889990f3a03143ed89a5020a2d4a3cec1f1013e027419a82f7074e0d0407d8141131a) (q (ReplayFast.packedGroup 6 0x144c3e1438d85f60e34732c0d50639398e008800d0071398634784b90d29397e3ef880f04e60d8c05481508d8f181436386429cbb00fc2374e5b83fe2c2c69a4e5983fe189a6b4c5a11bc12c5e1638b169acf1d446b3874c9a7b1d443a682b51a6e35a469e86c30d9a01d40c081870b2e14cc72bc4f51a713956728835e9a7b1d443a682b51a6e35a469e818700ea2b9c2cb80b91bcd34f615a8d370a5e14cc2ba84d3084e01d41f98d3c9ca717f45414e51906e241a727c6dd14b90e2e17d838a8a3f0c7c38f851f0c45393636e8a8a9c97145428b8aae9c93157c39f4c1f8e5e307c4744e478dce2a2a722c3850639390e2b0852c9c8307c461e4e3f8dce2ed271ec903174638ee3968a569c73190431e82b3043538de71289f087170e2c0fd831a9c5727a47158a5c96d32da44744e358a4e0c7c719c3fd03e23042122c2fb17da0eec1c28903120e2074414879f048a34d2718c6c30e9938be00b81dd15f138b63cf89069c5737841dd8229195e3812714c5f91c4f10e46834e2585de0f5a711c3bb068138862fc86e7108e387e480875a9c3b13ec22b4e1b8c0619ac3304e198e6223a459a8de09c2f17cc4234e158602383a6a5c6710e7d26a64d48d4a91ef0bbc47b4e138be217cc51c86f31475384617d88468fa71f4c3dc4e0f908e2402706cae707f6382e269874c90bf00cc2708441000a217a704c78b10d9381e3e480d692a30e144a84e0586020cfa701c2790d5513be27784f9092938066f883f90aa92ae61438ab89bff0e9c1af4dfd835a05926fdc03f049d37e611c86689bef023c27a8df58d5e23ec1444df3810a02242e54df1807600dc2aa4115836204526f7c4ef0a2137b627c845c848f17e41234deb94ea29c46f4c6d50d19379e0d681629bcb020c03f85ce9bc717cc30f4de187761d7a6efca1706020eec1ae4ddd89fa1c246edc08b0b9d37663098dcf861a1ca26c9c089010a173a5d2c6110e5126260d88116930b1834330498195d6297a4bec30d0e52078c198404d813a01324bcc1630b2d25d6302841b095614cc35388fb0b2e1b1453c4971820a273a4b0c013061e25824b6c6630cd211ec343496980e2058a4b2c03b007219a247cc1df11f12586073895d866a0ccc158821c92b312ac25284270a592556338874492a30bec0ff831a926b0e9c1eb490d8cee1d1247dc6a705521aba47cc2a5043523de18083a704520cfc477cba507ad239e17c8dce803324c400c48e5925a2392471c93911c523864a488e091bf253446f48dd928a237246bc92911ad232e49088ca914f246445348a39282228a44bc93d112d224648e889090e72494439486f926a21ba048c915012120ee48a883a806b009401a42cf8052364a151c2cf05450136012804c80930094024404b804a012a021c0950085010604a8040808b02540224043805a010a020c02d00810116016804481232434048401180220242007c00f012100360068090803325b400c48e592d20062471c975003123864c2801891bf262400c48dd9302006246bc9650031232e4ae8018914f255400c48a392fa006244bc979003122464ac801890e7258400c486f92e2006241dc9510031021e0438018810b021400c403b8076006201cc039003100d601a80188113022400c4037806e0062030c83b00c1001641d8004902f20ec40b47f790761fda3e7c83b0f9d01f6451807c8f1f228c3c7486b914621ba42ec8a310b91ebe46587ae8f27232c3c9478b91ce1e2a3f9c8e70fe51f4e47387d28f97239c3e547a791ce1e9a425c8f9112d212647c886a901f23e440747f191f21fc23e4c8f90f91203647b880c8ff323dc3fc47d191ee1f423e1c8ef0f85211e47d88dc87df23ec1f740b591f602d2419c8fb1065076e42381da8f77211c3dd4837908e20da3dec8a70f791ece45387b28fdb229c44844c791ae131a392c8e50e491f1647187248f87237c39247c191c21c92263c873098d0fbe42483ee8f7b212c1f741db8fda076a05ac7c101691eee3e280b48f671f0c05a407d8f7a01f23d7c7bb00f901863d980608f5b1eb403047938f5e0182002c79300091e3e3c780048f171e2c0024af58c262bd25a8c5f116a12b660178ad895a700c456948458182211268ac0111a291e0e0108782966317c45984daf8c0a36ba6ebc6d5167d1d1e1a787469b1f0d3c6c74b8586162e1260cc60f18312bde01d8af6821b00bc08641bd812e06f206cc01f01b1081e010820684070084101420580420812118c031046110fe019843e888700cc221444180661102207c023081d141e04d850695e3183c5784043803a010a020c01d0081011600e804481af007c06b4cb98cee32e26c9c2a51b250a8e05082a297cb00ec5f24c1d806e3072288c0a30a21117601d845c88af00ec22b445b8076116a22cc03b08b110a60158428809b00d4026450f8146143a286c0a30a1903c601380f081eb009c07a40f3804e03ca07bc02701ed0bd605082f48387027c0e141c7813e071a024c0350091072604f81c8809700d40254afb85262bea577c03b15dd044e01b8112822b00dc08a423d807208f211dc0390475045e01b8116884b00ac21240f9804e03e2179c0a105e5071604f81c4847f00e411f442b805610aa213c02b084d10b6015842c843f00a410f421d8052087210dc029043536560138d949a73) (ReplayFast.packedGroup 6 0x3e8648a800b0012001c0828341105a1fb473488e51a7a21ba7cfc00b0012001c2df886e8baf24941d387790e821d0c17b8a9f127215942b8857b126224b44948513020a0d04413882d0fda310421c89410cd61bcc49e8e17128907260e481c30bae06943b94f9d834e07127cdc55b0a5d30ee1008c3a9f3303b41994f97887610f45414f95873e0e8403a4f93905e1c927c8cd3d0ea23e3e3a6839b073a134c03a4f8d82b6165a7c5c51301a6221644285269f130fc422e4f8786822b0656088269f0b0e9c50e4f8386f60a9c1c04da19b421c4a7c0c1a10bc93dfe16181d304e13df65ca837f05b236a27bdc2170c7d3de62f78eb90c3d3dde2f986d70c3e3dd66498bb111a13d0e2f98f4319e13dce1a08f5507621ed27b8c8ad103a3dbe310872106353db63b088fd19253da63a68751056a3da403a84d11ed7178c2f681a703853da60c3852e9ecf3d0c30f4f65935a003c00688e2955307e45544f638bee0bf44234f618abe153a7afc8b50e293d760d481129eb7183430788dc9eb313947abc19f15013d561a082c90685031e06382ff06392ac62fc8ab09ea718dc31c84d49beb1c9c6fa4f51883a3c6a7a7c00f002200da75dc55509f22f9275cc3fd0a5939ce04d80951d75397e0628ec699db034c7634b6995b60c725afc1cf052a09ca3e8c6e3086a33b2263c505098d007600f801d16be2c7c75c8916858f17fc3c342458e5e144c5b4416d9abe0d6416382450efe05b42d08f4f0af6397c4f3438b969e1f120b6c2fb075a0e143af8903103a05b42bf85711386308c4f1416d870a0eb417d875f120220cc1af89070f3e240c414881d063a0f641c580c502da02a40c6852f13c6034c0de87e50fa239ca1c5c385075a0bec3af890110660d7c1ae89070f3e240c40e8957063a34d41ec83d7018a05b405481cf052a0634174852f13c6144c06987c3037a1e0c3f287f9046232c2122c2c71abe09142d082fb06b21dfc7a7857f0ae215942bd8e5f071628c44e683851dfa2ef46114e5f8e9a1d446ac82b5074606040c285950bd213ac286438b85f616942d1896f134e0eb41c28e75108220fc41e881d10662cd469a831d07160d7c1de875d03e605b454086d71cbd3d3e3bf85a106b2179c3a68751030a3d3615a83a29e9711cc1f884269e933a6c46d4ed98a26206a678c1ff19e12d265a485269daf1d6c64586dd14d90b1e17d82c7131e255c4f883ad070a2c843af83bd0eba2e6436986d70dba27bc4f6860b1dae27ac36186a904de3b641ae4ed7870a0bec39788eb177220cc61e835d06be07e410081991dad3d1e43a85069e8b31645ec8c8a9e872b143e04f0d81363c327a0c09f014617a21dec3bd1e7f1b943ae4b798d9a2de279ec40b18b13cee74581ff135d3ce620384669e6f009c015853512593cd604f80a30bd93cce019802f0a853cc636b875c9e5f17e44234f2d8b56179a77fc50700c221ea76ec40d0d7a396271bc6031db90b1e17d82451c6e260c4dd83ad058d38de3978eff11e90b1e71b8385108220fc41e881d10662cd41c58d3506be0b1c1ae4f2b8ade3ad2544c563151138de1c28e369bf7192c38f853e840f1fc401f8dfb01fa11ac10384010f0d357e6af89fe9e531af438e4f2784523812792c3f31e47132c2134f218b263c7e77085329abf357c5314e8583e23a1278ec4311e1d3c6e2ae852c9e3315842974f179dc606f278ac81d06393b562c0890c9abf27a44d5897305f60d641d683851abe210441f883d103a20cc59a838b1a6a0d7c1ae875f058f2e643ae81f303320b1c54086d71da93c4e03a8f118996165a68ec63f0c8619dc2124bdb8dda10dc68e8bda9e1f146429f4f0d81321c6a785c55f1e1319ac3a24f078ada1d12782c42f1e07144c29f49558b0225521f6c3ed08813c062b48a889dff1e7c77ec3ad1ce93bee6f385969df316842c94ef79dc2164a772cee50b213bd647c86ac9de7063c1a04ef194e617cc5344eef8aa631de07d8c769ddb141435a87129dd7184c3944ee9870631ea773cee10b2d3b960d685969dc71ebc3f54ee182fe02e40784edf906620fa76ec66d17852c5e17d831d06be0d740668199162d3b6e36187529db32e7c41a4ed795023b5640782729da71b0c3214ed184de1aa2767cec91ad9388e1808e22954b08a45524ecd880e11ba765c995001a004400788ca9d93065405781509d8f2c2c18e4ec5801e2242761c00f11c13b06053851b0a813afe062852e9d7b007c00e846902493aee237899a9d7320845d681249d6f182c3314eb5884214b2759c1f315553ac620d852c9d5f1a2c1394ead8a2e03342924eab91761f025c4c5a317113aa6273853e97d7168c5f58bda9d4f182c3344ea58be62812751c6dd14053a8636b8a049d3f102c2354e9d814e0d0274dc5f70bea1e1a74cc6d714bd3a5e28a85170f0d3a56302863e9d2707941444b67904e24041a0875f01f62d9a73cc5811cf13a4617789349d1f144c5264e8d8ad6113c2aa4e8b812a02641274e8987063a1e0a5835e8fa72e8c41a410d8682369c3e9810c9d0b0ff43214e838816189a740c5691a95204e0a8881304e539fe49e86c30dae251273ec6d714cd39ee2f98a489cf319dc39f4e778f3e39d61c28e249ce704341a04e718b02352a737c569092d39b628a85ff0f8539ae309827d0d5139a628985409ccf)))) (q (q (ReplayFast.packedGroup 6 0xc745dc8fc5127a3fe43be894d1ff70ecc5b34ff98e861cfc33c83509fe30e0c7f5c77f0ea13f162b28531125a0c5c40f8ac50232002c00480070efe1d0c39f83510ce619f445189290be2102c7e24c71824a31c41a14fe5847619a27f0c1fb15650f061e08341033a1d7a7efc3c102020d027e5c409097a119a64bc731192e150a41cc79310713eb656c8e689f4717c464e4f378be617e449e8b1b128134de0058009000e23942b88f3687cb0f9424d4cb3905e0d0a639c00b00da1a642574c478ca217ec56c4b5591b623a25a6c229188d2b5e1148ad69547164443745d78daa17e465943678dc6168c3b140d185ee002c00480071f9623a45508feb068203ec5a688f50f3e23ac5a289391a6e24b406883670bae0f640dd8ff31fc1175e0058009000e3e8a0b9c3dd02e60f5a068c2f7001600240038fcb11e223544748aa101a23f7c5a68feb068224e47f88d37125a0cfc11088eb17621c9c489890b0056009401485d70e261c747fc82e505de2a0448e8267154624f4321866f0d86228c36a89449547175c551890b00362cf674d8c728baf1c9c01580290d621af47d6436785ee002c00480070bae23847e588f111aa23a455080d11fbe2d347f5834112723fc47f2833f0442244c4858025003600a461b87b5167a0b94177891d04c63fe46d086b116aa25343bd87730e9e0d9c192831496ab2d3449c8ff91f9623a47f58b549ff31b4c371894d1fef1dec3b74b3d81a224e47f58fcb11ea1e7c47888d50e361c741eb86e30d620e0c59e894c9fbf0ba46d3871a81a33f2c4748aa105ee3fac47a879f11e223540688fd785d23fb455340d1969a0bdc0058009000e3f2c4748aa11fd60d0449c8ff11a6e24b47f280fb11ea1e7c4798bad11d62d14489890b00363f5c00c85531fbe158c45389290a0a140c5408ab3037603441ec812902f611942944fd7969a0bdc7e588e915423fac1a089391fe234dc4968fe511ea1e7c5f088eb168a244c485801b1fae3fcc7fa8c370f6a13746ad4ff5897612f46474ff382ee0f640ba817118f905de0bd817718f93fc607d800b0012001c08581011fc13fbe2b585529f470e241c88fa29fdb3ba41eb4fe59fd63f2c47a879f05da3f941eb4feb876625345a683a51fd61dca7eac00b0012001c2f985f111ba1bcc4a04b4d9faa25342d08b4c86db0db41444fd59faa24e27f5c77b12713f960058009000e0e1c1c78fa2954f0ba46d387148fa3168c3e84aa3801600240038aa7021203f400c8919154623942b0853095472a9c07e8919000e002c00481090032029c07d8aa3001600240038fe51fd3159c7f3cbb310dd3f960058009000e3f2c4758bb905ee01a4013802510de1d441c1831d1f52248419281409547002c0048007154e03f448c81090032029c05880fb0e4e00ac036802915463f2c4a688eb168a149c43785bf0aa615642c8856b09e612bc494840b1da624f2553c9391fca3f2c17b88e915420d047e588f111aa23ac5dc8d37125a1d34358800b0012001c1d282f707660e9c4a688730ee20c2c36988cb0e2a03345534fe595461dec4a64fe3819a0c72551c2f712720ecc7f18aa306813f8e01380250016002400380fb021203f400c89190ace154c2ee81429fc3006448c8fdf8ace154a7eecab3033a2a021dfc3bf1fb7369c3ae4fd9850a1aa27ebc02b004e002c00480070a2614cc4724fd58016002400385af10dd2a8e5518fca9fa72fb45cc878c9fa30ecc19f4fcf8c36149a7e6cd3711c93f2e0058009000e175c7e4c72d11c13f1e0ff8c389f3f1d7c5cc8b16969b002c00480070bae1e8447045d79f3e175c49c856516993eee72587ef04053e7e2eb8fb71f761ce47cf8921064a1d427ddcfbb0e7d3f0e2fa85f7155d3e7e7cf8fbb8efe24e27cfc5d71f3e1cfc7dbc56512712d260ff8b489f3f002c00480071f6e24f433c88910bae19ac4518727005201b47cf8d1d0d86251436a85f90d623d7e17782291ebe19325a4c40b160a0c7c38f8b489f6f3edc49485d71f3e24b420580070012002c7dd8673114617c47e088a701a63f0c7e2cc4b0c3d3f0e17b88b310462e5c18e4fc18ada3efe1a787429f773edc49485d71f3e24b4003800900160bdc44881ff1f7622cc4118fbd972e0c6a7ddc40b189639627dbc0070012002c17b86770cfa19c449e8891114607fc7db88b317de1ac43a783830636207c11488071f730bbc1244fb790160bbc7dac22904913e8638f85268baf24e4498800b0012001c3bf8fb70e8615fc453875107060bdc0058009000e04147da8921061624942eb83a7129a3e841a085a1104e21bc4198593029635b27dac3831a6e24b417b800b0012001c18b8c8d062a16847da4fb7801600240038fb710dd323628980d3191a206a7dbcfb70b4224e43bf8751000e0024192831506de34dc496800b119624c428983830e9a1ac417b806d0b5e165c2d6894d095e0ecc361893d1ee224741a78ceb114d3dc60ff82ef1ee221041eb4fb7800e002449c877f0ea20c9418a800b1f6b2b944374fb380160024003866b0ce624f47a188909f631b0c68e4faf9d5a08040fc80d5155710342028aaa9f5b190c49e4fab8352164a7d4c1c503423e742c94fa78dea37d27d2c4f50b2d3e8e490830b10e53e7e2af85308baf1de449282f70016002400383a70bae16847d08f9f0031) (q (ReplayFast.packedGroup 6 0x14c41d384308a63002c0048007004a14c47db80188a63002c004800700362484068802700520cd41a5889105de0d3445383370706041429888ef068114c60058009000e006c29889208bbf00fc415882d18062eb43f68e5d024e39a427f81b71869176e414888d1ba5009600380090016006c49080250a630c04218c27510e500960058009000e0094203c3a710e6006c490827581a2009c014879a804b006c49080d1004e002c004800700520094414882f108223d43978949066a0cdc1a583831c4a2242012c00b0012001c012884117463f241a080fb003624840688027001600240038029066a0d3413a4025868203ec00d892101a2009c012800b0012001c014833707060f640db814304eb229c0828939000e002c0048fe7003107de1e1837883b70e3c3db831a8347076c1c78274812308dc333406d95de153a034c7f30409006e49c80070016002400d801900d216ac437406980d225341d989311232001c0058009003600642b382f900da1dfc77788e080db01a44a683b312622464003800b0012006c00c856705f201b407d8341105620bc45d88f50a9e10bc04888a31f9203440058009000e1d0c1a78729112217bc63c409181a21cc44a4873f0caa1ca2036c9311232001c005800900363fa400c406b85c20f3a034c9311232001c0058009003600642b380270a5e0be42da877b0ede1dcc03482e100d623840368091026204447e285ea8123159c48a8027004a050c2ab81bf15dd01b64988919000e002c004801b0032159c17c8027004a31dc0a2406b8ef6002c004806d000e00a4580834f0122224200dc93112320be4005800900da001c01485370a62006c2bf81a3069e2244035894d0efa01a40fb876f012302442f78fd51e6e24f47d888dc83ef0be449889190036002c00385370afe068c1a7806b129a1df439f8531125a144c068802b004e00944c4814303ee1ca42ed8ded0e9a123c314868280d30344034800b0012001c1d283a70ee61dc443985b90b7616bc69b41fb850a0f0c1c040918afe1df4036876f0ee61b4c1708ad712821bf46a580910a1a06fc67b41f781a2002c00480070e7e3ecc55f88dc80d7006c3bf83b3001600240038931123214dc2bf81a3069e224417c8ff10e9a1ac4035833f0452250458d8f71127901ae3bf874d0d623fc4413882b1772235418d81ff1cfe324a00dc531125a24c448c82f90016002400388e100d615f44948c45129a1ccc47588e911ea2ee4550879f1cca314400d83af1b3a0f740de87e70fd21e9c218401b85f214c4496800b0012001c4708931123201ac2be873311d62ee473288e917c223c460189290a260c5c489890b004e00940fb87a5150210d429f854309ba03ec084846708da101c1ff804104820d4c0a085df1f7a244c485801b03f63aca0fbc2f90a6224b40058009000e2384498891900d615f4622894d0e6623ac5dc8e6511d22f844788c031252144c489890b003610c43d187a70f6a10d429f854309ba0424233840707fe1eb43c3838f03ee0c6a732c3911cc910c639988eb168a10c459ec3831ffd10c639988eb11e22ee4601831d06360334489890b003610c43c381f303ee010459e44319226006c1ff8431191e119c23584bd1fc20102622c931123201ac2be89290a6224b40058009000e238428982f91226242c1d9873111d623a447a8b4515422f843cf83411fe6042c6228ecd172e0f641eb81bd1b3a3b8a766c5a3086a14fa639c3b305f23f6a622c31705f20ecc298892d0016002400388e10e6223a4550834101f6009c4988919004a01ac2ef814106a6090408588f50f3e2cd44788c0311aa23ac5a2857d12520d9c7eb8ff31226242c00d8a810f6a1e8c3f28041037a0f641c78b3d95663fd4766406b862e24c448c853703460d4c0058009000e23841208531125a144c29b893112320be4489890b004e009400d80070e6223ac47488f517622d145dc8b3515422f843cf806b028603ec08b8ffd1eaa0d0c2a0854303160e0c272831d06361ee406681cd0ffa3e5c118406b8016002400381b7128a01ac4394945874e3112035c931123206fc0db80d100d601a40048007128a0e0c1ec83a5076625343bd8b3d02ca0e04639877505b6024437c828a98e716e404882db0ee12cf63bd85af0e9a16442f1877509e231ca4a2c931123206fc0db8531125a0be40688069000e40041ec83411fe60f741c78109021636747ff894d167a0dec1bc81650ea217742c887530d3e3cc44a24b3d929a40040688913121601a4005801b00da001c1e7808f05b20dfc0b287510bba16443a984af0d620d9c76d8a81127a2cf45595001876625347ffc77b0ea13ff629b82f901a2002c004800701f6045c0d48341035e0e9c1bd887291371e4c44d859c8a6324c448c85730a61068e0138025000e05140a481a3022d3fe62f888a29f9b19cc3a24931800e002c004893111c224e417c8fcd07061d443a9877b0d6225341d9872f11e223a446a8b3515422a9c1a08fdf020a244c4858fd29f9b0be40058009000e33b47e64f598f0e3d627e2c4f1012134de6fe809105b60e02498c93905f2002c00480071f8a24c4082877f1a6e034c7f88c8d063a31542d0882111ae2eb42bd8123036e179a62ac0d30a263e2c18e881910422f845d68c549f8b1594298892d01a6046417c83171fe2) (ReplayFast.packedGroup 6 0x1e22806c3f5084d402e79a89ac9e8315c42bd8f41134226742898439081614fc30f8bb1111540261fa8f1296172c2c4d44f41934a16d47a05007908e209c56150058c061ca2801c30304463f427a4cb35170d0cee540894f1222042419d8f48a0030dc43a94ffd828e052405b81169ff326b404f85a1014617927f8c59313513fa603280670ea6164c53c83991dc13f9e2c889a89fc3188c390831e9afb0e646be4f238d661a3253eca7d1e453f6e00a80f29dbf0e9c18089351dbe0d727ecc2870d593cfe19a8331030e3cfa7ebc30b06620e5e1ca839700e93f561868609066a0cc431f8641030e134c79fc2b500e923363ca88cc857f0afc79f4fc98ce62d0a6fdcb0717c237ea7e2c34b069a01227dec15b03113ede1778da29f6717040ae85929f63157c2964f9986163e626a9cd5315213ebe11b86629f4b349458e81b102250b063ae8b9900520b045404fa3804600843134fa180160c0c3c54bfd87762a2c19f86d317f93e5607380ef02c93e467d28592914f26340078011001a229a7c7c2f91f453da617c833e9eb3061c0784f5793ee27ec21c8d070daa28127a7cf27067e0d04114810513a93cde4ee8a0311ee27d2793ca471e4e283a787c59713513b4e050809d04ce1cf41314b0b8ef62c2a766c2ed15693ace1f18f0e800f001c7c84e63800e3e3a700c0071f2937ce0038f4e96f3001c5bc4df1800e3da26b3c0071acd374e0038e629573001c55c4087800e021a6c9c0071b2502160038084806f001c01b4089800e022201cc007007133de0038df08077001c01d4965800e2592648c0071c012bb60038aec957b001c55e4075800e01d2548c00715212aee0038aba986b16fc4d44b0b8146027c6484aa39f5e31f24c4c0071546225c01d8cf713123acc2ba88e1186a1ac401a8b0b0e5a23ac5d88dd3092213446f94eb393123b344c48f371d661d4269bca991bad33de4c48aa3186a34dc2ba85790e6e3c4c67b87509a6f001c4c48aa3186a20ec76987511eae12042998187152234da7abced30ea23cde4c48aa3186a238c2b98f1319ef14cc0c38cf69e27134c2134ee3884e14ca769c8e113123ace55188971da63aca4c4c0071546225c61a883b0a5a0ff426984271dc62a4469b88dd0ea226244708eef965a3162771c007186a14b42698aa3084e0ff429788970d6200ec01a80ef030e232c3a88df3092a3b8c56288f10e5a26244704ee38c3e39642f888910cea228a6f9c0071546225c044850f0efe176475988e09547001c61a80890d861b342578df31dde2a8a6f9cdf31d9b23842b888e29be7001c0448c350d861b34257883b16f200dc01d8ecd1dde3b8c58684210ade14cc6f9817f0b2d3bbe0038089186a1b0c36684af10762de40428df10a5e05fc0c385970ea237cc3bd85d09dc7001c46b8c350d862374393803900761cb447888bb1dc614cc31a86651146375c00c8f9b11c53b8e0038c351d9a20ec5bc81870ea23b4e2ea88e29d9b001c61a86cd01121b0c2578aa29d67001c61a86b1011220ec30b886f0b26164426684af152205fc299852f084e2cb46e94e7f899a12ba72ec57701e1374e0038727007200ec1fe84810c3e19947fc4b0b800e185c61a8039010e00d441d875107060ad469b894115222aec465821f188a061c4398b0b0a66396c2408267112134de15a86d11ad6107429685330aee33de19480f0986b30d44374c77899612b21b6c2a706d9311615682f2961714bc5858c76986b001c3a687530e4e021461a85a1188a24f42ea88df0a5e2d241d98c7716ea1d8a622c007010a1d4c61a874d107631143bc88e10e5a23ac5dc8c770a6633dc18a8f950742132c77d4cf7800e0e6c1b7839d1e2531de1c182f7018a0ca418e88ca988b001c04280890f02173c2af8df0986b164c5728ba38302058a5acc2a505112d260038b4896970be45ac4ad789ba3d5a554cb21189925064a0800710762b5c5484941800e2aa447088df10762a44042808716960f3c39788e9166a2a2c4a088729697001c41d8a9116962b5e1d08ad70ea12d2e00386d3007200ec46f86dd1d4e228a5a4c6d30dba25944514ad78ef6238a554c00710762a446a989898efe238a4a6c6d717e925262d283b70ec525065c2815b10dd24f63bd874c927310342028aa892630b247ac47bd963210ec24e87bc925b150c27285409253040c2a08193024524960fc82fd063d24860828122923b15ec6a549138a26034c48949198c161bdc7ec49158de61dc2489c40b169610c2485c77b0ee51ede1c7820106451c4622c8558886307fc5a487211609101e373875c880310042fa862284eb15c43be874283ab144c423411f8a26150a068c59109fa1a9a015c6f90b861dda014c19103261d7a012c2c90049009e0ea81cd0635009615e83d680371814769400b860a002628b8846800f24e40058009000e10c44708407004a006c49080d10056009c0148275066a0cdc492873507060c0447588f111d223d45d88b4518062a843cf834107ae0f64177891d0692229c082811b023e00642ad8563125a24a43db8941168e24f420585310e2211ba3dbc00b0012001c21888e10e6a23ac49c801b124209d44928301080e03440138029066e0e0c4198b3b06be21bc4a6814b0b5e164a298c40b1f4230ba203c0070012002c2034431803624840058009000e))) (q (ReplayFast.packedGroup 6 0x26625f3cbf51381018e2c8859301020194031808300ce26e469c84af0dae14cc00a80170eba03c47f48a7905160e941858c5c8e231a5c4e08711137222ae36b88ec8e23270404e894f0126020403f80830d863b6c1c183b30e5e23ac47488f5168a2ee459a879f07ae0f6417482ef032626445fa84e90dba1e544da88a50cde169c7bd87850e223b2a427c94f01260f5c1ec8ff305d23c5a3c2c5a30b4a253c04987590dca0f647f98f168d2f27041d986968e23034c41d8e8506451a5e5c589c082f70e6463d40a198ce269204ec697137a1e144d0884f136202744ce80a1136a182c4dc85ef0d6630b204ec17b014226d4033884f0f0a405c051809d092e1954247417b814226d4305884f13621a5c45540a1935a213c4d88697137a1e144d087110e5a23a459a88eb176205ec05085ef0ac6267461786b1127a4062388c17b01421a5c4de8711135a16d463689c090d30c043d4483b99da034c5f347118142153c2a983f90e22020403f808300ce20ec3098c828e23020403f8083193505ee2d080a1109e26c434b89bd0c8e1e144d085ef01061cb447588f111ea2ec445d879f02f626745828c2f0d621d4c1c18c6f0ab2153c06d87110c261844434883b0c96193421984371fe131be1fc84588e2302843238785109e26c434b808301b6163430986110e2220ea434c93d1a322702165c69b0b2105ee0508ff90ac626b2050c84f13621a5c4de8785134217bc4a7809312222694289872d11d623c44748bb1168a300c45d8be1163202844ce8b05185e102c21c8c27053e323c293864b0c9e150c7e5817905963f72050c0830c8e05ec427878500ce405c051809d09220284247429b817a164a0bdc3f908b9028642789b10d2e26f43c289a1134a1cb447a879f11e222ec4758b450bde024c4888c6f01421ac43a9838302f626541cc8999074e3fcc1eb829b10d2323c59784c50f5a1fcc61a82ef0c9a073410148698142213c3588753070626c434b89bd0f0a26844d2872d11ea1e7c1cc8999074e0f5c14d88eb168a3fcc2f788f11176144c4748be116322a844a7809312221014434830919c121a63c289a1109e26c4202840d0d621d4c1cc89990d2e26f44d2872d11d6144c2f7894f012624443d6878b060e211a0bdc6b10ea60e0c34b89bd02f62d2a3dec29b07ad05ee42789b10d2e26f43c289a10e5a23a45f088f1117623ac5a288f30a2617bc4a780931222036c30e829f03f21a246478527098a035406687ad186e1e2c43487bc8143213c4d88697137a1e144d089a50e5a23ac5dc8b45176217bc4a78093010201fc48880830c3e2c0c20280db0c26184441d80a5014205ec76540a1909e26c406d86130c2220ec05281f10d2e191c34085ef0d2e26f43c289a1134a1cb447888bb0a2623a45f08b191542028c050809f013a024c4888263069226342c3881b020a16842f4877b138216945698c5a82f72a8c49c852102f63eb2637c647010207a411f4c358d621c343a9838307ad1e1634b89bd109e26c42f7808100fe020c3c283fd07ea30d429780c518de184c41d80e71d961cbc4758bb11772187c358875307063eb617c831c9e1f1b543598b5098df26e43c283fd109e26c434b8eef137930d6427878500ce31bc806478580fe020404189a9109e14cc4d8852d0f0a184c308883b0172164c2cb869b0e9a17544d6484f80ce020c3028607095e020403f8fe70c0a26e430189b50d2e26f442789a5186a3c3c69b89910cf6267261ac6030c0e020c427845d134a168434b89bd136a18144dc85ef0146027404989110daa34dc4ce849108422684396851311e223a468388bb17c210ec21e8fad0c99213e2d0884f1206020403f8083202a30d44e04ff1814a024c488810f131a2b4c1d881b907b13c3e2f78603136a1a5c4de860513721b545a64de582c20dfa64dc0bd1fe1320e2578fe68e2315ac087871098db2c8480a4c678b5626a2624c53317df03842c5484f8d2e2e7c4de469781460274041900b0d2e26c43018607109e26742b4857b0cee1174248862f17de11846f24bef8d2e26c430286070106019c257808100fe3f9a427c9ad0d2e26c430189b50c0a26e436a80670106181c257900b0bde020403f85711342213c2ea8fe690c7039c299484f8146027c2b285e9134a16843edc5131c4d1a5e42789950c2e020403f806500ce40443a687510da21a5c1cc87db13820f1c3b847db909e26548088751073226643a686b10fb6269443189b50142027468c8a8b1206241465588d517a22f2c6498439044226444ce867d069609aa431c7db134a218c80547db8fb6402a427c617201617bc050809d00ca0c5c4278c490c16184c5f7821f18ce187c31186b103fe26443a6873b0e6e09b2624c9b901b6320a5f7c84f0c2e019c3088bef133a403462490110e99312618b900b0bde020403f80830d621a6c30f840b134215e42998ee11e1d2fbe4da8617201615d464d867d0e6e26446258bee909f402c4278c6c91130e0c191484fa016213c4c6857f1359218e3058888909f019c8058617109e31244d0840b11622d3c06985270a26218a624c575201a14ca427c8b1169e402c4278063062e406c4ce80c5134203e4205856d1892149a80dc5810aea03e280cd0151381405e1fa842aa02b34643ad501382c2165a805d00b20231dfc4d6500f9956) (q (ReplayFast.packedGroup 6 0x13cc2cd462f8c5e40221b6c1eb06d92d660ef8b589a1302f47ae4ceb8c163d6a65fc063001e003400888a29817302c659c063001a004400789649783018c5e04ca7801e374a651c1f107fa191264dc5f916993256210853299130c047974c6d98da1d4a643c3110e51320e69c859098f715b41a6874498eb004c078432b8c860cac3944c6d87062d2a633c349066931766a480b715fd30b61d98f6897cf079c11d4bbf934a08ea5c8c1dd04752d6e1108b5a971332cc45f483983be08721c9c83907252d8e5df848e9617031419c4a7981f62ca24e0c5770a5d213e5a28bb1109d26f613189b98442355a4dac0fb10d126c639688f5135b1e7c74849a583ce1ca24d0c7790e81267617c8342919b17dc0e686208de3233437849998ce226563bc873e932307c461c498d91d6253e2f88bb10c3d24465b18342914b0be45614899995a1d8a427cda50a451e562f8864c8f0b1afc61b4759876617c411488b90c991c4636b86979b96324a2cdc3f708b1018e03189ac8a4b1b9438d43e7837a0f7219dc2e91d990b062898b56819f2b4c32740a38cd61d02050c3ad1b1a1d7a04fc6e51b7d02763ca88a50b51024e08185a50a81020e2748ea881032f8459a8b8880ff084419b4067807e2e42032c4dd09d21c4a031c08100fe020c04e877f0ef626f403289b100c626a2032c09d0efe26f43bd89c1013e028c34b85a10bca01944d28567131a1ccc47a879f11d22cd44758b451762158c4ce855b1342253c049840b00ce1d4c1c1883b132a0e644cc83ad077a2e641ec81930f19019e205898d00fe1ac43a58c2f0a62189c2f880c501a607c44da8995066e345463a4065813e028c04e877f137a1dec34b85a10bca020403f80650106019c4d4806313621cb44758bb107ce02844d085730b2615bc2c884ab084e1c44299869f1dc229e41e78d7c814302743bf89bd0ef61a5c4e0872d11ea1e7c4758b450b461694067875307060b0408c80a0858302743bf89bd0106020403f877b0d2e27044d48063019e1d4c04f80a30b4217944d8872d11d22cd41608a8b13320e6476583830a3a23cc5d688eb17722d1429b894f012624444c68589018e034c41d845f06460cec49c43259f9e32da067c09d0efe26f404f80a30ef61a5c2d085e5138216942d1807f0102020c4d4806313621ac43a580cf0afa263439688e915420c94263cc390e42127e1d98ac2864b02743bf89bd013e028c3bd86970b4217944e085a50b4601fc04080831352018c4d886b10e96033c2be898d0a261cb44758bb107ce23d43cf88e915422d140f883250a4e149420684050c36127a19dc33b18a5127e5a2894f12220ecc7f98ac30b3a3e8444c4325818a034c19240cf8a3a26f439688eb17620f9c47a879f168a14dc4ce8589081630bc29881190c4e03140f880cf064b265419b8c7501b712ac2c840cf929e024c48880cd06323a6c42783b5150102861d9884e813b028c04f85e9010201fc041809d019e028204ec09d137a1d644e0874d0146027c2f485a10d8632fc4dc40cf8146027c2f487590ea202744de89c10b42033c4ca83991c322662067c09d137a26c4051809f0bd21d643a8838313821d3435885a11e6a2a5c19289a10ae615bc4c6899d0e6623ac47888f317622ee45d68f6f018e2f8478e8b350d62253c049891101b607e410086890f0e1e2c4368f49093e033c18e87230eb624a43728a80819f22644d080931222031406785330f5a166c1fe84c6864b1d644e080a3013e17a42d08324867723cc5d688eb17722d14289894f012624444ce857d131a03fc0698c310a4e0c8c4928405127207fc3c381750f4a011409443258a262f842a08b35129e024c3ad875f0dca1b8c0cd833a813b1d3435880a3013e17a42d08f350aca15c42bd857f134a26844ce898d0a261e143a88991013a26d4613888f11760c947a089b0864b10e43618d08813b0e0c04e8b0b17ce26c433583250e812f9e040807f00ca019c30b86d1192a2452585c9a1134a144c4ce86b1010201fc0418ecb01a62c2c5a989b096172684041808100fe3b2c4d2809d0cd62c2c32083fd1a523e2a585c9a10106020403f8ecb01a6269428981f10646321c40c4991870626344ce89a1134a1ac404e808100fe020c390899113621b0c4dc85f9136a19ac3a08325191a3b2a192c3250e5126464d08513131a102c2f985f1137226d448a86f319122634040807f0c4e07c458589911cb232544ca4b0b813a020403f80830ce63b4c3308c95044210bc6cf8eca8f0b3cd42b889a10aca2694289857f131a15ec4ce874d0d62028c04f85e90b4227043a887851362102c2898b0b0c3e1c846754b0b8a2632223c2c9c1133a269404e808101061b0c38389b90dae1e1471489b51c36198c22b874107e21ca4320832504a2328a3c2c66b1c5226d23acc08100fe020c58542c18ea61d6404f80a30b42179439688f50f3e23ac5a28383058204642b38573134a1e144d042c1813e028c2f289b10e5a23ac5d883e7194e12ac47a879f11d22cd45a2894f012624444c68c3507ae0f6417682ef058206ec3f88ab30e222684206861f1076189c2fb82028e23027c05185e500ce15bc7f48ee280c7027c05186970b4217944e0809d0e2226842b9859302961ccc47588e910662cd403186c31db60e0c5f386d30eb21aa4137837106c2) (ReplayFast.packedGroup 6 0x299451384390f3141be1a5906ea1cb0d2c198503b85f240ea871cdd314d934fe69f8a670bf2299211ec23d03dd436686c90e1811e02341e750df8f021d3286ec331066e0d2407950db948a316452450d98b86435c250905ea1af165486ac36b0ea5434e570867ea1a3182464350cf904e23ac39689d9114a292a866ca07140a3bbc50050cb873a01d25a4cb490dba1b5c67588a2a1930c2c77050c795a60cfa80ac3972029431616e83cea18706a405e8116a1831acc2f98f66849707fc12550bf95321e5285ec313070142ee30185550aa613e463750b9844e1bac326508f801e423a85bc4cf0bd93aae2fc8eaa8f370c2c3cd50b59f2234e42cb50b3a16229dc1c18b9f10821e044a2872f11d623a45dc8aa1063a1ea4062811b0a5e15cc4ed4e5f9cbe14ca858c7510e9a1b0c5bc8181030e3e442cb8d390a653f3e1048fcea15f0c2446d50ad8e520c34187803a866b1c9c19a50ab8c061984334866f047542a6301866f214f082c57c50a58ac22fda851c54f0aa611540888df2a14319a433386030d0d427e301866f0cc542766108490a13717242e38ca6a0c3180c8304f7599e21acc7ba50118aba404284cc5d50a5936a60f68da8a12f114c01d509588a619a2849c5ed0b661432848c50d0bd9423e006801111bd423637b86f51be5422e3f987aca11312ac8195087802200340078018a10b415465986550ab10aae135826905560bca841c075084614b2840c071030614342f24baf807e1cd45d78124a0ff15cc29750258b6240923fcc1cd05860a543fc507d83ce0784133507b861e0c3446f50798a26327279ccff51e71325e2898c96a0ef164c2c8815b094a01d23fcc2310ff208125dec3d7177a0c6a6d5c39b1b5541d63bd8baaa0e72de431a81870a690a36153828ca0e3082c320506f84120cc270ec6631c3a1992836c283001d41ae2fc8c68a0d319a4331866d08ad419e37f8770a0cb2de43a9506386fe06ac0b250618cda302a82fc75320bb0e7482dc39b00e933163a8874d115f0e745bc47bd8662331419b42a185421ef20b3c5770a5e3f1407581671bce359c45789fea0b32404815c8331ad922be2bb877f115e281a60fc39b04f60de2457cfc50a5a14bc75a83fd0826107407587031402232c60f9023073609ec3a9875106f22a443bd83a5140a282462c86d7115d307e4fa8de702ce058c6b3808d0b221dec69c8a090c262a4413e86a90da6307a1bac37520553f1607089c080c7018c7e24f3f80c63cfa7ebc0631fad354e0318d529fab018c7ea400780c6001a731c0631cc538060318e0096f3018c5bc4df180c637c26b3c0631acd34f60318d3c9573018c55c400f80c6003a006c06300190046031801095ef018c57b4aed80c62bb2024c0630091012e031804a95df018c577407580c601d2548c06315212aee0318aba8a2f145428b8ad2a0af080458182a1063541560318ca7001a0044007803b0ccd05363d6814d0f71414e158821ea0a3181c30488e0a09f0acc19b4ec380c600447614d4580c6170c2e28d44a09b018c10b8f7b0c82134c79f4f358e420d0a43bc22914b917ae1d983408aaf16d45d5876f05c20f1c79a81a50aae11e42f5406d80c616d45d5876f078a01b21cbc063072d1f2615a82b3067108ae3e487e6819721d443b88790f6a2acc11580cb0f15412e306860f112141260318671092212342c08048a08f018c54886a8a08b153c2ac856b0225410e031807509461642820c063073a0e6c1b58075094a1652762c06300223b1281fc4f70b2140f605b81129b5b06cc6d6503b845217c40ff8623115222cc550880b10460cfc12483d1063540e63938665130a40de16f823a91331b7444c8bcaa06b018c0068011128140ce35686a705b60a22818c063001e00340088872a05b1a9c81686aaa05f0e9c670502d8c2640ae16c8288a053018c6a9874c9a0b10e46eb8d050a89409e27983f70959409603184a500ea055c2c947bb8ce6198a0a7cab30f0e032c0a787ba962319d4588502386260c4446550218dfe1dda797c1a91e5d407e0c181c2a03b06cc6a7501b8816119a80cc66d0cc540560ad837ea023112c2a747f98ff21fba805c229045a080a804c5050812119a7fccc370f5a1ed43f988e7154d161e023858696ab144c1808b549fe30d3c6de4fe992022a2a7f3c10513893f761dd8301068d3f6628685e29f9f08d41344fcb8aca153a7d0c0a5155d3e5e37387589f1f12ac22b4f7788163d7621c8b509eb70c044fa4f41942a07fc4ef4f35835e0f1a797c0bd02c538a603187731c521dba6f9c063001a37ca791c1ff19913b8e2f8861e9da713ac264850e9d573aac66541a385f2144c2f88f8f0e4a1f044238ecd087a10ec41188bb11160e9c1d783b11cd21ee403e810915b21e2c40a879503f21b540d1831a9d9b144c64e8725087a10ec4178ce09d531be43b74e9385c21c12742c57b0cfa1232560cac1158538a60d78aee9bf30b7c653c063194d081e234820697fb0c045fe416d848205b26e9c6b31eed32363ab8dd298770be464646bb8d7630ea381c06302fe01d2380c701011e1c0a103c02f040d05b63ab816c9273008449c4df780663e5a6e9c31702d9372e2f98f2290bf0fa442f4dbf89fa37da3ccc5f90f312b5e04d8ad69b4b183c6fc4d8d8c263f62694c6f31d4d346616b8e928b37))))) (q (q (q (ReplayFast.packedGroup 6 0x170c2df91150df61aac3a9826f070607140a18a610e5a23a45f088eb106645241808362a2df096c15b8dc7233646843438a7d090211cc8ce919f0b9d096e8be825b0b5a34e42cb9189236610ac8d8807122dd46ce8c085d50e9946c6215842900e201cc24084850cea345c0b18f2f00261d343a985dd0746050c869c35712b9096e8be825b0cfe12048c0842b184201c48b7859692d330ec4ec4657946e3bbc51d425ba1be45f415b85c30b7e34e42cb91890cae1d4c297874d030212042c587671a2e45d4213868721a61ca411b80731ab20a3c1a482e304b60cd232bd13d085610a44b4807100e619d437f8d1705ea369432b51af82c641b427e8594a3171a9c16d86ac84f3182c37b918f0d5209e48c5852ea35b16bc8bc85910b26120423f8c210bca068453e4ddd8dba378450b42898856308403880730b2e3b947978de7002615546ee85cf0d56023c14451ab846607ba8d4c08b0e1246128d3c08b0e11469637d82790d51468e0ae8084a34319d46e3860b1e4a109c8bc86a70b2e01c437b81ad22e9467e6c3860b1b8e24542e287671a521aa416b8cb2a33b182c6e3854f163a17046f9908d0d5219a413c8d18a337182c6e3842b184201cc3568ee520da40ca8ccc6ff046e19a28cbc777232216428cac2130661464e1868ae0a2e746048b9519189ee34e23e9ca1d14ee1cb418087d2a31f184c83686a8a31b184c13e86aca30b055c0ae918500e9462e03a828901ca021a8c4c59122fe165a8c3c59314fa1c0c05c91859cd602128c1d0ff066d3d6e17c8f5aa30342d4297917f835a43fa8bec59122e630828bdc3ad142945e67928590a2ef0eb450c5175801a058a8b9c59114fa45c60468d388fa71f4c1b1516f908a058a32bc28f05c6195c39450d78dba1b5c5364be997d20222816d02d21ae28dc62c8a3aa1af40b486d90d705823164539516d8786170c008516b84fe1ab28b4c72906260c4467b4e7b9cf629128b3c5bf0a9d0f3618583cca21f29dc53989f1221e29ba8b2c1b30b7a2f0400882e10cd1458e186830f19ed45865078105138d451e170876ea25b283451f8c8d13f144a61af91039066433a880ccf51bb20212871c5ef0cd234fa86bca37058229a2816c8b1158a2d3c478872d147a323c5254f1193da438c5324979860231aa1b4cedb07360e741b4807509961ab21e6c397066d0ade15b875307360e741b58f1100e90ade15b89790c56442480e83cd2212164c816910302c50f361e6874ca05b37340064dbfa2aa435c21243cd8ed60f324bcd01d12f20f1a53ec5910b263c9487f90fa92f325e415b8dbf203a0b8477d8a7d090214bc87f91290b253c5678a8902a02f2e2c5b4ca1d14121cbc17d8b689b7f30848808efb222a16446df84fd202e01cc8165115984244b286bc07320653bee1708e0320590ade4bc8efb0c72451c88a82b70e9a1d4c1cd839d00ea132c86b876b079d32b66568406856f023c16c82d31a72404c2cb808706d6056c20c82b6a2bf003427a9012a2bb2b1c8958590a2b729d45178a711a6e2932663c30f198d45662ac854f0ada34228abc70719653a867508a08a2ab132c1f98424a2a71b7450b5151943629dc6468a069e4f3c9c4f2514f94ba297c89989e8a22b44541e4514d9436281c17d835e856f0adc03a514b94ea28bc5268a710872144c2fc86d51a0d448e53b8a73145a292c5378407087232b43cc49179d7a245a88ad1232229447e51d8a31143e28e488f89caa29343ac507881b138d451e0468d392201329617d8ca4a28b383c20351438bf231aa8a0cd5f143944562c98591035634e404783c69df73bec88a512b9a720fcc0445115a256407485a874d21fe14bc2408f25222a16427a0cf4113e944ee89d8594a27f3d74538513d88e644e289dd0ff0a5d44e61f88456a26f289c5338a65148a447c4e95135943228547778a1aa25f0d24199512ba256308486b874d0ed644bc88083ce9fcb19cc7f2513384522ac2897d12b184225e42cb816106e644bc04351319052313a897c3f50e5144b62cb8969802200344b4842aa25730842c89129a2460f22893c1811e5d44965358c5914e9448e3b5874ca243144c7a150ff817243fa2ebc5130bad44563b583c8a1b311fc267842c92f3436480e800f222a25e477dd0d5216925e686c901d001e0b641708efb0c121aa469c90b5220625e288fc1051a0944762a484569df73bec88ac61322113bee0458efb002e004c85a816321fe01c487d84269df7436400b8efb222a182431c9119223a003c0af81b30b2a34e42528287084a1aa43368708a23b0c4416e911b850207ba88cc3c3078a003a88acefb1842445288bd11314ed44563a9836b0b2d444e5358eef14e944464f58a6514ce443e2038cad1a41441e51d8a3714723e5c4f14efb802e004c883862b085630840388efb0b21441e86c91071a72442400781b32212353c007510d9c9e1d72885ca1b141a33b44e3510985c20b64354510792f244162cb910383021d4a4bcc979220306cc0d5859492f3004c4bc50ff82fe058a87ec20903dd43ee240852ea1f3280c4fd8a051bae27da4d2c9a50cd1436686c90f7811e02341e350f593da285c73a8a02a1e705140a3818301ed43c62fc864ca1df28ec2fc8a38a1db1b5464d487790ee27a2875ca0f0a262832874c48108e6153a873ca67148a) (ReplayFast.packedGroup 6 0xeec1af86d72251151e337838322aa151c50d8a7314ee27c436b8a8b135a241a2a3c783124e286439686d70a8d26c67168a8a924f1e0c39688e9166a37842d0859502961cb481588ea8f0728744d889f2848f065c14a825b0e9a1d4c0f98383048e286c5398a6f14ee1b9c4938423216a38040a58a0705f61e0a493ca7714e6455450d83830b2e16440a585a120b2322a123c1970e9a091c3c04783875a39545454247832e0a5412d874d0ea607cc1c186390c560ff43c18423216a46cc7008591093234e4279808d1a32449c49390d70e5a23ac47888e91186300c45d8b351ce61d743ad9177048e470a3c1d15523a647048ad429584b6065c31582950cde1e0c4f88a7714361d4c1c182ef1ab91e0e14a825b0cde065c3a6875303e618ac3c0875307061e0c2118e0107521f4a6aece911dbe20f41378b350d521b4c54543a98e5e23d43cf83a9191a35744ee47d3943a282417d90b28f07371c8aa8fe70d4e1ab42d886d304de16540a587d30e5a151e47488f5166a1e7c54583a993be0ecc712429584b6065c3a6875303e60e0c31583fd075209046df842301a2380422c87811a3235a44c18a1b145a29bc53b8a0714961b7417d83ad08722a2c4818901103a22346558833121e45341ae871f0296164c2d085d50a8e14bc05780c506420a543c14d698e9a1d4c3c080d108b234647008383124e35a4623c923132e282c50b8a0f0dba1cc421c88f111d237ec45d8be10b46243c6238d729ad31d343a9878119062ade397872911d2449c59a8d690b25249e50e8a71145e2934504843905f61cbc5cf8ec711e223a442080c5180622ec5f0852f08d6119c2b989db024204741ef870f1ae50ea63a687530d0a07ce1c183fd090211cc23f84210cda19ec20f8e010f02440c8a8912d0e5e23d43cf81f307521b748e190f487531cbc47a879f11d22cd447888d511d62d1454589df141e43ac4fa82c11702177417789491a620f7c7fa81bd156e16720f9c72f11ea1e7c4748be111d62ee489689bf1296287453889f3149a3a3c5048e75180a34d417783ab075203340f983df1bee06dc6e0853e9143041471145a794ba391c50942c9875a282a123c4d70f32091c37385f9080e00cc1108695033e0b2413781d30f5e07bc45080890b4e029421c89271bed475e2b98bf6a3ab1d7c8bb86e72385474e2d58590a3a337846458a18a39f3cbc2c951cd94360eec88750ed94ee29d453890ed13e5472e86b8bb4a39328646468a04a38f02f401b51c59abe284a8e1c3ad142d470686b872d11e223a445d8b3515160db650c8a0b06da285a8dfc1a90ab146f68ad8a769d1f3a3c51f4ddd9bba1d6a8ddc1590b2546e60be8d16a36f44c448151af81d614ba8d4c5611a121562068c4a901a1461e8d490fea25339445454d198b56156c68c4dbfa2aa10946df86a70d5a462c0388013235e023438451278302345a881c5ab1a33164c893855099071f742d891a90b251f7625485ad0b21065e12d862b0ea6065c64183630302345c394436d9bae283a1b1c5930b2e170c69c419784b61d4c1c1874d127a18e431582b7151e44a42e285bf0ece44f4394918f0d4e1aa48cf82f7099609bc15182a706da380403a8d19010e05a40c38185014a02fc88184250d0a14748d6811914c21cd40cb80d91d8e27fa0cbc8eb10661f1c3ee8a1306c60d740cb8150a207120424284210cf6050c79b8f81074e440c1ae5129951e1a2412d8753070624f43158617056e164c6c38591029606042658f2f00ea380414891a522ea06840ae80850e52072c17b91290d0a09048c38a60a36b0e9c65251878e6a284c4758bb9106627fc18d82050fde20348c351b194ba243c51251ad80960d5413151298296120424284210cf643a46ca8f370286442c1d39128a343286c8cec9f111ee29ba8cdca35148627fc5c089d0a30f0d8c1af82c504e5320e2e2808d190545be0068159234a01d258fcb1f123d05061a98140a2a710e463c4f27941e0e9c793508b94be2ac452e501781a630127f3d1551b7e462c0074f81a21627d276cd08b04051776602817916ad10ae17789ea86870c044234289996636944b2425b84b63b94792848108fe1d3414487810b623e042c9428984b63b946108f25090214bc062808d1a7212943a983831c023d2c0c582b70b8a467c8b38593230e057477086d30d4202140b3872903960bdc76389471376286c5348a6f149617c418e881f103222ec550864d0c961ea41178279821237da12dc25b051246b41a187530e9a29f41c185d50b4214bc0629189094a380413c8f5b0856286c53b8a071e2a3782215c42b202e2da41dd915288572ed45b4427986861d4c12d828914fa1d342ea852f2312129470085ad0706468413c800d001e40c47658ec31d8a396c44b4343851246b42158429184201c424084850b22165c8c48f2f0b4216ac3a685dd028602861a18a1b14ee292c51e89d90a2602821a1ca97166a2f848a48de1149a28fc76c89da8513096c15b916f0cfe1204242847305121d4c20e852f0e9a29f41c18e01018a43fc0c3878107463e442df8767055a0a9c8c78f5b0686286c50388e11f8a0e9c18e8bb9219d0d0e8cd8fc5001a0b8c39a822111d623a45dc8aa1063a0d0c7f389faa3373b1c4655115816e00da144c42b184201c42c8859723123cbc2d082890296)) (q (ReplayFast.packedGroup 6 0xbd60cb864317be435c380868511f2488c10781dd21be1d4c1ce82f500ea1cbc28588e909aa2cd42508d0b244948b65ef922c9c7f237471f88a2a45f2b1c04452238c862f7c911522d94de29cc4f88a071a4308a4690922b85f22b547e852298b422e2a913cb3514ba101c52f522586220e04171815f001d37961898de4a447086c158875288c312ac1fd86a709f61182910c2df0e11487e22383faa4331824303920b0112228c46e803b010a021c46b8559243148762c9859102b6128c03a521b9696232a90ccd37210d485e86b88ec969b414430486070bde228c5a688909cbb14cc72e852c888b11140445215832e190a243c5e9090e179a761c00d1d85484e2898cdca423166c2ac40ed8a5a14cc076858a894f129c044520f894e0042906cb9506fe0b64145520b8c0e182401b520994de1e6453952078022057c2cc52058e5a23ac4748833166a31341af920387763e12626ca19143a313450b4141809a0502900c9e5148e292411490f08baf28d44f485d714bd47fe1cb830b052947f601d80370aa147ee3358671085947e653889f314ea28748998ad5048d47de4f18a3b146e3dd44fc4e479c8e45028fac9031dad47ce15382e2a3e3282c4f08247145147be16d82d70cd147ae2e185c520ce0042571c39b15c5065e0cb801507e60fd48f4c7530b2e3b94394836f1745478e2de85c10021475627e8706a1eb43d46f18a04a1eb378c72c89ee922728ac4f78a49140a28ec48989d68f571eac4e5505b874e285281dd1d50eb53e5e51e87db14953c3e4fc81ff13c5389e3a9841720b51e863d087d314ed1e863d08a2f14e229347478e268c5718ac5154969a3321a1a4aec105133918ae51d8a6d14920cf62898c26856f292c48185f91956243a068cee501a2462c0084197832e1d4c15b839b23c90ade3a989690c56065c87a82b70b42395c80985971dca056c1b783710e9a1de439b877f0e5225742f78d9315c207a4380833d0b7a003c17182e514c6297c8f086b314b50cf61cd807507fa3c3c214867d14ba40ec86b9111220e3e5c289875b1206223465587c31cd20cf43ca4f0f87fa107452f8a5d21ce28bc5268a6b08723c3a873d0d70eb6240c4568cab18b2439a8cbca491876275a4b4d1e30ea618ac0cb82b723d60e741cd874d00ea1de439b877f0996404c6c9462b8c56465c0cb82b712d247ac3a991e91a36404c2cb808701120dc4355870923db1d9c3a651eb9b1a163c8944d1b8e4e163c68d51e9a3d2132c82e4d7f862235fa8f4c59706e21ab28f3c41f20b944a61889128983f1714189816103f6457a4b4d1e30c55195e11982e28c571d4c0cb82b721ea465c31591e712d2307c72b859702b619fc772839b00ea10741b88383090a1204380868107fa437c00980f70b4216b42d5800f0466430c171825f21e6070c32b4969832e0d8c0ad815f23ce0c44009862b232e43d415b83fd0cfe1204242847322ce307c2d085c30b5e003c140837907060e6c03a81c5083a03dc32bd0c3219a050c32b8a3d12d2292a32bc72f11d62d1432b883b13ae3bbc4e94c1f8622307c8f251e7832e18ac8ae8e572026238446e8897233f0ff4777462b832e18ac643919ea3cb16442c984cb02b601d28cfc19722ba395c80988e111ba465c45185a1233e38fc46f519f832e45748cb83630b7e05840ad801911c2228c46e8d3711ae107c8ed8074a32f065c15b91971b8e24648cf8311050e003c8d9c15f0701467e8cb919f0c16065c8d991e3832e476c83b51b38b4246cc8e0c3130e51467e6e382b7233e1bcc2398d7908ad46ce47088df16922ed28cbd1c1032e0adc85a815f02c2465c8ee91b2a3c3322c36b8d90a3bf13e427e8668a3bb183c64351b387fa45742d091dca32f0ff48cb85bf0b8644f48d9860f001e1bfc1444fe78622183c7f38239001d477644b88dd1e8a237a8e0c1970c56470485a51db87361d4a8ecc31122594706394836f0ea540ee53589f3207628228d9c8e1112e3bbc46e51879122452e46e86d31ee944b60438089010a455a894c287070144461d991109b2733dc6c9511b9a6e237287acbdf032d42ce36a8c929f2f291c4f28f97149140ae0af85b10b293f9e88d800e8fa70ecc89146399b1a0224230c6a723161c220cbc3fd032e118431c874d0ea61dfc1c187d31ab2109c33e86711e6e357c72aca1513be40ec50b47d3832e1d3439b87531c02132c7168639032e1d4c1d08e010996096c3a68739085219f439491890fa60cd2723cd5f239228544ef89f50dae3dd26edc08f1bb538b68c4852e9b831b743ac463988c2065c315866b0cf219dc026863921621d4c21187290e6e1ce43bf83831c020bdc2978d73030e02ec06880751f5226240789187028e39ac2c980fb1e6e370436985a11c5a277c50b822919820ecc6578f689c5b2a2c48188290f51370650e8a7111ee27ca6dfd14b147d35ce8c490b51a7235a604690fe9abb280c12389dc9a33324c4f64ccd94da23dc4f749ada3160344666495d8c561ca2230c461032d249e53289ed12a2280a43fc1e10e511f4e0f1895c8f070e9c87a4639832e19dc31591550c723474038854784b61ca214ac33706620d34079425b8b2e3b9468b42478452355a0f9c30110fd065e12d82470cde065c14a874d0ea607cc1c18547084642d4700814b1eb61f4c1d48a1b14e6) (q (ReplayFast.packedGroup 6 0x1ac46b58c3903e23134185814da1ba004c0b08f7c81c700945db86810cfe053439688e9166a23ac5d8921900e22d343588991014207c41048b0323861d7c2d080db0b2605644a040a180e22d3405085a101b6038c187830d1281038e06d8071169a0e84198833704ae038c0bf89410b2a184c34f81ee932301c45a6806f0616311c80a907705b20a1c2d685b1206905361a48dbd243234fc6858e01029a380428583991b7a011c2be848f24be1354358899104b64624633525f8942128c22e4d0b8ea61ac44c890d706620c2c68552199522065c90c87529b7b15f41a480e9038236f290cd0291c021d2c7cbc50b14fd2ede012867f0d023e5c3c0902921ae2edc6b34f978b56164c7cb91d7107211cc8fecd0924313e5e8e98c21242e1efe2b185ab1af6164c8e990cb094a38045a686cb15221c0c0ac8337041247f22d4c8fb20ed011661b8ab30f7e1e942d480451f2d497627f8712a2c722742ce4d7b9af6458a92dc50b0bc549662bb8bf6a15f392c8578aaea4af091c4f9525586220dfa929c2d906f5494617d88daa49f12642ca524d84ee0de27b2c0111ec9147e5d88bb90a3e211a925c01301e5492664f91c0a4671e949195247873609fc8b5872706fd49161c283d6a487283c17d89faa483284c17d89fea47f32944ff523d813602544d1843908d9139e27384df203548ee1178794872b0e54109830b066148e604484aea46f05fc91acf250a652c2e0f88b0aa113005c3089088a4670104237521f894a363280ac30b202a01d2902ce010ea1456e2179208a1f70be43e14ab98c260c4455c46ed8dda10f432550cb8c2212ac90f4add8e5e2b743e95025a21e03bc87d4ec5812e02641ee4e77801a3b126d1c4db0c95311e55b8dab21952ade1bd837902b62ada5a6ce010ea5089e11386ef0f292b6e262861e956f09fc03a4a93806600c43274a7f894a135241cc56f0a591f4e1fe8cbd032d138e1528838877303ec2a843ab82b6164a15bc4e307c905362698196819705f40e140ad8a6615dc7704025829a29dc7a980250c0a1b0c15b8643143a07c41d48a090e622b6c61e4025829a29dc5388a750daa17e4065867b004a02b41d586b116f20e843a8915b0f02474c5a6872c875729dc3a983830e9a1e0450e830122b616ac9028592815b032c0a6867b14ee0eac8ad4025829a032c33d8a2f14e229d42fc8a77130e252c4df8a090e62456c47588f111d223d45dc883311762a843cf8ccb156210cc21b83ab143a30f453f82fb070a07347638025015a1e1c54083b924590eae0a682b716f2056c2c985ab14c5032e0a68a7114ea1b5453b89f305de032c3e9814d14e21b544f982ef156e2874342845f0bf229dc4c389bf0ea60e0c70084b30e5a23c447a88d511761e7c69890b91996389426d850707562a4a55bc14d14ee0adc3e9c6b11b45032e0a689f305de29dc342845f14e229d42fc86d5130e252c4df8a090e6223c447a88d511761e7c698871519962ac425f84db0d621adc15b8753143a45041c18a7f05f639d479583eb1d8e0eac28380cb147d0ea69198eda829b3d4c3e9814d0c0a1b0c32183a914de286c36e8ab70cf6082c10a8a2d2066129476d874d00ea1e040c38181151614cc2c98903147a16842d5888d067a292a55bc9f114361b0c3a98a8b075a48cc4838e77140d0ea67a9814d0d86181432187d3075219ec105821520663b6c3a68781094a01d40c090250b2616ac55b8c4687533d4c0a686c30c0a190c3e986c30ea60e0c1d4923385621b0c30282111c0212948194b4d89322d344755231951628328e6c8eb2247230c52f868d16f717e452e486d951627d20a6d0d70fa63d4c5bd8a6f143647345398301077619ec2fc8a8b145a448c4818901120a20a4655883311862354904864d1b063bb42198437045e48c40a686b10d1a12648e98a60829b085c4dd8983128e190c82880a50f1621b424d868d0d6e0534615835ea463286c4dd8947140e48b61808ca50f5206540578ad296f71f4c5bd4d0b964231365458c4c96f71cb44748b3518da0eec62647d3856e2de41ce815b0d86342c33d87511df21e045bd87d29a170adc5bc815b0d863be46855223918e241277cd0d71df22ed2902c14b2409486e5cf88c4a43316ac2b18550a2bf03a419c51438bf6192a272c06509ca234c65587989937285c4ef8c9b143111ee2ac847b0aa5443e0778532a1db20d44818d1386ba1d741378d129f2f06740c981269ea718d40cb4e3f8e5e23a459a8bed0b4241da685c7a1221d33563978b3718db435c3ae4b4d91861a323d0c3b314ed18e617c9142894f457c56342f5894e2a3215bc197056e1814321846105ea3b6c1ce8075094a404c31c42f585623b6a15bc197056e1e84303860911be0bd433d874d21be2b1c2d085ab213236fa3d0c2b714ee065c32181f117be31b450442f5a1da0ade86b82f50f4229bc5399051245a19ec51690df158e16842d582b719151e8686f8b4d05ea065c3a6867b0bde435c66a8ac70b4216ac84c87a099ab18243038e3f0b4248625a6c2f521ae33545638b4c85eb435c0cb864305ea29bc53985f91ea619ec1058215145a1d3486f8753073a01d468588e1158e42642d085ab1f2d3d4e91682f5832e190c5ef81f105ea082c10a874d21be1d4c1c1839d00ea342c8e0921a9a17487425185d91ea5) (ReplayFast.packedGroup 6 0x19fc1f580e3140e032c0cb90df13b220e451e80d314de1b741d58a1b05f60e1478a8a8a875729cc53786dd090a16ac1d58324890b276441c8a3d14e61acc53786dd1376260c4a38a4b10da0e4461d875320ba142c26a84991b9623143ec8cab18a614f490443258d66474c2d585630932164c6e5815f1186070c468925d0bc9032e02e8a6f01c6032c1928484907717c441d43258d12281c3c0832512632aec3a8483b960624e430f4485a1be032e02e8a6f0dba038c50383eb004a19fc06586b115221b2c41d89310ade14bc41c8ee101ca1214209859311c22d8c2d08a8b0ec6286c1d291289263292c54881690d6227644dd8983128e28f4436c0d30be2144c614840d0dba21b444588b711a2024c5e58715057a0bb461b86ed0f6921b60698b45177230c43db889a90771a2450385ab20ee0c9650d83850165032e02e8a6f01c6009433f81971f2e1a243a9838320ba02ca02ec02501961ac402e897b0e5e23ac47888e91762230c46a8b35064a34fc86b8a6d0c3e368438a8dcb19161d7425d8895057e0f944248ad6864b038c02e83eb004a19fc0658a5d152205a450189d50e5e23ac5d8893f12f626cc3588325147215bc29788391ef2061c0c180e5082638fc64388a2864b1cbc4758bb9168a034c41d871f0e420c9241dc72f11d62d145d88c390c3e0804436461b9dc214ba02ec0250cfe038c22f80cb1076435c64186b10e5a17c447588f111d2186c5d888d511762a84027805500ba2c0c77187150e262a4c5e88bcb03f20af426d850707c621d442b8aaf0f6a10fc17f83b119c1247e2b7852f10723b8485a483b804a19fc22f80e301961ac4548816910761cb430dc6dd11d623c45d888d511762f545818ee31e1a1c4c5e882010976186a436c40d127201848b18eac90773a8c4ff891f1326117c41d89f90ade20e42428db8907717c43968c3911d623c45d888d511763b8c38a871317a2103414c861b89b63bfa065c3eb01c6009433f8197019634fc86b861b190229b230dd0d71076320c30d85331dc23be230dc78119ce186a41dd0d71072320c3a983830c371cc486b88eb11e223a45d88b451772235445d8b3517aa3c345498bd11796186c01380c710da20ec2028ed7126231b2641ca0519033204396486d955228ea30dcaa913ad032e0cb83eb01c6009433f886d1406275439788eb0196291c86f8bb9168a3e5c41c8a391702144c82f8a1705f6384430d8cb68197009433f83eb019521b6012867f01c60fac0cb886d1f2e437a436d0df10721cb44748b350ea60e0c82e86dd10da2a2c17c910a8197032c86f44798b2611ec05e8ba28197065c8658f970b56158c64185930196179423c91fca20709fc6f24e1f9c22387a640c8eb11d2230c59a8dcb1916126464050dd84de2bca7cfc43b15b12d7e0b0808887d72d7c5308b5f07d629cc3598a6f21ae009433f8681008e15f45b187a1080d35de2bb852c96bf485c1f5c0e3004a19fc3448d7714de281c7cf838321ba1e040598abb0e9902ce36e85f1140e260c4a38a1b075a0bec54589031202207465587c310662f2c5e883eb229a0d7405981d305861e3c40a8b5f1991437636e857d21ba1ac43a58a911576070450d85ed09fe358286ec6dd0be2065c7cb883920ba28f450d82fb1516240c65587c317a2144c217910314953e7e6bb90dd14de1b74012867f0d02011c2be87530d622a443658f9f14362a2c5b1c903120a22b465588d516c53e7e0e0815b20ee06242d685b101ba3b0c142837f0622165c6dec4ab010d35de07180250cfe35dc1c18dbd22b62a4455d8187138245147cf515b9b7a437a8a2c6dd0e5e23a459a8a8b142536f66bb838301c6009433f857d228a1ac45488abb235e36f47cf5145804a19fc2be8d770706038c0cb8f9720ba20e48a28f9f936625ec5018a392386285c17d872f1d8e23ac47480d5177220cc59a8f9f1515451639686dd0be223ac47888e91762235445d8b3515422f547868bcb17a210bc8818a8b13ea283c376843b07662b6462750ed894a41726bbcd7721bb1e043a84e878be230e26bbc0e31a1607043a986b11aee36f471fca032386285c1c282fb0e5e3b1c47580c510663a1c0c44dbd804a19fc2be8681008e36e639686dd11d623c45d888d511762d8e38984ff16c535de0378e3e96c717c436e87d316c5342e5488752989b1b2c15182f1208e1ab427b8708976f0eb41c282fb21d9038e0718317004a1a041208bb714e61acc53786dd0be21e8420389031202241448388ad1956230c46a879f0c3e18849048d830d1a1c4c25d829d09b6080c1f2886b0fe92ede0718bb714de1b742f880250cfe1a048148781243201c44c88b4d204a286c3588a8b120622b43e986210f7e07c40504bb7804a19fc34080470692038c53786dd0be22b7453986b3176e0e6450d8a8b120624144568cab11aa35da5dbca730d66011c1a48a6f0be21d443a987811ad6475c2be8a3d176e292c2898c4d06621e8417b9144989b29bc2f881f10426188403a88a90a16134c583915b091d2ede8e985ab099a35ec8ca86d095bb40a43c08dbd2431095e0ad8db92029038e071878120521cb44748b350ea20e642d38a5e81c7009433f80e30ade14bc41c80ef243234fc56e40e3804a1a0439688e9166a038c86b82570732313212bd0d71a7e1cb44748b350ea6)))) (q (q (ReplayFast.packedGroup 6 0x190c15883a29553164c0a585910eee0e9480e90f715521ca40608d17062a01c46194aa98c521d4c1c1891706be0bec71289dc922f38944ef425d8012164424c85930466320405a81af0eee19ec7a9814b0d0203b42c1821721860e9480e83c721fe25e439382f7061a0c3c8938643010e097435883e10e6a23c447488f311762a845d6836d122e26f44748aa111e222ec475883306ca47343458ead18d633624deca491586275a4bcc33707061cd447588f1106622ec3eb836c8d0334dc1d3872d173e23c469b88351176329487c448b802e181c680447ba48a43e20d7c0091af206bc2c9859121fe1a9479780bd21ee34240388181241611e425787530e52166c00b863722ce0c5409b8338816b08cc05a8f790cfe164c2c8849909ee11e41f5897888f311ec79780bd00e2411422384ae816b1a04119867f001202d42c8847909321cb447588e911862a84245897994261cb447588c31a7e2aa481289791c7d122e2c8917d1a7e0fac29685330116122c52f8a131f6a1d4c197832d188a26f2812ca451d5a372a7dac4990d6226043464ead8daa291a71fca371c7e28e266cca391462409482b40b5846634fc33f800922fa164c0a580ad1eb611e466c83830ea61ac405a8385205d02d639788eb17722ec47ad8d3f142a27d450790eb1f6a30e418c81090169336639788eb17722d145d88f5b19b228344fa91351d5a14847634cd98e5e23ac4198f5b19b13ed650a895f142e265c5068a1913ea1acc7da44798b2611ec0d78f2f08f2432e6b58752a0af28e44b3899f19c228c2817c9f918d627ea554cd3f1551409621e8cca835f06bc6bc4ead942a257c50b8997141a28644fa86b31d5a3ed6732883a9c7f1b546e54d5d9db6164c15886c7830201d2119c2330d0218143618f530c8607c41d4872f11e2201c36388e9154223ac5dc8c3d1ab91b1e50b89df05de38fa119c2331ea61b0c30286c70c86085c76d83a3190706042c94c818ef6359a119c2330cfe164c2c8814b0d42129434c8729032e1d4c5a682f701820e0c5d18c830e5e23ac41980ad1902336666c835e815b02b4296481387ae0f6415d818d10253e7e5a68adb894a1a9a34fc4c115b51a6e50085f1140508ce0048233001219fc39688e9154223ac4198f9f1eb61a6c6408cd90b26052c6528a01140627e434f89fa99b30e9c640ca15142e2834507869f8be231aa34dcf5b19b108ce2c980db151e16442528b4d15221a6c34f815702b2250400782331901336623d8cd91af13e7e2c983eb01b616440ab84a5152246127cbc4fb09ee0fec0444f79811a022c3824eff9a12164a69bca171416283c69b8a189df31f9c0de4e3f9f6a277a363c2150d8d382622591669937326c50b86d514312b763028adc9bd7463c8b780869bd317e46f448fb895223ea6dcc43d0876321a673c43d1f3d321e180902e9907164c0d4847a99030c3487e41d586020752614c24714dd2f2e1238ad518f12dde1e38d7882fb06840be917496d3067404e4b63834a0f1a316c62d2306164a5aac5930a6606ac87f4add8d522d6432145a9895216a2554ca3b14921cb45aa8a18936726cc91e899a94fb003c008889693230be472f486d90da289a48fc015095d23162259249208921b65328a37067a291241cca39146233cc50f47d786020d7a0d7c5bf035e06ac35285988fa7091c4f547bf870a0bec72f46a588f6484225dc3c31572021a1f5ca7d0757164c87f853281a3184425580d086eb05843528de484bb0d240a2825d06710c261e291190022003447242bd821e00da0e8c76b06ea16620a6c0eb1381032e45d88d50dc21e5415e8714801301740048a62804b033449c4009804a01745358a7114ee261c4df867f08be1a040048a750d661b541d580cb14121cc47778da111e223a425d88d511762a8438a8ccb05d20f8c1f540cb94ea29ac53b80cb233e20e2065ca7114ea1b5453585f114ee053450e81d10196474a0e8ca3f14d629d43598a710be229dc4c3894b149a3a3c88b872d081a101447588f111d21e5c461884711762f846f581d106122c64242ce09093505366b58a6b14ea1acc1cc830b187207c40a643ab94ea1b543598987137e117c0cb8839147e0eac50487311dde368447888e9081a101446a88bb15421c5466582e907d7136c283887510ae1ed4628843e875729d436a8b4d0a161354065c4990143486c6e5400980ba00945358a710be229dc4c389bf0cfe032c3588a9102d20284504873111d62ec43e98839147e20ec17f80088143009433f805d14ee032c54886b114d629c42f8868115ba26448128733187223ac0f88bb101421f4c3df40cb832e20e47cb8a3f169a28241d589db0196034c50e838516d10eae53881971f2e2d34504873111ea1e7c4748aa111d62ee45d88839147e29ac4c3894b137e04640658a1d05f60e141c6905716d2033441d86bd15661f9c4a287a9031f063c0de43258ea21d341cc8e0109a61334071d1890a650176012867f00ba29a452d8a6501c62aa453340e394ca1b7439888e9166a2a2c50a80cb0d962ddc83b40cb832e3e5c82f405d80ba298406583eb01c6009433f891f07d601744ec80e3140e28f401280cb075635ac53986b314de1b744dd8983128e19fc1928a4b10da0e440dd87a10fae101a192d1d3064a126450d8dcb24462a2a1d5c05d004a) (q (ReplayFast.packedGroup 6 0x3bfa68ec6050d86347439480bf03c20c5265ac77f1acd2c1652e859521fa3b546c480091bbe461450986dd1516240c6558b05196a296a885d10b14b5377e30286c30c7a473431f4d898012377c6c48ed51426467e52e8a430dba469c5454ddf9daa43f42ca8009233e22246ef91c491131814361863d0c7e07c41fe88891c9e4802444ca0d141e271c4fa80d31702221c41188891db5480636186050c7e07c45458903103a30f44ff519f9daa43f48c2d18514b5399e17d8e66a30b3d6c5099203146a443452189030a261f0c2f88a5c9dab43f45314d89869a3622728c6050d860ea431f4ddf869e36222cad0fd0012359c3bf91850b2a15b478385530a9e20dc1a7834d088e112c9008e468ff30eb45458e51194916566b3877f14ba46143fc834d1bbe3b546ef800921fa359c3bf91850ff2298c1a6919f042e16528cfc59122aa190432287270d9a3cfa6efc00921fa359c3bf91850ff2298c91e85810b223b4c8cf47f99ace1dfc50990fd1ace1dfc53190d7245a480c54586171206240440e882910664944501838502da3da466487f91bbd49466b3877f21fa298c9018f5b21ae2a2c48088c31066164c2c8814b09320d7c1c187530d6237a452f5185a30a359c3bf8a131ace1dfc52190fd1ace1dfc9019251221a469e4818829234d36c63a58db11c0149465268a7113b629d474785f924a146162c9918519b1497651881f31395496e5268a1d13b63a3c928c3011f2607ca927d2450ea606041d15245899a1b4291ec8390b29399e5458e67148548b686b8d3f1eb62a2c48187c3243728d42898a42a20f441c51f5219995e388a900d2010b21484617788eea4030a6c69c84af24164802904c24713d14806266863c9fab08447ea4c5f98be2292560c0d315813fc62c08ff099c715fc3a447898452338c3c44749869e1d228fec8290f8617e43eb51cf84222be28e6d15516b3462c5ac86aca38743dc3bb51a783e627428d1c77d0e7d467e610848d07ee13cc22e51958be2209c4158829108e22ec48185190a361bb45e68d6315a5399e7338902a30b15a46848552a307144c8becde122df384448051678a26458e70a8de0a2b702e40bf80f2a22f0d3c3a240098012121c69e87370a5e164c296817f032e2a446b944878012121c87ec7791acd320e0ff8bbc97ab28043598a048d4b324c4ee44878012121c352877f0ea21d346418b788d4b002424386770b4e20dc39b8d668b4f19e48e286770cf23d4c23091f914ba165686b8a5f0bf21a9448185a688c31b0c23045238ea21a2c700448780122f54291877f0ea21d3415a8d5907461b440c081850b2a17a425484870a19148e004911721fa148a8a2c38515f9445e00485230cfa297452d910b14c5148e5ea8dc10a45442e36e8a351f0f24dc4d58a250d02290a291cd5f142d0e2e1c5852297ab00245ea8f870cfa442c52e883984820c5c41c4f8780122f547c38a5c8e231acc3884bd58efe1d443a68e01099a1642582c31720521dfc41cca5b14c6284c36e85f11516240c4568cab152620e43268bd5144a22b42058b050c3e0a7c0e683011f761f0a885c00921fb19f466c50578efe40a2817ca7f16993e1e00486831f0e3702812c4af00e2473a7c3c77f0af61d4492d8e008f930acc3e48f8706613ed617786b323c1370652d8a631b8227a27c3c0bb01e523be4778f689ebb0e9c9164f2f83f2204a71fc00d112d34662058f6699b3164c2c8859b22b132a636e8a6a993702348d346a599561a949004c338c12373a56ed0d70daa29d2384c5710a591186302864308c20864108903309521c2467a80868e131c2456e4bd7881628ba340c513081633cc7ae88b70d7e1af43404a7d801a29f2585c9e513f60bec6544aa988162aa417b88db115221f45828b0b0a4d2aa62058333066203140f88bd692f3077401c4681968a1a04647491787762832340c6810a4d20de2a7859b0b211a964148cab0d491e0e3e08725117620bc352c90f23e11a2e366874c8d0305e444d463785f639d43cf87248c5b036c23cd1a30b250db617d87250f8220dc4638ca51bd2052c927402581aa0092119d0f71af102d608480cd1f0d002605a8009190229820d7ce67149502d60048233190202d40d786d31ef20db42c98591093211e431687530d62326c39a88eb11e223a446188d515421f5c34685f91a3118b60a5912719360e9c3164479846606bc7bc8009190202d41b686851ea60eac36986370b2213dc2c98f7908f118de64d872f1eb623ac47888e911ea2ee445d8aa10f3e2c7c90087d70c6e1a042fc87828d032a849288c6b0a320e9c66c4637940617e4817436d801208cc64080b51ea606bc7bc83ab0da619ec2c98591029643fc24c84f70e0a37e416a86370d02085c1b687270c861ac48e6873486db25e439a88f111760e9c1b646378cf600242c8859b0b261a948b38f2f0b1a04dc09a818104c618dc3a9425d89ee12ba0d7c0090466320405a81af04ba1a2c554432b8a66443c5bc832a8d17164424c859302963d4c3bb83a5203a2d541e3862d05ee0c341879127010e1d4c1f086b10e6a23ac47888e91066230c46a88bb15423c9c64d87d706ca2fec66c8de918d627b43458c928faf29b412389ee8c5b1ca431683830e6a23ac47a88330f3e1f5c48b4aa98e5e23ac47a88330f3e2aa25cfcb790ea6) (ReplayFast.packedGroup 6 0x33fc7b689030872278c4148a1f0e8e497234dca0318ca17e434d8b751409319603185af141227ec2d0916713f1222610b8fd50bad0ea636183a9242a39422ebc26d04d20b4411f405d94c2017452e45a78bee3f0c3c58c370fc20e1c767405d8bae1c7c03185a100ba17c42fc85a7141e27d450a8a19107228746778a0b0cee394241cc7792051169e2eb85f90be21c8438f80630b42017441c888914b6169c7288a752076240c63291fc9113018c5048d5f0d3628142d38ddf034e222241cc0630b86171441c87792052148c69f48398bf217bc34d8a051d961de465145d780c6168402e85d71472291c50b85131072458c53848399472285c03185a1148e144c5018301064227543bc90290a462fc45368a650b021acc68c8a288baf284c02e8a350bae018c2d08ccd13f629345f689031052091c4f28c65233e069c41c4ccd80ba28d42eb80630b4233347158a62999b01740318a350bae1684531919f0602069c6664c658696018c6ed85a7042e3f5411f8265188a0bcc19882af0e4e3dea2ebc779148624dc4d589ff2052148c180898114b61a042eb8a25069636625f9c32113a52ede44588b71cd21d8656c8ab08643206c63281f28167372c35c849a80bb007405987610b5e29dc02e8a1b05f628f4525851314de16841c28bf30bde17c42fc8a6914e61b0c8c080d10e9a37b42ea85d9191a2edc24a8881103a011c19089d897e745f453b476194c20076059801d17e61d8450b85f10bf2285450c8b758efe38c23b0c7210b5e16b42d083170efe1d443a68383056a35641d181850ec228e45388de1191a240c40e8c2313aa15fc3a390908ec31dfc390871f0be217e47338ecd0ec214342f6857f16ea3fc43618e1e9fe317c438f8cef144d1d86733877f0ec21b0c6468747232d1d8665487611206323440e874703453b3687786c3146d399e53586c314e9387e6778a2a99a305640c44bf3816600742d785a117e628e45238a17230629c25f9c0b3003a16bc2d08e1f141e287450683170efe1d343a882b5074606146688a0b067a223c45d8bf299a31ac43bf8a1d0af617b427f86dd19a1387e059801d0b5e16b42d0877f0e9a1d4415a8383062e35641d18185030e3b34733850d0bda15fc70f8b7585f629344e686dd18462dd43b04e679d9a0bec7338e8f0a261b743b08c8d12063fc440e8c231399399e76682fb11b61c944238819105e2404733910b24ad399e17d8ff11cce442e74a8fe98dba1d92766ca31147e0eb436e87651206241c4148cab0f3e3bf44f18ecd121e287a766cff124b9333628987c5108e1fb4480833d1999387e17d8513193a10e470f8a2e9ccf308c4ed4ccd9bc228ba0d1cc2313a50076059801d14ba333438f85a11cce068c5074e67999a0c5c6af85f90be2399c0d38ecd0cf2377c52f4ecda21629aa733c3171abe298c52d86791112297a666c5c50b8617bc2f885f90ef23d9452d8a5f19471b0c37d91090ee1007600e8a5c9237206c4ed4279801a0044651401d803a284a0d1ca1d0dba265c49182f9076633044818829111a314419f83410a7e08bc1168278803b28d400e81a2834f1604023867d09de173c0d881a71b1d068e53186dd1ccd00760598a350b42171400e8a4303460e1428987791cf223fc48d84391a0e1b4c36a8771199a1b0c1e386052211246e47b89e091af0034008800f11ad068e3bc8ecd070a23dc4c7891b12ae068c4f54ecd8e8e296c5128f87074e102c19e888b11262ec43cf8c350c3d00760598a350b42290c17d801d1c22262c4a983a71d9938461c28c3a91ff0d3c47f4ca3801e2392585ca21070a2c2a2cac38505f6308c4a889c2890f005400b831486db1344287432181a62e0465183208167018c5378487062e02cc2f885f914d229cc3758edb1ab23572059c59500c6286c17d8a4b147a144c53780b314d20db453986c3127a29dc70886dd1fd10db650d8a6f0daa32043e18a7712062a2a059c59500c6292c51e851314de0db405984b714ed06fe2be81bf0bcd02ce50d8385062e02ca1b6ca1b14de1acc640836d075a29da8d3c4e909ba1c627f1cc371fc62aba70fc6dd1c3d461635f8201160546066ef8a6886d31b0c1b44df18efe37c2560c2f9158145b6189916ca23b1b2c92350c788a64472813c6f30efa1dbc2d7860b0b721dc40d98bc10cd232cc16c86af221213348134ff98682042c08490c69d2f3e8c7fc4b1789d22c5a0a7ce97029d37fe3918dfe9547008c5515173a2e614b22abc5630aad095e12b807482cf49640b34f498b463d226f8c5711be12fae21e8bea91cf3e8c4734fbb80423eea8b6c72723b14596185920ca24f460429649a58c1e2692842cdf321093df61858f7c82db0c5c0b6511d8c1a4592854c017215142e62fc90b8a073005c81c5035801e40d2878c5bf0b2141be17c87a889771bec25d4add8c8e2b7260fcc1f158d408e0d9916ca0330c348374ed58c06406274ac359240512de2d78c80856f12dc15b4d8989f244721f2c4b707c934761b79126834306848dc4cb58616408a63bc3f318ed2c1604b809907bd1bae3618e948b2b018c53044978c7a107c6ae41338dd608bc87840638012165465a8b050266394466c85690e8a16440318ed31842125a099c595001232d45828cd9196a15a42a9854f0e8a16442238ed3094a34746108e6f0266))) (q (ReplayFast.packedGroup 6 0x3d400c834f1e0e19f4531870104b2052400b83f91922153c07d85a11899195e1d988108a971d4c26a905c82931c9c53187010c2a07b441b85a10b7a170476b800f18de240c2aa882901f6152c2cb8d9502b607140a482610cae0e94408cc4f13fd152e2d08ed7120620a469f84990b1e101c1c08bd5074a313a12cd0d700320d3c783867d1a7e1ca41888cf7106e16848f18ed71202230c73086b11ad6101c52f80f71f52126434781490b2e09bc130825906e60b8a203d0d71dae2404461868d14bd03d607a8811146903d607a86090c0e1c9c2038375003215b44718161158e404c2de854b095e030c03880f8902303d43048607080e0dd400c8cf71022168466d8cfb06a2243485d80fb1a42282453889f3145e276c17c8229007e31c60698c709a433b5c4818cab229d33ee303860919ee058440885bd0e4e043c85d80c3197219dc09d90131a723b4c7374cdb80320dd407a86070c1233dc40885bd0b421c9c2038dd5069e404c73f81610ea60e7407c80c301f632d65318c4d9dae240c62682f913fd313641485ea90230a6c2a940f580321ca4189840706ea3134408856d01ea33642e081c7196a33ec7304cb586260c4446e8cb51122237c69088a299b315a466c4811989a0064394831306220dd471585a10e520c4c1888cf705ee101c30b8e610d622de40ad859707ee155407d8cdb14e227cc7338e1f1021336e86b8cc10766336a730d1e90ea638fe251905c9c5733dc2a78c5787ee1642626c0190e520c4c2038679189a15b42b480f518ae33642e081c7193e33ee5bc839d1f79327e31e87530832417262bc3130622238a626c6790e520c4c1888dd50e7e33dc1a780f5189a17040e381130aaa0fc431e8b790e963ef2626c54f0aa60fdc5f5cd090b310dd61ba830b1bb22e9412b4b7d85aa09aa362c4d308590dd63628dc100322fac1ba4a7f8ad224c633e873e86eb0dd4214c9310e990dd600c86c5189a1c9c3088613085215a467b816114fe37941ba837b050a17041e74a7fa0ba1294809442980321b1462686130c22012c2148c570e7633dc0b08b7d0a2231bc53f85550a9e37940d882851be5315e30986110e4e315c0b08b7d0a2229fc6f2837506f60b3c15185c1218a098a53fd05d0e9629fa62bccf70072021c39b82aa989b1ca41888ac90e6e1cec2b4804b0bae0b3c10f806f0d9645ac6269047095248841354beb869e15b43a2867d15921ca45d2861319ee043c0b0855516fa1162564c311062633dc25580d11f1a2a42362c6c5034f1b0c82f40198e56017400c8ac9034d0c16182878a95930e6462b483994e227cc56e8f5e834f2fac0d380190e5601741cc90191b81069e41c8beb0e56017400c830b07322b2464f81a719f6056c14a821d05662f7a6e8ca37147e28ec38889e290db296c52f871113d1069e41c8beb15921854395805d00320e6469f830b0696439419981f1042645945ef921d22b61ac42d08ddb034e37445318d7d21ae0e943b19227120622a4446862110d937066e08a5c9b5744445354cfb861645941bf807300de138c8ff4839803220e4395805d00322b24308861304af0c2c1cc8257220636ac0438085079d095e5ef86c904ad2fae395805d080e0062564c72b00ba34b400c49ad872e01d40ad9164916b404c46f4811a26622d464946c58c0a1b1425289ac880f2c1c67d839917be2de436686cf02b640545c28f7d05022b241e740458c86065c31f40198e5601740228b0717d629340228a3113f6291c4b589a3125e1cac02e83591c3e0ecc17c8019149217e420389031202241c40e88291cda230c005879f1cca3da40ed822f045a1e2c40887ad04e2398200cc6c31db6034400c905c97d72974022872b00ba2fac70fcb070da6185c36a86dd15ba399c3028e1f0d4e1aa48aa827f050e2af20e8c1d10d5d387e36186050cee387c31e4beb97d6240c022872b00ba2fd45838a629c433e0c1454e1f883e417a6f6c3af05d20f725f5c9ff146a37b46558e1514c626ac49b88290a262fac2424e158876450a6f6c72b00ba2c1c0224d998b8a0f143b94cef85f2308a583c779198901164ff8a5b008a290a00cc4a5243e404c00c404594ba28d40228a63160e240c1d9910c960f17c428990fa896b3cec4c7448585f20ecc7fc404594b627fc395805d0ef21d3449886b1146a34fc3bc875714ba290c49b89731356260452f85130d023e1c02289e905de33c47a188a917620bf417f8b07118223446658de90e2e10f421d84b5090901165218513135624dc120874713a20be408288db108e3d9c75588a910321f54445840d087a461473280451cd112ee174871483f712ec189816103f533361e19119078a004471f45818b0219f488b4c658956481a25dc6fb050a12ec30884ab0d5d0c261e183088d371a6c4fa8ca300c616bc50e8a0d142e283c2d08a150be21dfc3a687510d621b7470083b31ebe3ddc26984d119fe277c505842f1d091a6e34d8c6519471dfc2914c658d36018c2d785a118ca28e45238a710a261dfc8148d3f22c5319634d80630b5e1684632877f0e9a40a43588d3f1946435c74a8ccd0eca25ac5228a4912063db418088ad195638848f08b031b060bb47dd4ccd8a263a5470a8764994734fc3bf8dbf23f21d1c92d4c6580c616bc2d08a31147e28dc1d6877f0e9a40a435886dd1dae) (q (ReplayFast.packedGroup 6 0x398400c91c1010a3e0c863c3f71dc9398600c8729238211848838e6119f610a42e787371591398600c846123821ca4883912d22ae44442e79097218e47bc730837d22164172730c0192382163c73083fb222f134c8fd51118efe1d4482e8d1d2217128c2cb5107a02a38844bc877f07ee1d4468e8596a2070ecc3884e218b9e425c4bc42d59c420e02168c2d505a2198a2e9c5d30bb21cfa87dca3f14ea29ac79e8a2e977f118400c808f23be13e427e86610ce62efa877ca45114a274a872ca4d141222944ed4c318816288461889c88f571eac51850c5946e3e1c0d1509182be164a230cbdb08c139f673e8a6aa0933da44ff501989524062821cae10031406637a8af49ebb25e45e08aef0cc511867ae901908c140ee1708706a05f1b5c35985f320571a34911875ca0331ca41b98592a02b00e401d86649fe316442c9815f12f20fdc01d4fbd889a4122542c45115092ae6008800f006d118600c8461158e164c55c8ce98c1a183c01b4ab98e520c4484b915888c300642308ab90c1a183c9174ab988c2006455c8ce91f53023c046920f0b213e1e17c8a0095732b1c37a80db157202227c1c6650cc20b7c3834f6d8ce608dc332446188c23d767ae80189ebf112481c4e998dae28ea742ce9914c5118600c8ae508c219c47424ecf8cc608e40f291b320a911865728ecf08c2013456380190e52359c2c98e8505ee0c2c39b815b21861ce407b81451ebe244c36b8a629ebf47dc4898a4313fe27a48908a5a9d9f00643398ecf1ebe1834307860b158e16448ae803b006a3b4c2484f5f803219cc5728e858e5216442c98e8522d92b96394907715ca1b2c3a94ecf80323b3c7aecac71e5f183c775c60d11c53b3e00c8673158e00742c885931d0b0fdc0af89798cca37e4330401d8ce6115c578801c88c30064301866b12f243443948313006e425c332866108c240e411b84f709561c1a031c60308ae018c57c4979803219ac30189790b22387e27b84f30cc1351e33184fb0cc922be70f88af0c79336e30190a9158e164c2c8815b095244ac6564979803225e43358cda99d345b43944cdb8c06327e64f859302b62de431e90d122b9327e3618edb23ce18f24bcc0190cd6180c563859302b62de431f863d193e44e4031c9790cc9007622b80390cc9006600e80190b5e018a580c34d160109662cc816106e63a14394401d803200742d5806397b6018a00ec0190e56007400c82590efe310a34dc4a309a9096600c869b04b23b3a3a3cce9093d096666d80190d361dfc5ed87510e9a10a43a385a107061ac412c8a7114d628246a389f284b309648834ecf8af61dfc3a8839d20ba142c7b54ecd8c0e18240434eab97ba021a742c6070c1202225eec31317b9387e3208e3911f2387a73fc3b305f239be11486dd18c138ae5228a2714ca454c4f549139226299a70fc31106f136fe159821e9a43005c71c4c3b958e0a0413b921d010d1a6e00c872b1876007600e869a99230c2c40b4c3b992216846908dbf19b600643bf875107060e646e0913723ea447c4568cab21f2465c79e8a21187627226e0c57f1f7e1a0c39f4d21803233ee3bf842899b7006466cc77f198932b6637863d099a01d2653c073099a2af2648cbdb003131be32082b30c793136045808d18c92fae1a78dd497b71dfc3a8874d073a41742688ae70bd2178c815857f03852bee3bc8e288033006407a85bf00c616fc3bc8a9f08521dcc6cc8e9315de13dc23049b7928625fc4db8ab4935b24ec4bb89af156900de01d80370ab124e669a81db194a3cbc1ae48e5a412284a40bd25306fd1256303860911c911868ac859887530c44775412981a604a21bac54f0aa6166c5f540f586ea37041ba80f508c245041d491f88927125424984cf0a1d118607a837500c616846ee8903238a32ac2308e51229d0ea630283a888c33d4c230914e86eb03d403185a100320dd42b48b9d1eb6205c5318ddd1206207444cca13146a27444ff83851845205e33e8701869e3c1a1bac0f500c616841ba88171426297451a89371356296c53189d1144a37841d685f106022f6c48188990e02458a486c5f11606188c35883fd205d205e02588170cf20d2c44448179426298c4e889ff1bc20eb48a247018a2e20a47ef437581ea018c2d080190ada0d3c6ea824106ea0c5c5318a1314ba28d44b98a5b144a37841d685f11132102c4819163045a22b4311861f0d7e3eea1baca631426297449b89ab14b628944ff8de1075a17c444c8cff120624045ed8433105220cc7ae4149994e0aaa07ac37501ea49240a48a63003215a438085a11dae204648188ad0f33296c52f8a351e7a2892380ccd9003105261ba80f50032052438085a10b82044c2aa842f0f31101e86b8ed71206241465588d5179e101c536479994c63b5c4818cab21ae34fc3258a5c8e033bfc2a9449b995a1e620a4c0f502923702203c9ed07f31acc64942599b56435c69f8ed71202096400589070f3e0ecc762890511aa240c40e88ad0d661a9464986211bc60be4732895712710966536875913dd05261ba80f51a7e0d6400c834f14c6435c0a4830b073225f4897872921ca33dc64880e904260f8407d89ad20862f7c25985a10d623b5c20389031202241441488c311aa297c34783b30e2a1c4c17684d9093621c440b8f7f15f607641a3414986ea) (ReplayFast.packedGroup 6 0x16bc1e180ed02921a1c11b86ff057209046f783e10c1a466421783f70b2e14b429987290a96162c06282f706ee1ac408c82e305e21b442598a6114b61cb44d588eb17722c7c4788c0311862ec428e89ff1cbe24941c88a5f06b217cc6f186bb0f5a1ec403087a710a220544388041081e09c4236850307ca1a4a0a4c14915f62d7c8bc4afb8c06106c8688afb0e512d7e0a485c30b8a395c730913912f218343179013010e47b482a4961a0aa1644563899888c31834230414992c22c1c0a48b8d0b261644563815f241e2664257877b15cd2c1e30190d118de1ca490e8afb862640520a4c961171a001c29685930a66164456380ed0b16057c09f813d241e05244ccce1f0c1e0bd20a4ce6120aa29f47658149230d25862e185c51cc2258410dc5af0b8a170c003860318de1904546897901da086c8b68af7046e427a4b0c5af000e14b4299858b027e001c2d7858b01da170c2e28e610b5e001c29980e1027a26644b0876d16fa35324cccdef0ece4154043860d2096198c2a582370d620c9e52d8a5f0be629844ff8fc713d1001e00385751332445a003c0070b7e2bfc57d8f6084eb40942c84007a22e001c30586f304ea2c1c2e185c5064e32cc89c91ef1c36455c3544b078de6182c6c3919701b6115c6948661134a0b747f24327800e09d488b8abf0de6182c2e185c51b4a32cc2999189017636f213ad117003b2afc379860b075207ec1898b5f12ca45b46324007a22e09d400386030cd61ca4583832708362a348cb8593227243140608665011600745f34a8d8b86171486243278c820c9c0f08533134302ec18a4007951a45e413a8a8d000e3bac79291170b86171489c8979201a42d471680710e7645d437f89a09dd72a348bc8275151a001c775911723ba3c942e185c52272404c88540078e72001a885c73f12f21d9c30680390ccd3bae54682750e76001a546c52d151a09d439d8d3c9343442c3b787710b8a0f1c16e89a11eb92a36546852d04ea1cec6b34a8d84ea2a342964d4da3d61dc444b918711952a362e285c3222e1c2439d873d12c21bfc6cc49619a9a415213ad11712c209d4301866b08361ca485a80c1202a079c6a391390cc909d677589611e4a445c8e6827523ba45745469139238547363bc8742a387445c8ee8f252026366437f83c3010e47ac39b8984a373353c3bb51b387ee26128cfc4570cc1465e37e91c2a307183422b496192c23bae3bc8d3c9d5718343944961a22e47744b086030cd63c243948d2d0e8215e41898e391e421d9c025909f05ea171411b814892c3258413a91171d5636662e285c31ec92686333860d1b1125864d0911723ba09d46cc8d2d12c23baa6ccc7791b31452e30680889b33445c5c6910b1b321dcc3b79119158e29f40088e7722963b2a4d0d1170ce626828c0ca5f0e2a1a94215917d99e227a27c4cf89092545b62e185c50021445e3bc9116a2d715e45f54b5f8b861be425485a90b3218445af5031801a004401a4183830614ba6fcc3a72061186e30d859291ef39dc47b9030974b005400b831517492df60a48df916f922762bc8bf68f9f1f3c44e5117a22e459e2148d3ca2b33c9435591579e4a18bc3575117a22e170c6b351438af23efa1cac34b0729445e88b87050ede17148a1800d224145163178196a22f445c3b883c31a79445e88b91438af244de003852ca22f0b6c1709117224144c67ac837ca2430c943a880071eb214ca88bcbdd1a7944462ba893086c70d8c299510b8b862f125c4c439045204145c48c789f5f1bdc7d750c588ae25e2212caf91c72086c0398424a097387c1fb8978a077006488b81969f6b00ec01c8087202a199c3058706978303e45e087791b31369600b800f08ae1bfc6d24f2fa18a2802767c9e103fe27da755c3c31d0b1de48334955869a2552730c60f0622003c88c86ff1d9d365611b8e38978303e45e085c3065a00643bc8f6519d70f0c8334bdb8dfe021c224898497830cb400c80f9171a3d9407c80190dfa2a7a5c6c3c320411d8e0ad8d95038a050a230c6fd08a21982196c0f90b5e2f6a07cc01908c22e34306860f0c1603e40af81b31cc103e600c80f9171a0cb479781610c16183c39384612076376c40b8019171a3cbc32a860b08c216841cc905d1782404c1d28ae70e6e155407d8a631d0a1d8c481913113fd2f0600c8b8d1e5e2f74137860b0bde404c24c8a631d0a297c1d9875d24461a52196c4610b5a006407c8673171a1c9c2d0832d02c2003440b877f20ba237e5739012865b180c307860d19d6412c46f8fb5112d03e600c8b8d0c06182c307860d0e4e17bc23085a11d562f0432e84f9007641542e781610a9a152440b80c30e8a0e0c062832d030e03e4809834f0932442c1378bdd074a44445048a7513e629ac7b8c6b31ee144465f6890322424444750512197da240c52f890111861a348888bd4a2173a148855111903a3eb2885ca6317da2404461869514bd2f0600c8b8d0c16183c306872708c22f04047808902c240ee1e782d49d5700645c6860b0c1e183423085ab0b5a441c22b8bc19d562f0481d86669d573aac82a8667010e0b5c5ee4eaba3aa0b6c75551078af6431e3bf873e9cc3022c042831305a908ee11d91de977f13e427e8660971b00648ee801923822efc730808b02be02145c68707220e431c7f25107977e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c2c8801d06d600240a485a9232234e40468d2e88b72de403a8753056218fa0a4cf2502910dae071800702fe164c2c8801d158e056c0af920f10a21964349836b0e521d4c2f7862f0d622de407685330a5a19fc30a8ee10e5a07a409f813d11e20aac45d87a715d6116a349d20f06f241742508cbf210e235c007911a8cb30dc457687528ac346a441b451187861dda0bfc08f0a22038c2c88d390116164c00e80070a6614b41d5817f01720f0c61d8d7d01e2158409f813d0cb21a4c5bc8ecd010e190c31e820b0d0919661e1808b011e34fc33f872d11e222ec3bb86d316fa1e9c71586b308b516a607685330a5a46242c580eb01c232b430386090a9721cc3df88ca88f72634396445b94da2924515915313dd0fd6188800f050244641bc41ed869241320f5cdfb152d038e00385af14c2001c2df85af01c607b4893858b07ea42d4211841b03d630cc5a688e302b22de20f5c0070b7e16bc07181ed224e162c1fa841b21621d9c3b585c50b86007422d88e3001e2b7c0f381eb05c60b9469b8731074e23c447a88bb0f3e11ea22dc0070b7e16bc07181ed224e162c1fa90b5084642c43b3876b0b8a170c00e8159001a2de403a8753054e0ab41718a990442422a1fac0ed0a66462407580e1173e2de430386090ea6356491c41ed81c616bc6f785bf000e42c43b590d103da395c20d901311c507b6299852d0b1603ac0708b790d26152c42880870b1e0b52071c0e30b8a00740f6832721690dde6b58f4c864f211410dcba32196379a0f6c0e30b5e16fc00e8007029303b4530872d1a6e23c445d87bf21f1038e003801d0436038c39381ed02920fd430a828106f20e0c0f4900d09660ff42df85af0b86168428e8d7d1cc61d9c53092250e5a0b9447588f111d223d45d88c0317c21e7c86690db13660be444f8b4b07be3b1c0628ec102e214bc2c5811901b21f343c9820114b5052600e80e3000e086c2d785bf0a6614b4062858b027e04f40a48a6083db17142e1916d001e18520a4c0ed0e4e19fc39688eb11e22ee445d90f905f20c7418f838303e21d4c1bc86b103da175c19340e3800e007410d81490ece038c1b1ce630ea1038e003801d01c6086e2e285c30b7e408c1e191191a8a32fc843800d2236235a0a4c0e3216a056c72b901307fa001c00e85af0e522144713837722da105c35886d1055e0b8c1108a611a7e1cb447588f1176222ec30f8a651562299a071c01d0b7e170c22d85af000e1ca4299852d2492162c42880eb22da0fec2c784a315c601d200ec01d01c605242df821b1b0e182c547859316aa06ac7a98f5c8437038c00e85bf06c60526379860b0b7e2e342d48acd2109038e0a4801d0b7e086c07186030e5216442c9919118ca03041d59097237d038e30187290b7e434418980370836038c583421b8292007410d8d790c061ca42df85910b262fbc5aa81ab018242147a989988437038c10d4149829200742df85910b263c941d58fb3035233a45b0855308a600ec2b08729061a3c820a4c01d029216fc10d86fd158e33a42c98ff102be398210dc5bf171a2b344b04149803a16fc2c885931e4a038c0a48659237e0faa0a4c5bf17cd038e2df85930b222e3457d401d8292038c00e821b1b0e036c379860b151e2d5422b8f530cc1086e0718abf0de6182c00e85c30b8a086c4ba845705123d4c05d85328293038c00e814906c745e45aa8d868293170c2e280e30c161bcc32d801d000e05244b489788293115c1f881490a59038e0718c8118de180c1b180e3003a001c2c88c491c3e34e2637c0e31902001c071801d0b223c940768c6e9a031834307808498df164479285930a660eac92780b9011a01cc25780170c1a34023d3c7a70e5e29cc53489f11eea281a3d3c8eb11e22ec446a918086c70d8c7a986030e52038c00e80070b22164c0608b5507561ddc632808519021e9a632c01703c2097426686429893164c07683ab02ae2e7a5f7c591011e022c69c83aa86c7038c640836297cf2d543bb4363800e038c2c88f2501da164c00e853307d62d5405c924f011a1ddc03986531a8212ba071c3630436038a5afc6ff046e198c8c186668437170c2e28da50c06086c20d8a8c81c7038c2d78d9881c7001c2d7801d224e162c2e180e30c1a115c1b185c51b4a1bfc043866701c2088429983fd14c244d439a88e91542355a071c3630b8a170c00e8a8d12f2412c1f880e286c716bc2e185c506c63d92438c6b31b410d8e2e185c51b4a16bc00e800706c61834301914522e6312404343638b8617146d285af003a001c89387290292466434387a7131202ec06083628f4f005420d80ed062905266c483f107ee038a00ec01d0291196e2e185c519650f9630683fb0b2e196c1bb82e2829305241f287a70c0643443948313171a16442c982f502be004443847a787ca45e43d34afb958e057c90788708f4f1e9c1f281490b22164c563887190a21ca4307865324721ddc26690d490a30c444c447a787ca2e343068a85212200421f2c5c30b8a36941f286030e520c4c3d3916d13111e9e1f286030e520c4c00385af0b8a170c6d28def010e106c299852d0b1603ac349cb790ea638fc2a543e58b860524003868707ca44f40cb91451e2646648b643e58b5e17142e18f65000e17142e18da50b5e0f94043816106c62fbc29643e5800e) (ReplayFast.packedGroup 6 0x1abc358858f03120e0c19581f1180e3cdc72a85af08f6249a195c6270636280212ac007019602b400e84210826086c1fe81970d62296c52e823f88f6298211ec01d015a104c10d85c50b8616fc2bb814d15221d340cb87671f12463c01a421b8b8a170c30586f30512196c4b284730435038e1aa82648197038c056801d151e036c2c88593094a3b4c065910f10c63c6c03a823f06560eac5aa80851b0e184c186820d04fa002422e823d03de124412a8f3f16990cae0af8f64847f022c0fd81628197038c065420f8cf641c20a4c0311b3e25aa071c0ad000e14cc0679189094a038c8878a911699038e0718a60827b02ec4c440e394261efc4ff40cf829210a2056c4b7041e00740718421019e02b411f841d1ae6164c2c891710279038e11f80ad019e164c1d580e30b2212642998b5510c60eac680877706561ca436983290ea61ac439888eb1186296c52f85f30d1908fe0038a61003a0fd421080ad1ae60ff406780070b2614bc2c88bef1382157424184811a72493c046806f02c6004c245872d11d20d54866823f154244d42d782ab1dde1f5a245c3f5019e164469c80ad232d0fd606780cb81960072071cf7901c5032e6bb8f20815b007405680cb0842443c5bc8bde8197083c056801d0196107420983fd019e2f7c2c8915d0d6212bc27b84f3134a1cd44758bb114ba3b8c52d4325878649320fbcc3b03ed032e00380cf015a0fd41858693062e0d642c9839917be16440af86b1248a0aa415984990e6a0a441bc87bd11d623c41e182411186483c52e8a5b14be0c9461c81cb04061fbc40686d5019609c434843f586161ca4307860d064b2f7c2c88863099a48e2056c0cf003a02b421083f4815b033c19280ac87eb164c563815b1cb902b60038a69140e29cc35985f31376251c00e8593015a164456383f502b60ff4209915d1a72464432c905d10a2135c80884f306f2292c4d283a514de0be430f86d511522d44550843b1ff10c960678591003a2b1c2c9815b1cba46448ae8d3909e6269418886932022135c8f2827b07fa0fd482e83790ea61cbc1d286b111d623c44748bb111762a8430f90db14ce24ec4d789771f0e299467086d51c29033e0038a61019e0c9400e842110c617142e1832b1d9a3d92192c0cf003a10842998eb50aee3b842cb85c3064a1e9c257801509151e9e36684a683bb19b46088ed503ba1e9a192ca5f003a033c858876b08420c9413785331d6a15dc77085970b8a1d9c86887a7093229744c085f90e6236cc34a432597ba0c923d3c66d0c063b546ca9060827b2d346b586d11a2e1aaa067c00714c20074067876702790c9629685330aee3b84898413d864a1d343a8813d056a1b4210dc277182d033e2e285c31eca007410d80cf061e218c073841d216a056403a86ab969a380482740cf819e171400e91270d56104c85a848108e2021c60c83268d57001c00e80cf224e14cc8c484990e6a23a45508a5b14be284c35586b30e6a297447588c31bd11aae30a8277137225b230ac675046e2f6c30786628b5311241fd421b819e007410d8fc50b520ff420e8d73216a14bc06081590902120c03a85bf000e1cc41aa90cd11d623a489a8bb11542436c2d786150c3e1a4e2f787288c2b1ac43a9874d07060ab415882a70ed6396c171826d044225744e145afa0b643ba2d4c0150b8614cc8c484af0b371334253cd590ea5086e06785c5094e086c85a454b9746432a253c01d0a6639740c390ca87eb01c420e8e5c819f17142e180cf1ec90a0639482778c1a183c04340cf819e00745ef87530706417420e8533018a1cc44758bb91f5a27fa067c3c3003a117c28e86b11ad6033c18b830b1afa2e1413b828102c201d4043872909660f842f7860d14be296c52e873511e222ec46a88eb1762378c61c840f10aa1fdc36a8ab10e2a0a6480540cf8b8a170c00e80cf027a12bc82e901307ea021a09ec41d099a02b42cb40cf802a104c72e401d819e001c00e8a60819f033c64040e383561dda00ec13d0a96038c067801d0012376431684a68b1705742cc456181b6164c22c81a9165105fe5218cf314b504f62a5801d019e002407185930b22129c25281570c5a057403a8a910c261d4c0bf8383055a0ac479287290a6614b417b81e701e204f472f82671e6d152e07180cf20ee137e36591da894f0eac8bc84231aba1baa067c0070b5e298407180cf21621d343a88a910302061c91a8596819f16bc6f780070b7e00742d080e30ece052425380ed07fa137c7928a5d231238b42c5872d11d623a45d88aa1019e289c771890d0d6207c4353872718ce47c2067ca430e5a23c460189b3161e033a26fcf531ca1129e07181490b5e16fc2d0801d000e137c25284a70b1614b429789590c0a3b6c7a9818708b5129e071801d0b4216fc2d787670292137c25284ab14ba152c1fe8f250c0a3b6c3618f530c7e0e0c0f884a7169627da2a5c53301c203ac54880751cd6152a26fca25231214cc1fe8a5d094f1cb44788c03136623ac5dc8f5b163e290c067c72d11d22f8447888bb180610e46b28f1d184e119c6fd80b102161c7c26f80ce82931d9c3b585c503f6129c1d4916d13121ca46238d1b0d921aac800859681c7038c640814886d70ec456941498292083e0038a6082ff1824107863e8293007407185910b36164c2b0800702fe)) (q (ReplayFast.packedGroup 6 0x251c5db40bf8b7e290c05f85a1019e1cb44d588e917c223c445d88eb168a2e0c7818e6914ba339c84540cf800e28d2061cad90a8102ce2898c59080a1ae452e8981163202cc4388a950a0d02fe06180070b7e168437f80cf017e29cc5038a1b147a0bec1c2811514d23b54110823713e20e9c90841159496144c37f85f31e8632744f8842f047902fe06786ff0186001c2df85c50b86168408a866d1daa180c1108237047225e47ad83530e5e2f6c4748aa117c20774394847508e202ec05f833f028a0e9c8a441158b421cb437f81c71469033e0618115019e298208ac5c50b8619b47308bdb06264012067c0070b4216fc39686ff0186033c0e38114847b19d404841c791d22f844758bb11486032c2898675046e14fc2178666822b1cb44748be111d62ec437f845f1256259c5188a3b13f228dc2f98eef19e21a7c3cb81f91d66278c20786151f422132067c0070b7e1cb44d588eb168a40b451a897314be296c52189ff15461e5a065ca5f14b645f44ff40c3800e16fc2d080c30196033c02e40cb8b8616fc2e286ff0186032c08a876b05ba06a433786030ea242843948d1d08ae0fdc2cb41a98ea20ddc3a640cb8dfe170c2df85c51b4a2d7c06586030cc244e471c40cb8b7e170c5af85c50dfe030c00381a9009a160c394860d08ae199c1108353038e3ff406541c7838a061486540cb9eb6032a0d4c5c30b7e17146d28727151a005418a41158b8616fc2e28da5018604547a98603173e1ca40388315002a03043ce41158b8616fc2e28da50dfe030c0038687046e04540d482370e5209dc30687531ab212bc2cb815907460bc48f941a98d0e08dc37f85a10d6235ac7ce81a905c60aa414741a98d0e160c12f82611ffa06a45038a1b149628f470889d883533d6c39688eb11d22ec45a28aa117c2086c8a48a5f13fe378c1c2925d1d8e148461841158e4e19a422b83f7002a165c2a5825a8187001c0618767198a06a2061c0c3022906a653081638e5a23ac5d88798822b16fc00385a114c2033e39888e917c2058a061c0c30786170c2df80cf002a2f7422b82d70ccd033e2e185bf0b8a36940618b5f009a0f0c0038583010e09dc4c28663209644e41108597022e1d8c14082f7115e032e4898a610e5a23ac4748bb115421eac52d8f3d1d9e1e5a061c5c50b8616fc0618da506222b7c33f40c3878637bc00385bf0b861684065819720be01cc25984d50d3612642c78457010e42f4189826f05460b5c40b83830e5217bc0678a610e5a23ac47888e9118622ec5f090f90c56059c06180fb1cd23ab434a40c38186031408a41679462287c6eb8a3882c7297451a8a25067a290a067c6032142087c5308313019d05365108f3d1489033e39688eb176223a45f080a5235a0464067814d018a030c07d81630a4239a486d416382f203643e7859e829b1cb44758b451762058c0a6811513ee14c45004163822a27e2067c72d11d22f8406780c5018603ec51a8e691485033e39688eb168a033a0a6cbd5022b0be476340cf946a31f452140cb87861dc43a580cb02c236d2065c3c30ee21d2c0038087019e2de4065867f00e62b8c1578325085a163c1f240cf8d620f0c00385bf0b4235ac0ad86290b2e0df424c83f704de0b5c3348a610e5a23ac47488c317c218ac4c08690819716fc0038583078617145bc80750d0e19fc92284d30502045c1f2825f04c22984879872d11d62d1451a8a2514b6102c8cd40ad878a1dda01cc04704cd007625a8992800f12dc056801d0196107400381150072004c31680ce822b001c00e80cb083a02b42df85c30b8a00e418780e7001a1bec7e281150186163c0ac80751c060ad41598cc6819f039c00e8b4d1c023f140e38cd1152100e6003801d0196107420980ad169a37644a04007819e00e4009801d019610841fe80ad000e164c3168c1f1f8a0fac06080b9157e14bc2ae84830299033e05685c30072171400686fb03f616fc00980cb003a001c7e280cf14c23d6c21083fd0e6208f447586b117721d4c0cb8383029a27fc2418ebf063905361aa8a61047a1ac43a9838320a6175c79b81671ca9033e00e860b157e02ec29784710902198201cc0ad00723734003801d0196108401c80cf083a104c1fe80ad0b2605340af8157010a06a400480751522184c3a98f5b07060ab4158872903ce058c77083550a5e09942ae8f371caa46740b3c72d11d623a45dc8aa11a6a086c79381ff03e6270a0b1c0090b2615dc4e081670aa603147c48ec7008e46820a6c0390b26032c067801d083a10841fe80ad000e058c0ad814d0302186c3a986b10aba08f45038a1b14d229bc1d3832a847b1cb447588e917622a8410d8ee3148e27545018a17020a41ba10dc5af1401058e03a84df02c5033e00e841d082610840568d870c161bcc547901d1eba3d2c1444039800e16fc00e80ad0196104c10d84210b8a170c1fe80cf047a09541aa823f0a5e120c01c87670df62df43a88cbf070623da01cc3fd084208fc297848306aa1074209828300ea2a443a9918f07060ab415888a30072021c13188f6847f3d6452d8a5d0ea61ac411f4283882610841fe852b09060d541418a07143629a453788e1231e0e9c358832b929e433a141cf5b0e5a23a45508283210e229c6fc8ac285071cb44748aa111d62ee45d88f5b038e021c1418613231e) (q (ReplayFast.packedGroup 6 0x35e41d282dd05a6036c132832b034209541658efb094a02fc0048a5d0e5a23a455088eb17720c04123834101f62ca42a98459050615ac4f58595169a2772195c0bf0df635e41d285931bb2052c39788eb106648fa14dc1f714250a0e2b5847d04d62d341aa4265800e002451c8a0d146e0c043988aa511d623a44f18bb115420d0407d8b290aa611642b5847708fa09ac133835503e22432131cc211da60a0c2c3848c84ab1bec3bb82d904c5068606d808682c702fc09a86fb03ee40841d282d901b609940438dd90b26052c39688eb106648fc509413594be1cb40fb800502c623c445d88eb118602fc0478009026a2974665842f0b222ca424c8d390536482c6008de8826b23a455088f1117623ac46180bf034200240458255065635e416e82d314ba1b54665842f0b222ca42a784990536044c6e58135026e09ac3e9432b817e023c0d0825511d22a8447888bb11d6230c004808b0da62974665842f0b222ca42a784990536044c6e58135026e2df43e9425591e222ec4758bb10116285c0fd8ccb085e2ca414d9044838f0e9c50941a1800e28e450683a706021cd447888e911762a846658341085e29e20b1c00503ee022c04780bf000e408437f82dd038e09d42c98b290aa643fc227858d02c6180c84f8729215a06840a041fb94163cf450a4005800a290a0fbc255019e02fc0fb800503f50c961c18ec683f702fc5c681fb011624dc4d58a4314be26044ff872f05f217e456388eb11e223a4423800b11762a8428a908b0c9610bc594904501f628941a0843706d5095605f8b8d14b905163f8820281671cb44748be111e222ec47588c3176234fc52d8a5f1e7a02ca02ec08b011e1bec30286c31b5e46948448deb0b2500160a28005064a14dc003805d017e0024509872d11d623c44748bb911762a8412a8e510dd639044ff425594ba284c4d5893714be095466543258572001c29b8145019e001402e875705e3144c39688e917c23ccc4758b4517062a8447888bb14ba26ac5098a5b04aa17c429f8c9716322da2002c00514c107de185839903ed001617880bf0a220b6c36980cf028a29741e18bdd1d9a35f40fd80bf14be1cb447888d51176144c4748be11e6623ac5a28b830bf22c6459f85f91c2a27fc8d8884704be0bf417f89e9000a324c698887b0d6a141a178c0cf03f6051417886d314be34fc39688f111762974487872d11d22f8447888bb11d6230c5d88d3f0166296a178c3c3052702fc3bb428f8e6a23c447488bb1542385464342839da6427212fc67b193d030e21d843d04be030a140c38707ae0a4c1ad42619d8a0cec559838707ad07ae1c38ab2838f183462b8668828b033c2898537017e408416c82dd074a1bfc5c6808f14c2284c180873111d623c447488d515422f841a0810b03d610bc29f8261002a05140e38a5f04cb182c131d1bb208d098605f8b8d20420b740f589ab12e60b6437f86470572023c3ab827718ae051422b81c70c2a297c4f486a905de1ac48d386f10e2907ae37f8d290cd2297c30181c6828b180c83440bf817e366208ac675092102fe0038115003202fc0a287791229077630586731f5d051600380190c161bec2e285c30b7e0b7416c8f5d1a521abc3388f8e822b051408a81eb0b7e290c00385a10b7e0ae405f81fb00ba1cb44748be11356077455088eb168a2e0c12ac0331b7229720f5c0070b4216fc05f81fb00ba1cb44748be11e06290a0eed0eb1246285c507853f0a8204240858df70bfa0c0c6354145817e07ec2df8007022a017415c85a1146228e45068967133e24ac1d383010e6a23a45508be11c0a0d041168109021637dc6fd853f0dbe1464643411594c21cb406785bf148602fc4748be10c161bec0fd85c50b861684781842f1a52466411082d70d521abc36184ab0e520a2417b830f11d22a8447888071aaa277c7a08fb8817f02fc0a28a5f017e001c00c85bf0b862f0406781150b4207744aa8a131486144c19089d083bb284c5218a5b0be60c040ee8a24822b1bfc2d081150ce2284c0f58f5b074e09544fd8a4513ca0e147b84255874e144c12a85ef0be6198c500842b04420e144774255874e3274392842f105e2ffc33341eb8b421bfc11b87bb1eb617bc11e842f20f2290a08ac11503d627ec5228a0f1cf62c2a0f5c5131eb607ac4fb8a271e8627820f5c1eb0be6296a0f5cf5b0a26284c0ee8a0113d60e9c31b41dd8a261acc68c4145800e00642e285c30cd6180c7ae8e84822b19cc5af40bf828a16fc00381dd00ba0f0c05f811506161ca41309050822b168453780070b7e292c51e851314e61b542fc8d07085e017408a8bb10fb628b453486b31dc618841fe825483bb16fc5218a5f028a2dec0a281eb0b4226ac0ee426182c22e120eec72d11d22f8478185130a8223ac5a28b8311e222ec0ee8a5c83d7051400385a114721b540f5843d08761cb44cf892b11e223a445d8aa117c22ac4061899f1256097e28d872306d63fe212ac1f107860c2c2e1800707322e143cd924906621d4c0ad80f3027e04ec1b6848e83bb2c6421d8760828b298452f85bf148602fc0a280cf0e5a23a45f085a10dfe3c0c2178aa103ba180c3348221047f355c50941dd8e5a144c47581c794b6284c2f98342828b0f0c1858b8502c20a0205fc0bf14c1045636a85130bf2341c21d843d1376) (ReplayFast.packedGroup 6 0x1d32165ca5901f23e141a58a09147e0d3c4ed8a1d070a2b045268a0905f2276c51f80f9143a0e146118819154241bc07d8bb314c50a6e18583331fae03bc159807485270064508428f96ca38a47e5419183223bca13cc5ff108d09d626c868c84b30bbc0b983e6846728fc5eb8a6a843304d451e41f7915a3cf20e8c2190c7d05f63378f7a82bb06340b58f1682af13fc69941378022003400788dc825f0bbc1128f1707b904568a38baa82271bfc3b74005896e0012067c603215902fe3398c7e815b0fdc22b403781f60d1a002c0bf21fa0012004ca4314be274452d830103e617cc7c940078fda150a002ca61006e002405f8005207e08ca002c0ad006e002405f808d022600145639044800b002405f8037015a044c594800521a2033c003810f05e9044e27d84f304b235e2067c4550dfa42aa056c037151e02b2059c2fb070a0d6a056c037001202fc0468005015a40fc5bb40ad815a00dc0468009017e02cc4628007800e16341ba40b3806e0024059856b1c1102ce05f80370012001c39688e9154228d405983a5019e2ca42a780fb026e04bc627811507320c2c19940cf817e13cc2c840b3806e002405f903f1af102b600480bf006e1154594808d232e02b45638112815b1154594810f03ed00de05f8005001209e480e80b3017e00246bc800503a209e406790f116c212ac07d80370e623d6c4748aa10159033e05980bf000e00246bc800503a209e4067844702ae00dc39888eb1772050201bd1011bb21a842c5803682af04447f741419eb62262067c0cf0166002405f80050ac209e207bc8e514b9033e05f8005001202cc13c901d1b0d02ce00480bf000a09e46a78005001235e405f8705016609e400380cf051e09d42c98b290aa6052c0be815d02ae113c32e90970b1a373c07b8731028223ac419829b142646d408a428f800a00246bc80bf0e0a09e42298fab16c109e60068ab883a341dc365827f0736379455681d11afe00da059c009000a02fc56380b303a30f1488c8011006d02ce05f8005001235e438290911be62bdc594400980122982015c6e12475002652180b3017e00ac00382790de600240e886050d861bac24b8dde83a302cc13c86f300560a3c3ab81d0851f001c39688f111761bcc369892b133e259c5068a39146e384c325843d051d09e6149802b000a40741e341d18e5a23a455081d114b908be1d38ec483a3284c0e382f1060208bc19f40ad8f52284a015c0b3000a02fc0158a8f1d8631341e28279015900ae0598005017e2a3c0e89087078a00ac3bb9087189a09e60af912915ca02143518bdc83a302cc0e886f9000a0b2c05f800505d63d920e8c0bf016607443bb90411db5074605f80ad016609e4002872d11d21ddc0e88a8f017e41042898005199a17c446d82f91d9640d43a941d1815a07445478cbe84f3001405f800705a61be4184827905d731340af9129158e0212169c0bf000a001c0568a8f04f107466c386f30c160f143b78cb30952406447d81d0858f17cc63441d58f5a30dc3c581d502123d520d0c3e31809032e152828a8167298452f80cb000e02cc51a872d11d629742fc81a0816702cc521425f90ba1fd20b3c2ed0d6e1c52059c167019602cc0038bfb0e6a23ac47888bb11d22f844798bad146a144c1cc830b14ba26ac4c0914f211617e470a8b190016085c569879b066203141a4892913a1059e06580bf0e6223c445d88e9154202cc12f816684c73c345c187150e263fd419d425f94ba18e44ff4167800e24ac4cf8a3913f21b546658e1522662ac46288167087a278c56980a5092a097a059c0cb000e02cc51a411f806600bc08f896a8197032c53041fb8d6e0bac38a41d58f6a2abc084892c81970b1c18080cb03aa02fc00291971eca033c16383a70e6223a45508d55068200c45c781fb0da60b4c131873111ea1e7c76288f111aa23ac5a28a4314be06844f48ff3021217fc3008e9119261e2c1c386b50f590b4e39888f50f3e0a6c4ff8e7513d10b1e0658a1284c7180c3378f7b04c6164a14dc6030cde164c0ab8b79094e116a131c15716f107ee05f91b883ab298400380cb146a297c52d873111d617cc0d0ca4303aa284a0b1c1fb143104564fb90cd08162802065c0bf000a001c0b183a5078a032c66286030ed232cc83084d7022a34b45308a3514be27fc39788f50f3e23c446a81a10db60ba47f6871483431cbc47a879f1d8a23a455088eb126e25cc52189e92092144c62882f9189e088c540884702120b1a08ac66f19b5032e0b183c5000a068406586fd001a0452065ca6114b6032c0b183c50342098c00282cb14be11341cc830b0e5a23ac5d8879718b207c41fe879b06620d5c06f829a85970f147b240cb82c60f140d082630e5a23ac5d880ca853726948a5844484c7001405f80070cea4154230844d0506098c5f441f783ee0c447d480888507183c11a8d4684cb102c602425585f231aa0d0c007000a02fc0b18a350b260f140b0837303ee068476141f79f522b8404441a1878a44640088ccd11ae23742058eee822b1bf43698ec315ee00440078a7d206223743598eef1f6e36841fe8e7709fe04520b1c0bf0eee1bf405f800521223d9209aca2d081629a202eca35150e296a002c0bf000e001400c86ff153d0016530829b017e023c0fb81350df6058c004805d000a)))) (q (q (ReplayFast.packedGroup 6 0x28da135ca4517e6285212bd0f70ee213f43b9421d8efe293a0f1c0730d550596621877f149e03ce07980150026310c3bc80f9158e404c43182571cad03ce0b2830b07322f7c135829b03c60ccc079915b1ad60dfc34e872883c7310c14d826b17822f7c3bc830b07320d2c0f1829500e201bc1cb872883c70c2c1cc82b309c608746be837f088e157400b81e3035601c46b583cf0d5e023c256429b85362f7c36786c307320c2c135816522b62b7c8b2429b86162f7c3cd86310e5109ae5ef8c43073209ac5bc86cd01de0a6c3cd873b0c7614d2135c39517be124c1358bdf05461b4416bc4d30a590a8e20b8a9084d7310c151816506160e6439d87370aea0cc414d804b03be138c364828b05ae09aa249cc43072a2f7c3bc877f06160e646be837f0356124c199829b1f2a133426985911f62376c1e7449386160dfc39d84078a5a14bc2698702872b2f7c3588c430ef21dfc0b2830b073201cc03786cb05521b3c1ca829b1afa0dfc2ae80490e721cec0af8d090a5a0f3c394900d011e17bc13b8f89092636ac57f842f0b42101c41c416587321d441858399069a0ccc0748f991782037c2ae833103be0a943bc816501160a2c5488bde82cb0c2c0b28817079e2e522aec30b0732418c6be454d8abe113c3388d2509df13bc249454b800a294a144c5b5022904de51386b3145500ee6cb8a36802319bc3018664801f0abc179400d8aba003465f83b3006a2cec761400d8766152c4748b350a9a00347988136801b0044007800d0076182c14445618d922b6a2a6c7570a9a0044007800d0da6194c3838a8b198221cc2d08ae510dd15363ab800f002200347da454b806a1cb47614035801e00340088f650a9a423c01a8ecb07661dfc2b088970a9602fc73b8711026e2504169454b8022003c0068561112e3d943bf80351d9615348478cbf0a961b743ac889106961d0a2b0cf65006a328c765432d84521d7463089030e42403a01acf650efe26a4006800f00223d9401a854d211e2d242b088a70afe44dc1968c8d10e500d618b854d211e3d94007800d002200d46f98b490ac2229c1a791430afe43ca2b0c54d211e0ecc2b08c5f210d152e7b285710a9515862b085651ec91586008800d001e33da2aed08f0a9b00144d4454b803226a228ccfff056a24f213fc06f04fe411a13cc51904f1150607d853f8b4206b2295c563175114460848ad90ca2193c3708e5289f715cc75844df8a9a06c44bc44d9800a288a0cbc30d183a425c0cb44d78c06386c264d0370cc90e5e3938397079a1c0c1bf88170d3a36a225bca4d096b276c1908a1c894f034445a4497934e00144df44958ae214ba245c005139d120e414848083d70e240f5448193a207cc509447da36611dc70f919e88ef183c680827701124152239d12b1b2602148ae913a88c3366c24f445d800a293a22bc0af021911362898a3488973a3c00283ca888f0dfc1bc81ab00d511161d28379087b0ecc7c243459c0a45841a2443792e2290220bc0ef0a5d0f2e1958a32843f11145f2808d207906b65f683b3236d065e0d8854e816f0f2c0cb8701089a1de42af87450efe06b405b804b16863ec46a48f2508ae087c1f183f108aa109c038807301e2317405d85cd01160bcc32f826687c7155421b854e843f094410f8427201a371210fc07100e603c4009821e8797065c380844d0ef2157c3bf81ad016e012c5a18fb10846106c6a483cb15fe155427c83e3042a082c03a80e519ed0f8e20d86030dd618fc72b8b790d9e115c07290050b9a33dc83e808b05e50f2e88a903d04160a0c11a808b0dd61c1c84f41ad832e1c040d68fb1084210f20d6cfb1032e1c042af8b43089a111c20b8b0d08961de457f877f085e11742e681ad07961074209855f0a5e0314230905d07c60dea230caff0b42105c586842f08c111762d08417083a1dfc3bc855f0a5e115c2e080c51dc2395c22e846194c637744818cab08e63a5452e846119fe2802239ca1517a2285a230cddd120620747ad8e4488bb2b2482e8ba1156d111e0cb87010abe2d0c20b8413088e3d8423a845d00de352462e8f59222a40f404582f320fa1d4c39486131ad511762238c5d0abe03c429744478abe10de0d88436882f157c2234197889a19e433e867308ba4294088c77f0ef2157c0888fb11a92111407580e101f601d4269841719ee11840cb8a6288c30ea425341978cae435c4148d0e82231de43bf855f08e615542a780fb021e04442d08cb500de2a4423081970a5911860378a911bfa173427a911d08c111ce0398f4b1f6111865d2918d19ed11767d886730cfa10f621e844488af3b9c29744458abe1112226c55f222239248a18673088f14b421e84459d762bfa21ec55f086e02340d88be51ec110de81e852e816f3e9458e80b70a5d10b635e8784881f1dfc7df8f2313e50fd600c8a5887c70c4c428429987c610fa121cb030e2a233414c82431db10fae300884687cf19cc3a043e5992623f454543ab947e245c6e843779c3e12ba1baca3f1d1e149a1b9c449082a12421b5c07516f235c21adc72707f50d4e2e580050b9d0d1e86c83fb099213ac258434394de2ac4539432b8a262902184c015022d0bd6301866d0c790bc63a684d10bd90bae1148ae8842303d4301866b182208443948cf520f640e41fb8a850b223b9471042d38efe) (q (ReplayFast.packedGroup 6 0x164419380f11ae614bc2ba8f250b2234f43bf8d491dca0d4c27e85a1216a15e439d873702960ff428e8bbf0bde18bc80687530706356419a81f114be001421e812b143a303425a89db1bfe04142ed883482572fb44808833025609ac6ff8a148257240c45686b30c49044620d84230c06387422d872903ce05644c440f18fee1dfc0788a5e81e714b429780eb0b1d03c63fb877f01e60014088855f0af204ac2998f211dc2376c7c885cf203a06b40788f59028e01bc1be90d1051506b600982d4828f03c47ac90ca82571fdc08885750b7e1dfc1fe90b502b6163c79285910b423d1452d41118b7e1fdc3bf80f3000a14b429783fd216a056c0af8ee1038a163c0a38111025602dc6c78f250b221684873412b9b561acc78883b31dc62f6463641118a5e03cc29690b51dc204ac09680fb0fee1dfc2df815f02b607142c7814713fe3ff478381110a7e43a20a3c52d216a056c2c7815f0fee1dfc0e2852f01e63b840b085bf000a47748ae84730b42183420983f10b5e1ce4339804d028e03ec0d689dd220628022dfc7f70efe0014531458f88462de482f4313810a183400285330b7e0fdc2c742d5800a05841898ac71f22376c2e7901d05a91fde5e091370ea215e482e88df22411f6e1a783e682271dcc5e281130faf0f1400647d38b0237023e7c73f1c621a0a196c6dd18c50a2632389dd14123a8c1d9832c822b1dfc2498289022a1a0a3e6c5b50edd1f1617c83b317791efe6468a168e031c043dec4f10bc51d863808759834a179a380c5e70eb2070a34ac761140118a62fc8a5488331dfc3a881852126179a0d3c45d0dd6069c1f9855f121204f60f0813d0a5d0fce30286c30c7a1bac6ef915502ca3bd20d3c6050d861bac31e841907e6069a300c609214d08fe4ff82f911322db411f445d816e19e424982510032293a128c0b70c0609448e0845d010a42a42a4c23516211176128860102ca02dc33c86030e02005c22989850ec619947b6854908b918063bc86288a93180c34a86c30832306c65384d488bb1ef4383808d1a29094630186790e0202dc12886651c363db457887630096377c17987bd0ab2350c567808484a3094433c860319f21c0422786d3016e114c57c821709263d6c509889910322cd422e8a8b14c5094622780b70c0619e42298af9042e07c485480850e02088412883e71baa15243bc872905ee03042c987bf177228cc4e7860113f91efe4138fd114b11ef684d91d4861f0c3c84b84c88f57245469581b304ae0d4a31bc3a70c6d118e391871f1446279c4e78b8914a5092e41588bb100e209c5d885f1045231e40ff824b08c62c923d4c3ad142103d607a85970b2613d4257860d1a851e9e3ce8f2f0be6275c6118a3a8f3b3a9450047858ee206cc3b74777943a0bec5044431946627f452889cf144610c44f3476986960cca3b1c5690ce2113c78084fd09bd1d864fb8f3d13f10ade138881510d60ada3acc0711fb11d3e00289e68cc3284c1d6886c859328ac1648f3089931324330469b861a1a6a3a2c34922bd18ae1d0862a8e4f001452841158ef2159408a46e18efe338a179c60305e513be277854e8d93005c30491ce81ef03dc56a914e8d572d6470f8c768d47180c10b817d16f21d2c8af46a18cf231fa34fc30d061e021234ec3a517091a467ff83a116f224f2175c2ef05d5074636781d0872f16e43484289a0ea15942da82890c520e5a26bc6031c721d041a88e7109ae109422891388d370c2c187903307e602120d3c605034e2d6234ac66b034e377a349c6730e011a462dd800c8d1b19ac656467f86260212003c0070f89197e00b860f1c3918ce31985328cbb185c3448e668cb731dc27b86a88cb3351c3328e1d2272348232bc7b7063e249419182ff07222aaa329c6df1b461c4a31cc5f10bee08c2201c78708062aca1bfc30b06fd18de1808ca0895b1aa435784cd095902462de85c10a922df4048800c85e705f41a582170d9e09b416882f28c6319f48838a628c5b1d043bf8a628487461435f824283570dfc1bc81ab079d18ae6b5874e8c532f1c31483c507860032314cbc70ee6419c2e4c5c90019186e2b890830a5e3ac430ac0e50109180617c8cb68bff29c44f982471439175e43b8c98850f0a1c92a42e38842083a11cc00d047241b437b82e28b9b183422985cb8a9e16cc26fc55509be153a0cbc603200a33d40cb45c58bc640a43a684d10da108ee11d800c8b5f2efc4bc4197832e16ba2e1cfa3127516fe3308f971f0516be18690970aa9167e305800d20963e9a044c727061a0c3c896408794a21e5c52a4085810a0224043800c8863034c0ff82f9196e2d042184595895216f42c840e3800a290201cc03901c5163e8c490c90b2d16361808a0e8b171b4c6e44587966a2a846f085391c4507b61a480470cf6085c0f68fd51112304418784152029160e2c88ee50baa38822b5c02f006226722aec6731919138e00685b91d51045666290750b6a04541cbcb630bcd0e564038c03193236ec235429b85361dfc3a88383085233bc4108b4f10322a8440f8ac501a60c5c1ca8a0b072e07cc60990c6872b1dfc1ca44938aca431a1cbcaa1023214741ca81f318261d0c1a886730032288a1cac40b0a4e1d3438f8cbc85371dfc2bd893102320c5c1a88742852b0c5c1c2831b052a165478742958346) (ReplayFast.packedGroup 6 0x283a18ad0c70afe271c8838a0b13ea1dfc7ad8105172e3152189c5a3170d0c463038084852728441498d3d0efe284a187c77d1b810ab60fc82ad1ec50b9e282846e85ab1a7c19b41fd8d7e07f474142d18ad22e740248e81197619c422784ef0bb23f2a157c6bf071e08047b742ad8e3e1c8c28f428b8ffe08c2144ce9b0c42187c0fc8402836306c484642838a1a13b42d9854e84ef00bc2d3426b82161442134c38d162d090e02f824284bb17c4329425b802e167a11fc005094d02d617c80b48477335c0a3416199f60022073cb7500110216073808481bb037404240e181c2021206fc0df0109045e0b08084817702ec04240a5814a0212009c013022d08464f38e6f14a507a61448a0283cf0ecc52c41e18efa07141e283c309c507163be87730ee21bec1cb41ad8bca1cec2f4410f9f5e043a0b1c3bd05ce36420acc1590109053610591aa8103144c0404147862219fa087c00d0dea302a07cc5e70bda16e428640f78c161bcc48a90271a561eac3c283c304760d4c27a8af481eb2c6c47f866b0c0639e42bc8bbb09ae38bc32c40f18ada2fda072c1470caa043c2aa40cf834e0022060c671089e162c5e140bd83663d7205cc2f91ecd02461d98a08811315e41a78fcc80c71d8c5e14015861a0c3a004c0e50032001407c8009002a1dfc2bf8b1b17e206a200ac009002a039400c800501f2018c34980890cd6180c8028c7b090e2be40f084248113001407280f90012005452f8799087a22a459a8f3114c5018e004801501ca001407c843d00c60224048820f120622b451a85131492144c0a6409181ca002400a8063000a03e40448a5f0122296c21e85f31c1e083a048c3011425022653a8a1d08960c0404440638012039400c80630fb60d3c00280f90d46180c0d68729062a03042cb859b01e9018e0028009002a039400c80f900c6024433586031426357c1a685230d923c242648cf5019e0fdc22885828123296c1d5843d041e07140f3890303ee27ba031c0050012005407280f914ea2874225830100c6022653582332181018e00280f922820064335860304221b248aa84c90b2213e489c401581ca006400280f912aa16048e2400981ca006400280f900c60054078877f017a022421e81e9012218c4004814b0172058c1c187688013001407280f901e21dfc07b80bd087a07a40488631069635d41078903111a164c2d09149243600220b1c20f120220cc6b68a128123039400c80bd03d23f241a58673000a03e403180f10efe03dc00a8089009616140488593029602e43b48383087a298c51a8163041f3cc452f41e981e21dfc07b800501ca03e4531843d10d9079e3888a5e838b289c515871113c102f607b80f10efe018c0e285970b22030405e87290bde16840728019000a03e40f38a63161220445f641e79eb607a45218bed120611343e141c581e21dfc00280e501f203dc03180150b36097425784f301ca006400280f91c8e19cc3338221047d03de078877f00c6039400c800501f2180c67a87290182165c2c980f51cae01c434640f180c6005407280190e9a03c433586030a461a2c5bc874106ee079c1a840f18e9a1d4415a8d6701ca006400280f90352491436880bf1dca134c26880f71d0203c207bc0e50032001407c81a9017e1d343a882b5248a165c0a58d670b420e0c07b91d303d207141d541e9889612da0e2d1d102c7240c48088ad106635b40b140f794c6284c82c8bec81e33ef448e85ce80c7039400c814701e2001407c854701ca006407b866b028e03c40318bbf0b21018e072801901e203dc0e28017028e079c02480710cd6018c28781e90e5232ec0f08af883d303c42c880f101ca006407b81c5002e018c772835280c7006433591d30efe247403141c58cd6051c04285971dca16440c085af177e1d4422981c483cf039400c866b04a2165c772859103022efc3a881c58efe0d4a0d6c66b002e18041058283046a2bc410787bb08ea1c1c168826681ef03c407b8d6b2209051e306860f010904460388d6b169903de07880e50032001407c825b01ee3aac04240f781e2001407280f904b6410a078c00501ca006407b80f109460214088875301f2051c6ac40f78222039400c866b0ce6001416980f7169a128c042814781122b82088c0e50032001426680f10ce619ac3688d6b056a1d443bf87390f9203de072800501f2391a078c0f1236611dc1bb40f189ee1c1c12e808b04ee412a072c00501e234f43bf81110a5a3ec429985790e6e15d48c48499038a1d4c35880f716f203bc0728f210b42376c8ea847d14c6435c76b9123120103de07881110a6646240e28753099a14b42bc80f71dc206b40a340f7822214b42ba8579009603c469e8737038a1d4c2999189099a1b44159873b055e09b43bf88631e7e25f418980f6838b044429685790aea012c0788533231234f439d87370efe00143a5812b0c8a07144318b4d0652128c394808503d22b84134866123f107168c48ee1028e35640d6cf91123d04ae0c382b1065e0e8a088c0f11a7a1dfc0028d73216a14bc6a4814b0af21cdc39d8575009604ac2118111038a38040c089ff07460ac4156826d0359071600290b50222106c025814b1ae61d4c3178b790c761ca40ac8339131227fc0f38269035b47e450990d70ff104ae0788d730a5e15d485a8f251dca))) (q (ReplayFast.packedGroup 6 0x1b542fc80f908961e0a07cc93d20e63ffa071ccd9002502e605c8474817b02e405e8a488173004c3be800703c20714361860504ae442405c40bd80261df400391a30cf2279458d8a47226622fc66c882f1e4d02962da85e680db004c00391a30cee1df403681e1038a1b0c30290f722120e5c3b0406d8026001c8d186770efa2c6c05285b500da06a47bc870080db001c3be806c814b1df40038013163600145298013000e468c33c800513ce02944e68013000e468c33b8a210efa33643488df101ee490c4fd8a31070a308c0698821175a303c0db82f101f102960098007234619dc0028a230026029466c80f6814b10e45e5877d000e004c58d80050c52294a009c0070efa004c05e80a51602038c37f86fd072e1d843b940e3814a1df400387430696468c05e8682814b004c003877d014a1bfc37e847d01730e5c3ac800c814b1df405287730efa001c05e8013061e1ef43b040a58efa001c05e80a5002616842dd83970eda1bec18780e3017212d450140b98efa02f41878d3f014a1c9c089911f024e312c05c4127881610c45104113817a0c3c6f840e3800a0f2c297852d203e42dc07c40bd800a038c4fe877d000e004c05e83970df616ec580862b03861d441788e0081c71c9c07181ff002602f41cb86fb0dfe34fc369800505d6294a071c4770e9d02f6009811305c2001c3be874308ee02f407183c7037e0d42071c1130026001c3be8d4b03c2038c74941138efa1dca071c5090bc502963be85b5051d004e3be87cd0e4e1df4089800700262c043a1834b014a0014071854b204e03dc1d38127035a27346f8848b07cd06b60098b01024e1df408980f7000e029400281a90b4206b2093c0050495038e07b89e70be2191c11484631481029654e80070026468c338800514a61df4089800723461d0c1a58671160202941d29029000a279c07b8301000a3d3c41588bb22662952052c77d0226155a009c00501c6294c00289fd0e4e004c3be8007024e038c0898005014a1f4c0d485a10b6a091c125cdf10795091e07b83850be2091c4e6884708a2209c6f8925c848f00140d6c321139d06a63ba90f70ec1029639380130efa044c07b80051446279c125824680271df408981a90efa001c3a18477153a1e141a880e30ede16d41d291a3024e1c9c0028751127a0e0c3588a9102d207040c385ed08fe122429a8143146603ec1848013014a06b452980051a7627f20d6c9ed13ba263c4ab8341104a20ea093c77d1eb6044e3b8876f07860e5a071c113204e1df40d440bd82ca1df4003825705a62c041cb876f0ec217141ca86cb0e09001e3be80050eae15942b8857f0af6112c07183a5094e03dc2439027000e02fc05e9193035a289c60a89d313d600fc18081050682401c41685ef175a1fb40938c41103606dc21785a1068e13220d6c77d0aca15c42bf80e3074a129c07b8487204e001c05f80bd07ce1d5c225857b035a122e0028a410602041480385f3145627bc20585df15850f9e3ab844b147628c44e58a370be60c0480343478e521a7c1a385e8800f129c07183a50eae15942b8844b000a001c2f781ad1eb6401c5204007817a121c2b8857b0afe1df400283e7017a129c243902701c61d5c2b28571089615ec2bf81ad000e28845188a4913f6305473d80d30d662d4a003c73d000e03da0d6c57f0915001e7ad83a50eae112c0828ac3000e209c3ce8bb9070a1e9a05ec4870c0619ac3be80a3094e038c2bd90f71eba02f40d281ad18361432243c565000a29040028a530af6001451184390aca1d5c2b8844b0afe001426b8893105e129c07b857f000a121a253c1130eae15942b8844b0af615fc00284a7117a1fb45208a53144610e426bc4370a85129e2bd81130aca038c1e1877d072e1dbc0f086d3000a135c2538a2089af15ec089856501c60f0c3be83970ede078400285710afe1d5c22583a50da613642718a6d09ae224c487882f0e4226f2271cdd714a5129e5298a41167e2952071c5650af615fc3be81c501c6129c08984318ee61684002854b086e29546828a2287cf0f9c21844b79582273a253c4b7094d13662bd84d8896f03dc07181c50eae15942b8844b0af615fc00284b709ae322445b8dd71445135e5158cdf13ad12de4458c8914a912d650285f91ead129e23e854a800f1c94003882f085e361223ec77d08f9121e0f989ce845308a431b447da0ce0e5c3b940e38aca038a089c77d022633ac1cb44778af619f48d14475800a2952239c5c70b91114617c8b7f19dd11362d985b7001910962e085bd001910666af80f687d70c0c1f54403986e10b4100862687ef017c26284bd0512396491943c588161c7c5978c2f03fe08040fc8e4b0f4630dc26284bf0a5211bc0698040875727d407b8a1b1eb63b1a1cac77f12390dde35882d286a7002452743398afe431a07bca130efe03da197cdd901090c9e2b88fb1082e3dac141c4cf050503de07b8a0d1a7a28420d3c1a70cb10c563358dde80c719c40314293807e180c40383951c66019a07bca130efe03dc5089029001104562bf8bf081ef284c28e829313ea0c543358673142a3d044ef811521d60bbc3bf8f5b1e86286407b8751143a0e0c3e2411585260c543388a0b0cd628542058673142615944ef877f022a28746e98a190ea23564169841915210c5650983150926) (q (ReplayFast.packedGroup 6 0x25cc0d68983005e00cc10a89630416325c4b34215806200bc019872d11e223a445d8be10c9e1c7c66e420b835a260c01880331e562cc44bb41ad8c8e25cc0aac0190ae21dfc114411f8a6e047a09ec66d0c06113c5e1848d09e2137a094c3030609026e373849b07d240aa04cc5d713d1025e0aa8d0a812b022c0d5407b859e36fc35440798c820fc457c404588e6428a00ec2151376269c00e80090416459a00ec01d042a01144dd401d803a263c10a89bb0ce601e40d689aa80f3125c00e898f042a26ec04c8095012e0d2c1a7899313160ecc17c83dd10821f64414849f134602dc094899e80ef14cc211841b1c020b52029c0e30a65014682e8ffe803b007410a89ba803b007402289ab0efe00742b88229134d011600c89a6803b0074022823b1375013e209852c808b01141178993047e26ec028807b00a601e40278077003a26dc1208099012a026c09e82570c0619b44cd872f11e223544038c03049a08842368e73085e0ff432186b10e2e1b4c850413d80a201ec0298079009e01dc00e89b7027a095e03d807900ee014c0278051135a3cec5e48cf0827b180c09e423f803a08ee00489a6845f08544dd801d02ca265c11d88d90f3e08ba11dc1bf1e19085639888f50f3e3b141d98496808b07c4022413d8132026c022872f03e223c431f88d51add01163978b231d15007600e89af0c160114361863d027a074434d9004834f1bac361863d16b2132c5a6413d8482011400e89af009a38c430586c30c7a1bac4c982f111f200146e386a90d5a125c37b84cb02da1e0400689970b6208ec1b48c46809b38c436186eb0c161de40d382f111f20134556813d017602ca0d3c60b0d8618f437581651ca21aaa026c6c30dd6182c47c86a90dee2e4430586c30c7a199423881a6803b08544dd8099012e00740b28997009a0f741d68496809b01143058099012a2104421880511aa013200ec6170482026404d801d100e201442188d3160a3ba438e4215808a182c04c80950e5e23c446a8807009b3c345ad824c808b01344dd805100a601dc03c807b009e01144d68241042a264c00e8803177225444cb8cfb1355085602689bb2052082e3bf89aa809b1cbc4788807009906c630581b0809b0114120801d157e013434f41b188a619a42a781b10aa9013602686b101a2269a026c09901360c9a022c66b0cda266c4dd860b0132025404d873311e223544038c031d1611bc0f883fd1ade190a01acba700e9004e0098631006a01345314035806a28fc5318013046601141a5834f059628244ed856505f229347c5838504ae2872022c013008a19cc31641ad8efe1d02022c3f5006b296401a8a6b051e004c531820b008a06b2105c20b042a186a01aca630e1215c430b80091e4a1f747168ee523a600d452682830d62363411f425b89563b9412d435b8956051a022c60500890d4e4c1894715050d1e002896e864f1cb4595871c862303bc5bc430f8bee0c1c46d43098db221c209ec13d0e510b8608b859721da049a158c60b1a59089e11386ef076a22e20fdc903120a32ac46a90b903f62ad205dc2e10cee0ac405d835305e3181437586c311f218f432d86ac85d719dc5b742e18cee441a05dc2b101ce02ea158c67702ca0ac472880088563328c527428f8cba06b2125cf5f0d3d0926297852d01d62a4471340b38cd60fca009c01314c5019e3f481bc8027004c535804d96ea06b2009c1ad0d12092c51789f3009a252c4c3877f19f61d4481480f70706282417781ff12a2207c40c8bb9158a201c5508831107e1004033824913b615fc009843d149a41bc111822507aa03ec08481b702862abc3c781870fca20541d1818f052205ac13980b285070ff430b8a2f050a456436986f7227d092e3bf83950af6092a12bccfb0359092e1148a5883cb19940f284c8848f0de422381ab05ba198a114d1370031040e08180ff1505087e3a789f283d3202464c40939ac62c5404941e1900232620e2c60d0c1e02120dfc00914aa1b5c0df41c38dae29520dfc1ad000e0d4a0d6c00914b106a656e8a708263182c394869f002a12ac229903b06b5049e09388170b26165c27a800c824f057c56541138dae372a07cc1472009038e3048310817b0c2c5ef8b790d9a03bc1e686330e5102ee6af8bc101ed02e61498904814b1d5c0f4406d8efe004c2b2806d1f9615542db903d1a9101b66a48e4900da004c05c83f11e96087c0388655014902e62b2852c814b31d405d872880db004c3bf832680271594009877f17e1004e08c85650a6e001c00984930efe1d0c6e08fc101ca01b405c80a501ee3d6c21e80bd13ba256c4c982ef16ce20cc3a88383126a0d7c420883d10522cd42f583c115162e6422b40bd8aba03da052c77f0aca1d340b086c5085245a4229854f1c1a029205cc5650efe3f040038a6b145e28244f981ff147e0ddc74188b310462e5c20740a587f616cc258406d8efe15947cd81390bda0a0c7d8401389261dfc33585650026154c2aa90bb0b662f9422c801700da17b40e08b790c862af4158875480db143426880731579004e2b287430262004c2d085e6802715945f5866b01f63364003856501ee10f43e791f921ae48643b240078efa001c3a1806d00262d9409880a48027004c3be806d000e04548d186770cf22c6c00280bd0172038c5298f5b0eae) (ReplayFast.packedGroup 6 0x1b4c5c981be861b15346928cbb0ce2174a030c50700c221ea00cc35b003207da03fc30d00fd0fee4078214876b033406a83fa851708fc145435b800a08721a9d01b0e1630ba0bfca2502fe2972093cd0b02b63e341ad812685af061c15a82d700e9064e52c83b3043a295c177872f11d223d459a879f07ba064c5fa86e50dc60bc2175c6dd0f11094671d821d890e07de0fb8feb149d058e372816283ef0e0c0fb80f7149e004c03689e701ea29443d48e910e22210452a881d20ae25444fe41f7949e004c67d81f684231b8c10a41f780da279c07a8a5122062952036ca4f03ee19cc0368a3301ea2944003877f218e1b8448e8565002631fc4e78a23148227f42058b8105f21d1a0fbc06d146603d452981f7149e001c863857b0aca004c1088a2283ef293c529821d0cfa288c0368a3301ea2944003877f0fa6004c3a189cf0dba0d2c1d989fd0eba0a6c48181f714a9087633e8a2300da28cc07a8a4f000e1594009821194821b741a9406d80da273c10e914280db293c3bf806c82cb027c1f9406d800e004c2b880f514a224cc88887430e7e288c1a5867313fa01b452982f91482127c21c83b481eb08742438013076603d41088a5302ca1b7422e86a10eba10dc8db89fc842303d44e78487002608445208a4f076638c466c8a5501ee121479842118cd603d44e7848700260ecc1758a2304a201344f38a550526241479840f5842203d4529421191fe121c00981658c8e279c1088e7f01ee059405240f5963615b407a4487800e293a108c30107760842242c9031052228223fc14911921b0223ed167001111de042852e832f098410a40f181e2157c0cb4475a35e2a42239ca4513ca1c4452441e1944a355c4e889e9007e0782238c60d0b5111b62d0859114ad118e11a865e857b0af40a1445983d23d1a22bc12b0c85114e2fc86dd09ca1d6c48189011956230c32584e11bd1114636e88f111d2235459a82bf0e2910b60df842c888f181c30480de886329dc53590bf14e110b636b8a72881f4014229814688073fdc83a86fb0df21f5a200cd8305062f3a1fdc229019d0da600983b3096e27f21a9c93306d22942094c1e9019d00b60168128803b00741a943c5805a00741e241fb805a00740fd43f7805a00741fb4103805a007408143f5803a100a1f9c02d003a3f4a144c01d005a0a22121c01d048507ae00e81ea87d3007421643e7803a00b432b43d5803a00b4378426b803a00b413543cd805a0074555415d805a00740ae43c7803a3b62061c01d01850756016801d03a909860168260813b00b400e809c825f0074016812e84c700b413143b5803a46521c9c02d003a3f8a13bc01d04ed0dde00e8484867700b400e833a86d30074340434f805a42ba012c01d005a00921a3c01d11350ce600e802d10750c1600e802d190d0bce0168fba85e30074016878c85ab00b47e1414f805a00740a742cf803a00b474b42cb803a145a151c01d07250a5e0168ad6851f00740168f72850700746fb4269805a392a12bc02d1d35093600e802d04d10436016801d021908fe016878e847700b43c3422f805a1e2a114c02d155d0856016801d1501082e016801d0f7107a600e802d0f6906b6016801d0f5d01f6016801d00f905be00e8792829300743d84061803a018208fc01d0f59043e00e8ab2819f007461b40bf803a2b62058c2a3169902be1808a1a80c719d4305810e80670074016883306022a2c6f083bb1c460efc1e084e9021a01f405880af102a211c6b68365052e3aba018c58d078100be1ae836502de3b22016c215005a08a44c1402d92e606b44bd802d072a258a016c973005a254c05f85790efe44dc4b7402d817e00b40198119005e16844b789730e1212541fe846b10ce202c0188ef6805f018c4b5802f006615144478807019e256c4b98031817e06b44bd8031005a15c47e4823e819f00cc0318148817f018c4b5802d0066259c06780bf12ed033e0d6897b019e254c335833912e5033e22f81190096018c4b589670a2606b44bd80cf12ee19ac08f895b05e6255c149888f1e65047e289802d005e034c09287d517c23cca067c06312d6259c0168033017f102c235886117c2047a031c1ad12f600c4016803300c625dc0678e8112c602fc4ab820b12ce102c0f4846a841706b44bd80cf1d02018c0368972817f082c4a981ad12f6033c018802d005e02fc339895b1c92259c17c8c70841706b44bd80cf00c625dc018802d005e15b4661895b05f208bc1058956845f19cc3a4420b83fe2442067c77f12e5018e4b781ad12f619ac3018063019d06b60d6896b041600c4019822f0bde17e42f8897f12ee1b0c12686510da608ec36e898684771dc43b7910908e508be117823b152508be549824d12ee22f443281ad12d608bc105802d0066256c12b8a7f0696258c5b98e9f12cd095e54988bf12ae202c018802d1931093645f880b045e082c018802d0476256c350823f9932255a117c983042a08a6018802f16ba316a105c20b130600c4017872f11e223a445d8228841708bc1a3820b12ee261c018803324562f32117c22f12b5082e1058215868e261a105c20b042a255a11dc8bf105e15aa10ac031005a00cc10a422f806200cc3bc8165130e257c36e8cd3151508a65508f351525085636e8651117e202c64c420b835a11744b541ad92de))))) (q (q (q (ReplayFast.packedGroup 6 0x388c2c3853d0212211c80485f504ed01c604b8a511466046c4fe80ef1f36290410e8a5707661cbc4748b351e6229540388b4d0d622a8401c81570f36273c0f884c68237087452b83b3012e294439788e9166a3cc452a8a33154223ac5dc8bb1007206cc49980a9055e313c50880fb0236342c0ab84370ab634347cd855114a61154840415780e215cc07585350492109a08dc8e91542313c17c88f50f3e23ac5dc838320ba0f6418e829b0966046c0b88294812f087452b83b31466025c4fe80a905f21cbc50888eb11d22ee459a8f3114aa18143618edb0706417418d842315a1025e10e8a57076628cc8eb873511d22cd47988a550d862f7c0f64039946600e4529807b05b2296203dc21d1a22295a027c04f05c101463698eb7038500e6519856f043a295c01c867513ce1cbc47888f500f623543cf83a500a100e65198039012e055a028c0511c4a2cf452c4157843a295c39788e9166a0e942b781b3127a29641e48f3114aa1d4c48c905d079e06946c04097843a295c39788e915422cd41d281b31a4a29042b780971e622954548841708ea27f445289ce812f094c52881b31a4a15bc52c8fff0ef60b5c18183630a6900e6519803913ce01ee10e8a570ade06cc39788f111ea23543cf805112162962028c2ef03660ecc71283dd070606dc3a985e50d62055a01cc21d14ae094c0d98d250306142c39788e91542014452c83b3007203ec8618869189e28445c289fc80a33ffc28c893d00a2361c7008d6b074500e610e8a5704a6294439788e9166a06cc69283b31e62295401c8429060500e610e8a5703060ecc129872f11d22cd47988a550c1623d43cf88f3175a23c446a88eb1066142c28484ff036634942b785e104d60f5c1728097135208e411b86f7048a01ec01c4097836a052c6b68a1120ba025a135c3830ea61ac438e83d3148214bc23a80c51242273a0c1c21d14ae15bc0d985e50bc606dc3bd872f14b223a447a83b3166a1e7c79883d914aa0e0c0c18d0a848b013c23b41b3857629641cb821d14ae0b3c52081b30b4224cc1228a230e6a23c447488bb04d6294c3bd906684d72f8478e84391bf6151436f826a848b087452b82bb14b20e5c1678a4103661684499877b05be419c5288a530be21cbc47888e911762a845f082d914660f2c1228b190876030c1828ab1142210a452a42d99ffe24f42b782d70a5d0b3e2da8a59057716841d982e283670aec2d0821d14ae0e940d982cf011e0b7416c830914b217445908cc11fd2070c529860b212a12b2184c2cf0b6a1dac1e182df14a20c0e10e8a57142202a44fe830114821cbc47588e9154207cc4e7902923ae29541e58e1685c708741b442cf83660e5c1e742bb8da6168416782bb14b216d41cb86ff0df6294c52a821d14ae17e4520893305be294412888e9217e2ccc5508be101850b7e3488cc513fa02a450842cf8ece296415dc6d30b42340c128421b8a36211a0f6ca1115422cd41338301077d073e10b821b03d906361d8821482df2334181833e81530e9c1c2821d14ae094447a879f07b20bec4758bb9063a05c473a83d703b630f4419893306ba32940e7818d01520aec40981510fc21f8c3f9816f035a081428083088293052416787f511ce06820fbc8e917c223c446a808300ca356c6d041a182160d040cf8a9a82c3149c2ee80d681a7094c336845f147e29640b0844b01a5058633686031c6e113c33282df084a3bfc2ac40d393b629340828a0901a6004c53b82f90c8e05845508be121ca07dc48d892d0a86067c105885b03421102129c25301f20b8a1b4ce3d0ebd094e336842106da3044224836904a60042171c36d08422d1c1718c95134240121b6c66d0c063ad42bb8049084230445e9836916f214cc43f861486d33cac210866d0c062f4c1b985a909d60db2171c60905c50b86296852f083a185403a40d1885203440a382e0866b020c36d821486431dec6a94127838a1ca2068c1270e960342169c21716f238043a2429b91ea1e7c4748aa1076206441ec4069823e07340344295821e3be2133c9cf142222841dd83011fbe0fca10dc447066907de17c8f5483470a8414e8e8682ab281406989d6815b387c05641158d2a281207ac2f91ff5031e45083bb1fbe01b61de83f2800f0e5408a82d300da37c400380c713f203d44fd851303ee04544e280f70efe359c2d0832081eb1dfc00381f70b56359a073c66b0525031e003877f20521172036c06d01ce03d2036c2d3000e0e543bf806d08fa07da036c007002603dc1c282fb062e04540638a37034620645dc8aa1107e3bf44f5806d02aa19cc249821a818f001c22e80f7052a031c07b8385062e0454003829b139a099c0aa836884cf001c0098c8d0efe1d4417d8317022a012c2ae81dd08c631148298267044232c42d08d6700d9031e14a8689000e004c1c282fb075a04544e58a3124ba209c4168829020a2ee44198bad1082314c0638938852b001c00981150efe124c2b28743052a272c1c28317075a0d4457e86731b162a2a14ac11509260e1417d8485052a308c3398155139d12163bf8565000e004c1c283ad177220fc1ec81b71e5a07da22ec00903ed0b4e003877f0fee07da0b0c87d103238d208ac00703ee1dfc2bf8115001205843a882d31ab22a440e085e70bda16b42864395800e0e540aa81f686b7) (q (ReplayFast.packedGroup 6 0xf7c6f6838f0251051607b8a1a81c7038c03b410d802629da07cc1f1003502ae36d84ba8153188442983cc80ef14cc03b84230c762d32043c28305fe086a029c0ab1d39000e5cc83010066000c08640458bea110a01cc42300a500460088a4e80570bfc1174011805627f40548a11002206cc07c8b8d010e00e44e78567008903e610e8a57005627f40548a110022021c39788e9154206cc01c89cf0ace100c83a8ff71ef20e9457783b9189d00e601589fd043a295c00880390e5e23ac5dc8b3d19dd01ee39788f50f3e23ac5dc805b0722399406a8c3f0e460bf417f8c05184a102c1ff817504520f7c3f782ef0409014639788f1180623ac5dc8b4517620abc07c401194b2087452b8039005627f439788f50f3e23a455088eb17720be461683b303b63994110805113ce004403d8a528023087452b8039005627f439788f1180623ac5a28bb10152284404381b312662a2451180f914a2103c00840f988160f1480b8c0516ae03341fb834680a306cc043821d14ae00ac4fe8a5907661cbc4748aa105f20d0407d8e7f14a614ac0a4860b185a088412080a9142214dc0c98bb50da6014484a80f90d0d00ae10e8a570056279c39788f111d222ec55081450306294c0a98a5907660baa0a9c153028b087452b802b13ce1cbc47a879f1422051459e8e9083070ac40a48a5902a70e647ff4149843a295c0e188ec828b284410e8a570e5e23d43cf88e9166a0bbc043853714b21ea403680ff80520f72015c0ff14a600ac348807b14b100ae07f8a53043a295c528802b14220514358873111d22cd4726893d14b10516528802b142203fc52985f104820c5c10e8a5700720e9c3988301187223ac47488f517622a843cf816f053a0bcc423402b81fe294c2f88241062e087452b80390a3a0c2c1cc825111d623c447488f311ea2ec446a88bb15422eb43cf81490f360cc406283490056273c8ad8123170a0e940d1817b160609740b78145042905260f8817b0c41048e0dc8101024503fe10e8a570072021c0d98a8914461cb44758bb101fe294479e8a550c1600e410e8a570e5a23ac5d88f3d14aa23a459a8833010e14dc814877b14b205245ef875314221ea41c18de1151601b40cc86d31da20d820a4c77b14b200e410e8a570e5a23ac5d88f3d14aa23a45508b35168a1ac4548874b1d0614c40f880c5013e1d143cd826681ff087452b872d11d22cd410b866f0d221bac52c81c317e9021e04389fd029229443488a5901fe12cc7008183043a295c39688e9166a3cc476d8a548293021c4fe80ff0966380402f821d14ae00e4520832b0d7a103439682c111d623c447484bd176223545508be11a661c4c35c861f0c4e279c0418a550e4217dc0f882031a161fbc3a28971051d03fe0cb86b1043a295c01c8a41036a1cb447a879f11d22a8447888d511d62d145d88a5103060cac4998ff303ee054c07f8621053a052207fc21d14ae00e452081b50e5a0cac0cb86b103ee23d43cf818311d62d147f988e9166a23cc528808713fa24cc39085f30bee17d452a8d530ef6296404f8d63035a082c10a833b0fc61fac117826101fe0f720a9c21d14ae00e452081b50e5a0cac0cb86b103ee23d43cf818311d62d147f988e9166a23c446a8bb111e6294449982ef1c4a324c69983dd0706072439085f70bea1d443bd8a590dca358c0d6820b042a1f8c3f5822f04c203fe0de80c901fe054c3d941c98c4230bc14e8060832f087452b803914821cb447a879f030623ac5a28ff311d22cd404389fd126624f45ef8a5914220d9c1de8d63032d06d604389fd0d2229640c1821d14ae00e452089330e6223ac47488f5168a2cd43cf83671e623fcc52a8d6306760f5c0d2c3831db5021e10e8a570072060c520873111d62d1447a879f1fe623a45508b3511e223540548a11189e3144452808709663fd482e81a5031e1f943a8877b14b20d9c0f482e90a49069610e8a570152284404384b320ba00e4520873111d62ee447a879f03060be40ed88e91542313c0848c51168a3fcc59a8bb11bda069452c83671e62085452a8edb1266294435e8288834b00e410e8a5714821cc44758b45010e3fd44748aa10306313c0848c5111ea1e7c7f98bb106561d5c3bd82df14a21af435c833903ee0f546d040878072087452b8a410e6223ac5dc88f50f3e060c17c81db11d22a846278109114a31445a28ff317c22cd447888bb065606cc499810f068e1f9c63e81bd07ba0f646f6833b06320d9c0418a590ef60b7c5288087080234ac529419b8336067c734418383061dec0f341958bba035430e83e683070e940d9877303cd05461db82f0823714843db8346812f31f43db852709821014067822f05fe3992038c3a7070a0be447588e9177220cc5508e6520de355c18e802706be03340ca8151108e1f8428a822e807301c44fe8a330072296410e8a571ffe1dec1c180a914220d8c4c84071946600e452c81b300e224f428c8fff0ef60c8436883a10b8a13442b981c90bd101c601c869114b100e610e8a5712660ecc39788eb11d223d44198b3515421e7c7988a55023627f401c8a911a162f7c5a68383142212cc1ec83d71ada0c045cc83c102d60cea01cc11b13fa087452b809714a21cbc4748aa1166a23c460188eb106600e45118a33126605a40778f9b148201c45088bed0602) (ReplayFast.packedGroup 6 0x2f7c02e40cb86fe205c0654251836a45fc008424b9cae34e46b48226836300440d8814b20b21d7a121cfad00b908e62bb8ba6846f02b4359801883df0a340f7423594921acc52241e18bf21ba4593405b8e5a23ac5a284dd1fea0bc202cc05903c1015e02d80568023165c00842278b2600420acc1590021056e0ad801082bf057c008421d8946004210dc5b1002108662d68010841f16ac00841fd895200420fdc4a1002107b6255801083cf129400841e189820fda02bc057048501ee7d182888047008c1f3405580aa01ea0eed113021900d62b78034803f007c1da410388d2040a0e7c0230799072601083c6834f18140d3414d8c1205320e3c349039d070e307854882fb180c0be41bf97f602ca0dac591002106ce2cc8010800f001c21841b1800e11b20d7c00721a502be00380ae803b001c00e4199800e3bc20c1c007068505fe0038218826b001c09a414f800e30a20a0c007035d04c600387a081db001c07640f7800e40b2078c0072299039e003913481b7001c7c040d1800e4542063c0072379030600390de8177001c1ab40b9800e27c205bc00714c102ce00389468163001c3c040ad800e29ca051c00706a902660038a2c8113001c525406d800e1622031c007147901760038a06809b001c4ec4049800e1a1201fc00714dd00660038a68802b142c24840138d6229c44f98a750e5e23c446a90b28013001c40d8a4a800f001400a8009000e034407b805d0232006452184811052240c41687ed020a071c0098a8b041e443452786d30c1640a42b0873b0e7202c41ad921b0f210026003800901a203dc0028d5e80330054004805d02320d44395819301a203dc1808007038e00244f4805d009200fc026822100c62a2c481890510520d0407d8b09144a039c00c40638da606fc3058cf900310136003800900ba034407b83010092071c08c8c61037e182c06081e08093297443b832c807f001c06881c700ba0464004804913d203dc18681e10442018c52f871101e2296a00ac007007e296c0028013002a290c06880f7075a00244f4893705de1c4452f804d013e2e646b1910d042a07a4305806d1082234c77e817304c227fc1f48d330a0a2894338824b0e5101b600a800701a2290c02e81190905013600380d1002a290c02e8119011100fe0028013000e005452180d101ee0eb402e800913d224dc30b803f14ba393c88682ef120624144838cab11aa1e7c649871b07ba05cc15084bf037211fc2fc86ed03f500fe784866b000a004c00380d101ee0eb400489e900ba02ec0268a250172083a00ac0d1000e017400489e9023201b465c8a25007e3c2c33586030526207c0a08015200900fe003800913d201740368cb9144a00fc002801301a203dc7278a8b1206201404c406d81a203dc003800500260eb402e800913d224dc52d806d14ba089c72782ef1516240c4828907195623543cf8bd119261c6c1ee817307d2136c0dc81e880db001c52d80d101ee001400983ad001227a4036924113fe0e140cc406d800e296c06880f7000a004c1d6800913d2017408c82d103c21c441108a5f0032018e2af8d4903620cba00cc9e914b6034407b83ad0145002602e811901a203dc0318537015a001400983ad016e35d402580190ce60c04008800903ba1654155800d0442062c7e88caf00d902b6002805d02320d2c068800700c602dc0a0881915422cd407b9241018e004a031c063000e290c02e811901a2071c240882912060014886801280c7001403140898906240a031c183000e290c00980d101ee19cc02e81190c16022403184811052240c5458de100221b4c1ad85a10cc6112411a84788113077430580071486004c339805d0232034407b8463090220a44818a8b0e52182c06886d306b602b46fa405d800e034407b89d100ba160405980db0ce61f6c3bc8013075a02244818a8b1bc2083c008835b0b42182c05685908113001c4e8805d0b02036c044813101661f6c3bc801301a203dc1d68673115a20a43cc860b03ba0044394814f0d3e38741109048829f034412d4131800e274402e80db01a2160404483150305036e00380b31486274402e8581144a034407b8a5d000a10e400983ad1c9e443424d890314be32ac0bf867922d6377a059c05d000e274434980b700310176002800700ba034420c405d800e06cc4f489d101a203dc1a681b5000a004c1d6805d0ada3c2452d80a38e22297c098801080bb034407b8007000a004c4e881b512aa0d340d989e91486486c051805d0166060a02eca250fa20eb451a82ef126e296c02e871114be182c00880db10fa220c4438b3510620c3c56288d51ac62a2c04f81fd00fa06b43698215102a1f8c2b082731c022aa439085f5005e070c0a740db80220bbc647852702f203140e48a8b1bc21b4c2d08f9f01b61d2c34f83328393240c48288ad11aa07f41a381c38a0a3ca2051c0d101ee0eb40518a5b0e2240a452f41b5803206ce00389d1113a001c4f480d101ee1cac4ff81b314ba064c77e86dd136106ce068800713a215e40e3800713d2034407b81b314b619ac4ca8d5e8367001c4ff80d101ee0e14920819985de320a05dc5750175032e0ef80ca832f0fec1384193800a0432068c0d10307002400841758212095a002c0050021054e7c68010822f045c00840d180220ea406841498676))) (q (ReplayFast.packedGroup 6 0x2cd4025808b00ee2fb42d08227036a3b8491a404b801e0024091873111d22a8459a87511a1600e403b8bed0b42089c15d81b48073054c0ad8f252132089a007c00902461cc4475883311d200e40078383011610f40258b790e9a04940a582c1087a2cd455080771e6203ba025c187030206bc299400f80720024091804b01461d443a982d716f21b3c0928ee102b6101c299843d0baa106c31a863b036a12bc047800f04da1cd44748b35154201dc79891c8824b089c0d7909880730024091873111d22cd45508039011610f403b8f3101de2922045d05d05ae2b9c7318f1f002100e6004873111d22a8459a81230ea21d4c045843d00ee3cc401c8a4882473e6c1078ee1044d03b60cb8af281171cc44748b3501160b94526408b8e6223a4550808b13ee27240768a2e81171cc44748aa101de0b5c36882a9052235ac358808b00720e940488445057e0bdc7708e5f032614ba01cc73111d22a8401c80ef940a275c53a80ed820a33f2045c73111d62ec42e188f111aa00e404883d107221c5438e86d90a0a0216087818c80731cc44748aa1166a3cc48724009800a002485280ec805b0f5c1ec81b905b10026002802d001202c4814402d801200e40164077810a276a01cce010732079c1288076801300240168399007210f4045408d824614ba045ca630e6a2cdc15b4039805a0b8401c4085943a07cc5264039805a0e6421e8e0100720e0c00480850116156c29683fd099e07740468c6d0b42241c2f2879f036e0f62045c73511d22cd463680c6810b00b40428f9b0652049a042c02d1c020e6421e80090e6a23a455080770246094416e812b065207142ea821d044e02141a290ff0442022c0f740778a660b44705402d800a01dc68580ef205200b409280b082832cb43134077800a00b403b8125028106be0088e57044d04962b7852e80ef0504016856f00ee048e128824b0a5901de0048bdf00ee00b42b7824501de00d400b869f00e6083413d80950356023c2578fe70a5a06d41fe85a12396444a073c337041a0cdc10981ae805b00140168edb205202c468580ef036100b6002802c811b3864073402d82820b8c00487530d6201dc08891d7005a1cd453589db129628bc0ee8a75149a23a4479810508121e5c5508bad10d207c450e879b018a24840928123037611946d083270db20cea016c6b10e6a23ac4748bb1166a2a842e182e517da168c2d285a1036a089c7928aed099a14cc15c843d21fe023425783e11e62027c016820a85730b945f685a30b4a0c2c0d58445011e0ae4257820b07c23cc4016c02d13790b964a68a4880ef0c4403b42e382824294171855b0a5a1d4c78983f107c50b8e7cd80ef20c90b7e535847b14e1038e2968f2504a100e670083990d9a108c01c84570a6502f646883a5118643746be400981c6475c00480e3017a15bc12282df05c30e7c1d0803485bf005c34f8d0b01de0cdc1998209017502f6004902901c602f40d880ef1a160e6470081e704a106c629785330327175479281b481c700248148005016100260c980ad017a00641d98f31205e240c4568829111a06c48eb8499009a038c044849f0e4603c400440e3804e02b400c855b01c614b20d8c0bd003202b41d9902f09321d5c058875107660e0c1cc81b10289038e1fe8de2817b01dc07180bd01de2de45a687530846115a16ec75115ce0e6412840eda3ae496405880ed0e9a134c90242898b460a2214ac10d0d121b6406388711b4234c453586b1052a27ca16cc1bb06750b5e1688ee10022089c265909885a314bc29985d5099606d206cc05301b106361d7818c859f1b44162c0750a5e061c3a940699b5a01a2160d24306be283a15fc01115da0df215dcd0b1db648da15bc75701622dc415ac74d0ea20ad40da822715ce1b1a158c3bb1bc2458c48185f510523814711822500390aae0f386ac854307b430886a6852b180c6724293a316003410d81b484231b94108416b8c161bd40b5428f8d4e079c03a428d966a02046b18214851310d42a2401d8216042400e42838a061b8c667831284ef0be442388db0f823d9c46889011152231c38a8c8b1516188435d868f02260afc0fc82b681bb056c143818901ba07b4008403788aa351c5df8221006e1562129c15b044d08de0fe8219036905ae0fe86a6828302c43a840fd822e089a078c5a1036903060bc834680d3086400640278182017417c8005026202b4086806900c602cc3588c2b085a3cc435b86b518c2240c40e8e6d1cca009a060c17b015e05140348063015a02cc1d380c100ba0e1435b86b5000a04342168f3118c2240c40e8e6d071a009e0138392818308dc0a283a7015e01a403180c1015a1ac435b86b50d22043479889031202241c4148e6d10661e7c078817d007e17e40a0820f0ea63a2411340f1828a0e9c05780b301720bbc80185eb126a05cc1ee81eb019e1f9c11480fd031d01a611b80c1015a1ac449e810d02623cc4481882904a614b42118b4d046e1ac406080ad127a04340988f311206207441482530a5a108c483879f120220cc35a86b70c2e0174616852f018a1d4c02e80b3070641741ec83d701e20c8c177816b00d1094e2ad8573011201340f988a504a509c61c2814484d70ccc19b82170175099e3048d50832f0b140cb40c1800a1ac4060425b8d6e1ad40674253828a) (q (ReplayFast.packedGroup 6 0x76c6288c4f03aa00747fa8d9d0e310086010810d013202240048063015a144c3e8802700da017408686d702621d7417c89031202241413c882907d623546278aa70039008603680090042282453a873111e22354601807f149a28bc21a850308ce0ff414a407f949a28bc51f844b14ea252c39888e917c22a8447888d511d6015417c81a107d609e403f8eed02ce075203fc6db066a027411d810915350086004872d11ea1e7c4748aa1166a23c460188eb168a01b40518021140a28ac5248d63013e3d240d687eb1ac601544a183b317da313c452853d031e3ce40a440218e5a23a459a82e500121cb44748b35037e008464585a101761d4c1c1806d01462a8447583130a26322c798819f1772024417c8c7307d609e403f831c8177094c5bc40a39d3223b203fc215019a08ea036c021001201b40868089085a0264056807f007e10e4007869d093501fe013839917be003c3679165170a42a41d28697017101b6010800900da112c0638a4d00121cb447888d5145e28fc53a839917be003c35886cf16f2459405581cb215201fc10f80c501d207dc60280a313b501b6010806d0e5a23a459a839918da0e945ca800f801e2f7a036c06d0041028e1ff8103175d01b6004830b07322f7c3678b7902b6459406590a900fe0cc407480ba80430d64004808f00da023c04a80a30e5a23ac5d881151772008439085f3163e28ac51d80b180aa0142051c08f0e5a23ac5d88115012a23a459a88f111aa24ec5338a27148a28dc73e8eed1ac6020404f805502ce04a2010c72d11d22cd447888d511d6230c5dc8bb1014604dc01d8c850816008414f90db01ee144c2628195068d028e310820103f201945158c2f147501966458f310dae01940cf80ec812b08cc889408f8032009c0568099021a0664044806302fe3cf421682830a263d1407b88b117622d4c2d28179169e2344131408da496456c7be406d87321d4c35880090e5a23d43cf88e9166a23c446a88eb168a0c5c025806d0e3e1c8473d85f314ea28ac1d98a3b04ca2a841a08aa71fe60a3456181091c0d01b6004872d11d22cd402583990ea61ac44758bb10616187c310823303e20cc43cd806d1812022e08883990ea6002404581390bca134428684eb0369022e7ed924b01f901b609f806c8097299c4a68a6a80730604113402b85fa00aa004c005001100d6084828a8013002405b800900231cc44748b350162298c60482b4801f056c5bc4009800a0044007857300123c647a88f1b01d6104c07080351e323c6c20980e101d63d4403a8573012a2a44309827d0d52083c6928227193643fa01ac08d00ea051c82e827b06f2083c87084af036900260458039001201740868011001e15cc83f852d012a03140758413028a342c01a80e1070a0a9c3098243208e012c40c408b801200e402e82f9011204340988011001e15cc056842d1e6231844818829189e042475a80ad1e62240413c88c3120602cc00c81990e222bcc3e182c303a614ec29c8cff051500e6008800f0ae600240458a0905f23cac051803881170044007857300123cac045808f012a3d6c051d07f018a03ac1928d0a812b08e423a905e811f003c0088f2b01160464004809113f61cbc47588e911ea20cc59a879f06ce41fc11c80c501d6342c1c1905d07b20eac7ad809f02ba0d7a045c00f0ae60234008800f0ae641fc11c852d20ba0b3c209875305660aa40a380e10e6202540d588e9011e2cd47f38d39009f03c476b404b966a348a008c009002201740078131021a15cc025804f028a022c0048edb1ab21b0c30284fb070a0be42b9907f058a0314070827d0d521b4c78a8bf4811715cc071907e809f15cc079804e80970be404680ad1e62240c45680270096390c07983fd1bc60062025c0ad1e62240c41483411202009c044827901e6012a037cc930171012e798890511aa240c41488ad0132006414180ab02de0072008c00f0ae6002402580111db60e0c0798f5b011601bc504408b801e15cc025801101e6002476d8d590d86181427d857320fe0b14070827d1a3e1aa2008c04b001e0464004851d0e5e23a447a8aa10f3e004450482f9011610f450e8c4f070a25147638171031e08ac06c408b8ae6055c685838300df3afc76340118e5e23a459a8010809f15cc0ab82490852342c548905d03ce0b446c680e08097003c2b9804b01e60232025c00f0ae61cbc4748b35002200e675c81dc8023003c2b9852d1e4a30240da400f801e00240088131021a00e409180888073017417c804d0ade127c41388291772240c79880ad0a5e031401c82710639004600481230e62004447440399dc200e40c3839b18ea013a01ccd0b050e01bc027401195422cd401c800f0ade0024296852f08263b84008822703fa168410d800d00962fb403b404b8116051c40b4039801e15bc004852d0a5e3b840d7400f8012003c098810d0246002402e82f9009a026404488a5020a209c415882d10522ee44198c030fda210448182891e6202b401c8edb0c0a1b0c1c1808b1a26051201cc00900ba0be404c80b3003200e41c183d9063a00b4090840905cd00e6004805d1a161d4401c81b1028a03141c28242801f0024091873111d22cd4550800f00963b6c30286c3011601dc5f68bf50b421b4c11386a903020a9c1d1404b8012048c39888e91542) (ReplayFast.packedGroup 6 0x23c445d894b14e20b7c2f88bcf0f2a1ac435f86bd190a10cc02a80cf03e207341348265018a007c3cd8a08810b083c014406180da00241198a6b147e28bc39688f11176112c52685dd19e629c4001806080db00241198a6b147e28bc39688e917c223c460188eb1762252c34484e700da028405d82df0d621afc35e808500ab01545ef8a0881430b3451f894b089629342ee819b07aa07a41f48ee280db28bc0048233001228fc535872d11e2300c1ac88f50f3e23a455088eb1762252c03680bb14e20b7c2f881a30d7a1c341a983d702e619247b482a280db29ac51f872d11e2300c2258a4d0bba01b453882df08721c2c80d406d8da60186305827f129600a4028802d04360864504839d02b63244006404180ee10f2000c3b30001000e37b86f50082000a022c3e904c5010610d800c80030084004800116721b0c30286d30d521a9c8aa801b054a077c39688e9166a1d7c2d086050d860a840168159044d00060008b388067098c19d86bf00c21c6a014c60b000609fc03f40038dee1bd4006815f0366079c34c905e80030084004800300da000439688e9166a2a840148035142a37840ce8e22805301b439688e9166a0282000c72d11d22cd405088e9166a00d45508bed033a00047118a0a800323a459a802911ea1e7c4798bad154223c460188eb176214dc37186dd00020f74019885910ae0102019c70f0e1a406c0228c2e800314dc0008ebd0066248a020c7a311d22cd447a879f11e2300c4758b45176203fc205870f0e1a0bbc2378c2f0a620104064825681bb0fa4063c50706761c72050c6e50a6e0fca036c009004201b4001408f9a66080a036c72d11ea1e7c4748aa1166a23c460188eb168a0024371808f00620844050893b142a289c52283011bc201b42f5403181b200c2050c72d11ea1e7c4748aa1166a23ac5a28bb10dca1b8c108820b0ffa02845058a21060207cc6ab8c6b1fe604bc31c408f8e5a23a45f08aa10dba1b4c0638a65148a182c13f807f005a16841ce8461011e274a063c72d11d22cd436e86d3018e037406c8a2081bb062c6b1892f148e182c13f807f005a08640b4839d02b60034028828506fe27ea06cc5a502162a6a063c72d11ea1e7c4748aa1166a23ac5a28bb10dca1b8c36e86d304220284514860b04fe48a403f40a183d20fcc0df85131fe609941f4805304ae30ba016ca91051d000e36e8a390c1628dc50f892b0dc61cc447588f111d223d46018b3515421e7c0508537018e28341808bfd078210bc1088003201200b2063c6dd147202ee30586d304fe083c03f40a197c22a8459a86dd147224ac3698a31014228341808e230b0e358c423810904ae0842050c60b04fe01fc2d0821b0432118400689cb050a24648238abb011f070406e407f836a079c0f6905d00ea03f40ad828680f3079c5a640778c0a1b0c11b87530526079c82e4035841e025411381e702b6417468540218012008401a8a751456286451d9177015a1cb44748b351732027c47a879f154223c460188eb168a2e2c4a18e2306020f0410a806d02c900b60f5802c80db3fcc29e8f3904c100de18083c107e500d6010800900fe01b401a8077145e043451f872d11e22354776816711ea1e7c4748aa1117623ac5dc8a1d129610f41808d5700f227cc01b8a7103c2360c83582690596033c1c4829a80f3355c18082ef1a623a4411283dd0a0607ac0c88214806f0c0401b81f1042e30f4504407780da28bc086802100fe1cb447a879f11d22a844788c03100e1b4c0d486d90db6180c50e843d0602355c43482210cd2427c21789f305de3a4473a822307ba05cc1c38191025e081c10a403580da28bc0868021001228fc39688f50f3e23a45f08aa111e22354475844b018e293401a81671dda2d140868a1d129610f418083eb03423fcc13c81d4806b191c52680090896043451f872d11ea1e7c4748be1154223ac04186db149a2d140868a1d129610f403b811906020fac7f98d57034221a413c812f006901b6036802100fe1b5c00488ab028a2a2c1d689031202241440e882911aa009c64980b9028a009c057806f007e00dc0f88217187a0172037c8c3016237a201bc6030cde00dc03c8f8280db008403f86d7001222ac0138099028a018c0448a8b0a2624143e888d500de026404486d7028a2a2c4818cab1bae00fc33786030dae051454589031052002403180af00da127c53d817d009a134c169407f8042002403f8027021a018c0478135003210b46f188a9118202c46e5407f8e5a23ac5d890fb11d22cd44758bb105921b5c798917b1e7a48c2010c0090042028403f810d0012018c0568027004204d400c8de31152230408980b18932025610781b480ff0084004809500fe0284533407f8012025451d8a2b128601fc0588a04812b008400480950143083c05d8753036a089c82e839d06de0dc48aa815f03f60874802800d01fa18240a6804919590256004809500120d6403f80910dae008410781b5093203640508a2681b31cb447588e917622cd479e804a812300ec51b89f90be6022e3978c3911d623c4474820103f2230c46a8b3500c901fe1858399004200241078bdf036a089c266800f0da2078c159915b0662159c045406d8a26043436b805d016604c43ae82f912062404482890704f2220440e8829111a0fac46a879f1fe6)))) (q (q (ReplayFast.packedGroup 6 0x16dc22685cd0aaa08f40a391c705b601ac1c0404b82f60024000800b001a435c69f853706b2117c47680ad007e114c0988f310936026c4818901120a10fc65588c311aa21640c1868f02ce203c7bf40158532141c42d8878801b0e641858bdf1ad600343cd8331011a04b4746400d97be0acc922809480170004004800b001a08d400a8a750d6629aa00ac00b001200040068bd50076117c00a80270e6223a459a88f111aa23ac5dc8b4514ce39f435b86b51292020404f89ad042a07a40bb8e6501aa1fc443a832305fa141c6988204802b009c39888eb168a2e0c5dc88e90a261acc35f86bd032a2cd4040809f1ac626da006c359001a02b4086842d0032066402e808900c6144c13b400d801a252c53a8a3f14d6112c5268a090be6444c3978c39081a009447588f111d223d40fb820103f22fe45a28bb911aa2f843cf80ab002a399408d4015880a0bfc01581cf0416066c7f9400d801a29245228e7b011627ea006c45f001a1cc44748b350095003600a80490a261cb447588f111d22d1446a8b350e2a1c4c4a482e91fea0032024c091147500560df8e991d42004e39688eb17622ee415788e9166a2d1428986e50dc60ab46b18211041607a404b80d5019a01ea005c0090016004c01380ad021a10b400c803f009202e400a8bde80931c4405e90b2802b35ac00a9245009207c458188a9166a013a024c3990616014200ac39906160acc02481e280272f7c0058399061600246b5801514ea29ac009879703e201463cd804986620d2404640158016485a006c1f708b1002e5ef800100120054086842d00320664098808900c6144c05680b30c8e0e6422f8f310e2240bc4818901017222343e188c3001a2bcc02681d9020a002c42f8542802b00246b586b107320c2c000801514ea28fc5358a4d0e5a1e5c47588f111d207c45d888d517c21e6c1988de3011a04e409f813b07fa0d244f98d3309fe179424785a11e0900561d986b10002117c004801508e606fc39880a311d623c447488f50a262d1446a8b350f3e07dc798804b1fe627bc64980d91a661b947fa81e9004321d406e40159ad60e641858009001a02343cd80e70196082403a9245022e134c238400d8cea0c2c1a4912f008e0cc47e780cb0566037c381844908220052000c00900420004086800d0d861814024803f0dba01540a283ad1516240c480881d1066014402e82fb070a0d7413786ad22aa03e4664405180920004086800d00120084028808900a71b0c0294055804201dc0064051807e1b7404c80630166144c21c8077028a1f441d68a8b1626240c5b5888d195617ec2a180bf0ca1010602080d08093008400680010012181436180771bbe19bc06880b905de006e0a28753169a0e0c155826f1dbd00360008131001a00040868021003600fc36e804900ba083c113814b0ff200d40a240498002006400d803f021a1b74006800900c604d4010875d120622b477186b100a5006e00680010012018c086801b028a012402e838505f6083c113814b194a20d4419881d184601342b380f4809300340108041812a083c0299193044e07b40ac8a9080370084042800d800204c4004800100c602640448513003204d408680b3001a00fc36e8cf31eee22dc35f86bd168a323c0608526801b00040048021021a018c09a801900060514006805d02da010435e86bf0012018c0448003028a01741c282fb0a2602cc442801b01aa0d1c1c540418012018c0448003028a017417d85131ece006e0048099021a018c0448003028a01741c282fb0a26221406a85f50bee051402e83850a261f440598ac1005202d4454887d10c208a4647805907e9003600181450c1640a400d83830e9638041d0839f02d6079c155802d231609bc369800d1516086c48081b31066052c1b0401b8012026403181350032022400187531a161ac40b4801b028a02e40b182ef0a261f4405783e51ece17dc2fa82b1003a16947118211104e20ac425884f11aa01b42ce401b8482144c3e88145015e3d9c2fb8029115220f4741829d003500a62fa85f7028a2cd45508d63013e082c00e87fd0c723f7200dc24102d20c5c0f881c904061d1428287f1009a358404982108007182c01480030436086413f802d001a0e740ad8285102e1abc0f681468003000401080511db601dc30286c3001202541078053044e45540c08b9e80030004010804100a100060008a4d001228fc517872d11d62d144788c030042014402a8a7108723ce44748be124260cf40ce844b0c0a1b0c47a879f1176252c00d83fd22aa0dd42ee846708d61a9c053811d0a061b4c76d833b121e38541c185fd07b608bc033401b80021cb4475802100a2015430286c31772006c31e81f10092085c5048c3d00ee287202ac04100a901b628284c50e390156004872d11ea1e7c03b8ddf0cde27cc0d28e2480a3015421e805080a701e404a40518002015450e800914d628fc51780510e5a23a4550886901f6355c18088f1180623ac419894b041e089c2ac8553029610bc2b3835f06ca406c80489db03d60b0c28181010429014650e8009046629ac51f8a2f0e5a23ac5a2894b089629341ba872d11d22a8418081f300a6177439688eb168a0144634816105aa1f1a030c3011b4e06841ea4055801200041198a3f004201b402a808500c101565358a2f0e5a) (q (ReplayFast.packedGroup 6 0x1cbc4748b35013e2a8429b8a89006e285a005c003006a001a001c003001a04340048a6b149a28fc39688f50f3e23a45f08aa111d62d14225800b03ee24b435f86bd143a252c21e8ff303e60424087811f0fce1f2c0c78347128a035c63e400b800e00345358003001604340048a4d147e1cb447a879f11d22a8447888d511d62d14000845f143a04344a5843d1fe60c040d080330d7a098a005c10d0012293451f872d11ea1e7c4748be1154223ac5a28bb108961a24041800a802707a4022805f0041002e50e810d129610f47f9830100c206846d381a30089000e0048007001a29ac5268a3f000629c42f8810d04aa002c504400d8026003400d80890012018c28980190002117c0a28a8b120e1e7c48288d5120620a440283ad016602bc63087c30bd6127c0eb85f10bea042412b87a50fce010c00e828b05de324c30c824e803b0ba46f68173031d006e0098089001a1b8c372801b1206022400480630a26006441480af0f8617ac2fb801c8037006400386e50dc6358c0f482110dba00fc30586d30012018c28980b30002117c00f824105de0344012801b02d21ac4014887d119e00847fa8d32805302bc0a28aa1061e236c2f5801d8bea007200fc145075a144c059801f115221f441e87f10a263fcc1f4826100be103430f85270c4e17dc12b80cd0405007e057802911b5004e476800d0012004c51b8a4519522c8437286e3142a45ec6b18de1042201f43ff893b0e5a23ac47a8b450f3e007c7f98260803f1cb44748aa111e223544758b450a2600f402d8d330602355c423801583ae08c2009c00d0012004c518872f166e283c1d686e50e5e23a4550803107e5004e5908009037e358c37186e5042207a400a872f11d623a45dc801f0a26004c0ca83e8803f007c5064025952200b40398b4c802b00946b1800108be1cb447a879f11e223544758b4517621b9437181e910ea08443f88009037e10f45f68ff3186a031c206805b0282187c2fb8014804b358c1088009141a06fc39788eb11d2007e55083010b0e21a40ba8846801b007c05980190112012c006805d0056240c4148cab00a200fc2f8802480a3000c003402b80ba00240318019000e1a240598003005600fa022c21503d2043c1f4840d1dc500ae2f889490a26027c18981e90416014445b88d11c2a00ac46d887d103239940224051842a212410585f10a262ec47b18847010e00ac20283ef0c3e12e424e404b803e001c36e8003007d00f626184c5191d007e00f88ec8077079c26a40258dda38541bb401f800e1b74006801f004a000c53240258e5a23a459a86e50dc61b740018a47127e3a8c289872d1ac6004c47581e907d22ee40ca401f8012000c51c400d800e002e1cc830b17be342c365815b00fe205c034400780020024005800d000e02b40868019028a0eb4058902e800f007c53a8a3f14d6287435985f30076001c3bb8a09070a444c61c80251d8d001e18b8a6b14ea14dc22f9113000e1cbc43883fd11e213fc46a8dc307f219d44f9403b94ea117c36981a90db2008c4f98a6b14ea17cc359894b22261cbc61c8405081a23c447488d503ea00ec6994023889e008a01dc507069e21d2011c23d089a2a2200fc8ab143245dc39688e9166a378463685a1151100360058009001a007c0868a7514d6112c3bb82c6803f007c031842d0332022402e81451516144c8b7401f915628ec5028a1922ee1cb41c28b8b11d623a45dc8833166a0934545400d8016000422f8009062e0034086894b14ea28fc535844b143a1acc2f9872d0f2e0b1c47588f111d20c1c5d888c311aa449435c8405069e1fbc43a80150a0e1b6413a4015864e34cc1768202801b002c004800d00c610b40cc8089028a144c5458903015e1f0a006c00b001a08d4004803b037e1cb447588e911ea2d1459a80810f3e027c6b181e9002a299c8bd8f30802b1acc1f491771fe500360058009062e22ac4a18a3b14ce292450c91770e5a144c47588f111d223d45c58b4511aa2cd4040830f0f3e16941de82150fe23fcc130805f081a3fd404781408017000422f8009001614dc00f810d14ea28fc53586b30be600345048fc70e5e444c4f988f1081a013c46a88bb035229c4389864b04ba0052006c01f001614dc000845f00120c5c006800794e206a453a8a6b0be61acc086872f1872444c00388eb11e207345d888d51176015c1fc864b04ba080c12f8298803f000400580090096007c0119217004d008e00480010016012c00f835908be008c056803f007a01260378900807b02b401f845321ae14dc3ae8c8b013e0542011c049004634445364023a1ae34fc0118a650e6236845da8b3b11d623c422882971186235445d880f0d1e059c7bf864c80472c8486b875d013e0edc6d08eef112a103422c401f8ac60d6422f844f009e0144013803b17aa1cbc47588f111d22ec45dc88d5100e2cd402a8a6713de1afc35e82ef03fe3ee41278221007a008c3698d3109fe123c1fe86231fc217dc2fa801e8047299c33390e30cd2188c07281550045015636b86b30d6a3cc404f842b076e1c6c44a845880a301440568019220602e2028c72f009223ac47888e917622ee446a8b3500a2299c50289ef21ea0abc7e381ff1dba101439085f7003e0c7a028c8c30dae1a9438a82ed08560ab4032404f889e158c54481c30cea) (ReplayFast.packedGroup 5 0x113c301804f03ca091a003c00300020024005810d00c602240988007028a02bc00680ad00061814361810d0012018c00087530706003c700805d01a22b0433d804d0dd6116c2be8047025606140c081430a82089a007c50b083e00ea006c51301663cc400689031202241c02e88291cda0fac3cf886903e6042c084804d0452071c3f282590171001e001807702620024031810d0166000c056800d000e0172006cf31120e1e7c289890107d6240c414881d05f231446278c2d114a09e43e18e65021208a411f85f90fca1ffc00e81bd1a4e08c2005c0030002002c006800f0e6223ac4748bb915420054336867b0bfd005650e81a70dd63904504400f9642000c0058bf517da1b4c2d086050d861aa4353875303ce0a9c01c8074801b000c03b800b8006000422f8009001610f4006894b14ea28fc2258a4d143a1cc418088eb11e223a447a906b11b609e45a283eb11aa2a845f0879f1fe621a46ab81f30342042400a822f047608a43f487fb04b600746498230801b2c845fa8009087a028c59d90d70dae1b8c372800d0cda180c4a18a4914320744289873101b20c041b588eb11d223d410888db02d220cc550879f0fbe203c13088691aae00bc02f81d704e5002e00180090016252c53a844b149a1cc447888e911762a845f0800f035229c42fc8ccb0c9a2c6409980c3000e02746288a08801f0024005873111d62ee45a2844b001d005636d8083066a082c11d885b02120fb42a1400f800600043368009147e331400a800716f21d2c50480d302b607040c480c517c638cc293400b8016485a003c30b0732003c5ef837b102e001c7be400b8002000c33686030016191c004800d11d900563a991e705e9003674c86d70dc61b947508a490766095417c873101b223ac47488f504162ee4550879f0ffa39944528c2d025e0052005c30b073207440078bdf170a459440b80078d9a2e6c8708017095e06ca001c00d0032043400080030ac6001c098800b028a006c01f8e4d120620a4655886917a203ec00f401b815e051408680210eba31844818221105226d400d40218da6008c0204013841e153a006c00b001a28745358001000e000c39788e9154223c445d856310d2355c07d82210026006c5388bcf003f10bc1078550803714ac00d86f70899004e00080070006002439788e91542002c0068a1d1aae08844348301087a29ac51f894b11ea1e7c47888d511d620cc5dc8bb108be1b4c6d3801b14e217c411686df041e089c0a58c3505023b8c581801303220a6c08383890151004e10a80130fe20e34805401b889e3a9a006c00b0002000c39788e9166a10f45f685a11676))) (q (ReplayFast.packedGroup 3 0x2cec3df40098026002c7ad80010006001c006800f0c0a1b0c2b180090cf6099c3a986eb0c7a0e0c6ac812b03e2105422d8185002a036c00b872f11d22d2c59a8e4d1411005e51c8a0319da275200ac0470579004e001800700a60032007c563089e004a006c00b087a001c00180010012003400a800f19aa252c51f8a7514e2287450485f900e21cba00ac43d19aa47e2007c0010006001c10b81c70cf6158c004820f044e0ad46bd915b1b6209aa006c5630cda113c30185ca8017000c03b800b000e00040068a7514e206a42fc8b33085e158c009400da42e002e00080070ac6000c336813d0b9a107c0a3905d0cda) (q (ReplayFast.packedGroup 2 0xbe473f80b90cf60034361875d0dd61d4c48181f1070636da007c009021a002c01f86dd0262000c000800f0d861d745ef8903028a069c414814f0cf602e2007c009001600fc098810d000e003601380ad00923cc2005c007001e0002004c00b000e000421e800f00263d6c004800d14e22a944f9400d814a) (ReplayFast.packedGroup 0 0x1400080b700220006004810d000e000c0008131001600fc36e800f00ba)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h45 h48 h52 h56 h58 h59 h61 h62 h64 h91 h105 h110 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115874 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3508,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z4056,Z863,Z863⟩,Z1696,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z302 71),Z3710,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1041,Z1839,(R Z2695 u120 120)⟩,⟨⟨(R u27 Z480 27),Z3882,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1229 27) 57),(R u56 Z2014 56),(R Z2853 u120 120)⟩,⟨⟨(R u70 Z667 70),Z3970,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1480 u125 125),Z2269,(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3569,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z4103,Z898,Z898⟩,Z1733,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3754,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1077 6),Z1880,Z2738⟩,⟨⟨Z538,Z3908,Z538,Z538⟩,(R Z1294 u58 58),Z2135,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z714 71),Z3994,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 Z1526 126),Z2382,Z3341⟩⟩,⟨⟨⟨Z162,Z3616,Z162,Z162⟩,⟨Z951,(R Z4123 u45 45),Z951,Z951⟩,Z1769,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z411 65),Z3801,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1120 7),(R u6 Z1923 6),(R Z2778 u62 62)⟩,⟨⟨Z574,Z3928,Z574,Z574⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2193 u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z778,Z4014,Z778,Z778⟩,(R u27 Z1553 27),Z2421,Z3403⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3652,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z996,(R Z4144 u48 48),Z996,Z996⟩,Z1800,(R Z2641 u123 123)⟩,⟨⟨Z451,Z3839,Z451,Z451⟩,(R u71 Z1156 71),(R u7 Z1971 7),(R u56 Z2813 56)⟩,⟨⟨Z625,Z3952,Z625,Z625⟩,(R Z1452 u61 61),Z2253,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z826 65),Z4036,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1640,Z2481,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3514,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z4062,Z873,Z873⟩,Z1705,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z310 71),Z3716,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1051 u69 69),Z1844,Z2700⟩,⟨⟨(R u27 Z490 27),Z3895,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1235 57),Z2042,(R Z2857 u120 120)⟩,⟨⟨(R Z682 u110 110),Z3978,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u32 Z1484 32),Z2273,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3575,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z907 27),Z4107,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1743,Z2568⟩,⟨⟨(R u1 Z373 1),Z3775,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),Z1892,(R Z2748 u125 125)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3916,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1301,(R (R Z2143 u44 44) u58 58),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),(R Z3998 u45 45),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1536 32),(R (R Z2406 u45 45) u48 48),Z3372⟩⟩,⟨⟨⟨Z188,Z3623,Z188,Z188⟩,⟨(R (R Z973 u28 28) u52 52),Z4127,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1775,Z2613⟩,⟨⟨Z425,Z3816,Z425,Z425⟩,(R u7 Z1127 7),(R u70 Z1935 70),(R u126 Z2787 126)⟩,⟨⟨Z579,Z3934,Z579,Z579⟩,Z1415,Z2201,(R Z3104 u122 122)⟩,⟨⟨(R Z791 u96 96),Z4020,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R Z1582 u91 91) u96 96),Z2427,Z3413⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3661,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z4150,Z1001,Z1001⟩,(R Z1821 u44 44),(R Z2646 u123 123)⟩,⟨⟨Z459,Z3858,Z459,Z459⟩,(R u56 (R u32 Z1172 32) 56),(R u7 Z1978 7),Z2818⟩,⟨⟨Z633,Z3958,Z633,Z633⟩,Z1456,Z2257,Z3246⟩,⟨⟨(R u65 Z834 65),(R Z4040 u48 48),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1653 1),(R Z2485 u110 110),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,(R Z4081 u45 45),Z880,Z880⟩,Z1720,(R u121 Z2531 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3722,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1057,Z1848,(R Z2724 u61 61)⟩,⟨⟨Z507,Z3900,Z507,Z507⟩,(R u121 Z1260 121),(R Z2062 u120 120),(R u56 Z2875 56)⟩,⟨⟨(R u7 Z694 7),Z3982,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1493 32),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3589,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z4113,Z921,Z921⟩,Z1748,Z2574⟩,⟨⟨(R u1 Z383 1),Z3782,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1100 70),(R Z1902 u69 69),Z2753⟩,⟨⟨Z559,Z3920,Z559,Z559⟩,(R Z1317 u122 122),(R (R Z2167 u105 105) u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4002,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 (R u27 Z1540 27) 32),Z2412,Z3378⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3635,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,(R Z4133 u45 45),Z979,Z979⟩,Z1784,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z434,Z3827,Z434,Z434⟩,(R u71 Z1142 71),(R u70 Z1947 70),(R Z2802 u120 120)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3942,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1422 u91 91) u96 96),(R Z2218 u105 105),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z800 1),(R Z4024 u48 48),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1589 32),Z2434,Z3422⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3670,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4157,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1827,Z2681⟩,⟨⟨Z468,Z3862,Z468,Z468⟩,Z1190,(R u71 Z1994 71),Z2832⟩,⟨⟨(R u6 Z644 6),(R Z3962 u45 45),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1462,Z2261,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z845,Z4045,Z845,Z845⟩,(R u65 Z1670 65),(R u57 Z2490 57),Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3563,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z4085,Z889,Z889⟩,Z1725,Z2548⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3745,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1069 6),Z1852,Z2729⟩,⟨⟨Z527,Z3904,Z527,Z527⟩,Z1286,(R u57 Z2078 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3988,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u126 Z1514 126),(R (R Z2328 u105 105) u125 125),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3602,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z4117,Z937,Z937⟩,Z1754,Z2583⟩,⟨⟨(R u65 Z399 65),Z3787,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,(R u6 Z1915 6),Z2759⟩,⟨⟨Z565,(R Z3924 u48 48),Z565,Z565⟩,(R Z1321 u122 122),Z2183,Z3096⟩,⟨⟨(R u32 Z745 32),Z4006,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u27 Z1546 27),Z2416,Z3385⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3644,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z987,(R Z4139 u45 45),Z987,Z987⟩,Z1795,Z2626⟩,⟨⟨Z443,Z3832,Z443,Z443⟩,(R u71 Z1150 71),(R u7 Z1962 7),(R u56 Z2809 56)⟩,⟨⟨Z613,Z3946,Z613,Z613⟩,Z1428,(R (R Z2222 u105 105) u123 123),Z3231⟩,⟨⟨(R u1 Z809 1),Z4029,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2469,Z3434⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3691,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1034,Z1831,Z2688⟩,⟨⟨Z473,Z3868,Z473,Z473⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2002 71),Z2846⟩,⟨⟨(R u6 Z651 6),Z3966,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1476 u125 125),Z2265,(R u126 Z3291 126)⟩,⟨⟨Z854,Z4052,Z854,Z854⟩,(R u65 Z1682 65),(R u57 Z2499 57),Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3509,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z4057,Z866,Z866⟩,Z1699,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z303 71),Z3712,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1043,Z1840,(R Z2696 u120 120)⟩,⟨⟨Z481,Z3883,Z481,Z481⟩,(R u57 (R u27 Z1231 27) 57),(R u56 Z2017 56),(R Z2854 u120 120)⟩,⟨⟨(R u70 Z670 70),Z3973,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,Z2270,Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3570,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z900 27),(R Z4104 u45 45),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1736,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3756,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1086 70),Z1883,Z2739⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3911,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2138 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z717 71),Z3995,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1528 u96 96),Z2399,Z3351⟩⟩,⟨⟨⟨Z163,Z3617,Z163,Z163⟩,⟨Z952,(R Z4124 u48 48),Z952,Z952⟩,Z1772,(R Z2592 u122 122)⟩,⟨⟨(R Z417 u105 105),Z3803,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1122 7),(R u6 Z1924 6),(R u126 Z2784 126)⟩,⟨⟨Z575,Z3929,Z575,Z575⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2194 u44 44) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z786 u96 96),Z4015,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1575,Z2422,Z3408⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3656,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,(R Z4146 u48 48),Z998,Z998⟩,Z1803,(R Z2642 u123 123)⟩,⟨⟨Z453,Z3840,Z453,Z453⟩,Z1158,(R u7 Z1973 7),(R u56 Z2814 56)⟩,⟨⟨(R Z627 u69 69),Z3955,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),Z2254,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4037,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1644 1),(R Z2482 u110 110),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z4078,Z875,Z875⟩,Z1707,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z311 71),Z3718,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1053 u69 69),Z1845,Z2713⟩,⟨⟨(R u27 Z493 27),Z3897,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u121 Z1249 121),Z2048,(R u56 Z2862 56)⟩,⟨⟨Z686,Z3979,Z686,Z686⟩,Z1486,Z2274,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3577,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z4108,Z911,Z911⟩,Z1744,Z2570⟩,⟨⟨(R u1 Z376 1),Z3776,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1095 70),Z1895,(R Z2750 u125 125)⟩,⟨⟨Z555,Z3917,Z555,Z555⟩,Z1303,Z2158,Z3052⟩,⟨⟨(R u71 Z726 71),(R Z3999 u48 48),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1537 32),Z2409,Z3373⟩⟩,⟨⟨⟨Z189,Z3629,Z189,Z189⟩,⟨(R (R Z975 u28 28) u52 52),Z4129,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1777,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z428,Z3823,Z428,Z428⟩,(R u7 Z1129 7),(R u70 Z1938 70),(R u126 Z2788 126)⟩,⟨⟨Z580,Z3937,Z580,Z580⟩,Z1416,Z2203,(R u126 Z3199 126)⟩,⟨⟨Z792,Z4021,Z792,Z792⟩,(R (R Z1583 u91 91) u96 96),Z2430,Z3415⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3663,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,Z4152,Z1002,Z1002⟩,(R (R Z1823 u44 44) u52 52),Z2675⟩,⟨⟨Z460,Z3859,Z460,Z460⟩,(R u56 Z1176 56),(R u71 Z1988 71),Z2819⟩,⟨⟨(R u6 Z635 6),Z3959,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,Z2258,Z3247⟩,⟨⟨(R u65 Z835 65),Z4041,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1655 1),Z2486,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3522,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z4082 u48 48),Z882,Z882⟩,Z1721,(R u121 Z2532 121)⟩,⟨⟨Z315,Z3724,Z315,Z315⟩,(R u6 Z1060 6),Z1849,(R Z2725 u61 61)⟩,⟨⟨(R Z521 u91 91),Z3901,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u121 Z1261 121),(R u57 Z2067 57),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z695 7),Z3983,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1506 u62 62),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3591,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,(R Z4114 u45 45),Z925,Z925⟩,Z1749,Z2577⟩,⟨⟨(R u1 Z386 1),Z3783,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1102 70),Z1905,(R u56 Z2754 56)⟩,⟨⟨Z561,(R Z3921 u45 45),Z561,Z561⟩,(R Z1318 u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z732 71),Z4003,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 (R u27 Z1541 27) 32),Z2413,Z3380⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3639,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z980,(R Z4134 u45 45),Z980,Z980⟩,Z1786,Z2621⟩,⟨⟨Z437,Z3828,Z437,Z437⟩,(R u71 Z1144 71),(R u70 Z1950 70),Z2806⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3943,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2219 u105 105) u123 123),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z804 1),Z4025,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1601 32),Z2466,Z3425⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3675,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4159,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1828,Z2682⟩,⟨⟨Z469,Z3863,Z469,Z469⟩,(R (R Z1213 u96 96) u120 120),(R u71 Z1997 71),Z2843⟩,⟨⟨(R u6 Z647 6),(R Z3963 u48 48),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1466,Z2262,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z847,Z4047,Z847,Z847⟩,(R u65 Z1673 65),(R u57 Z2493 57),Z3491⟩⟩⟩,⟨⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z892,Z4087,Z892,Z892⟩,Z1727,Z2551⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3746,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1073 6),(R (R Z1874 u5 5) u45 45),Z2732⟩,⟨⟨Z528,Z3905,Z528,Z528⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2080 57),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z703 7),Z3991,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u126 Z1516 126),(R (R (R Z2352 u45 45) u48 48) u62 62),Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z945 u91 91),Z4118,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1760,Z2586⟩,⟨⟨(R u65 Z402 65),Z3789,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1113 7),(R u6 Z1918 6),Z2760⟩,⟨⟨Z567,Z3925,Z567,Z567⟩,(R u27 Z1334 27),Z2185,Z3097⟩,⟨⟨(R u32 Z751 32),Z4009,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u27 Z1547 27),Z2418,Z3386⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3645,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,(R Z4140 u48 48),Z990,Z990⟩,Z1797,Z2630⟩,⟨⟨Z446,Z3833,Z446,Z446⟩,(R u71 Z1152 71),(R u7 Z1965 7),(R u56 Z2810 56)⟩,⟨⟨Z616,Z3947,Z616,Z616⟩,Z1449,Z2250,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z814,Z4031,Z814,Z814⟩,(R (R u32 Z1611 32) u64 64),Z2470,Z3437⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3696,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1035,Z1833,Z2689⟩,⟨⟨Z474,Z3875,Z474,Z474⟩,(R u57 Z1223 57),(R u71 Z2003 71),Z2847⟩,⟨⟨(R u6 Z653 6),Z3967,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1477 u125 125),Z2266,(R u126 Z3293 126)⟩,⟨⟨Z856,Z4053,Z856,Z856⟩,(R Z1687 u105 105),(R u57 Z2502 57),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3510,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z4058,Z868,Z868⟩,Z1701,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z308 71),Z3713,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1045,Z1841,(R Z2698 u120 120)⟩,⟨⟨(R u27 Z484 27),Z3884,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u56 Z2023 56),(R Z2855 u120 120)⟩,⟨⟨(R u70 Z673 70),Z3974,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1482 32),Z2271,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3572,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z903 27),(R Z4105 u48 48),(R u27 Z903 27),(R u27 Z903 27)⟩,Z1741,(R Z2566 u58 58)⟩,⟨⟨Z368,Z3757,Z368,Z368⟩,(R u70 Z1089 70),Z1886,Z2745⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3912,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1296,(R (R Z2140 u44 44) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z720 71),Z3996,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1534,Z2401,Z3352⟩⟩,⟨⟨⟨Z164,Z3619,Z164,Z164⟩,⟨Z954,Z4125,Z954,Z954⟩,Z1773,(R Z2593 u122 122)⟩,⟨⟨Z421,Z3805,Z421,Z421⟩,(R u7 Z1124 7),(R u6 Z1925 6),Z2785⟩,⟨⟨Z577,Z3930,Z577,Z577⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2195 u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z789 u96 96),Z4016,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1576,Z2424,Z3410⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3658,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z4147,Z999,Z999⟩,Z1812,(R Z2644 u123 123)⟩,⟨⟨Z454,Z3841,Z454,Z454⟩,Z1163,(R u7 Z1976 7),(R u56 Z2815 56)⟩,⟨⟨(R Z628 u69 69),Z3956,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u61 61),Z2255,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4038,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1647 1),(R Z2483 u110 110),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z4079,Z876,Z876⟩,Z1710,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z312 71),Z3719,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1054 u69 69),Z1846,(R Z2721 u61 61)⟩,⟨⟨Z496,Z3898,Z496,Z496⟩,(R u121 Z1251 121),(R Z2060 u120 120),(R u56 Z2863 56)⟩,⟨⟨(R u7 Z688 7),Z3980,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,Z2275,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3578,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z913 27),Z4110,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1745,Z2571⟩,⟨⟨(R u1 Z377 1),Z3778,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1097 70),(R Z1900 u69 69),(R Z2751 u125 125)⟩,⟨⟨Z556,Z3918,Z556,Z556⟩,Z1307,(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),(R Z4000 u48 48),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1538 32),Z2410,Z3375⟩⟩,⟨⟨⟨Z190,Z3632,Z190,Z190⟩,⟨(R (R Z976 u28 28) u52 52),Z4131,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1778,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z431,Z3825,Z431,Z431⟩,(R u7 Z1130 7),(R u70 Z1941 70),(R u126 Z2796 126)⟩,⟨⟨Z583,Z3938,Z583,Z583⟩,Z1417,Z2214,(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z795 1),Z4022,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1584 u96 96),Z2432,Z3417⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3665,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,Z4153,Z1003,Z1003⟩,(R (R Z1824 u44 44) u52 52),Z2676⟩,⟨⟨Z463,Z3860,Z463,Z463⟩,(R u56 (R u32 Z1178 32) 56),(R u71 Z1991 71),Z2823⟩,⟨⟨(R u6 Z638 6),Z3960,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1459,Z2259,Z3257⟩,⟨⟨(R u65 Z837 65),Z4042,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1656 1),(R Z2487 u110 110),Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z4083,Z884,Z884⟩,Z1722,Z2537⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3742,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1063 6),Z1850,(R Z2726 u61 61)⟩,⟨⟨(R Z525 u91 91),Z3902,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1263 u91 91),(R u57 Z2072 57),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3984,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1512,(R (R Z2326 u110 110) u125 125),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3593,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,(R Z4115 u48 48),Z928,Z928⟩,Z1751,Z2579⟩,⟨⟨Z391,Z3784,Z391,Z391⟩,(R u70 Z1103 70),(R u6 Z1909 6),(R u56 Z2756 56)⟩,⟨⟨Z562,(R Z3922 u45 45),Z562,Z562⟩,(R Z1319 u122 122),(R (R Z2169 u110 110) u122 122),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z735,Z4004,Z735,Z735⟩,(R u32 Z1543 32),Z2414,Z3382⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3641,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z985,(R Z4135 u45 45),Z985,Z985⟩,Z1789,Z2623⟩,⟨⟨Z440,Z3829,Z440,Z440⟩,(R u71 Z1146 71),(R Z1952 u110 110),(R u56 Z2807 56)⟩,⟨⟨Z609,Z3944,Z609,Z609⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2220 u105 105) u123 123),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨(R u1 Z806 1),Z4026,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R Z1608 u28 28) 32),Z2467,Z3432⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3689,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1028 u5 5),Z4161,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1829,Z2683⟩,⟨⟨Z471,Z3864,Z471,Z471⟩,(R (R Z1215 u96 96) u120 120),(R u71 Z1999 71),Z2844⟩,⟨⟨(R u6 Z648 6),(R Z3964 u48 48),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,Z2263,(R Z3261 u125 125)⟩,⟨⟨Z849,Z4049,Z849,Z849⟩,(R u65 Z1676 65),(R u57 Z2496 57),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3566,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z4089,Z894,Z894⟩,Z1730,Z2560⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3749,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1074 6),(R (R Z1876 u5 5) u45 45),Z2733⟩,⟨⟨Z529,Z3906,Z529,Z529⟩,(R (R Z1292 u28 28) u58 58),Z2117,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3992,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u126 Z1517 126),(R (R (R Z2353 u45 45) u48 48) u62 62),Z3337⟩⟩,⟨⟨⟨Z141,Z3614,Z141,Z141⟩,⟨(R Z949 u91 91),Z4120,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1763,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z405 65),Z3791,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),(R u6 Z1920 6),(R u56 Z2765 56)⟩,⟨⟨Z568,Z3926,Z568,Z568⟩,(R u27 Z1336 27),Z2188,Z3098⟩,⟨⟨(R Z761 u48 48),Z4010,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1549,Z2419,Z3388⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3649,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z993,(R Z4141 u48 48),Z993,Z993⟩,Z1798,Z2632⟩,⟨⟨Z448,Z3835,Z448,Z448⟩,(R u71 Z1153 71),(R u7 Z1967 7),(R u56 Z2811 56)⟩,⟨⟨Z619,Z3948,Z619,Z619⟩,(R Z1450 u61 61),Z2251,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4032,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2471,Z3441⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3707,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1037,Z1834,Z2693⟩,⟨⟨(R u27 Z477 27),Z3880,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1225 57),(R u71 Z2004 71),Z2849⟩,⟨⟨(R u70 Z661 70),Z3968,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),Z2267,Z3296⟩,⟨⟨Z858,(R Z4054 u45 45),Z858,Z858⟩,Z1693,(R u57 Z2503 57),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z870,Z4060,Z870,Z870⟩,Z1704,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z309 71),Z3715,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1048,Z1842,(R Z2699 u120 120)⟩,⟨⟨(R u27 Z486 27),Z3886,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 Z1234 57),(R Z2033 u48 48),(R Z2856 u120 120)⟩,⟨⟨(R u70 Z676 70),Z3977,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1483 32),Z2272,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3574,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z4106,Z905,Z905⟩,Z1742,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3763,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1091 70),Z1889,(R Z2747 u125 125)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3915,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1297,(R (R Z2141 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z721 71),(R Z3997 u45 45),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 (R u27 Z1535 27) 32),(R (R Z2404 u45 45) u48 48),Z3353⟩⟩,⟨⟨⟨Z187,Z3620,Z187,Z187⟩,⟨Z963,Z4126,Z963,Z963⟩,Z1774,Z2594⟩,⟨⟨Z424,Z3806,Z424,Z424⟩,(R u7 Z1126 7),Z1926,Z2786⟩,⟨⟨Z578,Z3933,Z578,Z578⟩,(R (R u27 Z1348 27) u59 59),(R Z2196 u59 59),(R Z3103 u123 123)⟩,⟨⟨(R Z790 u96 96),Z4018,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R Z1581 u91 91) u96 96),Z2425,Z3412⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3660,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z4148,Z1000,Z1000⟩,(R (R Z1820 u44 44) u52 52),(R Z2645 u123 123)⟩,⟨⟨Z457,Z3854,Z457,Z457⟩,(R u56 Z1170 56),(R u7 Z1977 7),Z2817⟩,⟨⟨(R Z631 u69 69),Z3957,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1455,Z2256,Z3245⟩,⟨⟨(R u65 Z832 65),(R Z4039 u45 45),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1649 1),(R Z2484 u110 110),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z4080,Z878,Z878⟩,Z1715,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z313 71),Z3721,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1055 u69 69),Z1847,(R Z2722 u61 61)⟩,⟨⟨Z504,Z3899,Z504,Z504⟩,(R u121 Z1252 121),(R Z2061 u120 120),(R u56 Z2869 56)⟩,⟨⟨(R u7 Z691 7),Z3981,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1492 32),Z2317,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3579,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z916 27),Z4112,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1746,Z2573⟩,⟨⟨(R u1 Z379 1),Z3780,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),(R Z1901 u69 69),(R Z2752 u125 125)⟩,⟨⟨Z557,Z3919,Z557,Z557⟩,Z1312,(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4001,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 (R u27 Z1539 27) 32),Z2411,Z3376⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3633,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z977 u28 28) u52 52),(R (R Z4132 u45 45) u48 48),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1780,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z433,Z3826,Z433,Z433⟩,(R u71 Z1139 71),(R u70 Z1944 70),(R u126 Z2797 126)⟩,⟨⟨Z586,Z3940,Z586,Z586⟩,Z1421,(R (R Z2217 u105 105) u123 123),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z798 1),(R Z4023 u45 45),(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1585 u91 91) u96 96),Z2433,Z3420⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3668,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z4155,Z1004,Z1004⟩,(R (R Z1825 u44 44) u52 52),Z2677⟩,⟨⟨Z466,Z3861,Z466,Z466⟩,(R u56 (R u32 Z1181 32) 56),(R u71 Z1993 71),Z2824⟩,⟨⟨(R u6 Z641 6),(R Z3961 u45 45),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1460,Z2260,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z840,Z4043,Z840,Z840⟩,Z1661,Z2488,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3525,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z4084,Z886,Z886⟩,Z1724,Z2541⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3743,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1065 6),Z1851,Z2727⟩,⟨⟨(R Z526 u91 91),Z3903,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1269,(R u57 Z2074 57),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u7 Z700 7),Z3987,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1513,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z4116,Z931,Z931⟩,Z1752,Z2580⟩,⟨⟨(R u65 Z396 65),Z3786,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,(R u6 Z1912 6),(R u56 Z2757 56)⟩,⟨⟨Z563,(R Z3923 u48 48),Z563,Z563⟩,(R Z1320 u122 122),Z2170,Z3095⟩,⟨⟨Z739,Z4005,Z739,Z739⟩,(R u32 Z1544 32),Z2415,Z3384⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3642,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,(R Z4137 u45 45),Z986,Z986⟩,Z1794,Z2624⟩,⟨⟨Z442,Z3830,Z442,Z442⟩,(R u71 Z1148 71),Z1958,(R u56 Z2808 56)⟩,⟨⟨Z610,Z3945,Z610,Z610⟩,(R (R Z1426 u91 91) u96 96),(R Z2221 u123 123),Z3211⟩,⟨⟨(R u1 Z808 1),Z4027,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2468,Z3433⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3690,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z4166,Z1032,Z1032⟩,Z1830,Z2687⟩,⟨⟨Z472,Z3866,Z472,Z472⟩,Z1216,(R u71 Z2000 71),Z2845⟩,⟨⟨(R u6 Z650 6),Z3965,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1471,Z2264,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z850,Z4051,Z850,Z850⟩,(R u65 Z1679 65),(R u57 Z2497 57),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3568,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z4102,Z896,Z896⟩,Z1731,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3750,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1076 6),(R (R Z1878 u5 5) u45 45),Z2736⟩,⟨⟨Z532,Z3907,Z532,Z532⟩,(R (R Z1293 u28 28) u58 58),Z2126,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z706 7),Z3993,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u126 Z1525 126),(R (R Z2354 u45 45) u62 62),Z3339⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,⟨(R Z950 u91 91),Z4122,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1768,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z408 65),Z3792,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1118 7),(R u6 Z1921 6),(R u56 Z2766 56)⟩,⟨⟨Z569,Z3927,Z569,Z569⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2191 u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z772,Z4013,Z772,Z772⟩,(R u27 Z1552 27),Z2420,Z3390⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3651,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,(R Z4142 u48 48),Z995,Z995⟩,Z1799,Z2636⟩,⟨⟨Z450,Z3837,Z450,Z450⟩,(R u71 Z1155 71),(R u7 Z1968 7),(R u56 Z2812 56)⟩,⟨⟨Z622,Z3951,Z622,Z622⟩,(R Z1451 u61 61),Z2252,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4034,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2480,Z3443⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3708,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1039,Z1837,(R Z2694 u120 120)⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,(R u57 Z1226 57),Z2011,Z2850⟩,⟨⟨(R u70 Z664 70),Z3969,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1479 u125 125),Z2268,(R u126 Z3302 126)⟩,⟨⟨Z860,(R Z4055 u48 48),Z860,Z860⟩,Z1695,(R u57 Z2505 57),Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115874 ok2115874)
