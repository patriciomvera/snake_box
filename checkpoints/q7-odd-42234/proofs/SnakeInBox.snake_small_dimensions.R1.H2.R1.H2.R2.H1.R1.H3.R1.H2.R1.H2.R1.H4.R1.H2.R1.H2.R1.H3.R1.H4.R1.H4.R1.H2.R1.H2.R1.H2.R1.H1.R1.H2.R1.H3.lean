import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (node (lf 8560118009301034107016) (lf 125357211287616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119310502125765) (lf 136904835899561)) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 62127843434569) (lf 140203773485263)) (node (node (lf 1286173) (lf 16912523388) (lf 1286173) (lf 1286173)) (lf 1414164371814563866) (lf 1558297154291458122) (lf 2089087)) (node (node (lf 1351717) (lf 16643981329) (lf 1351717) (lf 1351717)) (lf 9371810785588751483038) (lf 1876069) (lf 3195139))) (node (node (node (lf 188423) (lf 3342661) (lf 188423) (lf 188423)) (node (lf 4094009387) (lf 139651399532616) (lf 4094009387) (lf 4094009387)) (lf 1663051) (lf 1941613)) (node (node (lf 10537345173) (lf 3416479) (lf 10537345173) (lf 10537345173)) (lf 1396149973103861798) (lf 8265082710607389065360) (lf 111225898279995991999184944)) (node (node (lf 8117414157133615939732) (lf 13422362631) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 15101304989) (lf 2105473)) (node (node (lf 25841275035683) (lf 15704719384) (lf 25841275035683) (lf 25841275035683)) (lf 141300197744825) (lf 1612349146718330950) (lf 3260685))) (node (node (node (lf 368657) (lf 3408215) (lf 368657) (lf 368657)) (node (lf 15906349229) (lf 16912449626) (lf 15906349229) (lf 15906349229)) (lf 14027432139) (lf 139104396091621)) (node (node (lf 1253401) (lf 1187845) (lf 1253401) (lf 1253401)) (lf 66524279136297) (lf 1540282755513507910) (lf 1024121)) (node (node (lf 12819095703) (lf 16643981319) (lf 12819095703) (lf 12819095703)) (lf 35738356244527) (lf 52232909938767) (lf 70926889394241)) (node (node (lf 127005338427555) (lf 136350717116456) (lf 127005338427555) (lf 127005338427555)) (lf 5033746499) (lf 57731273498697) (lf 3408153))) (node (node (node (lf 918828892453732484) (lf 3375461) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819226795) (lf 131956831289446) (lf 12819226795) (lf 12819226795)) (lf 7449731147) (lf 69826572574799)) (node (node (lf 7969714099905612644488) (lf 1089622) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953526425) (lf 66526426767385) (lf 136904768684216)) (node (node (lf 106113677893785) (lf 13422362641) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405487) (lf 106390194929471084095471648) (lf 141304224751841)) (node (node (lf 89464347826477860678582308) (lf 105565599039546) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687899719) (lf 62129453998121) (lf 3227943)))) (node (node (node (node (lf 10872733828) (lf 3277119) (lf 10872733828) (lf 10872733828)) (node (lf 102815948431523) (lf 136352327729216) (lf 102815948431523) (lf 102815948431523)) (lf 128107668906183) (lf 136904835670185)) (node (node (lf 663569) (lf 3539313) (lf 663569) (lf 663569)) (lf 8855234388183685070992) (lf 62128917192781) (lf 8855513644349823500462)) (node (node (lf 4093911069) (lf 1105937) (lf 4093911069) (lf 4093911069)) (lf 104466222637210) (lf 1558297154224209946) (lf 1720445434923302974)) (node (node (lf 95119098552483) (lf 17046683665) (lf 95119098552483) (lf 95119098552483)) (lf 35738356162593) (lf 130307766132933) (lf 3326211))) (node (node (node (lf 1237127) (lf 3408201) (lf 1237127) (lf 1237127)) (node (lf 4094009381) (lf 15435874390) (lf 4094009381) (lf 4094009381)) (lf 1486237360290619458) (lf 68727060930637)) (node (node (lf 30238247673875) (lf 3359103) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036613654) (lf 1810649) (lf 111225898279994892218925104)) (node (node (lf 4228128799) (lf 737287) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 16980353181) (lf 70927023841345)) (node (node (lf 56628003282983) (lf 139648178307096) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171361) (lf 1612349146650951718) (lf 3211535))) (node (node (node (lf 630813) (lf 3539287) (lf 630813) (lf 630813)) (node (lf 3288719399) (lf 15705309280) (lf 3288719399) (lf 3288719399)) (lf 14027432133) (lf 139104396091565)) (node (node (lf 48932092846103) (lf 10201636888) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023577) (lf 12617996333166656798742) (lf 8658034777)) (node (node (lf 35736342749209) (lf 17046683655) (lf 35736342749209) (lf 35736342749209)) (lf 35738356211743) (lf 69825364451359) (lf 70926084087873)) (node (node (lf 8486285992611741450374) (lf 105565330604086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530505183301) (lf 62129454243881) (lf 3522841))) (node (node (node (lf 647199) (lf 3359079) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 16108044400) (lf 16040583343) (lf 16040583343)) (lf 14027448523) (lf 13503584176538181550126)) (node (node (lf 7969822190145161560200) (lf 15033475168) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622809) (lf 16711885001) (lf 8389369917)) (node (node (lf 7084274890716363292816) (lf 737297) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691372703) (lf 141302345490653) (lf 141304224555201)) (node (node (lf 89464347826477860678565896) (lf 123157785346106) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 98531217785703672605851654) (lf 128108608659657) (lf 3457321)))) (node (node (node (node (lf 303109) (lf 3440961) (lf 303109) (lf 303109)) (node (lf 129204361715875) (lf 13422510152) (lf 129204361715875) (lf 129204361715875)) (lf 128106595131529) (lf 9150666052579047833768)) (node (node (lf 1712273) (lf 3424633) (lf 1712273) (lf 1712273)) (lf 12416491669) (lf 101553901350691461298487312) (lf 1974385)) (node (node (lf 12684861595) (lf 11274616839) (lf 12684861595) (lf 12684861595)) (lf 35738222026797) (lf 53332555816989) (lf 141304358887615)) (node (node (lf 125905692565667) (lf 102264782405656) (lf 125905692565667) (lf 125905692565667)) (lf 96718788228421268288241696) (lf 129757943210180) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 3539273) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611234469) (lf 16912449622) (lf 11611234469) (lf 11611234469)) (lf 5436448843) (lf 139104396091627)) (node (node (lf 47832447000599) (lf 3473791) (lf 47832447000599) (lf 47832447000599)) (lf 101167352037526) (lf 1810581) (lf 141303419347177)) (node (node (lf 86441664369572614550798358) (lf 15301640199) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 16980123837) (lf 53332690034767) (lf 70927023743073)) (node (node (lf 56628540203047) (lf 109962437656616) (lf 56628540203047) (lf 56628540203047)) (lf 7121298999747529801888) (lf 130857454854342) (lf 3326223))) (node (node (node (lf 1417361) (lf 3318163) (lf 1417361) (lf 1417361)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 15906611405) (lf 9298240007368016167084)) (node (node (lf 84628054252200188107210772) (lf 12214902838) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639129) (lf 66526963769431) (lf 13872528070709319761976)) (node (node (lf 53328528777241) (lf 11274616849) (lf 53328528777241) (lf 53328528777241)) (lf 34638576148511) (lf 140202833862815) (lf 141304359002305)) (node (node (lf 1384489) (lf 123157516910646) (lf 1384489) (lf 1384489)) (lf 125907840344261) (lf 66528037642341) (lf 3490079))) (node (node (node (lf 1695889) (lf 3506535) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 136355548954736) (lf 62125695688745) (lf 62125695688745)) (lf 13893198023) (lf 140203907735783)) (node (node (lf 50029859659795) (lf 15436128358) (lf 50029859659795) (lf 50029859659795)) (lf 136901614182553) (lf 123709622395033) (lf 141304224653501)) (node (node (lf 8265006124671490523280) (lf 15301640209) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911309487) (lf 123709890896033) (lf 141303419248833)) (node (node (lf 128104984289447) (lf 131953878499386) (lf 128104984289447) (lf 128104984289447)) (lf 126457663250566) (lf 132506789404841) (lf 3309867)))) (node (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 1053937981860438178) (lf 15705112648) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560226109437932765320) (lf 130857723322538)) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (lf 12349374612) (lf 123709085556937) (lf 62129856716849)) (node (node (lf 14832378013) (lf 12482723847) (lf 14832378013) (lf 14832378013)) (lf 68723839311901) (lf 68725987057693) (lf 140754603065534)) (node (node (lf 15369314469) (lf 10201284632) (lf 15369314469) (lf 15369314469)) (lf 106115691421881) (lf 1062977070777794724) (lf 3227913))) (node (node (node (lf 6198790635083801870468) (lf 3178833) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12685025453) (lf 15435874394) (lf 12685025453) (lf 12685025453)) (lf 5436448837) (lf 130307900350669)) (node (node (lf 84022336846697872777953286) (lf 1105925) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953558569) (lf 120960776175764) (lf 8892402629997261095088)) (node (node (lf 14966595743) (lf 1916935) (lf 14966595743) (lf 14966595743)) (lf 16980091037) (lf 69825498701911) (lf 70926889590881)) (node (node (lf 100617059377319) (lf 125355600674856) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933327044768) (lf 130857387475110) (lf 3195157))) (node (node (node (lf 1679493) (lf 3473761) (lf 1679493) (lf 1679493)) (node (lf 11879702695) (lf 136354743648356) (lf 11879702695) (lf 11879702695)) (lf 5436465223) (lf 1957999)) (node (node (lf 119307280507029) (lf 12885991488) (lf 119307280507029) (lf 119307280507029)) (lf 136902151184567) (lf 66526426882073) (lf 136904835801273)) (node (node (lf 87046200935750735069642768) (lf 12482723857) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216672815) (lf 70925010329693) (lf 141304358904033)) (node (node (lf 57727649128487) (lf 131953610063926) (lf 57727649128487) (lf 57727649128487)) (lf 1630279) (lf 66527500738601) (lf 3277089))) (node (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 139654620758136) (lf 62126769446957) (lf 62126769446957)) (lf 16040714439) (lf 140203907735727)) (node (node (lf 10404368998033204142098) (lf 16107217008) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414164371881812010) (lf 52233044189259) (lf 140754468831420)) (node (node (lf 11208532131) (lf 1916945) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 9445746397716005191840) (lf 9482770504547611443392)) (node (node (lf 8560118009301034123428) (lf 109964048269376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 99135164195684672269221896) (lf 136905372803301) (lf 3424567))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440955) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1400875) (lf 126456722931776) (lf 1400875) (lf 1400875)) (lf 128106595147973) (lf 128108474212521)) (node (node (lf 139273) (lf 3457393) (lf 139273) (lf 139273)) (lf 132504104607917) (lf 62128917192783) (lf 140203773485231)) (node (node (lf 2214830107) (lf 17046683653) (lf 2214830107) (lf 2214830107)) (lf 105016045559979) (lf 1558297154291458074) (lf 69826438225983)) (node (node (lf 55528088969251) (lf 16644186232) (lf 55528088969251) (lf 55528088969251)) (lf 9371810785588483047582) (lf 7315693605) (lf 3219847))) (node (node (node (lf 319495) (lf 3162439) (lf 319495) (lf 319495)) (node (lf 3288703013) (lf 737366) (lf 3288703013) (lf 3288703013)) (lf 50033081278531) (lf 68727060930661)) (node (node (lf 1253525) (lf 3441021) (lf 1253525) (lf 1253525)) (lf 1396149973103861782) (lf 8855378520966094717072) (lf 111225344864161882050265136)) (node (node (lf 1302559) (lf 13422878792) (lf 1302559) (lf 1302559)) (lf 12685107373) (lf 139103322218701) (lf 70927023841401)) (node (node (lf 30239321546787) (lf 131951596797976) (lf 30239321546787) (lf 30239321546787)) (lf 106115691323553) (lf 1612349146718330918) (lf 3293453))) (node (node (node (lf 630801) (lf 3424599) (lf 630801) (lf 630801)) (node (lf 8707709976289488486564) (lf 17046683738) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13758980293) (lf 132507057823949)) (node (node (lf 18143619768329) (lf 1089553) (lf 18143619768329) (lf 18143619768329)) (lf 66524279136281) (lf 12617996333166656798742) (lf 991333)) (node (node (lf 14966579351) (lf 16644104312) (lf 14966579351) (lf 14966579351)) (lf 35738356244511) (lf 69825364451415) (lf 70926621089889)) (node (node (lf 127005875298467) (lf 138549740404776) (lf 127005875298467) (lf 127005875298467)) (lf 1450199766641705027) (lf 57731273498665) (lf 3424537))) (node (node (node (lf 253969) (lf 3391845) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (lf 6375989319) (lf 69826572574767)) (node (node (lf 7969822190145161576596) (lf 737285) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16711688377) (lf 15101272265) (lf 1153058409375531192)) (node (node (lf 123705863938201) (lf 13422960712) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405471) (lf 106390194929471083827036192) (lf 141304224751809)) (node (node (lf 89464347790445215167578120) (lf 109963645616186) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 56630687883331) (lf 66527500509225) (lf 3309863)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 138551351017536) (lf 129204227498147) (lf 129204227498147)) (lf 128107132035269) (lf 9150666052579048063176)) (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (lf 8855301943827497320592) (lf 62128917192777) (lf 9372026984762365821102)) (node (node (lf 6241394717) (lf 1187975) (lf 6241394717) (lf 6241394717)) (lf 103366643761306) (lf 1810525) (lf 14093889002892771967038)) (node (node (lf 11342749859) (lf 17046839422) (lf 11342749859) (lf 11342749859)) (lf 35738222010417) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 1368199) (lf 3424585) (lf 1368199) (lf 1368199)) (node (lf 7315234853) (lf 1917014) (lf 7315234853) (lf 7315234853)) (lf 13826097355) (lf 68727060930605)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (lf 101717107859607) (lf 1777861) (lf 141303419363565)) (node (node (lf 2080595991) (lf 1106010) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 1135030266232406172) (lf 70927023808625)) (node (node (lf 56628540153895) (lf 100066832859176) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728441) (lf 131407277777095) (lf 3244303))) (node (node (node (lf 630829) (lf 3391835) (lf 630829) (lf 630829)) (node (lf 4228259887) (lf 131956428636256) (lf 4228259887) (lf 4228259887)) (lf 14832771277) (lf 139104127590605)) (node (node (lf 31338296188937) (lf 11274616837) (lf 31338296188937) (lf 31338296188937)) (lf 66524279021593) (lf 1540282755446259734) (lf 8658034745)) (node (node (lf 53328528793625) (lf 17046757502) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956087) (lf 69825364418639) (lf 141304359002361)) (node (node (lf 8486322021408760414342) (lf 109963377180726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11953832472922519257092) (lf 66527500755017) (lf 3244315))) (node (node (node (lf 9961593105864873607174) (lf 3408231) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1450033) (lf 16644915320) (lf 1450033) (lf 1450033)) (lf 14027448519) (lf 132507192090855)) (node (node (lf 1269787) (lf 15301640197) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 14564270233) (lf 68726792364093)) (node (node (lf 8264866511433774596240) (lf 1187930) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117047) (lf 123710025179345) (lf 141303956250849)) (node (node (lf 92919941079177) (lf 125356808634426) (lf 92919941079177) (lf 92919941079177)) (lf 98531217821735768159698950) (lf 128108608659625) (lf 3506473)))) (node (node (node (node (lf 565253) (lf 3473729) (lf 565253) (lf 565253)) (node (lf 129205167055019) (lf 123158724870216) (lf 129205167055019) (lf 129205167055019)) (lf 128107668971721) (lf 9150666052578913616040)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (lf 12684927125) (lf 114912858317001) (lf 70926084202605)) (node (node (lf 14832345243) (lf 11275395112) (lf 14832345243) (lf 14832345243)) (lf 35738222026781) (lf 68725718605901) (lf 141304358756543)) (node (node (lf 15369281699) (lf 105563317338136) (lf 15369281699) (lf 15369281699)) (lf 96718788228421268288176160) (lf 129757943210148) (lf 3547567))) (node (node (node (lf 79790579942186610048679940) (lf 3162443) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12684992683) (lf 17046683734) (lf 12684992683) (lf 12684992683)) (lf 5167996997) (lf 132507057873101)) (node (node (lf 47830836371475) (lf 3506559) (lf 47830836371475) (lf 47830836371475)) (lf 855785096552431766) (lf 1613973) (lf 132507057856721)) (node (node (lf 10805829787) (lf 15301927012) (lf 10805829787) (lf 10805829787)) (lf 139101174472877) (lf 69825498701915) (lf 70927023743041)) (node (node (lf 88859811120685952352403462) (lf 11274993704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9445602264933595545776) (lf 130857454854310) (lf 3391763))) (node (node (node (lf 1679505) (lf 3375457) (lf 1679505) (lf 1679505)) (node (lf 7449468967) (lf 126459138850916) (lf 7449468967) (lf 7449468967)) (lf 8707854109071898132676) (lf 8855504637150434525356)) (node (node (lf 84628054252196339615170568) (lf 12482723845) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16711622839) (lf 53332287348761) (lf 141303956185305)) (node (node (lf 53330676293661) (lf 11275477032) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705591) (lf 123160269275294) (lf 141304358969585)) (node (node (lf 26940786663461) (lf 125356540198966) (lf 26940786663461) (lf 26940786663461)) (lf 15369576645) (lf 62129454227529) (lf 3522847))) (node (node (node (lf 1302663) (lf 3539303) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 138554572243056) (lf 62126769446959) (lf 62126769446959)) (lf 14966972619) (lf 132507192058063)) (node (node (lf 50031738740763) (lf 1916933) (lf 50031738740763) (lf 50031738740763)) (lf 9150449853405433495704) (lf 136904298930329) (lf 141304224522429)) (node (node (lf 1335331) (lf 15302008932) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 141302345474209) (lf 9482770506747171700960)) (node (node (lf 128104984289445) (lf 136351925076026) (lf 128104984289445) (lf 128104984289445)) (lf 1646665) (lf 136904835915977) (lf 3178801)))) (node (node (node (node (lf 1613957) (lf 3391811) (lf 1613957) (lf 1613957)) (node (lf 1053944579064430763) (lf 131954818023496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262138234951729288) (lf 1071986469458493610)) (node (node (lf 1243008891726479364) (lf 3187075) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12617810068) (lf 132505178579145) (lf 62129722499121)) (node (node (lf 12684861589) (lf 12483354682) (lf 12684861589) (lf 12684861589)) (lf 11658900734477227884572) (lf 12839492372788972978204) (lf 140754602934462)) (node (node (lf 15369347237) (lf 123155503644696) (lf 15369347237) (lf 15369347237)) (lf 141300197744829) (lf 1892455) (lf 3178765))) (node (node (node (lf 7379382255801213173892) (lf 3211601) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906250925) (lf 1917018) (lf 15906250925) (lf 15906250925)) (lf 6241787981) (lf 130307900350637)) (node (node (lf 100615985504407) (lf 1089543) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558553) (lf 52232775721031) (lf 9445818464107209818288)) (node (node (lf 10671579287) (lf 1917063) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401632412) (lf 53332690001951) (lf 70926889590849)) (node (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (lf 9445602263833815416992) (lf 1908841) (lf 3227925))) (node (node (node (lf 1417373) (lf 3490145) (lf 1417373) (lf 1417373)) (node (lf 12819243183) (lf 138553766936676) (lf 12819243183) (lf 12819243183)) (lf 6376005711) (lf 69826572574823)) (node (node (lf 101715631349909) (lf 13422362629) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297257) (lf 66526963769417) (lf 140754200363224)) (node (node (lf 87046201075363972919820304) (lf 12483436602) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823216672799) (lf 53332555800657) (lf 141304358904001)) (node (node (lf 31338833174537) (lf 136351656640566) (lf 31338833174537) (lf 31338833174537)) (lf 47833655337027) (lf 57731139051561) (lf 3195173))) (node (node (node (lf 1695903) (lf 3342703) (lf 1695903) (lf 1695903)) (node (lf 62126769446953) (lf 139654889193596) (lf 62126769446953) (lf 62126769446953)) (lf 16040845519) (lf 140203773485287)) (node (node (lf 10604478619) (lf 16643981317) (lf 10604478619) (lf 10604478619)) (lf 1414164371881811994) (lf 52233044189211) (lf 140754468700348)) (node (node (lf 11476967587) (lf 1917073) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 9445746397716005126304) (lf 9482761497348356702400)) (node (node (lf 8560081976655523119240) (lf 12885606464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135754527523827993837576) (lf 132506789388489) (lf 3473719))))) (node (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 32438613270563) (lf 15705047104) (lf 32438613270563) (lf 32438613270563)) (lf 110514274869385) (lf 136905372803273)) (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (lf 132504104607913) (lf 53331750395977) (lf 140203773452495)) (node (node (lf 4093878299) (lf 17046741118) (lf 4093878299) (lf 4093878299)) (lf 105015911211163) (lf 12765570287955624935450) (lf 1720445434923434078)) (node (node (lf 55528357437477) (lf 16912449553) (lf 55528357437477) (lf 55528357437477)) (lf 1581121) (lf 59930162274341) (lf 3227907))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (node (lf 4094042157) (lf 15033172054) (lf 4094042157) (lf 4094042157)) (lf 1486230763086635074) (lf 62129722662989)) (node (node (lf 1286293) (lf 3506557) (lf 1286293) (lf 1286293)) (lf 1396146674501730326) (lf 8855446076609906966672) (lf 111225898279995991998988336)) (node (node (lf 2214846491) (lf 704519) (lf 2214846491) (lf 2214846491)) (lf 12685107357) (lf 139103322218653) (lf 70927023841393)) (node (node (lf 56627600613411) (lf 136349643374616) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744817) (lf 1612345848116068390) (lf 3326221))) (node (node (node (lf 630789) (lf 3473751) (lf 630789) (lf 630789)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (lf 14832738507) (lf 132507057823917)) (node (node (lf 31338296188951) (lf 1187973) (lf 31338296188951) (lf 31338296188951)) (lf 35737953443865) (lf 1540282755513507862) (lf 1024101)) (node (node (lf 14966841503) (lf 16912449543) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 52232909938719) (lf 70926621089857)) (node (node (lf 127005875364007) (lf 139649252048936) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 66528037642343) (lf 3473689))) (node (node (node (lf 385041) (lf 3424613) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 7449731143) (lf 69826438291535)) (node (node (lf 7969822186296669536392) (lf 1089626) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416524441) (lf 16711950553) (lf 2072701)) (node (node (lf 123708011454621) (lf 704529) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117051) (lf 106390194929469984315408416) (lf 141304224686305)) (node (node (lf 89464347826474012186542088) (lf 12482953274) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687948871) (lf 132506789404901) (lf 3375401)))) (node (node (node (node (lf 73733) (lf 3375425) (lf 73733) (lf 73733)) (node (lf 129205167038635) (lf 139650862661696) (lf 129205167038635) (lf 129205167038635)) (lf 128107668906181) (lf 9150666052579048063144)) (node (node (lf 1319057) (lf 3375481) (lf 1319057) (lf 1319057)) (lf 12685090981) (lf 101553310987325458780586000) (lf 9372026984762097385646)) (node (node (lf 4093878293) (lf 10200743943) (lf 4093878293) (lf 4093878293)) (lf 104466155389082) (lf 53332555817037) (lf 14093889002892771967038)) (node (node (lf 125905424130211) (lf 92369177608216) (lf 125905424130211) (lf 125905424130211)) (lf 96716463925156082222497824) (lf 128108474179749) (lf 3449251))) (node (node (node (lf 1630343) (lf 3457353) (lf 1630343) (lf 1630343)) (node (lf 7315365933) (lf 16107044950) (lf 7315365933) (lf 7315365933)) (lf 15705161931) (lf 13429788191944442740780)) (node (node (lf 30238650343447) (lf 3408255) (lf 30238650343447) (lf 30238650343447)) (lf 104465954168998) (lf 1777813) (lf 141303419363561)) (node (node (lf 4228112407) (lf 15033171975) (lf 4228112407) (lf 4228112407)) (lf 12953559213) (lf 1826911) (lf 70927023808609)) (node (node (lf 56628003266595) (lf 102265856147496) (lf 56628003266595) (lf 56628003266595)) (lf 141300197728433) (lf 131407277777063) (lf 3260687))) (node (node (node (lf 9887797121271134814212) (lf 3440987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449485359) (lf 136354475212896) (lf 7449485359) (lf 7449485359)) (lf 15906513101) (lf 139104127590573)) (node (node (lf 48930482233353) (lf 11275378728) (lf 48930482233353) (lf 48930482233353)) (lf 12953526455) (lf 1777753) (lf 8121032793)) (node (node (lf 53330676293663) (lf 10200743953) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956079) (lf 69825364418591) (lf 141304359002353)) (node (node (lf 8486322024707362447494) (lf 12214517814) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11953940561512599404548) (lf 66527500754985) (lf 3277083))) (node (node (node (lf 1302673) (lf 3424615) (lf 1302673) (lf 1302673)) (node (lf 62125695688749) (lf 16913350780) (lf 62125695688749) (lf 62125695688749)) (lf 14966989007) (lf 140203907735787)) (node (node (lf 50029859676187) (lf 15301910628) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184553) (lf 16711884953) (lf 14020102025498287898684)) (node (node (lf 8265006124671624773776) (lf 15033171985) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117039) (lf 123710025179297) (lf 141303956250817)) (node (node (lf 128104447402149) (lf 126456320278586) (lf 128104447402149) (lf 128104447402149)) (lf 127007486189767) (lf 136905372803303) (lf 3522857)))) (node (node (node (node (lf 1122437) (lf 3506497) (lf 1122437) (lf 1122437)) (node (lf 129205167022243) (lf 125357748158536) (lf 129205167022243) (lf 129205167022243)) (lf 8560262142083443769540) (lf 131407546245291)) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 12617973924) (lf 123709085573321) (lf 62129856946225)) (node (node (lf 10805813397) (lf 12214255623) (lf 10805813397) (lf 10805813397)) (lf 68723839311931) (lf 68725718605853) (lf 140203773386943)) (node (node (lf 11611218085) (lf 109961363914776) (lf 11611218085) (lf 11611218085)) (lf 96718788228421268019740704) (lf 127558718357668) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 3195211) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906218155) (lf 15033172058) (lf 15906218155) (lf 15906218155)) (lf 6241755211) (lf 132507057873069)) (node (node (lf 47832446984211) (lf 3539327) (lf 47832446984211) (lf 47832446984211)) (lf 104465886920854) (lf 14564237461) (lf 9445818464107210014928)) (node (node (lf 10805829783) (lf 15435874311) (lf 10805829783) (lf 10805829783)) (lf 139101174472861) (lf 53332690034719) (lf 70927023611969)) (node (node (lf 100616656707747) (lf 11275026472) (lf 100616656707747) (lf 100616656707747)) (lf 9445602264933595545760) (lf 127558852591782) (lf 3424531))) (node (node (node (lf 1286277) (lf 3408225) (lf 1286277) (lf 1286277)) (node (lf 7449600047) (lf 15705342052) (lf 7449600047) (lf 7449600047)) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 84628054252200188107210760) (lf 12483338298) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719529) (lf 66526426882121) (lf 141303956185273)) (node (node (lf 53330676293657) (lf 12214255633) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705583) (lf 139652943691934) (lf 141304358969569)) (node (node (lf 22542605918217) (lf 126456051843126) (lf 22542605918217) (lf 22542605918217)) (lf 15369609413) (lf 62129454227497) (lf 3178785))) (node (node (node (lf 1433735) (lf 3244397) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 139654083887216) (lf 35737416605737) (lf 35737416605737)) (lf 16040714443) (lf 132507192058031)) (node (node (lf 50031738707987) (lf 1917061) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 136903761928345) (lf 139104127525053)) (node (node (lf 2617548835) (lf 15435874321) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 9445746397716005191888) (lf 9482770506747171700928)) (node (node (lf 128105521225897) (lf 138550948364346) (lf 128105521225897) (lf 128105521225897)) (lf 48933703852103) (lf 136904835915945) (lf 3359031)))) (node (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (lf 8560262142083443769480) (lf 129758144315562)) (node (node (lf 1243008891927830532) (lf 3219847) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 103366442385556) (lf 132506252353741) (lf 62129454063665)) (node (node (lf 14832345237) (lf 12885426183) (lf 14832345237) (lf 14832345237)) (lf 12953559227) (lf 15101305037) (lf 1153061708313116862)) (node (node (lf 8412490009117514285188) (lf 125354526933016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691389105) (lf 61029942616135) (lf 3195149))) (node (node (node (lf 7379454313395251101828) (lf 3342673) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992677) (lf 16107044954) (lf 12684992677) (lf 12684992677)) (lf 7315529805) (lf 139104127639757)) (node (node (lf 86871620378758) (lf 1106053) (lf 86871620378758) (lf 86871620378758)) (lf 66524816023607) (lf 52232775720983) (lf 9445818464106941382832)) (node (node (lf 12819095707) (lf 16107044871) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 69825498701903) (lf 70926889525345)) (node (node (lf 127005875314855) (lf 15704850472) (lf 127005875314855) (lf 127005875314855)) (lf 4765294659) (lf 62129454243941) (lf 3211543))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (node (lf 16040468655) (lf 139653278580836) (lf 16040468655) (lf 16040468655)) (lf 7449747535) (lf 62129856897103)) (node (node (lf 101715094446217) (lf 13422862408) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297241) (lf 53332287234073) (lf 140754200363192)) (node (node (lf 123705863954589) (lf 12885426193) (lf 123705863954589) (lf 123705863954589)) (lf 96111964126363120197550110) (lf 106390194929471084095537232) (lf 141304358772929)) (node (node (lf 57727112241161) (lf 138550679928886) (lf 57727112241161) (lf 57727112241161)) (lf 47834058006599) (lf 66528037642313) (lf 3227941))) (node (node (node (lf 1695919) (lf 3375473) (lf 1695919) (lf 1695919)) (lf 91882494649641645491191824) (lf 1712209) (lf 131407411994831)) (node (node (lf 12483526811) (lf 16644087928) (lf 12483526811) (lf 12483526811)) (lf 11584834534455803985946) (lf 51133398212635) (lf 139104060407996)) (node (node (lf 11476983971) (lf 16107044881) (lf 11476983971) (lf 11476983971)) (lf 140200551833759) (lf 9445746397715736690848) (lf 3162371)) (node (node (lf 8560118005452542083208) (lf 12885639232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135754527527676485877768) (lf 132506789388457) (lf 3506487))))) (node (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 1342097980676988962) (lf 131954281152576) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 119311039013063) (lf 136905372803241)) (node (node (lf 401425) (lf 3506545) (lf 401425) (lf 401425)) (lf 7084346957107568115856) (lf 62127843418185) (lf 140203773452463)) (node (node (lf 6241361947) (lf 1187847) (lf 6241361947) (lf 6241361947)) (lf 104466222637226) (lf 1558296054712582170) (lf 1720445434923434046)) (node (node (lf 10773348923200854310916) (lf 16912621692) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 35738356260921) (lf 13134568226422339960868) (lf 3285391))) (node (node (node (lf 1122439) (lf 3375433) (lf 1122439) (lf 1122439)) (node (lf 7315267629) (lf 15301640278) (lf 7315267629) (lf 7315267629)) (lf 1486237360290627659) (lf 62129722662957)) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (lf 11437260579666835849238) (lf 8855446076609906933904) (lf 111225898279995991730552880)) (node (node (lf 2214846487) (lf 1106006) (lf 2214846487) (lf 2214846487)) (lf 16980091067) (lf 16980353229) (lf 70927023841377)) (node (node (lf 30239724216359) (lf 138548666662936) (lf 30239724216359) (lf 30239724216359)) (lf 141300197744801) (lf 13208364209916567142438) (lf 3162383))) (node (node (node (lf 368669) (lf 3490135) (lf 368669) (lf 368669)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (lf 15906480331) (lf 139104396091597)) (node (node (lf 48930482233367) (lf 10200743941) (lf 48930482233367) (lf 48930482233367)) (lf 66524816023593) (lf 1540279456911376406) (lf 2039929)) (node (node (lf 1318945) (lf 16912539772) (lf 1318945) (lf 1318945)) (lf 35738356211759) (lf 69825364451407) (lf 70926620958785)) (node (node (lf 6715398561535624495238) (lf 102266795671606) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55530236715075) (lf 62129454243913) (lf 3490073))) (node (node (node (lf 647185) (lf 3539301) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 139653412798566) (lf 16040452263) (lf 16040452263)) (lf 7449862223) (lf 69826438291503)) (node (node (lf 7969822190145161576584) (lf 15033171973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622825) (lf 15101272217) (lf 8389500989)) (node (node (lf 123708011454617) (lf 1187926) (lf 123708011454617) (lf 123708011454617)) (lf 106115691372719) (lf 123710025212121) (lf 141304224686273)) (node (node (lf 89464347826477860678582280) (lf 12482986042) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 98530627489893313900199942) (lf 136904835916005) (lf 3424553)))) (node (node (node (node (lf 172037) (lf 3408193) (lf 172037) (lf 172037)) (node (lf 102816082649251) (lf 13422477384) (lf 102816082649251) (lf 102816082649251)) (lf 119310502109321) (lf 8855486620552901755048)) (node (node (lf 1450129) (lf 3408249) (lf 1450129) (lf 1450129)) (lf 12685090965) (lf 101553901283135817486237712) (lf 9372022478413690945710)) (node (node (lf 10537361557) (lf 10201653272) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 68725987057755) (lf 1720444884026638398)) (node (node (lf 11611185315) (lf 100065759117336) (lf 11611185315) (lf 11611185315)) (lf 96718788228421268288241712) (lf 130307497435301) (lf 3482023))) (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (node (lf 11879686315) (lf 16643981398) (lf 11879686315) (lf 11879686315)) (lf 1679437) (lf 132507057873125)) (node (node (lf 47830836387863) (lf 3441023) (lf 47830836387863) (lf 47830836387863)) (lf 104465954168982) (lf 1810629) (lf 132507192074449)) (node (node (lf 6375858207) (lf 15033491552) (lf 6375858207) (lf 6375858207)) (lf 12953559197) (lf 53332690034775) (lf 70927023808577)) (node (node (lf 56628540137507) (lf 105564391079976) (lf 56628540137507) (lf 56628540137507)) (lf 141300197728417) (lf 128108608413863) (lf 3293455))) (node (node (node (lf 1286289) (lf 3277149) (lf 1286289) (lf 1286289)) (node (lf 3154468903) (lf 138553498501216) (lf 3154468903) (lf 3154468903)) (lf 15906480325) (lf 9298240007368016167116)) (node (node (lf 84626873552489231146975240) (lf 12214255621) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12416639145) (lf 53332287348809) (lf 8120901689)) (node (node (lf 35736342732825) (lf 10201735192) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 140202833862863) (lf 141304359002337)) (node (node (lf 8486322024707295297670) (lf 12214550582) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13758963909) (lf 57731273269289) (lf 3440927))) (node (node (node (lf 1433745) (lf 3457383) (lf 1433745) (lf 1433745)) (node (lf 35737416622121) (lf 17047568510) (lf 35737416622121) (lf 35737416622121)) (lf 16040730831) (lf 132507192090799)) (node (node (lf 50031738724379) (lf 15435874309) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184537) (lf 136904298930377) (lf 141304224653533)) (node (node (lf 8265006124671624741008) (lf 15033573472) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200686117023) (lf 141302345474257) (lf 141303956119745)) (node (node (lf 101716705222823) (lf 15704997946) (lf 101716705222823) (lf 101716705222823)) (lf 113263121064070) (lf 132506789404873) (lf 3260715)))) (node (node (node (node (lf 1220741) (lf 3522881) (lf 1220741) (lf 1220741)) (node (lf 837765199746654370) (lf 126457259802696) (lf 837765199746654370) (lf 837765199746654370)) (lf 7969930299079227113608) (lf 130857723322570)) (node (node (lf 1234000593027235859) (lf 3506553) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12617973908) (lf 132506252353743) (lf 62129856913489)) (node (node (lf 12684894365) (lf 12214919222) (lf 12684894365) (lf 12684894365)) (lf 68723839311917) (lf 68725987057741) (lf 140754603065566)) (node (node (lf 125905692598437) (lf 10201251864) (lf 125905692598437) (lf 125905692598437)) (lf 96718788228420168508112928) (lf 129757741613220) (lf 3178761))) (node (node (node (lf 110512261243017) (lf 3342667) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686309) (lf 15301640282) (lf 11879686309) (lf 11879686309)) (lf 7315497035) (lf 139104127639781)) (node (node (lf 47832447049751) (lf 57349) (lf 47832447049751) (lf 47832447049751)) (lf 1515577) (lf 14832672917) (lf 9445818464107210014896)) (node (node (lf 12819112095) (lf 15436144742) (lf 12819112095) (lf 12819112095)) (lf 16980091053) (lf 53332690001999) (lf 70926889590897)) (node (node (lf 127004935774371) (lf 123156577386536) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595480224) (lf 1071984270166769830) (lf 3178773))) (node (node (node (lf 1417349) (lf 3440993) (lf 1417349) (lf 1417349)) (node (lf 11879702699) (lf 131956697071716) (lf 11879702699) (lf 11879702699)) (lf 5436465227) (lf 9298240007367613317292)) (node (node (lf 84628054252200188107194376) (lf 12885426181) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288719513) (lf 48934106505241) (lf 141303956054201)) (node (node (lf 87045020344130017658339344) (lf 12215001142) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823216705567) (lf 1843297) (lf 141304358969537)) (node (node (lf 26940786663433) (lf 15704965174) (lf 26940786663433) (lf 26940786663433)) (lf 1026932878649892996) (lf 66527500738633) (lf 3211553))) (node (node (node (lf 1695879) (lf 3342701) (lf 1695879) (lf 1695879)) (node (lf 62125695672361) (lf 138555109113976) (lf 62125695672361) (lf 62125695672361)) (lf 14966972615) (lf 140203907735759)) (node (node (lf 10404224882845128286226) (lf 16107044869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399003) (lf 1117015867454455960) (lf 140754468831452)) (node (node (lf 2886000675) (lf 15436226662) (lf 2886000675) (lf 2886000675)) (lf 140200551866543) (lf 8302034753247350751392) (lf 9482770506746634698944)) (node (node (lf 6789194545579406164104) (lf 139650460008506) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754527527676485877828) (lf 128108608430249) (lf 3408183)))) (node (node (node (node (lf 73735) (lf 3195205) (lf 73735) (lf 73735)) (node (lf 3288703019) (lf 138551887888456) (lf 3288703019) (lf 3288703019)) (lf 8560262142083443753096) (lf 130857655943338)) (node (node (lf 10537345173) (lf 3391869) (lf 10537345173) (lf 10537345173)) (lf 1499191) (lf 132506252353737) (lf 111225898279995991999184976)) (node (node (lf 14832607389) (lf 12886007872) (lf 14832607389) (lf 14832607389)) (lf 106115557187757) (lf 16980386013) (lf 140203706269886)) (node (node (lf 1368103) (lf 126454038577176) (lf 1368103) (lf 1368103)) (lf 106115691389089) (lf 61029808136231) (lf 3244301))) (node (node (node (lf 237585) (lf 3359063) (lf 237585) (lf 237585)) (node (lf 15906218149) (lf 16643981402) (lf 15906218149) (lf 15906218149)) (lf 6241755205) (lf 139104127639725)) (node (node (lf 100066162565254) (lf 139269) (lf 100066162565254) (lf 100066162565254)) (lf 31339772715033) (lf 52232641372183) (lf 9445818463007429755056)) (node (node (lf 14966579355) (lf 16107233392) (lf 14966579355) (lf 14966579355)) (lf 35738356244535) (lf 69825498701855) (lf 70926889525313)) (node (node (lf 100617059360931) (lf 131952670539816) (lf 100617059360931) (lf 100617059360931)) (lf 5033730115) (lf 66527500755045) (lf 3375385))) (node (node (node (lf 1679533) (lf 3539297) (lf 1679533) (lf 1679533)) (node (lf 11745452199) (lf 15705358438) (lf 11745452199) (lf 11745452199)) (lf 5302214727) (lf 62129856897071)) (node (node (lf 6789122479188201341064) (lf 704517) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953526441) (lf 66526963769369) (lf 140754200232120)) (node (node (lf 123708011454623) (lf 12886089792) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405495) (lf 106390194929471084095537184) (lf 141304224751857)) (node (node (lf 89462576903014139050622984) (lf 139650191573046) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630151028807) (lf 66528037642281) (lf 3309861))) (node (node (node (lf 927837191354318982) (lf 3408241) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607919) (lf 53331750412361) (lf 131407411994799)) (node (node (lf 12483543195) (lf 16912449541) (lf 12483543195) (lf 12483543195)) (lf 1414163272302936090) (lf 52232909840411) (lf 1153060608667254972)) (node (node (lf 93469629776035) (lf 16107315312) (lf 93469629776035) (lf 93469629776035)) (lf 7084410014100092207262) (lf 9445746396616225063072) (lf 3187075)) (node (node (lf 8560118009301034123400) (lf 123158187999296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 99135754527527676485861384) (lf 136904835899593) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec14c8295040212d405282390b320184321828a95bb0adc37085bb0e4222e4009800d166a2b5c19e826515ba232c16288d70ede1d5c3b6839b11ce240c47b8295097a05e445481c90f2a17cc4138b9e95bb16ec009800d16aa17d446d8ae911dd2ade43488ab104d20be46f80b1119e029c0638ab717462ddc46b82d90dba16ec006800f1672035c0a38011162e2b5c5c0833d06d60d9c0cf879512062d3c4348b8d11fe232c0f287eb0f2220bc56e88ef0bda17cc47b88db0e4a2d325bbcb7702aa2e1a5bbc00f001a035c59cc7c50f1e1fa44168b38969b004c00687e50fd61e543c888a9105e1c2425f83fa956f233c5a688e7166a2b5c19e819f156d2d364678b7702aa235c3b188ff169a2c5a5bbc721001e003406b87bf0f2a22a45d388d70eae240c5bb84bc974f003400780d70f861e3440887bf0f2a22a459a8721067a0e4425e89030e960dd447f831511a52e9615b86de960f004c006848b0b8e196c58383fe97472cfc4674ba18cca1c125cfc8db09160ffa064c2d30dc1031e06380c911bd2e76321806097370cc437d4b99913207943f6c7930fd92e5e31786b88b53196c2d447e791261f9a5cacab90b4922de16582c91196235c15b88b69727004400681e50b76178c2ef85d911b623dc47586c111fe19045c8c3d30b212dae3238b6a96930dac58b48b7916e0cc45a448b7852a066445b4b8f8b76230445c8011001a17342f185df11de236c47b86710b6616c40cf81c507da077c03f826b06fa1af438e847d093e14b447387470ac52e1615b8013001a0b144658ad7037a1b7447785bb0c12236c574cb8507c22ba44384b8d8dba2cb42dd86090c0e23bc46d88f717170f845c4c65b0b412e1e27288e6970b16ec0cf81bd0c1223bc46d83e10b492e0e15b8b8190c2209c3f280130022003456b8b3f033e1b742dd8b811196078c56e88ef0be6179c2f688db11d623dc1ff869b0b0d2b76009800d09d22b725c0c5bb00260034596860915ba23ba583cb070e0d2dfe2728b0496fb196c2de85a296f70f842604b3b837a16ca59cc0130022003456b82d3033e1b742dd8b3b03ca2ce446d4b5786ea0c2225ec5390e11032605888cf014e133426c84d309ae12f406488fb11ce236c59f8b770e421dbc3b5875511ae23dc481870911521e544068b5707292de6342871696ef0cf459a4b7595fe214a5b9c26500fd2dc63c6885696df17b436d445d8e5a14f42b1845d0e092cee008800d0b76182459d4b6d85c61b7a431c8a110c52dae324806096d32a7c3f24b6781ae2d9644b8b6390ba1f1a5b0c6050db52d7e457878d0ff20a823fac7f516bb22ac4064b5b8f1a22425abc27b16ad2d66448889310212d5e4658b558c122c125a9c70908ce1c1a5a8c34b05412d3616c88b900160e6c3628b4d11d52d3e16c87630dba2304005833115ae0a541dd817903da08dc14485f903392d3614a819300112c8e16c876f16452d2e580870896931b0447f4b478f2a22a43844b4586620b341da4b43850a0ee25a0c32706112cfe16986de967b0b4c591c4e50dbd2ade3aa8761120623fc36288eb09ca2b5c16986e11646179c4658ab711dd2cee0f288ca964716ec3aa8903037a182447788db16460f844588aab0b492ce61fd88cb07c206f44774b378c961bda59ac2d3055d2cce3c787e89663230400586c30d8223ac47f851f0e9e2c4637d86f7066e0ce45884b2f8c9a0182596c5f505da1b72595c6710e312ca629386f6913f228444f4b278bce16c2592c76f0db52ade008800d05a61b8436f85bb1646079455b88a896471c843b587070cb623da590c5e70dc12c7e3ab8af6963b0d9454c4b1b8e5a2c662998708962f0b341574b159172002c58581b500112c4e32c85b29623192c0304b0f814e2c2a586c33300c12c2e16782b096131d8c36f4b0795fe209a582c2e70dc12c0e395865b0da21c1c580c88d15ff22ac4544afd91222bee44988808f0f1e1c07c48bf912a1b4245bc6c311d5000645f8001116e01ac0d987ab0fc3222c3f04af985b21b7257bc2e30db92bd63a886f695e71d8c578c2d90dbd2bbe1e9841e95db2b9c3f54aeb8bce1b6a574c3fb15cf1e444174ae58c6e1be2571c4e90db52b864218893115d2b7e171876d0db92b7646d83e107f52b6e2a083e509812b6633886bc8fdf0cc41dd47878f9a1e1c3f7820695af0b4c1584ad58bda2b4e3b586da95a31d44567c3310df12b3645588689597028c17486f3052d2b263aa84f30dbd2b1e1968060956b111455a4ac58b2a164c227864500c12afe23c8abe9587085430f4ac1836e17d42da4abf84d201fa55ec7530e2d2aee0f08ab990d22ade45587e4956b111c37b4ab38cee1d3438b4ab1816e02d454a4aaf8542168c556c7fb155722144374aa981620a8a553c1ab05412a961958a9a8f53186430f8241088e01823cec7a90f0701343c1879c8efb1df40014aa3800601343be889b0f352a86150888d153f22ac3fa4a9d90d2168254dc63f0c7a018254cc31d06112a5e1a98706952b06bc0d88a93800601ac3c0889d0f512a463d4806a951f22ac4464a8d837a16d2545c0a300122a260c58298950f0f4c0cc8594950b2724541c2c713552a065408a2509b6283a540c4d109aa284a53fca7f14b2298c2de8a7094ff29fc52985c514ad29fe2df85d114c129f651384d11489) (ReplayFast.packedGroup 6 0x25ca3cac85d10b51c4e20b89628ad31d5461d445d8a1614b44b38c49189630e44bf8c0b130611744af879512ae31644a78c070ad21c4c4b78b3509a6313c0538bf910a5301e3ca89571816260c2548b3e8f2b11746058983187225fc62589670a5a142c603856912de1e542698c5b98b2253a3cac95f189e214c3ca883f18b22ff44a74c59811a022c17484ed1879313e046808b0aba157c245815512c6253c27482e91879301e4b3845d12be302c4c18c4b189e261c296850b0d8a25cc60384cd0db61f1c2ff894f09ae258a603cc590db61b7c3e385ff0c020adc4a7896312a62ff401888490fda301a62cc4ed09ca253c4b78c5782aa2ff462acc4d0abd11766248c0b130630e44bf8c4b12ce14b4285875718aa255c5b684cd09da13a4272894f12c625bc5fe848b08ba210a62ac757011e02341b58c5385b20ee2605cc4f187d300e1648c0b129e028c6014c39989e261c6248c390ea630ea61ccc49189e261c61d8c51187131362ce88529873261c048808f18721af2625cc4f130e30ec3908c4f130e313436f86dd09ca25bc39e8c4a989b31243908c4f130e02440478c4d09ca1b644b7873d12fe1af4628c66d12f5313e038806d0a3e154a626c7210db61c845b6895f0e7e312e61c897e989301c40368554988f305c2d34c458d3e310e4548c41915621f261fc6c1130d30f605180e898771b044c14c398bf21b144b94c378e86122c26d855c986b30d41ca47918f22216a61ac33d1867196438c4c31833218425fbc74d17ed30be05182f2985b05544a74c2b8612256a614c091011e1af437786b8984f0244047875f184b17b435e478d90da1e344578704984705542af4c218b76182460fc953183b06ac2d14c1b8916157260cc8af0ff3224c3fc4c17915e3056449886c982718c43474c118c2e25ea607c63112f51e465ee8791110d3036423885d0ff92fde5fb897a9817023404582b705923026073894e96e32dc44484c078b76179c2fc897712fe06ac602c27b03cd300e046808b00da242c05e80bf05a203a2600c59d11192ffe036804f01f52ff605884c497f701b448580bc97f31e5441f84c487331b7c1cc806f00da0c9c59f837e97ef0244047866d0c621aea5fac2e705c6254c4af874917e709ec3504bf1811e022c16d8bbc96231cd45884bef85b60ac25f6c2e70db92f0e047808b056e0b0c5e14beb838616e25f4c15515d12c661a28b1897cf1d3437b4817916a0e443c9c793102d2f9629c870497c7122c39e86a897c30b4c14a4bdf89161a7a5eec74909161aa25edc08f011606f40fb4bd985961b425ebc0b117ab0cfc1514bd381460a625e8c5ed0ebe1b725e7c74b0ded2bee57d87c2979b19642d84781913a1e023cec79d00d52f2e05884c697930f84245869f10fa2a764558a9c978f05341a48394978b0b9c1004ad98122023c3a68ad88f371e6c0264bc383fe06f44ab477f8bee0b2c4a9477d8efe1df2385c733068a1c2a5e0c89b10650aae0bc82ab05312ca63b38bbf161a191c5944bbf8df61be42948b6a977b06f40ff4b0d866a2c325ddc44d089216425dcc675038216ca5dbc2d505592ed65da8b378a462cda5dacb2f0dee1be42928b0c956b2ad42154baf975e2ed44d885d514292ed62f085d313712ebe5d78a56976716ec00c801b11ba176c5d8c59511d92ebe50d85db137d2eb65d68a170bb626ea5d6c5c10b8626c25d5c36b0e352ea61988296974f0fb42d84ba38bde16ca2b8c57109712e7e25b841e905b22144164b9387a612e25c7c6710b652e3619f819f05412e1e1a984bc970b0ba436e4b8389da1b7a5c0c19f05612ce63ca883f09812cc627686e08f1f1e3c47d4b158cda2af2588c53915970d2c384478f8002231c3c78a8b89da1f1a45bc539097a202657084c08fd3224c42147c785d21b7a3c7c001118e13b400088c705d2029c46088b90016028c072878f151600f23c7c2e90dc2028c2ff841111d612e43628acb11fd1676455883e88bb2dc42ae40c584f607a2000c0c511f622dc000435d80d60d743d688791011031e0cc85fd0b25000646f80b1119e031447d80a70002235c45c800b0d8223fc166833105620a540bc80088003237c05888cf015e031447d80c7014e003c00686c30d822c5447588ff119600044818b3111ce1d1c0aa80d70f861f143e3878d0f1e1e4442b87e9112e1b442ef8b8f0e9a23da000c8c100160004473851f16221d9459c85df11ed0006397800f001a055429c80d70f7e1f0c3e287c70f2a1e343c78791107e22a442b87e9112e130425e870508ba1b441a68b930b3a00025bbc649169f0cdc37c4b4d87c216825a1c1990bfa18bc2c94b3985920044007800d0e421b4444a88970f1e1e443f487c703d2035c13d815511ee1d944734b07896e0a6a56ec2df168520be18e82948f1701ac3c587b0818b029c46f80b1119e20bc15b80c7018a2b745c288d717061e5436f80c111522e1c59a836b12060da41b3833d1182155c25e872711fe0cc45a78297022a05aa574c48b0ac52b7656e8721166a2b5c19e8ae911ae1dbc3ab876d11ce240c47b8539097a22a43ca88530ac6122c59c4ae984ca1b4c15b80c1070a0b1446581bd11de2c1c473876115d223fa583c385067a1b4c3908ae911fe1d7c3a588f712062c1c59cc4e911b52ba646088b900161b1447584e90332)) (q (ReplayFast.packedGroup 6 0x17402d865296bb02c46348cc4907f0aec0aa8bfd07222d7441f4cc98a9a1c22663cc45152d331605884d7098d330e43787069983169c65fc86d112622bc3834cbd81a603440aa89b70062284a65dc3ef08d611e435c4cb98a52149c0304cb78a46149403043ab87560e6c1564cb586d202ec1574cb393de0c545024cb1889a12823c6c3310f1932be15c8cad867e0a82655c63114a932a63038bec96e700ac5b94ca78cf20ddc38c4ca58bf21662651c44b0ded32862978a488f4f226c3d34c9f947e13a45084c9d86ea0ad264dc8ab098132663a58716992f1d4c36d4c958c0a216a649c27b0d511c4e048808b07b20f843894c9185221652647c6bf191b18bc4bd4b978122023c3358b96990f13a46434865912621923e1c8930f8521be43788b08fdf1d8c3f74c518eae1b7a616c76d16d930ae13d8394985317e43704c21912620aa60fc7f905451ffe40c87fe873319ec38b40cb819625cc1cc8c138d86260a5fac74d0ce21c5a455caab1089216e048808b121601c41f8841c8f1b0c9c1bf4399991a147c4b780cb09521174285878d10b6262c38b8c5112fe0e643a48c2a87331c5c38d8c0b0cb222ac31083990df122ae4bb897f0db616ec36f88ab1826224c4408bf4982721b459f8c2112ad22ae4bf85bb12c6183c24582ed05e21a7c4af894f1106055426e888510b21592454c8911025216e646851f12de25ac29987010f1a032c254850b10b625fc6078b6f12ee30b44af87350e0a22bc4548893115621b44298c13183e255c64786de98270244047806f00e230a460986be983f16ec3038c1e991f0b7436d894f0c0a05544b184dd0abd30b63c687ef1919303e048808f181d216e42d8c2b8fde257a42dc73112d614cc42d830f167e255c1a58acb115222ac40686df056e0e441c7815504f6253c178895290b725ac29989730df2188464787310122022c61589770b7a196c42d870907b222c444288830d3e1a84245827b12c6254c304841c98571cc436d85bb0be617d44b1895304f62f7443e88ab11522e7e25e89668f1b1e344b3485b8b7a2e2460b87088f1b1e34646851f12de25ac3a5898b0a661d8c4af875f12fe1bcc39084a901220234045850b10b6324445788ad1152224c45088ab1086212c406850301d630ac60d8963185a0f6426584c1014e134c4a780e701c21b545cf4c2d8e420244046808b082e107425b860912a609ec1ca86d501d230b260dc4cf1835304632c8c10992312f4647cbff1855216e299885a8f1b323428f896f12d61d2c4c585330ec6257c3af897f0de61c8406584a90a16259c3c68c8f12c6133c245855d10b7215442d88a110ba212c4598503097a03ac6154c8f856e0244046808b082e107425b860901d2254c162894e8f1b25cc1ec8c8f12ee16f432d878d1711323e15b890b00e21b842f983ee991b032c4b98c8b8d8a261a644c5e70b65321627086d08197117404884a9011a013c02980cb0a5615f44c38c850ad315a44c54c8592d6259c22e8091095202340278053019614ac2be89870a861c8436089830ed61dbc62c897f12be253c6428963190f17fc3774c8589ae31ac4ab82d30dc2179c63789769897196c4bf4c2b867a0d146154c3198021b42577c1990b251bbe048808b15dd032e06586ef12f52b6645886a71123221444147b1899e0f8424583f68ddf01c402986370d1710ac30b40cb8952117403780710f62032c4c1868b0dde1a342f384af0b211bbe3a586f907321c6a345c06f00e21bbc31b8aeb0d11032e3d8897f0cb212a44b5845d01220234045806f00e2142c61886210dde18dc2be868b0d1225bc065889112c617a420f48918e862b64245869f1106221442c8c370a5e259a065c743011a022c28583c507a612dc4b18ad909b6122c34f88811106224c442882b112221641ff86d10aca032c15b80e9129d30c63d8897f0cb225ac61889771896262c395850b0a3e25bc2998705115222ac4298c3712c631f62f48b909897312c568895e989712a4046809108ba32144b78c7d0f6225fc3a18c3112ee25ac28584af0b2217a44b18ad9011a0244642896f12ce14bc6258c030da132163a7857c98631ec42cd84a9190a12bc36385911862165a642c09101160f4c20b890b00e20fc2641c07100a605ec640c42b0c3931f626889668f631964254896b08ba0244046850b0c8225ec336866b131625dc63d898318fa25bc3d884db12c631fe2fd8b9098fb1d942be4c7b8c820244047875f18f317e435f47b18a66241c047808b01021cb438288af115a22a444988a1115621b4448884b10a615742af8c790da20adc2d185a10a02140c0cf8459078210c40928425106e202c3d8806b0352254c2fe81fe98f316ec2e5859118ef0f4c4b14c75833217ac2ca4c73868a1c1a638c63712f531be32d83e118db20243824c6b81620aec5fe834b18d3303415147ef811e023417187ee8f571eac0354c6787c2131a632c5e50b2120ce44d88330849318e360851f130d3186170895e989722444498857186e312c4bf4c0f8cb2303a547c8a9151e1b42607cc0f0d75317e335897a98bb0f84627c4c1108a21be442886f0b41312e3a68c510e2d31262f186d098732dd42af4c0b8cf625ea603c1550e8e157c5b8cb710da12f0e1658bc312a52b662dd85cb0bba25dc56c897e97ef2fdc4bf4bf98d86) (q (ReplayFast.packedGroup 6 0x35e605382ae9aef03d4551410389da040a6bac48b07f935ce2f986da9ae3022404285629adf0cd4294852715362c3437c4d6d948a289c2978a3692d725ac003880a9ad709ec487483390662072081c2ef0dbd03de0938095020603da6b4c2dd0db90cd637b86fb066a2a6a412c1570f121f621f4c02508be0fa4001c0031049359e515867b14510bde17b85029ac335846b2cd63146a150c5124d638a6614e45114d6194a228cc2978a429abf29342878a3e9abb11b423b841c9ab70cfc18a838e9ab326bc2ea8a06973b08545ce4d578912120c3ce4d55814a0cbc14b4d53816213226a8cd5113560b2c4c74d5185860b044c64d4f827e03ea6a6c2cb006207a26a5ca510a1e290a6a4c13902d5351e32880611a8b0f542cb4d4384c6099c0bf4d41838216e269fc07d08e6187c48b82169a7b11b42534d3b89ae2ff269cc1550ac134de524850f147534ce6668d329a6b0d141a989c8999b1c246988ccc9a67278456589c6976b2ed45344d3186a61c22697c48b00620ff2696c019002e0a62356c6ad0d62185a695c143017934a660682a49a4f349c69484db09c2266a694ca1309be2652693ca4d134a137450e4947879e105a49dc947127534962ea85df14b100f6045803c9a47345c4d582bb1319345e16282b9131d2ed63118a549713291426f899c960729142878a369297266405889ce928f251c51284d91335251e26884df132d250e44984d1117524fe405850f112510262d985b90812184a49dca4d145e134c4d24937805a00ac2dc49338b7a26ea497c299052e08f40ce492b89d2249e2f986e092470cfc15c838e923f13a448dc5ff0dc1245e30b82350c3d244e0aa82c5072d243e19f82b903560a843fa838e92170f5434549098ac2240644186a891cb1da45da48d58b8a2c0a462c72717c9230e2de8b88801323e400448bb91c2242a45cc8d91211228646888b8913b2404450489391d22272445c8fd112521e6482888a90bb23d443c485191ba2172425c8c910a1211e478884a906b23b4423481b919a20d240cc8d51035202e472881880ff231403f4805918a202a400c8c31009009e00a8026803b22ec00e400b8016200245ec2571a2d00f600a803c8073005401c403b802a00ea019c083006500d604180348067007c0194035803e00d203fc8bd00fd001e003807e801324fc004490b924e0022484c91f001122e648b80089143251c004489d925e0022449c9430011222e4a5800890f324ec004485d92460022428c90f0011212e49b8008908f24cc00448359226002240dc91b0011206649580089017242c00448059212002203ac075001101ce0398008805b00b4004402b80560022013c0270011007600e8008900322e4004407780ee0022014c02900110136405804c8007202c001406b90a201aa3d0c8790f411e2643c87888f0b222c3c247dd91161f723ddc88b0f751e6644587988fb7227441a47d3913a1f6a3dcc89d0f711e9644987a4878722841e140979142025a3e8c8a110951f3e45088008263206409847c9903220123dac8190f911ebe42e87ae8f67217442343c390360f0a098c7d302611ebe3e881308f5b1f3c09840978f66025a3d2c7b5012d01ae3d7806a8f431eb4035404d8f4a01323cfc79f00991e263d0804c80071e2400147858f0a000a558c02115612a560118a94997700b465d4c9589d23252678c2f119e1348616b8cb484fb021c13e4157810a055a0adc08502b5056604281588137003c04d41878022061a05cc021017106ce01181b287cf00941f343eb804a0faa1f4c02507d10f2e00983ca879b004c1e6448d81121232019c00d00650276007809c89230224248448f8112123a01ac00d006933ce3b18cf29a3f0b8c4174d17811e345a66dc2df19b532c60488cb0972f17945cb4bf18bea2fc2253c091094d0fc601683f087df00b41f7403d804e00f2250c0910941129604884a4894702442514289811e0a22143c08f050d05a6046816882df02340b74039804e00e20b8c08d02e100ee013803a82d702340b54abf805a2afa05ec0290179073601581cc838f00ac0e340bf805202fa145c08f051505b6046816c839700ac0e541cf8056073a0e4c02b03910f5e00d83d6833b00640ce4d1d8c021b8268dc18b032a086268cc4d917f9345e117828a9a2b11ec23686bc9a270cf43834d1196ea158a687c03701d134360cf83d90b69342e1768c409a1318e430b84430b21341e09f83089a0b18cc31a80609a072a6c37c4d01841a0c1a3d3c7a700d533fe11a821899fb153c38e4cfb87fa0ffc1de83cc99f3095412982a08f47013442887a2988b150c26048858e4a122c6228be49107220c442885899ef20b41fe482b912620ac1fe47818f02000a67ac24b04920a8240fc89d103d33ce19086f899e3182427a86e299df182436e4ced82fa0c1a675cae117f933a627a86e0835f06bc2d14ce7893215da672c215060d338e3df80d499c311f420b4cdf8c0e1b72620c6010db9210e4498843098921a6620886890db22bc32d85bd10d9337630486e099b706644174cd9913e21fa1e8c3d10b212e76186830702221ea244dc6210d5119463228b9c8c9f193c02f86509047226c4114cd78cb6168a66ac1bd055921b6449886d0b45334e2ea8bf299a30d4c17d4ccf952e1c1c666c3451391332e0e182b498d3) (ReplayFast.packedGroup 6 0x23a40028ee29e03222c771c6c11dc523c676c88d911a2005c002801905320a6c173830f10360e3c0d5827b11e22b5447c4cc187c206ac32d8cc09dff09ec77ec48b0d4d3bd60538ef49df7088c1c74ef984260c32719ce3300653bde134838280ff3b6446c88d100aa001419e833f0e361c6440c854f0aa201fa2a5c54b07ba130277ac14701c13bce29687169de304d405f4d4f8bea1b8229bc005127d14ae29b8de480ff353c03f82630619016602a80590a5639ba777c01b003216ec2ca435b86b63bb605682a291eb23d400d80190bfa1662762c5330e12140c19e80eb0611201e3c488069767006c00a85bb1d8a2eca724c4e51c913bae3ff82a49dd3134c7564ee1816e131276cc0051db2222c0028ee11d913b9e54f82a4976316ec00d80190ba22ec2772c3e119893b6600b80191db13b8e724889c955f06ac76d8aae9dc3005c00c8edf86620a6a76ec4cd09b639244744edb856e34b276cc2e305313b5e18e83069dab14b438f4cf599ea1a9a769c52f183504261ca8109071d3b463a7871698db152c6364ecf8a5e3a9a766c7690df53b2e361888a9d6300142f486031d62211a764c6c111393b1e109861891eb18bc47a4ec5893e107a761c55100fd3b0633c867700fd3afe3b78b6c9d7b16c42da8675038d3aee0fe820104b20a2a75cc2f10dbd3ade13d81e09d6b09ec4914eb381d2039409a816c9d6306ac40d4eaf8c460022756c0b105461ff43d98bfc9d57055415d80b105461fe440883910e9223e42b6cb1511e905c60b881690ada04dc38d4ea98e6a14e46994ea78e92306a752c63b0c720182751c2e91d43028c14b4e9f898e3a7645585a49d370f842e780310b4a2adc1fe4389835602c41f085cf00623314422884916661ed43ff81e701aa0e241534e9988d60fc274bc3e307ca2a4a74ac33706720182749c329065632e4030844f0ded3a4619e83089d1f127c20e4e8d816226a2745c3151ad53a26184830b04c233fa743c27b0bbe1a9a742c319029e0e5a72cc2a31cea0d243d343a98a3e1bdc37d82411cb2018422685750afe0ea409cc13902d1396608b811b1cb13a0e1698ad7055a0dcc05e4e8185a60b4449d4e7f86ea0c1a1e5c433079539f60cc863b0c720a5414c811b00c139ee4b78007112539e616982ac88c700943c184629cef1a1438f446388c604be0978a909ceb0a8c12882a487b70f6c2634de78eda379a563cd55158d2e8600380288a8f151c5d04e738cd616ca738c62f14d539be00b801b097139b627084d7145d31961ea8c649cd7022404183ff12c139a63178a6c9ccf150c5134e65893a15fa636c66107ba31b2731c5d1137139863b781029cbf035472ec7b51091396e139838e9cb31d8428f84b90afe15e423684490db6102c2514e5788e20fba72ac5250df5394e2bc857f08da128a728cc151699393e41c848c86670cd429283329c9b11f42be4e4b8112021c353435586aa198c3834b2f8c962cba723c6370032006c2cb445d88ba391a724c0170036147c25c445d811a024422e857e86670cd46818333196d391e04680910af939162f686e09c870b146fc43eb89ba0faa720c48b09ba36b424285630a32386a71fc2770d510936126825303cd38f61628155072938ee0d285a29c73110c1eb4e37868a37ca71ac5ff025538ce3cc879e9c631e4c42f4e219c420fda6e7c1811b9d38be1ed84c09c5b380c5374e0b9c160562715c4f5123538a6314869e90df19941ef886f1741389e13b862b0d4138962dd86e09aaf02246ab4e23899238862ce8826924f13d44934e1f868a1c2270ec5631b4a386e0a5879c9c3311ac2524e178c5e164270ac5111c29042e267848b1836042c2b14e1581de140a709c503086a1422708c7d10a11383e01883fa9c1b055c705c7a10fb138262b1843b0abd381e17d8e058f9e203a1f5c03107fa0fac1ff4d75804a007c6ba89209c0718dc37e4e018c6e165a6ffc03307f936063318d809bfb0d5c1aa8a909bf711fc1ee83fc9bf30d146fa4df7888212826fac3151be705541c8412b87a6165204ac12b012a03e26f8c12d025203526f7c007103537b6003888a9bd71f3c17d48a5914a37a63ca855e890b145c2424de78bf22be26f2c47f0ac5378e2768996801f003c006800101a537861e985989bbf02542624ddd88ca13026edc54b10122e825afcb5f0e0d37660be82169b9313d46e44dd7941a0cfc4ef4dd58106021c0f44dd3849a094c0f04dd194d618c45384dcf878a165a6e6c65b1405372e5008daf0bf2196c5034c7198e225ca6e4c5ff0db5371e058898c9b8b00c40f34dc38c5e18426e0ca6d1b7f18bc6dc4dbd8c76165a6ddc03107fd36e62f285929b6f1894244869e9b6b19ac2d847c98f9222d26d9ca470cb6292a6d8c65b152d36be50085e7140536b624584dd0ab90fae1de83ea9b5725d449a879c9b53178c50a4da7835206945494da58a1a1216242855c9b4709ec1c74da183d2079c0ba81b29b3f09ec4894ab58c6e2ad465c86f69b3b29a42458a18956b193437c82330c32187423a8ab49b372ce44464d998f2a15726cbc3c5030216526cacc4d1835364e57087049b231e4c45a4d8f8bf2164a6c6c353154d362e17786e29b130d4c1514d87915a1c126c2c47907dd360e50c88dd12c635ba6c0c2710d4d35fe2f686dc9afb13b46bdc2dd0dbd)))) (q (q (ReplayFast.packedGroup 6 0x1b403884c10a5e25aa749c61912f500160028e92958f00145634e95800a3a525d0c00517412cbe0028b2e9d4b00147524d03800a340a6b7c0051add39f60028e7c875300141d44d47800a351a19ac00506692ad60028ab4973b00145ce4075800a01d2039c00500e500a6002802880ef001403b402b800a00aa016c005005924de00289369973001465c4651800a194265bc005196d34160028d04977f00145df4b6b800a2daa594c0051651239600288e4961b00145864ac5800a2b12030c00500c11ea600287a89537001454d4aa5800a2a92761c44f07ad3b062a187049d5b13ac0704eab888610aa724c23905152d063b286f6911700141988075168239244458e4710ba001437e80770c3a11142154e478462085a449c0051c8d222e755876311160cc472486fd11260a7442e8005100a32e425b8dbd183d2d064498331105e0a5c5a08e490df92d060028073100a047407d830b046232e2449c0051d561da4449875110f21d8c44587211d5a00241988075056e0b7c17082cd0742206c42588a10bbe137c368888d15fe3b0440c8b41060e1bf46638cfe968300145a0807308b53b06002802b005a0d4c54b88d50cb216e44234eb18662046437d4ead8ece3aae1988e490df139be08c816a88b7044c07d412f88b604ba724ccc710b9374e33d85b8998f331c6e9888a9c8f196432d8937108d374e31b8c1e998f00144028a9b0672331c3a58dd29a5b0a5c14d82e70339331e002802900562b5c450880515360ce431880090c7e18dc310807300ea009c43c8d2d070622e414587331c8e0a5c14a811d021e067437d8b4103fe1d8440c85bb0bea1824449884710a2196c2458cc69c8f0ce4173819d1bd3029414d4dd38a521bea696c339183e222c17187630df6047414b4c1f8d8620d20c2c00503092ece29c855c97631d3c37b4aa38932114a199c1a91ba6168a0c2c7690665060e0c2818315452e0605880d096df181427786da955f13bc6b949058c0e1b8a47ec67f1d8d23e633d871891eb1d3438c48f1827602f2476c5d10da123a629784c0802f02bc00b48e181e60d0c09840178a8a131200ac275030a0782002c0051a5a005c476801505a63b2a46ec0a7170123662a184c491a30dd438c48cd89ca1d5436f48c98a861c22455c52f098915b61f08e9e8acf1d8c36e453784b60a2a02bc8ab098d006613281c8802f015c47e8015002e0064169829880ff227c4074057800a21747238ec880ab1d6c1b5871880370944124838e802b01fc47c853711da005447a88cc802b001400d88470a6e23b402b88d100aa222c00a84cd1db63bbc2b386d1111a2a7c553401b8a6e23b403f88f9003600642f285948acf001402a888b0a6e23b4777807f11f2015c00a8ed911b2234400c87210e761d1c397889d11d224143208db917ce211c2b387170cb22aba29bc00500aa3b2a03fc015099a3b6c002805511163b6446c874517621b444688057111a2a7c151801700320a6414d830f11321e4c1c7827b119a0b947824057800a01544458ed911b2234419f881900fe3b2202ac015099a3b6c76c88d911a2005c002801905320a6c17382e90dae0c3c40d884b00ae002413d856d067a0cfc1a5805510322414474807f02aa1d2444e871b072e14dc2968de9102915b600288bb1db22364002801700320a64173881b00ae002413d82e910960a6c1878edb11a202c415187f910220e341c781550e7e23a4724889c80af001400b801905320ba44258015099a3b6c76c88d911a2015c482834b11c23ab42a1880a80af005400b801905321b5c76c88d911a2015c002856d067a0cfc40c8719194e1c6c760866d043204fc186456d800a22ec00288c9108e005c00c829905d2212c173881b002a133476d8ed911b223442b688e909de0e2446e456d800a234400b801905323b6c174884b1dd214b42b648c9802a232427288e89193234476d8015002e006414c88e1000a0ba442580b10dae232460f881105360c3c76c88d902aa0e443a0889d1cde2fd2464c33d165501fe00b801900b30c9c14d40159db223644688017000a006400a833f103201fc14d832700b101fe00280151e0201564688ed911b20d2c482875500fd005676d8ed911b2234402b8055002e001400c80150e420a6414d88c911fa0b9c40d88f1113a0cec3a0873f0e5223a447c890516de2ecc6538847155e196455e854f1d8523c6002801700323b6c00a8299119223f4174884b05360c3c76c88d911a223c44748735120a23847558e6f8a5a3ba2478c8c91c9223f2464cedb002a3b6446c87471dc5005676c88d9002e001400c80150ff61fe45558811119223f414c829b05ce0ba4187881b10960e441c7827b02aa23e447488f10ed62ecc0028b6f108e16940028b6f108e23841f086db0c0a2142464c01b002e001400c829b0d821b0c44e88ed1cde1bd42cb401591a2001415182a1002a20445ad8f071116234400d8017000a006414c86c1113a3c0c46482e510363c2436886c31dba23b44288eb10b293c262ec8eef11d93c0e46880051e053c1e46882a3002e001400c829905d23c164258f03816222ea6f9c75f16dd005646882a11db2236400b80050032005447e88f105320a6c47482e9061e37cc425401591a20a8c0538ed911b2005c00a800500320a6c1878391028e038442581551dc7) (q (ReplayFast.packedGroup 6 0x25fc62f8b3a9eb306845ff8f5917e2254c2ed89631eb70b4c4954f5997fe25dc2de85c112fe32544b14f53833a0a525ffcc131ea60d144ad833d034201b45ff8805061a05f415682b505ba02f27a9c1a1011a25bc39a806d1ea625dc361898312ce14e438688af182a168c0cf8c59017a2b5a7a9c1a11ea6254c5f88c129ea73d4c6454f57855a3d560bc819c9ea702344b787351ea61b0c4c188b11122032c7aa895b064e1bec37e875f0c42334c4bf4f55834201b40378701070a0bd41c082d3055a070c4024f53811a25bc39a8706834306846094f518c4e1e6a613c2b90b8606ac2d188730ffe2d420d0cc2712ae06844a982b9069602344b7873518b21c1c4a788af1e9f1fe455489669087210c4574c279916255c0d08953069602344b787350cb23d3c45a87930d86260c6078977184e25fc13d8e3d18b5303e32d897f0ebe303a7a7c95700da01bc038808d12de3d364b58f4b8e6a14cc56541a18342304a7a4c6310ded06860d0897f19521d7c64541a19826255c046896f1786258c2458967099e3d244a784ed05e206827a4c53906961cd40aa8b471e8b214c2b14bc389d22d523bfc77f1785394672888ae88bb2a7c55440b989ce30f2046c08d08ba1dac4c180b9187d15a62a18b7a811b3d141c2845d0172261c04685689e8f01c4029842b15862012046c45d019602e4048808d00da01c4380877509ca15542bb4f4588ba02e44c3895f0ede30ea22ec0b9130e11742728c3a9e870b743704ec984e63b2279dcc0b0b7132366468972984b0244047867118493ce62f386dc9e670f84749cb39104d37760538b3498e302bc2a684c498c70b5466a446788ce3772630c193053504c61a7813098571784062c031058a0312608c317071d2d2e701897a8173259c5a5876113061c843a787650172262c037806d00e2150c4b54c09842e187a546c5eb15192f6e13d839696972d2c6388c1309ca11725a5c0cb0ded13c61a58aa881731da44af898b01961b0c4b980b9068a256c4bd83271c0502e64c586c312e61da44af897f011e022c037805100e22d2c4a78709115e2d6c05c82b7057a0b1c4ab895303322f6c14a81f70d1a1bc41938dd91d2502e64b380b9099a13c436885dd12c52d2e4b3876912be02e426c8b4b05921b442ee84e312c5300e113838e97f31d3c37d485b8c421a5437e830f071d1ef655588b111891bbe4208bfc83430234045806d1e7502e642d8977017213544b186ef17f102e642d89771e66300c4b18c11014e3ce42dd8bf90bd6254c60486d1112e1ecc05c8c631c5d02e679c85bb1e663044053885b12ee2fe42f5895318121b444468c631e7216ec7998c11014e216c4bb8bf90bd6254c60486d1112a2ccc63085e512fe300c4b18aff01721f844ab80a7120e2304615894f015600c43c281a11b4209ec4af8f37162d02e67998c0312c6216c4bb8f3917f217944bf8f4115fe16ec60880a70bd6254c60486d1112a2ccc6308957120e02043de80b91856253c05780310f56068613881a103cd30ae046808b05a2039a3dec0a7120e02340458081015602cc4a787ab01ce198c16b870d069a257a05ccc11014e216c4bb8f3917f217ac4a98c09120e23043c087bd01713026046808b181102e67998c0312c6216c4bb8f3917f217944bf8f4115fe31842f589530b76304448380810da2225444c8b330f2602e405780310f56198c138870d04a2079a05cc957014e0234045894f0172039c096812705ae30ac4af4c6190b625dc79c8bf90bca25fc2f589530b7630440538c0312c63ccc483808d0116020446080b1016e02d4160894f0da2039c4468aff153e16746308c631c5e3d041ac8a9298c30b040d18b5118c10d661ac86630e193d062ce854a9e731b0c4b98f391e7f164c79ec19310093ce63618f3912e53cee05f80e698ef25fc5cbcb9712f53046799807100a62fe40658c77098a10ac3f488af0e0a304479cc97b0d8218dc4c34c0398062fe2604c2b70596302279bc33d0e1131de048808d0a5a14e42bb896e9807216c4bb86ef8bd21bba42dcf3718c6300c4468c7717f23ce442d89629e7316745bd485b8b36216c2fd83d312fe1c4c32d8a9c98ef1c04048808d00da01c463b4c038e020244046806d00e2300c63bc4d112de155406585769807318c79b8f33011e023436186d112e61b0415b89871806257c19883bb0ece25fc32d8c4f07c231dc3894f378b36024404580710b76172c79a896298c714e44b7808d0a5a024463185769e6b0fc420e4f338e421cb422e896e9e630d7c798810f15313cc616682969e5f181c796c2db0db93cae19383069e531cac3824019856200641574f27867e248c702ce0505f13c9610a861c9e3b0a6414a811b1e393c8e14a8f2186460c940304f1f85320a542c985950236113c78ec24100c121ee3c5887a9e3717d45824f1985ce0ba401c4f1789ae317278ac451023e0182789ca9b06721bea788c1bb0b653c3e1b7871a9e1b1d44785c68706da1c62784c75716593c1e4ab800711413c167818a0b0e5e29ea781c7230e762832780ca0b13ea32b44ee4013802600442c34eef814a03ea425c94f000e212a774c2ad05623b8e0a080bc9d33107c74c841a9dbb3b6c15082a3035602c44cf490f84f61d244874edb954e28a276cc1ed0db23b2e25682989d9309e43ce4ec780de) (ReplayFast.packedGroup 6 0x2edc028804f00e2014c21588051e4a0cec5e7468b80da25ec3458977011a25bc4bf848b176e0f1426d85dd12ce0f841fb88270b3a3b1a5e7c4b319060a6a5a5c0cb179d1afe0368b4b021a25cc048808f191a17e43b686be991b25ec5db8c8d00e201bc687868d021a25cc038890a9a1f04344b98b4b0bce3cfa647c5e715ed31e608689730122023c63c4c8d96962edc3ab810d12e60b8c5b686dd096a163414c4b4b93061b044c380cb1695321e299850f0ab92d2e086897306622d2a57ecafd0da131de2e58b9712ed30ee01882c503d130a603883ef100a05e42da4bb7976e2f160868f3d12e51a2e03880530cf61a2a5dbc10d176e25ca036c06d12f52ede4bd859700db04344b986210c6e01b2589c3750559241e2678b7a9183132457084bc910b0434646406d80da261a415c53d0cc23ca2231c5f915bd022e18a8eb480db1b044c1806d010304344b98601011e022c040443f81460b9414c408183322f12036c10d12e6254c036808112ee10fc4c185df18ed10fe4a9806d010225dc0868973190e258c2f08c76810304344b985cd0b9e260c643896280db30ec03684ab021a25cc4a9808112ee179c21f83d90b6219642da8967190e258c372808d12de01bc02880530b2216540bc81c708c625fc32a88850cf6262a21fc953010225dc0868973087e31da389c19f1625118e08689730bce164423186ab0d1f0b4c36e4463821a25cc643807104a110fe4a9808112ee04344b9808d12de321c4b18c59129e137401880710e7a122c1fe8c2111021a7c32c825187de2c9a040c967011a25bc0868973190e258c62c894f09ba00c41f0825112fe122c415808084a304344b98c8712c6259c1f08c59129e024404785f904a2257c3b68de70dba1af44ab82b70cb206ac05885a71dd621ca128c10d12e617e4643896318b2253c048808f04a2262c3a98c8e84a302344b7874102aa0f8426e85391672214c5db855e80db04344b9895300da2c844bb8251185225fa128c08d12de04344b98c8712c631644a784dd0062122c0408c211b760ff41e2871312cd0206046896f09161cf442b888119262f8c34f895f04e209dc32c808d12de1cf448380811182196c32e898b1c821d5c779406d92a631644a7810d12e6321c4b182b700da17e44bf825105c6257a128c08d12de122c39e84dd00620204460825080db0adc046896f021a25cc643896312a631644a784dd00620204460806d12fe1cf424582e312be09460aa827b1926220444388890fce30843ca879303ce07a46dd83fd0aca158c1cb83951d0a0944114843f08c501b608689730122023c0378071192e01b44af876d15d61afc35e862f0d1d01b64c5808d12de0adc4a9810d12e6321c4b1894f006201bc036807102aa0b4c4ab8c950f7e2bfc7a64c95811a25bc0868973190e258c26e8f6701a9322e3b68d8a98971d5c0814c259122324a609c4d11155302e0bd819c900f0c9c37e431b900e0c6a5fdc2150c312fde051829a83430b9427580a31a1d04360868f5f129d04360d0898b0d8a1b0c4c3898301961fbc4af810d17ed2ede046896f00de01b4038850f12d521ee1b28718821b02344b7874902aa06844c580cb0e961bec43d830f0d220c9c4ad810d12ae0cfc1c88f4f1021043608680c10b020b4c59f86dd17f62b5c76c8ba389d2183a43dc74b01820adc36e86df0662257c16282bb12a6255c76c8bfb15ad1fbe3a88b9a8eff1ff4152410d982604344b185810342262c037805100a617cc43d84e90db61d2c32b897b0cf618642d98f471bb104363bf81a113160fcc5d18bb712fe1b0c4c187ef12be04344a985f512f601c433d8f62821b02344b7874902aa122c26e808111820b14018827b1ec2079c3f58b330fce2d8c57388131102035c6dd83fd122638f435486a7021a0f24116825508c51fbe64586c30fde260a5dbc1a1131621ec6094ba38342262c2eb85d3130625fc43dc753184919a643d86688eff1dfc5d1819f0b7201c41f74ba38342302c4c548ed86d62eda3bfc19f1896255c64a89830efe02344b781a113162e8c4bf8c9513061d0c26f88ed111a22642ce87931bf23d9405382b5067a0dac4af8155072a09ec58589529bf3068479d898a989706844c5819f174625fc046896f1bf23d9c62587fd0ffe1ecc44c88ed130617cc4b385b509a63d92476c4df0e8623b27b3c0b112cd312e0d0898b1bf2312a7b2c3d9098e259a6fcc2bb057e0b0c4af89531e12260a625c19f05460cf46254c95834232544c54c4b8342262c6258983192b17cc60585b2989706844c58ba312fe02344b784df0e8623b4446859d12f619ec38f85b90a5a0f646a98966974719c45d141a1982606844af86c50fde261a607c3d709712ffe1528b6903c92fc660b870c8343259c6258c1317fe06845f88977181e322a625cc131896258c046896f1ebe253c29c81a117fe325432c873512a60b147b0897f1eca25dc60783e112f6261c59c880d1bf23d1c4ad4f6580e217b47b1c3ef0b613d862ed8031058a055413d848b0ac6215c42c87e7184222440f48dbb0b0a2f72625cc1317fe06847ad8c4a9ebf31646094f5d89da391264ac08d12de259c26784d312c6253c16e892b189725dc64a8c4a9eb318140644de5844e08b41cb4c5f8a7a37925ffc1a117fe16ec7ac89830bb216fc2e8895312ee))) (q (ReplayFast.packedGroup 6 0x28bc51184cd09ca378c5128d6102aa143c61c87089eeb2b1c4fd87011e9e28bc7ba8f77099a12a425684e509d2378c5128d61141e055438488b30f2a158c2458a2d052e1d7c7bd4f779eea2b1c4fd87011e9e28bc36f87611ac21c2445a87931e9e28bc36f88bb14463ddc4cb8ea301463a5437986f1053212e40bd84431f0718745154f778dbe1d84512875f145a03047bb89cd1dd206d44d98f8184f638f27bbc2bb1eee259c4d9830f1eff062c14a4f75958e27ec7a78a2f14460adc17482d305ce265c4e689b31eea3ddc51287610a3e0ba41d48f7d8df63dee37b8f798c8e3a527bbcf4b115e22d43fc87931db638f46f9827b14593dd615b8f4f145e288c25484e50dae1bec512830f12ce36447a54ac79e9e28bc5638a251ee3139475f4ac794463d3c51788bb0a661c24456889f1ee228c41718ac7052a064c7b9c6c5144d2b1e7a78a2f05c62b1a7b8cf4f1ed628ba6c2c5b31b0a16d27b5c7631ed52b1e1878ac7144622ec28786ed0d8a188451383d50326165a66bccd714593d3e7a786c114613dbe3418a2a842308440034f6d8a3e2ec27b5cd6f14553da61e786129ecf063c19b829a9ecb16e42d985e907dd3d8e34387189ebf070c0da86109e9f22ec3618a27032635167a78337067235127a7c29b1bd212c459786fc9df70c2c73bc13d01f502462f4809086570cac19480609a8b01845978d44985f0a54617829a9807153c73b422d845a300a114c2291df53d3615c81a316a13d1e07d8061027a0ca410483069e2b0adc14c404f809e3c5278cc04f1e313c760278f1c9e47013c7914f1f809e3c7a0c2c04f030900160278004958f013c5634e95809e3a52597c04f165d3a960278ea49a07013c6814d6f809e35ba73ec04f1cf90ea602783a89a8f013c6a34335809e0cd255ac04f15692e760278b9c800f013c0034cb9809e32e2328c04f0ca132de0278cb69a0b013c6824bbf809e2efa5b5c04f16d52ca60278b2891cb013c4724b0d809e2c32562c04f158900e602780388077013c01d4abf809e2afa030c04f00c11ea602787a89537013c54d4aa5809e2a9222dc30b060e04f422d4f3f87da16da79eca41119229ea30dc6310c353cee2978b7a9e430a640c580289e27045c7504f05859213643684c6789aa319a779c04f1d2a1be476cc23f053537b60278dec9d8f013c0cc8aef0b2a113c78e4ea994ea0d2c5034e9b93a206ac5234cc38cb6171c661444b8af215f422584a29d2f013c7904e87847a391e08f833a9c87090411f829c9c6f013c54d86189bdf013c6f7498b809e0ac42da898b0b65336666c869e9c43388439b873914953886526873d14e1383639b873b140d341e0a28d0688ff0d2c1a98a0b1a3e27d21efc3df08fe0ff26fdc267038d37e671084c69bef013c28e852100c137d660b85a297e3196c5f88b7c9bb31ccc1a5870c842f098410b4dab809e3c4c37b4da79e0a29da6c5c9e10e5e27ca6a6c8710f66133c29c8b7a9a7f06ac2e785a4920b0bb43b689049a1f11c42154c958bea16ca646c6870e3d320e08a816898f717942d94c798bd216ca63bcb7509790fde24383c907ed31962a786770e2d11a62348df685530d4c1544c5b894615d262cc14d1aad30fe0db81fc985302c474f4c0793e2188c4f54bcf85760cfc4b14bc58b8216f450d4ba1809e2e825dbc66d14d92e9e1bd8b96973f1a0438b4b978d061c625b9c2690d112d2e02780071139262e0a08abe930f1a04515498384ce020602780808713135c1c4497f870a3aa2278c2bb09e1255e26f895690b7013c0878060907f1a4c42d418389a620fa008c01103050e2615c838892f7009474b49778046369a4b9c4d71d3525be39a8e4292cf1cd471b49638e8237d24afc0851c19256e4778daa92af0b24603408b8e7e022a295c4cf0a55254e3218c64929f1d14743490b899e37ea1f4c3c107d122e623d8d3e910b178c6a6412f811204ba1e5c3bf0795211e12f8dd88d7f05ec723468b809e001c423410d8cf6275a065c04f000e22e2048cba7011f013c0038936811b013c5b94081800e00aa038c2dd1c5501be19086fa80db0b341b582ac80a70d4c150405185a6246a027c10d12e6013c4b183d300da2f142cb404f821a25cc046896f0122023c35f895f009e2214028898700de260c2fc8c790b261ae43a981810cb2262c038868b12ae020416989530dc213340298155058a00c440288af019520163e187e701aa23740f2405380de014a345c6bf12be01bc4c1808112a60ae434588af0f8602344b78c59129e05540188c948d1701444c3806f1306013c4428c790ea6262c0478091021a25cc2fc86b90cb202344b780cb918a259a038c06f130602044a985cf12ee04344b98b97009d01be61f8051809e2214028898b01962f9a028c08d12de1afc4af810d12e6013c63d89830e8e22140378051111a2bfc06586fd064e256c1a28b9e80df04344b9804f18f631dc4c14051811a25bc35f895f0e8e136c0278885021a25cc36882c7018e254a027c10d12e6013c03686bf07e6023402880cb0dee1de403785e71852164a037c04f131602344b7897f09162edc1e289770b8e196c4b384cf07c20fdc54e882680a7316c4c14051930e25ec35f808d009e1ddc0868973176e01b4037807112161a34360898309562baa027c06d0d16260c5a5897b0d7e) (q (ReplayFast.packedGroup 6 0x277284dc2b5055a0b4469550999456292484584bca12f36444b35095982e1c3a849c99709aa2652848d08b0e113bc64fa835313b910360748ef101c9102e206840b0ae9423e4f58345140142364fa83451415422e4f783451409422613f86baa10f0cfc5005085a0a61c1c45888910d4e29a2841ca730e8a282a840c20d0c3941fe83f8a4f14ee1d1c505507fa0fe28243a08a4ca0ff1ce439d89fea0fb1d5c5b6507ba0f641f4525873313fd41f63988735140d41ee5288a750e92283283cca710e62293281dc72f0e56281a7f8cff1207541de08e811f053541d61678298a0e727940588990a0e33e4472a506f84d21c5a836c39f074215f2835ca4d14e21d245044f9d85923e72833d06720d33834538873f1411419e5058a770e8a29ca832c2d10531418e8318a4f0e6a282a831c7290e4e27fa830cb4b20bf001c7f2490f93ea293c4ee8a0b14ca29cc48789c2a0bb001c42e505b949e13445185059a022415282bce9705352d665ac8fd0a0ab29643628a76a0a7297c32d8a68a0a33f1453d8a770e5629ca827c9ed0cb627c276dc9cd1db626ca817cf9105353fc67f8902f0e7e2832007c00f118d413603e837e92e706ac4b9504b8eda2bc281ad0351c3d3fae7f58a070e82292a824c2e5052d411e7f2889ca08b1cb4525504394ea29443a18a789f8b3f1453c872514e141065398a0b0e92293a81fcff514f629cc3988a4ea07b017402f833aa07729ec539873314153f163918fc4a07309ec50050378eee1b7a81acd9112dd40ce132820f02fd40c61bb8379000d40be3928ff0976b2ed4536502d94aa1b1453650038e121c1c801865b200940ae74a86fca05309a41308618a04f26ac359898ea04b0df41bd8006a047407c052818f00c1406e5408a1d145e133c526500ba01629e480d8a7aa0431b0c52a4c83852a0a6c1688c82a03f3e4480ec2cd0529406e39c8a50a0331b1452a50118d82404280bc3a1073a1aea805d017201629da80bc7230e5a293a781c2e11d41369e7818da6a02b1b0c535501394f21b0453d50118d86296a807ca79201b1b0c52e500b8e4e29327bfc2e71efd40261738294a00f29ec5188539149d3fb67f68a26a00b291c29c8a28a00729d4800ca2d0a72292a7ffc5a714320f845154ffd9b221aca7fdc3e114313fe605889a09fef29841f08a1a9feb3fcc53a872714953fce392873d14a13fc653a8729140d3fbe517853914990c8637e86f706421de27f6c53914893fae39f873d13fd3fa67108a7314ee1d0c5274fe78d822d2a7f2c6c510693f8e0a0813b06193f8613283829fbf04ec05f4e6581d2347401e4e5583320b7c14e48e58ed239544724771800e21e235ac7711cc908be35d86b504ae08bc2fe82869e073c0c504872914f13e560308f911f2930fe0c58c3e9fbb14bc26884c09fb719ec38f4fd9878a31d27ebc195053938ce0a981551c65316662c83949fab23e44eb4fd38bd616ca6bbc0ef1aed3f463a282c71b453f3e3a68f7890ef013443b862c9f9b0df42a8871e9f97269c5398d2f149d3f260dc82b49da3153c7684f3f8d0a3cfa33ac5b90ce619d40034fc786be0c227e2c73714e93f0e23d814504d2001a114c22904ea07a27e0c369011a0b341b38ba105613efe33f867d17413ef6506874514e93eee35e86b504760a1a7dcc2cf19a922ee00388ba9f6f0b3c7c94fb58e8e032a67ec1c501021a1467e4fb38626355a7d8c32f02d53ebe2ef89ba9f5b1e5c01a4f9d89be177c7ce86b29f5707fc0fe823705153ea6340871e9f4f0cec02e8117023e128c2bb4b65859600c43688b6501a52e66165803117321b427d2c23705113e8e23583ee9f43064c14c4f9f83363c742cb4f9d96b21b427ccc3750e3d0ede22887631f320edc08c80611f3708d41834f9988a208ec030811306113e5e1b787189f2b027c14b4f93837a0ac27c8c32f065a01827c7c44f00c13e3630f8917108d3e2e5c287c709ea183a7c4c2dd05b600e2680c3291a012fe628f8bf89f0f182427482db0dc13e161678f1c9f033e044c982bd131d3e0616482c313913dee51789a5147e29c450489f313b6293419f852f0e92060a09cc57f027215d27bccbbf1ef23dd27bbc4e90c0a325a7bac6f90dee149c74a4df58466086a61cc2e31199159e2f985668d671d247c0418d831a165217bcf4f145e22ec38086b3067a0d141a989fb139a2c8c16c82ad1ac2067c0be8179036a070c4d98a2905ee30e451586190cb2335e6fa8704987316ec2e18593144d0bde51588bb0d660d4c4e6833d068a27ec7a78a2f05b20ab40bc817d0e022c8c6b08a2305ee28c4563c7631add0bde3108a2506a627341a289fb0a1e2b1c38288ad113e1f4417b86ec958f0b6432c861f088e3c72359cf4f145e22ec56389fb1eea28c418a8c391eee335c384852d1ef61acc7c28a2c8d673d3c517876b0db61acc2ba8a2b0a4234127c2c7070cb2196c5158a291ee63e0e31c85e7164e16cc687817d0c3d3dee66b87071eea28c47a78a2f11761b1451381930b2617e42f38a2d0cb628a266bcf7514622b1c4fd8c391e9e28bc45d88ad0f9e22bc60a87f9062a1b1417c8a270406064c0bf819f1ef61b8459085bb0bf2335c5144f7b856e0b4c5a889cc9eef1c045118a251ac2143c38488ad113e1f3c3e886ed0a02188421082f904063e0a61cc7011e9e) (ReplayFast.packedGroup 6 0x2e660068e3296cb178c5b246f589c22e621dbc6f5076d3bce02f8ef2a25b170c8ac511380be444a1fbc5d307ed321e0038cc692ff1c9c64342f585ea25fa787c5511e1d3cee2cd912c9d63133c79d43a7874e3ac2897c2f5225d446e8d4911aa3e30b345d450938d8e424a8f7c47707dd013e120804e835b1e0c3cd8a91035a1df28f6c085010e0e5a8f5c6370b2547a629d814d0abd06b632f81ad0b45479e32e8a90a197432c4ea51e593f61cd451243ad8332433c1d68200a3c7478c2e785c7137d478e50d85c9136147864ee8caf1385477e3b78af6a3bb06648674f1f83263c7a8edc7570db9476627991d89e8713cc7a151d985e21b8a8ebc6210d3d475664982791c6542c685886bf0c39474e1748e2aa3a3264c19f898ea39f1fd45ebc2bb17ad473658a8a2aa3971d0450251c9940a1d04524519b8ff2466a8e3c5cf1371471652387491405470e54e887d0d4d35ee27a8d7a9bbb0cf46ee517b8e2e1a048bd51c194e6196c53d51bf94ae196c52e50ad80f642b28dec4510cad45de016807722ed46ee4db89d11d1627fa8dcc007001146568ca89ee9ccb0ba4279809f02c6399211cc23704720a6a8dbc757175546d60c08099053146ce52991b18d8a2992775c873057e02c477551af8d8a29ea206c0a305d213b420651ad89e635ea45bc3e1116d46164fa8a1f1386282c8c289dca35721cc3ff919aa3531d143a38a4aa237446c4ff51a78e8e280a6dec19b1b7946961b6836f1bd9468e0cd8596a293452453451a193e226b45f989e0a33f29848ceca0713b232bc4df519b94be28144eb8caf137946665158aa91341465e5248155134141360cc90748f0f01ec826424786f61c7a092c38f0722091c0928786832b06548675195996643aa8c9c07b00f21a228c8c75d17553c3e3ae8f0ea31f0b7c8a0517b8e3609a48bd518d9f9a0dec5a5518b8f5208cc19d5189826e05040734eaf800e3abc41a518786da0dbc5a55181a302298a8c2c3e12181460e35f8596a30332bc4ed517f800e20d28bec37b0e3145ee1be8b4a84932aac448865f0b4609243505179915e1fe427841f7847a08e40fb5177894a105a8baca4f09be269a8b9c21502fd45c65808f28a1bf29cc50590df13e945be08a8117052d45b63628a30a2d71bec35886fca2d302240428564a2cf080c17f424385ca26920c4c1890416090a8b2c1170af5458e74a86faa2c30b144b3448f9076123a332c66507ca16828afc37306e237b2247ca91091e05342b0515d810a021c1ca515b8936114a8acc1a90cce168a608c0250046169213ac2751821302e1188c0aa2af1d9437f5155814e2c5a8a9c0a7056145467e082ae9f3f017c7cf514f858e0b244c6514d982e30728a5c9f1152e27628a4cbf31409451e5f989bca28b02ac4bd5143934e137c3f95141833239f42cb513f8b1618e478e513d813e0a726ffc7991bfd10e63c5883d07f60ff421c8490a277053c3ce4f9ba0a61c1a18fc31f1f3544468888a78a273287c1f08a30a26f0dcc1b88006a26b15ec20985789f2b0b847ca5133800e22ec26a88508fe71b4436089c30596269a13ec7a70fe609f2898c3090616098410c512f9a6a375a896d05314dd444e82b8231222544ae84e89f4a25329243a48a04a24f08cc30e5125a1ce29ca891ca7b22431b1452e511fa14e293a88ec9e31362285c4e58caf13f141163959044a2371d0c5035119948a1cf452b4ffb9ff6313a88bd06314f629443a08a0ca10f421c4f54fbd9f7a29e4538873314113ef681d8fbca22b445453c8a090e6a293288ad1150e5e1cb44ff511594a21d1c50651139d2e0c1a888c9db06962822887ca011596274a542ca85057a0b044d7510d88da11ec35d510b9a9a2d32884c753194d441e3a9866d0e3144168298704a11319e43ad9088a20708240bf510194ce27145108a3313be28341c489a89d533aa44ec50ffa17a273287ec215061943ee18e8f02a1f3275c5658a04a1ef06042c350f58c2e42c434650f394ca296c53989c314162774878c65b184d07160e282aca1df3fdc51650ed93ee299c53a89c5141a35ac4ef50eb940a275c52f8d6b1379436686c88b4a1d31b1452950e78d8a295a872c6c513d5438e501833f13a9438619f8a04a0833fac8204c77949a406c5178c7717653fbe5268a1d14f2406c5178fef097a2b845bd50df8cb631ca860ccaf21821fea657c1ab195d22fe41688bea10702ec5d04e0d9c1a420a86ecd9118e5436e70f8dcd0e0943663c989ef14da292450289bd12de2682849d0931cda136450750d793c60d144fc4dd79bae27da86ac9ed068a280a869c34b13c13fbe7f78a78a1a342bc3824dcd9b9a281a867c2cf052943365238b4d1425432e5148bfd133d432650d89a313b23fdc66242278d4e089c34f4bdb936628b45ed89faa18f0f8419f8b5ca18b19b438e50c387c22254860caab1a7d42fe4f289cd13f60cfc76d50bd93962dec4ea50bb9ae225b285cc9f31382298c5388a091d16276a85bc7f9100542d6503833f13b140e681c89b89a83023c6a08936a01b4034361908ea1670b7c14c50b18c2e098c30e50afa15e196c4ec8d3113e142be4f68d3113a942b603c868ca157065414a50a98d8a274a853c6c5148942964f0834b138d1f263e482f8a147082c30e50a1984e3c1a84fca3114ca2dec50f509d867e))))) (q (q (q (ReplayFast.packedGroup 6 0x4bfe2f285b0a4b3496452352fd85ca07e2862c75b21894bee0be81c6811f3f6c33d837d011d4b4e0bc81ce98b3042462c52c58362168a961c0bb25a5421e84389d29cc705544ca45d98bae29c42ec8a568baf349473189c08ba317445388a570bae286a2e8c5d125862872770c9e913a20cfc4ff45d18ba24b1229dc53b1dc12a0e15e8a8287cb0f8c1f28ab109894be61888782a5ef374c52450318bce40c297ac08125e7374c82e485d800e2172978c30f1fa119fe2fa867ea5974b2c50b85d714a54bbe4c691ff135535666ac8a00a58f122c1ee8bdd258e158a976d2bb13d14b469688a170bba2982975c07900fa49f47ed52e993e6090c50452e7806e3ab279fc1bd1e7d4b9692b8a528bb317644df52e394ae29144ce89b92072244c5004ed9809e3b62970c6c31bd90636301818c9f930dec7e448a582aa229437652df8d8228c44d38d1913b94b760a58d568d7340ac74a8ed88833183401c841884af164c35c82570d7d4b6e0cd8592a5b3278c4f58f3113c94b5e5128f3114894b563a88d6ea5a70b4415752d18b8a172c50d424393b646045eb824313814b3e52f8a2b14323cc452a52cd807a037a0c8c1910b254b2e2df85cb14294b26555922aa58f0534764522b94be28ac50c922b1379446e1728ec6a0d7446c8354005800a1bea962c5dd14294b0e2e98a58a58329cc2e88a5aa57f29cc4e18bf314154af64fc89cb1d6a26c295dc9d1195a27fa5cccb9907f93f4e2eb85d9136106ee0dd8fd28feb293c4ee8a31138627d44d3827b17ae1fd471e52b9a0ae0c8c118830aa39f0cfc8e786b2a56f1d4c6bf52ab94e64aac50352b58ce22af27d5c1bd1f554ace1f8841ca56323c415a436789da0d9a957cc4d1aa52d761f08b5ca55b482450546ef913e1bba929cbc324a54aae4d189d9149628b44f892a9a39e2f3a953cc4d0ac5470e1f0848b23854a962768eb8a54729245e48a68a543280c4c989fb13f226bc77589c8a53f291c3a08a02a3f747ec532529d8bfe2b8a94dc4e916d934be26985c91a5d3c461b582d9055d3bae1f08d3f03563baa33fc67f1e214a661f7903099ab06f416d898b19a94a5e3b086daa52b278c4f885e113594a4e33f861ea5230a844ec528f9416270c50f8a4f1c66269a42ec081005a374c42e528d85d2249a945d16f02d92be63b68af8a5134904502528794160d2c4ee528588ee11ec2d8528385de249a940c47508e22faa93fc209061549f6818808d157e16ca93dc02b005a16d293cc763165940c62da89830b612b062fa83ef158240c290ac47508e216c223cc5b308f216d2818c3ef005616d264ec37906ee40c490a8c9d22fe1a2c5a58def0012188c39f91f6a4ef0ba456452758ed6181c8ec5273a4ca269a938c5c917e549be24c8138a38f06ac32d8b5e975b2eb450a91c714a549b6478830ca4d702c44c952698d8a27d2933c3270df54996362899ca4c7165411f8590871328c45328a1f134e270c1c489dc86cf0bc468e427f86ca1c6a08bc27f06ce045a930c05d00b6195a92fc8f3127225e43ce525d91d624c44b8879c99bf0bb43b68cdea4b73064699525993d227fc4e88caf136d47864fa91e11415107620e841b089212928ddd1a10d3e122c8dd8a4ea33f467c4f852579402274c65789b8984f27844d689eb184e271a92ac2a31b12434a857d0af199a429438652538076494630082e7240d2e665cc8562a49f0d3c6ab524ba4962b5a926c9e31dfe26b2925c08d166949260408faaa3c7478c53089bb0bc2285a923c34b16bd491616d8c40a487281452491971b3a158a920ca4914d228644d08e33137948fe37e8453065548f64488bf2822f0ee41d9811702d548ee60583069a37346c605523994ba46fc462523785de38aa91ac199201148ce3a98ca8a463445c382522f832645ca916c05b03362b12915c3e11a7d21a64348bf2a4530ba491252278c020b9c76352259d2e3c8c14b819b013e018277ec5c71df932760408ba1193a3c1a6ffc82d1bfe1eaa911c34704e60e52910c70514f5487e2458ec90d4d48761f185a09a5f0f846974fad9f5a035290dce1714d948661bc871a915314ec2b1469b8d4222a41cb424b84961a6c54881290ac502ce059878482a305442af5217829a158a90ac37706f2032a674c60519d145b68b68a26a42742a44ee5211a1ca27d2907c60115dd48363008b04a41713bc48d52098d8a2802903c1991e3e481610081fd04b2073a901c09519a133be1738ceea40326744e991ff97fa30345eb51fd9742020456b51e586f647928fdd185146147e60cf8e78a3ef16f46698869183947d627a8b54a3e7171c5a64cb18d7a32c435b4f6f91760db47b74b9786da2e5a8f2c7530cf21c62428c00710a13dbe7b78718a3ab0bc462051a98c123cb28bbd1e5146540d630284f5192d400e22684a49f3b1d2481a4f3b8e02400a719c4dd1c650ea63b083a8973302145cc4cf38e863e725b2c4e116c91bd62f186f4876f0edc6794f318b822d325bbc6911e752cde1928f30961b1d945bb8cb71ef923963b488e5166e2c328acc67b0eaa1c5c2a78719028a02342dc808f04c2187c81484471a1d40d600691d49c831cf472043ad859a0eb245bc4cf116d3d8601391769e8f1c9c81a40fd9e8e03f2719c7491ec10ea627283a89bb70f946ed42498b7a092213ec08704f9) (ReplayFast.packedGroup 6 0x29ea339c7a5144900ae0e1802a813b02742f68b0509da02741738bd1080219cc90947bb8d8a2772339c5ed15be1004852809d24660b9c5e8911f05ce2f0c01d8c3f0f4a1eec3398a0b0a1e27f23ddc9a70a1e26623d2ca310a1e288a339c27510f111fe53d9007046d0fae4f28275a2f22c4211bd1791595027628590a5080217b456f8f7d013a4adc3a98c970ce23ddc15b82e9099a02a411b89ff13a2266c512827510921ffc5eb89e922122cac55e8fbb06f211b42a9427597fa14b495a42378a1e4c92068ce590f3502a64d389c3149e282c4ee8a41143e28c40aa9331006202c472f409d8a163df485285ed15be445c04e8e45056e0ba405480d1134e270c50589dd14f605541a5900714622d1c26980b1097a20343df88af072a03543fc81d7054d0346285809d0152391417485ed15be42947be91170a1e358452189cf144626644fe86ab22f21c22054c5ed080237ca04ec5ed15be42942858f7d222e100426684ed09d219cc11b847f223e13b4266809d141a277c51989a90fae348c0aa80d10535027628789fd0a1e13b469189cf0a2e146427484ed099a02747b94003806205543e187f9184203547a683fd1b760fac05483bd000502761a58b110a7222bc45988b50f861fe43f487950f26003c6b884f1131a24344ca8f4d04ea38bc3cf87bb0f0a027405a8ddf0f4911fe88b89a71386293c50589dd14f6401c5188a1f08fe055415d803101622d1c671423789d217b42008d851eaa05e411b823f19763af2339c4e9080217b4339823d1eaa3612339c6730dae3b2a339c30f0bda1b7414685ed0dba0adc2748adf214a142c7be91171ac219cc6da8a4909da1b1c99d850f14861aac99c533b934e282c4ee8a7b146211fc0c14f7d8ebe3df299cc4cd193e290c511899913fa26d44a580310e6a2d1c0aa8ce29b971fa44578dcaa5db1fe48cc525586160c1c09e8ef68ce70fbc7d1807d0ce542962f6876b09ca1b6a6ebcdd7225e42928b0c9e10e5227d2387c7070e1e150c99d4bb99296288a355c9cf069627f2200c5ed2672064c6dc840125fe1aac36d84e508024bfc33885ed26723c7c16981931b721aac36d86410c5e19643218ac505d216549138adf222e12d471a905721b2333a200c4010ed64582200c5ed2672064c2ca922717722b7c36d84011f460fbc339c6731f75458699c81931b72190c32086210bda3c7c17482d3056e2b1456f87210ea61aac63d819f244e029471a829b20ae35841878d33115e22b445a87f9113e1e4c97691610dda143c4e78a231296495299ec997144a308c4fd533b94621ca44fd53398bda49ea8b0c9a71386282c8b089f4a1a70c5437642a9999e22bc3fc82a70552434a6f9c6db0ed637cc88f4e918c0e2c12410ca7b23821c12232c81d10421e9c0268465044d23b632c871e837306e447640058a3e00126e5c8a3109a0a7c69987050a1e140c07586c10d8a28245008dcb1d220c3c74b86ed07aa18842c84e91853e34cc7488708a66f274429989ce999f333c8528706a66b42ac030533385ce1b7a998c0b109a622aa7a8c6251ea14cbe3f48ee4a65b209c2ce8eb0a657139494b532983360182991d1ff13bd3a363208c7e96c30f6459347d789da3a3451941578eda2d820a8c51102a1049e245810b0ac6049c4af81570fae1e0c313826d0d5144ee0278f749f2717d436e4f539ea616048924f5394d20b7429785811f2613b43e387210e961d8c53a8a071ea622bc3f4913b25173a8c05186f31d2a46261e784b89ea71c2470f8705067a27c432c8b9d1a020c9c7a94f9389da3e4a66ac5f519a93e4e8fa8a1b05ba1b843e38d4f0b761c843a58a611fee29d47c98845116e2aac19e91f90b493e4e16e91f514363ac42678a611156029c7c9513b85a6155c01e8a1b099e22ac0538b3501ce4624945426f871e0e44137913a957f050c2a94a8d96762a341b48abe87a3018459783d085d713ac99182eb006e4c9e05180e4a64b1b1451b532385d6028c79041cf84ce073a990c26f068238f298fc6f7089a15fa880c46f08f615f271ad101263e38d2880c0a522020a6c98fc19310f1440698d89a9263a283498f811f13be0aec510805d061e3a5474b8a7b13ee375c5199227220221e45218aa909ae179c57581930fee47fc3908593113e1f3c31082fb09f61bb208fc0a505a6032414c82970b1a047c25c531fa63a283498d89a91442029402e84cd09ca29440aa9321263e277c82682d3138a0a5c16280311d2a3a5c5218d6114f627dc287855f10ae217c3e1879301aa37744b1531fa63a139498f932180b6017439091171d2a32e437d531f89ca294451984cd263a283498d89a9014a01746b08e5d18ae29ec2858e950df61b5c14b531d85c6355298dc367007a3c4e05282e909da3c4c0744abb857206ac55d8c1ca6330cc43b186f8a62f1d8437c86f70a47148c74a4f23852e3c8c052823f00c139762ab8a431ac2143c62b40d18132290c0688e5d11552efe5df86ab0df94c565fc8bb102362cba822d045208504a6094812705454c4e4fa89f10e7e2782988c2bb13494c3e3618a56848f1a0c123408f9fb60dec047530d8bd62bba985c3750e354c264d782cb1325382e13d81a71c160e52983c6870e2d3ed66f68fb51cf54c1603f86eca13b17d45f647f593ea42743fa530391224afa980c7b3098d)) (q (ReplayFast.packedGroup 6 0x4ccc40d4127800e2e84040812715b10f265ca8c04824f22ec0058e7b0eaa049c05887c71095092e64d85a6824f217434581ab003a032c15c800707a200242e488bb04f6002c73d8755022a049c3d984c50a5a0a943fd87f91122204438d8717067a19641ca86a7028e3932093c1ab05721dfa00ec01d00163afc73d406991b2150c6c9401d8016139473d400b8016007442e868a803b0074428855707a2001c016802700d2049c20e4069803a21442748068824f0074274885080d3001c00e88510bfe166c00585570aa60f4482f889d0e96326434480691b5612dc7798cb880d300b40138f61082e18f4651400b803a214400383d100121dc4034868b0cb6155c3b8800707a2007442880690d1622ec29c8115005a009c00587050b7622bc20e87e909ea47f44258bfd1e0d01a62f9927a801722ec3b885390e0a22bc60a88bb243a14e400381151002002c5d080810e0a376c45787e9098a168c5588ad8803b22ec00383d10012007434585c700d21dc432d910a80d3001c1e88009003a1a2c2e3848b0aae154c45d811512d614bc75888450fd2224442b855d0a1624fc44e874b19321bdc32c91d6803b001c1f9801d1582206a00ec007005a020400e92f30ee100760348031000e0f44004802d206220d42e9848b11760454400800b003a14e44498127049636ec1e48be5116222cc4488795044e1a9c085856304e2386a125c5390ba6122c413882d18422bfc42c88810e1a042c1138db70d4e1a7c3c1824a824f3d04413890a80d3001c1e88009005a40c441a85d3091622ec08a8801001621743b885391126049c0348f4107ba214c43e882707ee042c62f8eff044e2092093c8bb0a72001c016903107a200244498705000e0f4400488350ba6122c45d81151002002c00e88af116222cc3f488910f2a3bfc1138db70d3e042c2ae81271d5e1e2446c884f0a350f46003880b000e15544288027005a0f4473d881901963ddc3b888bb23fa3c1c7a588af0fd24cc4206884a8aab47f47838007117636d442589431bde3bac34585ed005a15524a1c60712861dc440c80cb23fa3c1c13a8e7b1d1b1dac27282e70dc536d600391fd004e10324a1c0070ea6250c7bc889c928725ac00388bb1032032c8fe8f07022a1b148bf85f9192e13942768e7b127e212c3a0852f18ad2066003888b16962b7c2fc8fe48ae313a40ab45559b6a41721e8c4ef128504562b8811510960ba41e8440b8a3e3d221e8c40b022b04548dc8007099a15c445d802d004e135c2698851128639ea08ac8bb022a21441e884d70817212c2668007004e2e8499343d1822a214445d84d710960ba42b841158d2215c42668007005a009c08a83d10daa106c20e929707a641821e8c571000e4a7482384cd000e00b4013840b0aaa0f4474a8bf88aab15c408a88bb1cf6134c40c440b899a15c46b9868b0d2204546778def000e4a7441a86db11761dc42aa865b081639ec269884b020635ec85080ca8817147c89a840b0972036c1d441158ae2247c08a80cb20c21d8c6b7905c822b001c2b88ba10102045456ccad7114104560038571123e20d4495868b099a1b843048def057209ec0d5811510962b64878877095b315c44668e7b09a622ea08ac3850ae2133400380271742039c0728147022a05b4466877116a21ccc1a587f910220e524a1c6051d1d2066174884a81c302840b180e08ae313346f68007128622ec26c884b004e00b48998ba11032105c051857101c1251e5fc851f04822ec240cc00707a6307a1e8c499128d00a61e9802d00e601dc03a80270052138c28f896b0836105c25c88bb0b7617a42fd86030bfe11f498a88e50d1600246f78ded0ee2032c81d827b0a86196c56c8f2880533a3403b807300ea0f4c0048e7b0052468c91f805d00be192c1e88c7d0b2e16ec30185ff0d1637bc6f6888b100e1d0c4a180cb10320b1c368888d153e32bc37e88a1051a006291fd1a300ee01cc03a83d3094a10ac82e86370b2e48fc85851a387a632e432691a2a687001c397872d0e464d060658e7b113a061482e533f8d8237b299dc2e70fad40de7489036a6730f846a688c2a5a74b4c100447f9462445c23f518d8e2e1c642a7918ca65b14b484f52f995621692673c51d19cd128665884a11f75465e19e91f8a2f31b145205127964e37ee6fd85b4a24300e420f4f7d8e6a279415087f9115e12f27aec5750afa04640b44f4d85b63472765d12700c13af629789ce9c8b2a0c26d86d09b3336644594df3a65a34ba6e5c27b0b8e122c01881550aca215c42c87e71842224460283fd0b3e3bf26b8c65b0b8e1ef26a5c54318dd1ef63de8b4c8943128402f8286926f1c243828d3321f20cf432c8b9d126d338e998899c97a30c4c97c4b7594f614cc5204acba32e28123ebcbd1214a100488f92b7214a35843eb8e451eba17b436e8721099a2f4495b809d214a100456f8acb08fe2dd4890447f88fe269a5bac5ed15be429404e92b717a2391426686dd0e423d743eb8acb08022dd42af8ce3115e1fa436284c5133a02c44e94ce3897a1aac6718f4b1a952dd620085ed15be214c57f86c5221d2b2e51989fb139a4cf45ba8aca9a9705544c74ce39416264c4e48dcb17f932ee4ff89d113362f5c4f4447f941611fc4ee409d813a21e616987d78bda1f5c015898a8faf00ac73c47a59a96) (q (ReplayFast.packedGroup 6 0x3be2797c27b0baa0782783c4ed05d24c9a779c2e916413abe03d807d0701009e13d85e1192618840134d959b2a3ac2291cdab0a461492747c0a715ad3a2650f86c514290e0e1858307027a0e0a73dc65b1d8139ce4578f4a9c9b286c3a489f89c3731a437c4def989a2dea6f6c8830ab900763a4848b003920864108a649b9f0b4c78f81991b9e02f400c4dcf85a6006403c8141039239e26dad16f02d5350e10a830a98cb1d64632418d80e60f4c0c641c18382350c2d94d8da12628bc4d284d7143904ae6c689a500e639b40c98a1d0bd204aa6c6cd8d0bd2424a6c9c5930b22066c1ea80609b1b01cc8498193025515d665b85751b561bdc22686529a8308fc0ce4d1b8bd63b1a4a1c67b1286374a604c07d0cfa302232bc23f0cad343644186a499ff3fb452e4013802623aa1b1c363060d33ae02e805b065e027c72a8656998f01e468d4ca394f228bc0348a3e83f30b7c0fc8331194532563b18af683f301dc2278c7505be01cc0db818b02fe07e43278615192a41620fcc5f1050a07e2660c2df19470a5403ac18b00e701cc03a407785be35547c8933480eb01dc03a8006993729e44d28a3f13b627cc517854319d634c2648c4f70971321e85b82f898bf06f42f88e729877181c2768f2f00764b4c0ff4c398a86290260fc9ed140627545eb899e981f26742ea898c97cb29142ea89b6974328dc2ea89b4973f296c2ea89c2972b30644644b4b833e2d7a572c179038d2b664648ac195c22362404c543101223224b5c37b06fa3cfc0034943908e187a49fc603223524de0108023054a245245ec51f0df522ee38282550e112286268855e913b18048ed48939e1e1d545cb888b800e153c5cf485d8bc22ccc4168c051a1a0fea428c543126d15be2ff891f07a64a7478c841f0ade324425c484f8eaa1b6a425c9bd05b6275a349c6930d2a0e5a41ac37d000d149637d85251a05202e33686188d17289c500920113d505be0b7874b0df632e42588ef28a371e1c38c847b0e3505be751859b010235845e1851b10160b8c345816f103732e42588f6682df0b8c5e1803901021bec37e86d515360294959807b01fe05bc090480b9ac2020414b8b09014a12c41e8868a8ee30b8c584468b8b3641ec53790af20a622bc8cd8c268b4f01f41c1445b85a60a5a10cc9a113ae08262698c5681030824403868b064e0204597864b014a3c8c02c86d70b1e12e2040c45b0412201c345875f064e1dc410c880b103602040308653014a085469640818d16169c227844d010200e409386d5083d206e34588070c421d7c3a587610e42206404081270daa2ebc6c28a6f14be414c51592a31431206654d863d014a303a405c32704be05f467f8d2d014a2a6a10cc68b0ebe1d8c45e85a7064e1b5c36984e9052a3c8c01d817b181618f410c825f03fd1dc63458209100e1d7c3a587630ec20c9c795830b027a1dc477782969003267c5308a4717d2285a3b8c30b027a0b4c78c86d50dae49541c18fe100fa400c2d98f351dde1cbe76184b888b70824403805b046a032a104c32708b632e4104851a8d170c9c37c86fb08b608d465c45a7864e3a8a28dc07700ea01cc00540cb864e032a093c327052a0a5c6058115814a032e77d8f2a81030c9c1738f7f21560a5c79180a50c7a3a2407d8079027a0864795402d864e1be437d8ae5165e19340899077032644c2014c74b05c64c64198907d0fde00b401488e509de183a016c33126320b8c3a58f8b165e162c89e402980520ed438d81191a9100a61b7836d1cde0eec11d8288804f30ec6e78dba803b055426e8564800f00743b88007005a009c97a868a803b002c6f69343001637b47f385a7004e1a2c003802d003a19646a0401d801637b400e8def058e00a44468aff1742001c04080ca805300746f7800b1bda045400386c3189245fc014885081971c1c19e834b056a2282013c0071742020440088a10a36001c0058ded003a37bc09380cb058e173408a80270ee21cbc368888d15fe22ec464880a887300c421c4801801637b400e8def024e032c16385cd022a009c3b8872f0da2223454f81ab16a11dfe1608d8c804f002c6f68007183e002c6f680271fcd1c360d58895155617342d140278efe001c013801d1bde002c6f685cd022a1c3406582c70da222342ce802910a225ac3a78e7b1d623d3a3bfcab520b91c3696a905c8b4f049c06545558b9630c46334027824e155200ec007004e45fc0cc801d1a8a2272145c23b05151556065800b1bda001c39d8fb50e8a227458691b88a370cf415a43d195361bf21bfc74315d1049e003800b1bda222c7f3402780164b8200ed33f0017001c1e880090016009c00e8770804f009c0058721000e0f440048ba12496049c06587490e7e39ec44e9317190e33fc344871906fe1e3422d86fa824f002c00383d10012222c5a5873d187239ea013c02710ba1dc2013c00700160f44004801d8e621ccc39293408017001c0058e7b003a227482e8cc7262d00760938771003a032c5d0924b1e0e0d2c00383d1001200b437280271bde0ae482f8555224e146a2aad05f1742492c783801d01961b940138def024e1dc41a588bb000e0f4400485bb0bce17fc3458cc110a1009e00e83d1000e009c17392490c02411a28dd1c70d1510760d58b5e824f002c73d84e5001639ec3aa8007024e) (ReplayFast.packedGroup 6 0x13145bd80b11329222e5d3837d11151cfe516873f09493a2e62b87f90fd242fc5bd8c1e9b9f0b8c3ab903a98af348c4c989af057e2722252c4a51399252e4f489d113fe266c8ff8a24894b28c451489e513663a2c4fd411f823e18e49138dcf094a3a5c4a58073032648bc5ce90330399258e50d8a13141e26544fc8c571395252e34186810c2a002c1bc8306921f1d546ae837906ee222a252cdcf244e047c252913f0daa0b8c31c851b08564d7403987190e2e187c0a28210894b46ec6e792271d4a18dc3178621081e0adc17184a51e6a410403981931bd20c3c955890f1296204444088a30dda19cc95092a3221627b44cf8a4721c6258a951d2bd13c5442e1f0935f2546442a9afc50f091639944da494b8ff21fa492c911d217e307c26783e112954d763418615039a4d6e0399359832605fa79ac11f09ca213a6aec7550e361c643418fe0894b047c25284ef109d129620782e3244e46ec6e7811f0c7218bc2528d5d0f0e13a401c8f349abb18bc31c811f1b9e103c17184a5244e46ec01c935b253a1b5c6ae9358a6b7489c8dd8039023e1c6c7d493598dae3cd2252c4a508da4d5e3c38fa8a3773a948e9931a9b9f0b4c89f840f9e3e01ca08fc639023e3a5c914840f05a62f8489f8dcea337150c4e6834b13f539962e48c92881f047c31c8e97081e01cc10a819319ca40cc1c1440fa63a3a9208fcea5263a3a9431b862f081e0b4c08f913f09ca1ddc36e440f9fe238d43108dd7081e1ddc65b929d2636478c5c58f3b255622bc458865b0ff222448dd911c971729844f68a391376267c5018a4704f638f2207cff11c6a029429084e50ade103c73284b90b121b8415b92a1171627b48cd89d51452267c50b919389ae47fa5c5cdd7171622bc383865b23252e2e8f187f9182a467c85f8b8b2239103e1738199081e13cc68e535594f627d44ee8a31138630344d350a38776428c1da52b3a566278a6a6c65b149e28c450f8d4d23e5032e08e8cb90462032a9a9c2ad04b208129a8c52f1479250e48b8942a6870cc40fc86f8a147096c7d24e4381461fbc1708f751c8632e22bfc1f92619128e2bc857f0a9e128a105c527197218fc851820b1ec210aa004d34300124d34206534f9e2601829a6c0a31ea72a24039440d807a1032004c4ed26863d4c16e86e101464d2c00481931512183a9a5c0a320c94d260bc81caa68f1d5451e850f14954d0e8e990e714e62a9627a928b09ea1f1a194cd0306522a9465c86f69a071bec2948d029ea73d4c2798a8b0ec24d0a7a9cf5314954d1619c82969ea70ba49468a2d09da353c590803d147a295c7a9840ca6870ba45909124a6831d2c36d533f828a49f299ac0a31d6539762748e5c9963181c17689050eda0a142748c3b00fa32c2993c1530ac54c8e5248a5f14321ef451543a5977a0e947dc4ebd93a23af44e64d4f89da0bc46a753158b6607bc35e4e6f87760ecc09b8e6ea60f0b6c6a7530180ba31a48154a8985ce2a2297ac2f11f25411e51589a1208e4662979c71b16f24c1c1bc8006876f158c6268bfc80df1d2c0378365076d4b8613281cca48f17e464b444b8cb6491a08cc119026e112a08cc44b023205a296ec6810d06001a969c8f90cf60e640a285530a3622e423b8bea87531d7c27283a90dbd44c683d8d6f226229a2959c99109ba27a2951c4d7133549ee515924b87c23a745bd524989ae31aa3afc75f1ef132d665a8006a47f26c44d98b7b137548064fb89a9264628328fec353155147664eb89ef137a30344d051d793fa0d144f351b98e32051438b51ad800e154c33c8abca2ef45dc99e51a3828a1c628cdca290a8628e2733ce67146d316e13382590d6d21ee3ab887a822b0c9c08a80588233112c02e811918b52eae38d836f000d045e03c8116968b0abc5a281351b6908165d58f0f0409464e53a89f1147a28b42a18e1ea2af147c8ab4fb386820d0c1888fb2a2ff12c437e4b078c6e2c1c7004dfb9bf616c271ec345163236466c88e3c8f231e4400e513d8a5e315a89ac55f25ba157270dc7610a49377e6b6868a8f970ce470d42058a9e001a07cc2fb05f2377c07c87cb0f9a1e1410287888a4b36ac292804f262d36666cc8e1e981b02c415f8bfd181a3622899c76123b1449e1ec91269d770b9c0cc930d040208ec0cc8eba9fcf17847f350eba1d627ba898c7311491398e73189f8a24f1964593511ba16248547554c578e92315a885c99b197627443fe80b1260134a60a2855280af0f8402b4cb78c022fb22b3c2e30acd2ec60588d2926612d665ac86d08c9b193419b8339165e2ec2326c74f0c992ec665b8bb0960f2c1c37e50f1951e2322326c6f90df6193465b50b78c9a4b6a722c7470bc639127f0c54f1fc13bfe2f08efea15f0ba42798b20a1431d2c849c71b0e32464c83bc47b0aa541862fc868ea0bf00740aa84f90ac5417644f86ec918314e405388c0a08f30349984d8f8c5e363a207c601240e34742ca840f007540ee1da83bb04b60a22818c52f23fd3f9e77f8fe5988631ca7f0c551000d305e5a68c171d8101fe03f83969cbb1b8436f86050eed026e3a084d31cb9024e06a80d70126026a7dac76123593dfe09b81350569169e03d85a6955b2ab460e4f618c3211d430e4f498c32187c223842a9e7f1c5c38c8ca7028a001a4a5c4c1098e14bc4a54ef986e2)))) (q (q (ReplayFast.packedGroup 6 0x305496c4ac985e22b2277fc5c7182d3ade1b390e49d5b279c4f689f1135a172413d865b19c20e1472a88b111221a9c4b9847d0bfe01c427483d322413956299904e9ca71d2c9344add93e2196c67089ad0baa09ec1c288d312321c1445788b1116622d460a88910f2a1e4c89691a10d4e05443598627249d0b56142875b06d62d2416a8add026a3ec216ac36b05aa0eca722cd6f13dd35166a28e3d832601ca706c6a10d4a17742464cc9869e3322705c663069a1c1a6e5c53913c92a362f58a8d18c536663a78d8b91162e9c6a6cfe10e3533861c291611b161ccc65ac75f13e1319e7528d92919b23342a94c598e961c6261aca4f091629ca608cc2b003a26da5e4c2b91c1506b660881ac84df0b141374b93899e3cca58cc749243d2bf63a48c588153315c054473f870a1cfa558cd4d14f50aa614f82a892e71d2492649578e0248c2062d1e301890ede26983b688971ccc22547358e6a38f24a1c7351b3122e63af90a0823b1d2408e470d8b8e2f222bcd0692171026e13a809a80531d7c014455589aa1552290d3711fd112fe9b68fe8894719ec4a1445d83a239121f2c73516310dfe26d837e85af1d2477f42458cf6185a0b2c6c7208903164dd899f142e29840628a0282c30b1475b411d858a372a089ca731386282c0628a1e81c7269c4e18b65143d028631b862f023e29dc5328a310142269c089811d1c1a41449b889dd0c5e18dc70687211d4a18e40718b971fc1038e2908e0d02ca1c842bc857b09c611f450f897301c6270a08ec1130c6e28c408f8a770142269c26c8a410c5e29cc5328ea50c7218841228895111a224457f8e7b14f616740b089dd0586346405885550a5a131c50f82d714161d7408e86590e3a0cf422e411d82ca225444885c50c421a7c386847d138615ec027811d1ca90b5e1ec82d682c318dc3178a7314ca290408f8a77146218e475280a1048a223457f8e7b14f622544488113134e13643108161098a319c263852d143e0f648c88a0b05af0f4c0c684e3138600e46708e6482c318dc51880a1023e29dc53286391d4a18bc539824511321e4c4468aff02c20cf479e836b141618dc3178a731d4a0294039904d0326270c978829a848b28c453b89a709b2171478287f301c6282a0b0c0a70c6e28c408f8a770142269c3178a7314ca17140b08f05162e282a0b0c637146202844d380af014e047c53b84d91482299456d81130aae18bc53985c5130a2514310888f112a22343e8889115562bfc73d8a7b05ae1a7c3508245169a168425f8160848b09141398fe12322282a0b0c78b107a058216bca6515b6155c4c289450cb2197c476918d0f1614b47f0875d107a2dec50581611cca3f244e14161891a10c421d8500822718dc518811f14ee02844d384d9148218bc5398a650b8a26144a288ff1d4a04043108fe9149e4dbc089877b14164af41648f0512ae225444688990a1a224457f859d0f26208456d88ab015e3b2461a86a0822718dc9b78a4f0c5e047c7f48a3114ee02844d384d9148229cc5328ea50c72044c4468aff0b3a20844558d19014e2d244ee411394ee17143f980e3814a41c2050c6370c5e29cc08f8a7714ca17145208ea509463fa4527936f20b60b5c089816101421b441608b92814328c4532898511fe22342ce88e915b622ac84f83e3014e2ac444b8795112a2ccc2e280a109d60f4c9738ead01c612e44e1802f056e142c38681e70d321572089c2d7053e18dc08f8a770946416c9b78a4f0c5e3fa45208a3114e629942e2898511fe3a9450582bd0da2223454f859d11d2427c1f28f01014213ac1e984b9009e044c2c4cd4300e50b5e31b89dd0946047c317863705ae1dec3108ea51fd2293c53b905b0b1245ec0508afd0cb21c641ba837d0aa611cc45c861f02f6419257eca7314ee29942e2904d1416270c95f82c715f916265398a7714ca17148e0882111622244050904d257d0b5e31b811f14ee128c82d862f1fd228c45208a6514e63a940b082d70142162453d91c100d2353405384eb01c516261b58247196a3ea42c44cb5848e0dac16b85890d0211cc30f82ad02fa01ca2c4c2d71969091e03e80790aa6091a251c63714ca047c53b862f1d4a162472984a299d71d7467553718e4233ac8284e539462133426a88bf143d128e27384a299d72e9c1024b9399d6270a251cea50c6e18bc5208639094622fe05085211725128e0b184a30e42148472944a3943e28c45398d4b14f614843ae84a28b1328c45398a650b8a3834050852109ce12e42c483d300e6287c26a83e1117e029c2aa82b71e3d22fe05084e70a4212e41e2816301c2038c01782b7117e0fea9b7ca41149e14bc518482196ea20829b6c7211a1641029b5ca7b1a9a29929b4c52f1e6a1fa442b936721c6287a9b3c52f09163b4c2b1850f25794d9651e8a43147228446b88a22a27b279c95989910a1e44f29b1ca7314f629945208a1f134e28c486dc4d71a95413e38290db209d4d865328a412382287c60b8a30a6bf00244d151c7936a471c51c4e5382ca394a623cec107c2311a943d28714f54d7651485c91365002e3ab8b970e2e1c6c340836f00154af65278a0b02aa269a8ddc75715e1442e4db8eeb13350e261c48a0aa1c7284c5088995139627e428790cb89a644f285ec9dd138640ce51889a71dd6287a79ad0cb217a) (q (ReplayFast.packedGroup 6 0xf5c60885f5213a3ee45de83a50a6d30464f189f113d2122c0c0823d078a26b494a819d1b760f54418882d1f221fb442c8c1113c10ebe1698299052e08f478d8b2107ae067205dc2d31256353c2768d7d01464d2c751803d01ca08f47898c3d017601841d7816d0ec240f256ec2d3016630942768d7d01462b7425c43d785a6070c1eb4c25958202ca603c2c518092b7603984b100560a5c14c83ab0de6063c7234ac185a600ac1ebc2ad1dc62b5a19ac33509ca0f5c59f876113ea02cc06485e721c91e7e3b0921087af0cd427283d70ec227d43cf856f21c91e7e4f289c7066a0f5c3b780b309ca3c6c3aa89f70e42278c206899120e6135c4f38449958221421ebc9c701660cd42728ad513e2142c55786db15d61b7c4f185bb0bea0adc4d6840d1d7e26444f0803113ca41cc26b83d70972026405283a901a604e44fa93130f8a11f46038c2487af0f5c02e844902710cd619a89f1013a02ca19ac9e90f3e27dc56e83350a1a279a1f5c9f713d202cc6a783ea95bb14444f3479f93d2142c05989e70a1e27d43a586f70c422794297846513c61e7c276899115ba133c24580b3196a05542b183b710b2271c4488973135a0b6c7c949738bc2324a3cfc0b313d2279c28789f50e9611944f189e50a5e2bac36d89eb0bea26b43cf89e11c661f1c4c8446589d235ca19ac46513c225cc4fa87630a160cd44f7497393d2143c4f3467f85c624aa232c46513c619fc4f48991016624ac4f2827505a6271a33fd28d016511964f487310916365c6e5846509da19fc4b98dd9188125ce059873111a6256448c8b3d1de627aa33fc3f313d21a4405984651a9e4a546e58731091626b4649862104f613b46cb83850e02142c46989591232217c3c98eb705ba35f4590877713d62cf437e834f029a0c3c1c944659b96365c4f483f3070a1a44059899100764acc23285f513ca09d44e382db1f5619fc4f7446589160fcc398869111a6256448c89ad252a25cc64980310cc6379442f883118820ff459e846519f53796162827b02aa1e4c4898de50dd60c6a6e5c9e909161cc444387951bb23ccc4c881551b96158a799c3f313d202cc6a784ed007a3adc16e8dcb0ac6051c61e4eb78166353c2064dd993d2133c4f24d9787e61a444f480b30a7a19846cb8eb7252a25cc4f5887d15fe37644e38f33099a4acc16e8b209e673d044f24eb78cc20fcc2e9897310fa27942678f409b2f27a429e848b07e61cc40598d4f13224acc4f281551e823d12620c53f242d2cf62e9848b1d922c6435486630f4e3d42564c7611b5627ba42ec2c500622ccc42e8d97185527b627987c6816702cc4f68ac9135a310459e8b2305b2379c4f4891f13e23ea44c88f3313c539562ff8b90967b02cc72a8b3d0eaa27dc39084e515a627c456489ed0ade278c01e89e713ca0f842a18e7b21b622bc4c887e91e0e029c2654ead9116357259ece55167a3102569c5f915a539564f08c4101663ab42fc8e5501913ab64f889e91d6e2b244f18cb5188226b405989ed1d5a27dc4f284cf07c2279c6f988e913221fa46be88570e963b4c28789f49d6f310405984e900a1310656480b313da31047be8eb709d2247c1e985ff1e32107c20d846b20062e4275bc9ad1d6e271a7becac9135a271c4f680b309ca15bc75b4f3393ca37cc4f34c41938e2b244d680b313da17e47998f77192e278c2768c4113c93cce56489ad138e3ccc3b689e105721dac4f48dd713ee27b40d58f7c9e6702cc4f68ac9135a271c94e8eb793ca278c2068c419dd62642564c2e71d6e02cc4f6891f13c6310439089e515921d4c3b6876b13ee375c45b89e8959302cc4f28c410e42247c4f189ed1d6e271c4f88f3313d21d543b78ac913ee264432d8ccf265e22ba799c55713e2310439080b3123e278c75b84cf1e6622743a589e706ce4da2799c9f11e6627b2620cc4101653ade05986011e9a395605989ef023e12ac2c84e538a1e3152722cc4d1d6133c63aa83a898ab14bc62a8eb0816727ac0598e5313de27ac9348ce19a0644ec6d54cb58e821d2465a4add93c21e7e96a89ee8ab70b6c81b40b393d63adc05989e687d70fac4c840b3a1ca27d43cf89f713da43944fa80b315ba27a429989f10cb627ac2de88d312b224644f08ce11caa22bc45688b1182a1f444488db71c8a33c44d691a104f644b431386a713ca120c2ad921d0a02140c2128837009a03b43c54e4593d2264426989e4816727dc87289f5016627a456ec9ed13e2196c7b88add184f1d841d44add93da3ed45648c26816743944fa80b30f3f1d8c72240b393ee14cc4f689f10cb61cc438288af182a1fe44f589e10166264456e89e525b213c47c389c6816727ac4f889ed21ca27d44fb85330cb61cc438288af182a22c444888b30f2a3ec428889e10b7a36dc3f488d312b2246467889ad234209ec8968e3b0c4e1a9c4f28d570f3e22ac90e80b29f6327844f689f70cb616f43988db711a6256448c855f0aba05540a9814d090626447648cf10d4226b4313912d1aad32d665a89f49f533ea42fc8c8b89da322a7d4c9f105de27b4625891f1e6727dc39889e313ca133c6a589e69d6f1d7c9344cf193c227dc6708ac913d2279c4f6875f1caa22bc3f489e51d6247d44f14ac993c227b493a89f1159227dc670865b1d6e27d47da87612266333c6788601115e) (ReplayFast.packedGroup 6 0x1d2c8dc917d000e11dc6a2860f1c3b2fac0394dd98bfe295256accf10cb21d2c56a8b4589d22cfa56acc9918b20dac296811925110da65a28ad506d236d26d1c4d711b135ce08c8a6e9abb1374297810b1c3933c667885e72059353617484ed1e264cd2678ccf120a629b45348a19205a18045bb81191a9a292452f803d137a281469b811d134213b4174931b2669047626e811c96ef2ddc5334d4da05a33c45348a5f0c0228ec5bb8119149226f450c8c4b134237cc5154cf18bfe40b264ed1c114c92d962f38590965f122c4bf4ad58662428c14a49198eba3c2c6a648939126419a487c6c10d86282c6a28a0091bb14bc4fe48938dca3fc408c8fea90db15042a287aa909f21b473d47bb87c2135c6a9475599720cdc3aa46f596ca237437a47559972066c14d8cb9033614a459784b70b2d1abe4d589cb05ae2722344cfe12432001a33cc48b076d15f66028ee70fc912560cb81fa873f26f41bbc2b9154d0586087813a82331d544f6811906ee224c3aa84e502c21b7c5758ad30e2e1c6c5b9839f22010dde2728161023246ec4498755109e18042ff8aeb0a9e3c3c52f8a19137a26847b78eeb13ad04660b084e5109e17fc3aa8aeb15a60ddc4878d5d1d5a047c3c390291fc204621bbc75509ca05845758a5f02c213944278601137a28ac0b084e5109e17fc3aa86df1432268477582d313ad09a632f91e682c31d540b083770d0e3f8493b826909ca3afc34290a502321c6a1bbc75509ca1b7c173884f167e3afc134816115aa183c33c86770d5e3f84003857d026e3a8c75b4269892a000c3aa84e5109e16ec6ec8f7102c209a47f086870cb22b5493b8b3f0d8a33c41bb449582c209a47f0826304ce1c543aa84e50dbe0c1c1468f3284d30584272875504d2002c36f8b6f1ae61c6c836849516e509a60b0891904d21a242728dd90eaa35cc5b7891902c219643dd8c9d06f212544f68f5c8f771d54272884f0b7637646b98b6f02c2246432c8ad50006368c75687ba9b472dcc59f878692331d5438d47bb8d8a0dde50589dd14ca270c5568cae82c32b540b0875509ca2cfc48c87ba82c305843aa84e50dbe0b9c4278b3f1d7e0ddc56a8ef31e8a45645028ad50eaa0ddc2728ebf167e213c36f82e702c23bcc7a29159145649dc7b1875506ee000c2728b3f02c23afc56a884f0dbe0b9c7798f45214a368c2968cf1143e464c4d34f638d8a2b527a2c60f0ebe46c2779c59b1d6f183c3af86c523f5058693b8ad50d8a05846ae8eb682c31d542728b3f15aa1b140b089dd0a4a275a0b0c4e5109e17cc93b8ad50d8a05846788a6482c31d5493b8b6f0d8a05846788a7282c31d542728ebf167e213c2dd86df05ce17cc93b82b70d8a1c5c7f0826125c20cf475b8ef303563b743fd8b330a4a282c4d3816103023cce0bf80729de71d5427286df05ce33844e14eb799e229b26d1c71d0f0e04621bbc7190e2e0ddc7f0432b9da246e48be800681b70cac25c80db263d2b5656a890f14a92b5648c8a5b09ca3afc5008ad514ae1d5436f82e713722cfc4e99277133a000c04588110ff22f5c5134ad58eaa139436f82e713722cfc4e99277133a2b545b78a53142a3bac5134919a4ee33c2344c0810eaa139475f8b3f0a364c5c3af92771fc21c5c08c8575123218fc34442518ce209421dac2c51b450cb68648a2c8513057c1da83b9065a0a22751c755221235326f2cf631a9937662778609109d2cee2fa8b3a91fb23f40398f25042a4a0489b80071fc6332a6e5cbf31b2f310c7604cb59e2246dc02a847b157d1b8e3b584e50dc5322e2d282530b41316e1688ea098831db46be8c8b0c0e1032612c75325e611b479f4c118eb2329c7f08716979b0cf48aa88d897672d6c62445f18be206f42db4add80623682564cc19170d2abe32c806893ef028c2768d7d1e261dac75949e79fc21c723b2c6710bca36e43ad8c7b18b62b9209dc13b01f5102e3b2840a9323262c15649278a920d3c38449198ec22aba3cfc2dd124d14de2398d28875f0074059c85d10b1000e05983af000611266a780d3a51a1032001c0b300060b8c06990a50a6e4c4c224453781a6147c5644449875e000c17180d3016627d487285e709ca213c4fb856f13c626444e389e713ca41cc26b844887d71394148819b0b1e0cd66fb84b8853b38f42c940d380060b8c4f083af138e02cc06989f10ebe100490840d3932227a419a829d13c9000e4c883af138e0cd405987d7125627c429b89e92566000c4f2907301a61e7a14ed0cb13cd034e059892b13c63e4c4d68031075e271c15f89e51e7227ac4f487d713ce4cc442487b50d8a035406989f5028e026419890a30539000e059892b13c61f5c4f8853713d2122c9598991075e271c19a8721000626b42fa89e5123227dc1f58bb30a72278442b88530ec61fa457f89f51aa623141ec8bcc92330cd40598f090f3f279c86589e0800702cc4958537256627a43eb89f113220ebc4e380030e961d5c4fa89e1227a2792001c3af138e074439080b31256278c3eb89f113d2122c19a89f700061d8c90885e71e3e37ec4f283d9176614e4957400393ee271c15f85e113d2122c059859b11a624644f08dd704ea1acc6cb8003102114de05984e516421e7c36f43af95ba12cc05982d3125602ec01d899115ba1f5c19a8297053208f41d784cd09ca))) (q (ReplayFast.packedGroup 6 0x1fa460a88e911560f8c05583b300220cca72fc4d310ae217c3f4879311d2005c455932122891e964e28d730f4a3ab472f8eb794de2b1c8914e5f935228845288ee71466299c2e78e5f1bce29d46f98a429d5b1e944d48d7314a2288451984cf141a05547568a7b222e3adc7738a671de7394c5214ee78bce29bc71a8c669d6f448c756ca0d0f4a26a46b98a51144227143af8a751a8a29746b08e329d4719ac30c47a58f4a10326f7cea3222d1e9601e8d731a9a31c42768af30f4a179c89147a59afa1db453a84ed15e61c846b98a51144228cc2678a671ac21e946f78c1a9d471d7c83d4ae994a229d483d8ae89ccb055416280d49ae735cc53a8d9d8ebe139456991229ae701cc6b98d9d14ba39940c985930b2e1b542598fa09ccb29bc6ce8a5d1c6a3a926b9c4e5167e35cc5108d9d14ba13945758a67138a178472f840d1351397e51984d71466277c05883e103563a7a6e7c7611569367653786c51c3629ea6b9cd731b3a1d848914d9d9ae629bc29291229b2f01cc10a87a91a8535ce6b98a6f023e39526b9ccb314ba13bc2f99297235d32ce277856e96df186430e847508552bb636289b88707365c3534265860e49541c182650b650dce183837306e2001a3c6c76b16dd0eee94e891f05c61dda1d9c0af01562a4a1d3c76305c60cc41d983bb026e0e9c0b5425d96762ef412e8faa8d2701f41f740b3816635cc06dc78d15da1a4c06d865917de40624b5c96b1f711e3606d8aed14da1e342749340993326a4269920097df31e41e9807302f21652576ca2b15da19643c68cb3193229b45248a190cb229a43498aed01b6281451d84cf0a5e143c76788570fd22fbc2604679949e287c4ee936f134e4af433c40d181620aec0684d37899e4d9a64ccc9918b21d2c0a285530102146a664c4cd193e26644fe874917d132ce50c8a4901b631c46648cb3134133265768a04996719643498b3b137a29a426e848b0d26036c32c8031058a1a562f085b10b660f640cf869498e30b745984b7785de2cc2576c0b301b62c7c5374acb963e2972425ca051432292400e89a08f1b02cc537469587fa2bb460246938d2629b406d8a2b192a29a40598b770d2629b406d874b0db613a453480b316ee046452f91290d2a2b2c51d89a10cb21a4c5368c990a5a036c3a586dd149228646ce8df3076e212a34ac0b314d22ddc34980db14da1d2c5c2469394be29a40598b770232292439e80db0d261a545988c4b05e20b748ca469381b61a4c56a89a08d2719640598a6916ee21ec5028a3b0232292439e8d3701b60304349801d143213a406489d7041228aa34aca69134202cc5bb81191a6e1a4c5248695140a007450c873d01b632cc2748bc3019243aa34ac0b314d22ddc06d8b1e8d2729a40598b7701b62c7c53480b316ee04645248855113e1b1452a885f0f26216444888570fd2268432f873d1a6e036c5028acb0f1a1a546388cb30d26244c15b8ec7137931c653480b316ee04645248d3710ae1fa4502873d1456268451d84d30a5e086445582d306ea35e23c6ca3b11e624e439e86ed061e0c5c18c9235145626f426980171aae3992104c52f041102ce534870101b602cc536878d166213b436d82ef0eee1b1452a878d215e414a570ccc915c231c23c6c0db20a61e3452484e50dc20adc8ef8a05134202cc53686590d8a29542b782d305ce322450c89d7137a067c2f0803116a233c65b48c048f1b26843c68a05016629b406d82e30dc213346e78d9d19e225fc51d4cf193421e34502905301b6373c01d8af705c633c44de83a513ae215c3f48a2b266228ea6e7c0db0f1a281417184e90dc133c64d080b314da25e447989390cc2198c50c85e1006233c44168c211102352442c8e410a7228aa6a4c5e104ee18ac5f14cf19b3a286406d905313421e3450282e30dc2133432c83fd17df0f642d8478d8aae02cc38080db070a1ddc3478cf08167414c06d86590f1a28149958a4917de26846788b3b01b61e34502932b14922fbc4d08cf1147614cc0598d2b89d20322059c9bd13422924502873320a6286492084dd14aa02cc9214cf193ae09d45154bef81b62b561748b308f1b325406dccf101b628143b1810313421e348298cf101b628143b18103147617cc50c85f51456150c26b8ad505b22c8c1b44ad594561d8c081808123b125d626b8c0c91df397c46c40db8f1a29a43998cf1147623bc524876109ca1b7c51582b70a8600140018e1f115e0ba459f87f9134247f44eb400589ca1d8436f851f000a22f406d83a891df1e3482985f5070a17cc2f38a55007a155c6a68a3b0a664a223c6c78d19e229bc4778a0500531d2c08c802905ce1fbc98c92a50f9523be53781190cb233c43a591b91932154c4778c59070a02043c3478d8be617d4477840d19e229bc32c8c590e9646e464c88ef0bea179c08c878d0aa51f2e65c804f12e91e3603e874b023202043e5878d0a36352437d86f91b9e0b8c4bac23b1cdd23be5378cf10e9635f432c8cf10e9646e48be800708aa31641ba800319320dac29681190b762b548d485f505b61b7c2668f750c422fbc0cf81ed1f0a10bc6958a19149249ec4778975126a28e450191c51452267c0aa880110aa216442f87d1112238545ee8ec91bb302bc4704d2b943629849258a2c97df34ac5f74ad599e2196456a8dd91932) (q (ReplayFast.packedGroup 6 0x2592389c08701120b8c58f871323be1b844be84cd0fd6215c42c8c2111221aa4310862312e232945b283c51cd51fae266896d131242ec29c89648e7313cc06c87eb1302477c39c47eb88863ea2279c443130a13cc39dc6c1130113ce221898500ce01940318043007e010435184f30886261406c871312fa25b44ae81d10e76258401e87031a9a25341d7850f12d11cee38987228e73110c4c280d90e2625f42ea85e112e22584391cbef0cf6126a389c06700ca018c021803f00821004351c6c524b913ce4ae80d9214a25f427986a30baa17844b88cb312c113ce15b82c50dc213cc4a646a3a14a25f44ae80d9088616144c286a323da45741878315067a25642d5cce500e516164c2858512ba224c39d8741130242944b645858e422bdc4c087390e46380227ac62f1d45110e27a897101b218dc2218755100d110e8f590b70c6e16448588443197240aa2b0c6370b2247ac040911a89eb16144be84f50ac225743a287490e6638d44c0456189ea16144be856113021d0c3958e008ac3036464a44f581b207443618981192a25742b082b7058a290c370894d09ea16aa2b0c0d90d86260464a895d0b0a25f42ea8e1b12da1a8c8f6830f0ac225a2351c0d9010e020c40888130fce22440f387131c9515860408959010e021404485610c421aa444088890fce1e4c6ea839503020cfc3f545618102256404280890dfa1be4285874b02de14cc1a285611c6245722d7c4450c3916163af873681b3161469089811c36161406c81d10be616ae01e8ac712ba0b142d745858082010c031806500ce00fc2d5858524b90366020804300c60194033803f0b5649740e88d21130217cc4b0803d01b21a8c2c247eb97c22552381c96d099e2592351c4cd0ee2386c4b684dd0b5f35344a640d99a4226042f989610bda25f4020804300c60194033803f0b5649742dd80870106022406c819f03ce1fac59987e70f2a204c44085af130a188c3548be311263dc44b645af810e02145638ce112ba1c843a58761072a392c85d870302dd036669089810be625842f6897d0082010c031806500ce00fc2d5925d0b76021c041808901b21fac3f38ae711020ff41ec85b90cb21a8c72586230e4233844c240d99a422604020804300c60194033803f0b5649742dd81d11baa16ec2f981810bda25f406c82990daa33842c2c6c5130903664b0818101b2021c0418085011202642d78e6b07fa16141ec85b9081a19644a686a315f6035a2d7c0990106021441887b501ae3f2206cc087010602140448be11cf20b4c56b830f067a050414c80a70b5e0f641fe88310f6a1e4c06a838d129a257406c83ab15e138064c48f6312d93486020804300c60194033803f0b563026361925c913713647e447378d8626022d5c5ab0bce26042f489610bca16ec44d8fb10e6d226e2f38981059630244a6473792fa2604043808301121cdc44a8891166620b40f38dd507fe067c0c083c51ba638042cb9051113530262d585e713020adc16382c112ba2554690802b0b5f16e47df82b08b5716bc77985ab07b217a44b085e50bce30244be89810b76020c0448fb107fa20b444a8737056e0b2c7d08fc98146253239bcc490e421cdc55a89849f6313547a74fa98d822612604c3ef08e2245c6044ef3a45e01ca6ffca3d188a28b26ceca41188a28c2521c7610db905be521816f09ca2c145218d9d0ec23ec40b74d9d94861394999816e95df3674521c16f1de63c6c537816f148629743008ae9823e2bba521ca671f5229bc53a816f03a216f48d78bc3158e288451983e114ea294424584cf141a25244c48a431ac22ba47588c4f029a0554422865f0cba37fa7d8c60122453ea60b78e911de705bc77985f509d213b401d82e7187f30fc0394ef39de629bc563816f05da448c7c9c6011d8d2ba65748a509de7294427689a9141a055453384e9144228cc2668ef30ebe2ba65218d611d6231345744ef394a213b44d48a0d02aa37bc53384e9144228cc2668ef314f53e161e284b89ebb18842c94dbf9b7e29aa5cbc75d172e3d727bec75d12320db434291a49ec71d7433d836c9ebb1d741b68f0f0d02001a549c94111f62a4a1b6c7190e2e0db47f04f45946a1cf451e4f3391f2002c788d285267d3c2e516873d14492afe38c8f110d022afa773ca470e7a298268ec2ed1a393ade6c7925e9d5b1cf43928e35931204644b641ad82a202ac0d64cbf838a420c15748e986962322333c70511d21c1a1a6d12d0cce0d3465f4dcda2da399c2a191789ae7447c67f86c516e92c962778b24994b17fc64cc2e3081d2e464d18a0713b22f5c51649038a8628aa474d19b0d5510764d789c91406373420e47a58d7e01f47554333937e268c4ec8c0d145905be6b987a502de0ccc537849b8bfe0eec31b8b9086671e940b785ff09d20f4c48f8e351e32194420f8ca509364ca20b7c7a502de0ccc2b3912286671e940b78f5b02de35cc3d2928d11d105be89187a509d20ccc75b8a671ae61d7c040907b02de0c3c87648e9935228cc4ef8a0d14a2358404d8c99010229ea199ceb70f4a35cc1698e5d1d6e29743d284e9138a28343af8a7504f602040018d7320f628cc1698a670f4a29444c4890312921b7c9458d6100e626a4521817309a605541628e5f02a2158c7048483002220443598fb31225004626985c30fce) (ReplayFast.packedGroup 6 0x2604276808312a21d2c75c408792ca126c03180650082019c01f80430e26256c043808903bd126e03180650082019c01f80430e0626042c289850ebe25f4279895d0dc62624398849a8dc7020c4a88703130216144c2875f12fa13cc4ae82ed0e2600a48ed45858e06260404189510b0a3ab44ae897d05da181c371896d0e4e476c4c446e38e06260404189510b0a2574756897d0c0e0bb437147138e06260404189510bea1c4c3908bec8e271c4c380808312a21c0c4c085f512ca2c14266873712da1fac25d872b10a60cf457f8fb90e0a25544bc865906a6256439dcb9d00e51cde3818981010625442fa8b7e8e57021404484bb1a2212f2389c08312a21c0c4c085f5010a02244c4811912da1c4c39589850e964bd436e894d05b625544b284bb076d1cae4b487031302262408c896d0a1e1cac39b895d13121c4c3818981023225b44b4808312a2353c4a6896504122cec4aa472b80ce01940318043007e0104395473793121c0c4c080831e122542395c67b24bd1c4e3818981023225b404189510e263c244ae47138e06260427987410e251ad628e86b48e071b0436189851a8a25c2344c7591822329c33b86888d47066414a462d92da14bc85d44bb8a5e25a206cc2cf01b1110e7dc8ee31f6d10fe04180cf12a103663018ec6819f01d421f4083819e260404182c1058e0b2c4aa895d129a259406c84cd09aa134444d896112da2b9c62d40d992ca033c4c08083058e257431680850112110c4b6872d0a72158c42c889101b21b044be8b291309110e03180650082019c01f804324be033c4c08083058e25740c28fa881b318b403180650082019c01f804301b2256c06789810b9a021c044865b0d4d020e06789810886020c7d444438c5a018c032804100ce00fc02180d912b6033c4c085cd12fa1cac32d8e4b110221f460a8b5b15fe1b4479485a109762592041c083161a25b2041c62d00c601940208067007e010c06c895b019e26042e6872d01062ccc44a86d109a23d3a041c62d019e2604396806300ca0104033803f008603644ad85cd010e020c0f38dd5035606044aa864d12ba1a8c2218327101a256457f83e512d11a8e03180650082019c01f804301b2256c0438083019e26042e681e7035625546ea81810c5a1cb4042829505360b4404c894d09be2d9c368464d86624072316c9890c5a25f43268fcf13091936067873a8c5b033c4c08fa91312018c032804100ce00fc02180cf130218b43268c088c5b26244b6862d12ba1d4406789810e86018c032804100ce00fc02180d912b6173404380890fde0cc4521850b0df245a431089008c5b033c4c0896d0e8618b40678981058e018c032804100ce00fc02180d912b617340448b330fce204c44084430d86324c4b886210eaa1bf2316c0cf13020b1c4b687430dca018c032804100ce00fc02180d912b6173404380830112079c6ea81a503021a8c0c387dd10ea1c0c2218813112218b464947038d4625c403180650082019c01f8043160e497a351c0cf0e6d126e351896c819f018c032804100ce00fc02180cf130a126c4b686a3019e261424d896d01b225a403180650082019c01f804312b61d7c4be81191312196c2e4808701122574279838312c9126e4b485570936258403180650082019c01f804301b2256c06789850ebe25f40e889090e062532484c03d09da3534579840c8e0737cc4b2449b80c601940208067007e010c06789850ebe25f4381896d09362624484874912ba4b5492f4909819e261424d898912121d7c05989f78e963382484c0cf130a126c4c4874b00c601940208067007e010c06c895b0ebe25f42e48e4b1102305460e8b4512a9126e381896d00c601940208067007e010c06c895b019e26143af897d0b921c0432d87311c9621f457f890912e2126c4b485332209242603180650082019c01f804301b2256c06789850ebe25f432d85c91c9621f457f8881182a2df460e819f12aa344c73c470392ca04644c480cf130a03644b4806300ca0104033803f0086256c3af897d0cb61724043808907061ccc4ae86a3830a497a067c06300ca0104033803f008603644ad80cf12fa17244b286a30e0613bc362856f12e11c0e4be896d12d23ab404380850112143c29789090c42188c38146a392ca033c4be8ead00c601940208067007e010c06c895b0b9202144b089f712da1a8c729896893ef018c032804100ce00fc021895b010e022408c89890cb60e0c4b447039caa25c2351c70312c1077e32d8382819f033c4ae84630082010c031806500ce00fc35140cf83a20e1406782b7058a0ae44a6895519d200f44fb40cf8b0a03640e880cf23da45741878315067a25640ef89550696262408c87530e361c64683907683bf2f8473c8179039201f412f8372819f018c032804100ce00fc02180d912b6021c04188110fce033c2dd85cf0b8625844b884e915f603240c089550356077a57dc06300ca0104033803f00863ada067c7e70f86018c032804100ce00fc02180d912b6021c04180851baa079c0c0819f035625541698ad70532029c04c80cf1f910366033806500c6010c01f804101b2497a39cc76d1afd1c4e4c2875f12f916163a087291c6913ce39987491c69110e187833123da257206cc0d9088626142c284f30e721c4c39d4ae79f2214748c44a4389a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc3d547a7807e00143d3478b800a00fc3c547a1800a00fc3d0406b800a00fc0354789807e1e223d1c03f0f45013601f804c8f0700fc3c1479b807e1e6a445c03f12ed21f601f8a9490eb0afc57647eb93fe23744fd47dd93f209d44ca47bb982a1fa43dd8f31133919be1e78452850b1db4658890505da0a1433784e918751e762fc86511b251cde2e78b4c86c70c741b147039fa636a44dc45af82f616bc5b746a39e4a11145b7467582f20ac415681411d5e49f433a85ef07dd03fe09e80fe8c5b0ac431682ac8afb19b45d3888b13cd11e69af89bf147a135c0a2c5431819010e0bc857d1bde010c23c90410d46051494f4479808615f43af8479238a298223cc57d0ebe1c8423c85f30dc6062c01e8081031e06046a68cb919c20f5c37d828d0dbe133450285bf00061c0c3898a3c8e071d244db8a250e062da465d4713a6be28b48188a4a8e071d24615899a8dc73934509447982f216d423c846507dd1a8e6f7904114ca05162f68b8e808715f46f78179028a010c1698b12808715f40a28081208237bc2cd872102f6062c7bb840d0712010c3518fc303c64722351c719061a0fe609f9076828b15f46f7859b0e42063c0bc819303160fe48208f77007a3534320851b071246b40a287190cda47220a2cdef028a2c548e4464195ae39e4316c37d017916fe4e889c90e921d044ec875f13b915f6390906b1ef241fa277ca47234e298a261d02505590fe63af8cb90df60a3436e8ba30dbd078e30f84731e91065e2e68a60820b0b8436380a3175201cc7d09058812b0be418081050129009636089dc80471b144e140218bba2f7a002c00512821b0c49886c11a8a251200fc75126850016002859d124a008401289290e26132a002c01f123a065c49a80050cfe248200fc7bf000a24844928197126a078c48a8023125a007c946890c803f007c01081550576134c06a402383c61f940cb8935000a2484011801f09de4a348528b551a4624f44888c050ade175449841e3832e24d40028f5b124100164928197126a008c00f85bf000a133c26b892d121a39843168d4f123a244413d83f90fca30140f182b903024d2c48a43f9924a130c4a486a30b3a1b8c4924005924a130c4a485bf07e6065c49a8021004a0fe44868d4f12221784002892d0a72388c6ba40058b7e065c49a83f9121a353c48885e109da008c00f80211cc2247400285e716423d0c15b857d1229001632085bf098625241fc890d1cc22474399892500423ed40028dd715b224a21fcc4c3129224941fc86a38a8624a2316c4e50b7e1784316891087f324942df83f3004200942648845166620b435183f912591a8e2df8197126a008c00f8f7109ca247478d8911058a178460244c38b7e0fcc4928021004a0464494892d0e26133c2618845105a0fe66ba85d307f224c22dfc93d0ebe25142df8197080224d233bc8550ab9190633b89308c5b065c78d89348b7f1b1449843f9832e24d400f8025080224f42f0848b12223f641fc45a985be1a8c2fe8199065e2b122c2cab91809065e4928021004a24a42c285a91292065c3898119099624b43f488570b7e1c843a58753128a24f42878c1b0b9224845e189108b7f065c2c285bf126216f42e1893d195224422dfc929004200940cb8713099621243ff87b50b52252408c892d0b0a18b400f86db099a16fc48885c90b9e24f44909035121a399458f891c8b7f1b7415b9245126d065e4a087030b0a16fc49885cd1222172c49085c5127a16a44a4862d0e9a190437b8de1032e32e22d4c585127216a44a085c50b9616fc49e892112621cae3178c7e8b53009449480210a86132c4228aab0b5224f43af89450d8a24e42c2859b1262047c72a8921241e173c48845859252008c01080250b0a25043898e9d09951c4e2a1852f02de046449647038d8225122d4c023004a16a2371c021004a132a33bc6c5128918b601280230b76169443887b30c5a250401086e3125a046433b89488dc7009401185bb0b4a21c43d98021099614bc49446779252150c265462d8b7616160118021004a3a7c2c286c31261161626c890d09a224b426a8921099a0f4c71e84f3814612e42cb8ed91bed12ee0de8fb9059e262a24dca27133a2f2c4e9443f99721bf20efc21500e502263b38d6e810f28f43af8a3e810b30e45184083906e1092033c5f50cf616cc0db807280cb293c5208a0b13ba269c8658a3080c7017c42340438e420464372827f0e361c5c44983790cee46b2020cbc31d11003601f800d003e1e7201fc969087e077c4c289650936018c032804100ce00fc021871312b61c0c4c0808312a20214044808712da12ec1db850f09a6255462a8f8712c1021e381898102322624279808312a2021c746897c810f1c0c4c081191312020c4a882e7010d13ce3818981010625442dd86070b0910fe21f894c810f077c4c2806300ca0104033803f00861c4c4ad870313021b1404389710b8e13ca2c2c08712f913ce48f896083bf25a44b2849b00c601940208067007e010c389895b0e062604041895103be2534279898902321d2c4b68cef09a62584722862c89e7077c4a6870313021d7c4be89650936018c032804100ce00fc021871312b6020c4a890db010e25842de84e9241a25c20efc70313021d7c4be808312a20bc427681df1312389404341df8e06) (ReplayFast.packedGroup 6 0x3f3c52e8ec507ca27aa352ca4314ad08fe01a851f0d8629f44c08d6d144e291465c821d0a4e3a5428588eb0d8e2ca452b87430d9e267411f8a5d0d4a1b3211fc99d148a1d0c3638751159e08ec11f8e6f0c9a0adc16f89d30bae30c499846cf806a149c74a8f028d9b01dc4dc85d717b11a96446889715fe1e5445d815112711a5e36192d514a90e2e3a18c3709b62dc2136c6c30d8e1c043bc869683bb077452241e98d86291439681e91e6e34020f4c6c3148a22b445987d10f2a140c07592b9014607764ce8b89184500d636186c7006a399c6b6900f0e9e1a5a01ac6c3144e262c4c086c703d20c9c37d8721006a1da459487ef1e06291453e8a5714ba26740ee89d3058602c499880690f6646fc44b8a530da207e42eb41dd864e2cdc8f88fc706be407454d8eef198e3caa01ac1e9064e1bec39086c3144e262c31089810d8e1084500838b14ae1a948078bf9148a29f413686cd133a00d44e98b5706ea23c415a8ced00e500d60aa82bd01624cc41db88490f66122c3da87ff112e035448a82a51e0a1e5c0ee80348d9b0c9c37d80a3209201640398c0b1e560c2c3888e77158631a2352c38b0d86280419386fb0e421b1c38087790d4a028c0678c5b09ce016425c823f1816113c32992550c3d1a963618a57144e1b1c4ce897b18d6274c352870500d222bc0538b5b13ce3c12352c65914aa1a76561807287171b0c65541e98d861b1c0f4900f0fde28041c587210e8a3de452b438b8d860e2c34bcce114a90e2e36186c703d2403c3f7898b0c422604378874f0e9a291453e869715260e2a34bc6c314ae28045138b5b0d2e267434582c914851a5e3638989019e175c368438b8d86289c52b826d140227ac47589810d8e204442688571102385434e84310d2e0e2c446859d0d4a267406789b90bae2fca352c0170592055449086cc8d2f1b0c50088eb0cb21a5c34c888d153e16747ee83d90d4a267416481550d9b0e544a083968d4b01cc067829b18b605e492b85b914a51a7652b88eb0aba158c286814702aa05344ce89210d5217440d085d68d2f1a5c4c486d087171b0c4f58981109a385444088571006289c52b826d140223ac36386a508620e2c35085bb14fe175c25d90490d150e2e34e89210da20d0c079838b05f51a962ae85630d4a14340a6892084db1b0c500846108be115c26088450fd2224442b80210d4a158c50a9039028e05540d0899c83d31b0c4f58a27131618844758a9514aa36ac3188a9b0e421bc452b8301115e22c43f387e911222ae40f4826d08c2117c22b84c10d9a1a7a0f4c6c3144e0f0426084cb05360a5c26686cf0d9a29f44bd80a703020b940708185137240e401781e895731b0c4c58a9514aa36ac390830111661e5445687d1115e2d6c3188a570de22a6c51389810d8e10d470980eb0242051c4508a45030a058c0ae8a01133a25ec3458c8300e63c140c585d6860327ac3848d31211e47c44e9426d82022604212883717821f6c0268839120a232445688b111661f3c448879504da0c0411082fa84db03ac07984fd02421e2c0a3866304da22847064a958d862a4e0528a9b14a9262e36186c71316399c6b68f6d201d262e36186fd0662280419b86f70e4240ac40389810d8e10844c5833d210e423c807874f17ce291452b8a2714fa26245218857152628541bf8155133a033c9a582d11ead2a4e1e7845308fa158c0aa899d01462a4627584b894871b1c3f48b5b11561b4405389e794fe3edc2eb498b8d861bf41988a01061e1bdc390880713d610844c58a5d1c3e22b43e782f90406187452a498b8d861bf41988a01061e1bdc39088070e9e2f9c52b807314fa26244c580cf0d160b3c0da862c93171b1c4dc85d716b1262616482c7133a033c4dc44238fee1fe43e787d110220bec17c8e15071e087c4908423123926064c089858d86351451b464b8c96458a4c0c6c114810f3621983cc92fb02cc53545998c8616624bdc99d09b2289a253c4a70c9e114a4adc2b1055e067c4ad4979949a28bc2978a3e92ef06cc3f087aa811b001c046826126b125c650082751489026e51a809b13f91ef651c8a351422310426783e10b8226646a987bd108a19645558cb11a7e26d2041c04d010525b660f8a2892d300744cb47dd8fba283a4adc33d12b5259652b875f14b525863038e8c92bf3bac50a486d936621b44da89bb137e263486d89b08047008c4dc495d942e28a451c899f0162135c034495ba12a168a4acc1ab19ad2556728870490db26fc39289c2854f02c415f82a6807f00fc54941ad807e06b2412c03f10490016002803f10d9254601f8e5e8767001401f83b28023001401f801081a300fc00280d0929b001401f8d5c84d3001401f82689293001401f8b3c86bb001401f835c928b00fc5e84941800a3eca49ec03f1ea124e6002913481f3001401f80f88cd300fc0028668926f00fc97c426f800a00fc1374439800a00fc21c4935807e00145e44931800a2bf2496c03f000a4b1a494c03f1f392496002803f163121de01f88769243001401f8ec884fb001413e448f800a00fc247491d800a00fc6bb431b807e0c6a097c005025d245601f80051cb1244601f897a921b001401f8e40920b001401f8dfc920300144af48dd800a355a3c0c0050f011e1600287848efb00143be489b800a00fc54847ab800a)) (q (ReplayFast.packedGroup 6 0x25e360803513ba0014363907f20163fa41368a1f0d86296c05180a5134e1944063876513862994046ceeb1461001601a86c104da1b0c52d86c7000a1b2c04b815b011a12cc1ea89dd1386287c518815f205e3e440c0858d1e06269c0188eeb016229945ff819f1b09057e6d3906718ca1a241f791fb0ce24bfa046c6c1006a025c13686c314b61b1c2108f4f00e60c043968193011a190c2f2822914ca415c8179184811b1c84828906702be24641b68f0f0d0a02320afc6110e59056e00286c90e4200d4360826d143e1b1c0ad905120ce0b345a4806d06d6029c0cf93530772057c67e8f4f0ada29920adc6c7006a1b04002809713861b2413686c314b610840ad819b059a355403083d503d1066e36386c1006a00143908da70afa29b20adc721143e017c02d819b0c8a4d2c80f8db9134e369c532803106020f140ad81b90d7608e425b84b5027106e650f847d092e0ffc413859d03224cb438e419186f620d20adc9a70cb2287c518913902031cdc55b8e0e812f1c8436086c3006a296c3638097059e3b1c2fe905120ce06e410240978d8e00d436086c314b60664364826d1302277404b80cf134e04040ad83d500c201dc0528a0b0536415c1878a3113ea0ef48ff833f0fee13fc6f541018d821b0c52d86c720ce01dc16f83d5228229b204bc05b00be06643908077019e419c01d85fd0ca20a046dc819103f6073c35b4005806a1b041368a1f0d86296c080823f07aa01dc50580cf134e138416486d1111e223454f859d1e9e00d436080771416269c164826d00761b0c52d8199077a0264052807300c205cc00290cf059e06d40fb4005806a1b041368a1f134e138447f898113ba4b7c05884ff1cea0f6c04b878500090ef60cc904d20ae27745eb89f4847f00d436086c314b604040cc8597006a1b043618a5b020231d4450415b8bfa1cb2080c0350d821b0c52d815b020239a436086c30602296a0f4c6430a3a07a2114c0a50ca2165c0cd8df700c207a624e8452820312cc0ad81e9006a1b043618a5b07aa0f14348826d007a270c2ab8a1f13020ef44d387f300620b2c44a888d11322ccc416859d0f2636ec707843108ae124441c883d047e415c81789f5141604043228db922722992080c8ff00c228c40808017009a1e9c1a08228877b1b043618a5b09ce38f436089c32696415c14d902f13ba3c544fa830f1416312419f888d11322a7c3c98bd51dea0e420f4c0350d8209b47d88a1e82b71b0401a826d143e3ec401a86c10d86296c0ad83d5078a09b450f89c314e6248c11f8461130212cc360829920ae40bc14d82b713ea282c1878c4903d209ec44a8899166620b43c98eb51fa227741a0934b0f56269c3f080311c1e36842cf8c0482b700d4360826d143e270c11f88eb02b631243f982b717a5056e36086c3006a296c491823f0b2e22544468897166620b454f859d16c61b3414c815b0367139c279415b806a155c7a782b70d821b1c1368a1f11d6118453989c30d86296c4c089a7006209341de888503ce05d400b889b0f4e1eac3dc87d30faa1f840c380470126056c1c2872d05e6184414f859b03650ef601a86c104da287c01882b708c21b0c34c827b07fe0ff448783bd079a0b3440e89dd0f4e37c477646cd8d9a296a491c0350d821b0c52d898b1c7a188436086c3006a296c2cb83d5006a1b043618a5b0c42165c49184b3205d248e01a86c114e6270c505827b058e1b0c52d86c704da188450f84210b2618444d68c490256028c9a59057053627744fa830f124620345368aff048a333c80949ad8c4200d44c086c10d8e10844468aff14da09148098ec11e9d262e3608035138609b450f86c314b6108453689ad131623ac2cb8ea50c72029414c82b7189240bc981889493171b043618a5b143e1b1c1ea89c50c764b6c840861113ea091480989e7203e27744c58b01152d279e5058fe5257d271636086c314b60f544e18061014a0a6481782b714624afc26a8bb3110126b601a823e93171b044e182c11f623122475c4d5146109b613686c10d8600d452d88eb12730f4c39648eb8bd222860508a6c900716ec39647978332270a396c07303261652367c3d300e6064c2ca829b0bf6013c7f484e309711b360528ea514d91a961e983019c7a165a136c6c10d8600d452d83d30b2e08fe36086c31c7a296a0f4c34301e6381c7e840359a8a00d20eec9c507ca26b20d0c46108be313a01ac9810d861b1c47580350a16149c65c851f1d2a08745228a271ada29f411f8a010e8e077405181e914ae09b442688570a063a9c45091e90aba03ac50a814702a623740d08c5b1372175c54192b913a6069c3689087154109b636181e914ae077401a851f148a08fc500874714fa35b451385271d2a142c3638b5b04da1f4442a8ea7114228540a381a118b6175c54186d084db09b436180350a3e26046b687f903ba028c11f8cb90a4e3a54294850b0842140c07592b913d6295454d82452092316c972426d8d8600d428f81e9047e09b452e41e983ba028c36180350a3e291411f8a010e8e29f44c08d6d144e32e410e85270a1623ac7e78a5d14aa07a44f58301128622bc456843108ae1fa43e884c11c2a0f0404141dd8d8600d428f8a45047e28043a38a7d130235b451385271d2a142c4ce81dd0592082442b885510a6274c3e88aff0d4a) (q (ReplayFast.packedGroup 6 0x27042e78a630bc236fc538448f800a07642dd848f138208fc50e85e10b9e29c45318953245a01840528e3d053240bc179448f8b7624e40ec8005134a16ec01d848f03ef07dc039448f800a076450e819913b616ec53192070b8e0adc16f8a7114120ee41de905713e60cfc5ae8a2e87b700145048a7107720ef482b89f313b6155c6af8bcf101e227c7ae90d2877b029456243b987aa16620ecd22703b10eb60aa8d390abe10c422b84dd0f06123a1aec4e515a50b561b382ed123e00ec6858035075a49420ecc5bb19320762136ca0f0bc228b20ecc1d909ca13a40dc826d11260f6c3a089b708020a02136c1d909da139427481b9000a09b40b782d50582478c1ae83b907790d768f182c1136226fc560835c877313b427284e9158211842f083b888c3268c5168a3d08c2276216ac4e90ea60f6c27684e509d216ec200868f092a0b544db449588d60a0424885cf132a327c23089ca8923267c51c89d508c3143c10443db93f212444d7426d83b213b427284e9099a06e4002842104da0f6c23089f90923173c2008a0288c3133427484e509da0f6c2dd840108d60a0429c84611e6a1fa4457895721f2196408f861688c310041698f1f003223c423042818502284a235ca0f0b9e28a2230c2d3080200640538539098a1fa445784bd1c3e0cf40018e790392097c18643db935e26dc4d8898d136610040aa89bb0593394c4da426d8e0213b427284e90b760b043bb868f04da26bc4c689ab04ea26ca136c5bb09d2478c27287010eee1a3c13682c8877b27e42f08a068593164c0c98d851bf61a4c572426d8b761cb427685bb09d2139438087770d1e315c1ea84b50b1e415c16485e1255507662dd893903b1037606e803883b309b408c816f15a616ec8ef86e1056e1b6c39081b9000a200c8f183d501920ba414e83eb059207644d789ab06960ef41ed800287ff067c9ad43db931a26d417b854309ae4bba0ecc5bb0dc20a741f580c9023205bc56991df056e1b6c3908005084217847548a0713b20ef400181d90cb225f47c685b283b327648a58b5f116a07643c98d5a859326544d88a1b139627e413d834b05920ef682b80a500e6319c030897d1696440a164c9f90006356c40887f917ae283a136c5bb0dc21b6c39081b9047e09b406482e905c61ddc16082c906ba0ee68718a0e86bb17844d782d5931a26d44d5850f041226ca164c721134628f450389d9268e082451642c1942626dc2f08a4a8503173c523426d847e200c1ea85bb0db61c843b68c9701921b84174826d0f3a029457780731ac2064c9ac8d8f20ae0a6c10190f90006375c18787c884db100457793490f3a029482b80031ac20bdc66688af0ff21fa488e9259120e307a11fc5bb127106e62dd800514ee06e4532823f04da0a044e185cf0b9229cc50f83d324350a062dd8a65047e0d9c7a68d1d047229cc2e3818d143d08e636d876b047109b60028a770372299411f84e909da287c01d85cf0b8e270c539825182b6494211fca5b0b7a17042e19125143e270c2748e908373001453b81b914b608fc2748a1f0bb6174c4e1933b224908fe2dd8f1b01921b845cf82e905c644948528238837300140dc8a768473325c23f422984761252102d2b70ea619c412892ff08d64c520fbc1b71b0906e62dd840114e600d44e185e11272287a01ac1991e360b9c63a84b50531001636086c3006a296c1368a1f000a178c2ee85cb138629cc53281991b81025e9988a30812733e49624005930200d43608005149e06e44d3809313ba09b450f84db012e0b0c368888d0b3a4cc47a741e988be115c1fe41b98d8200d404989dd0d86296c05181b9056e0b043cb8298837300d436080a30d86296c0dc890f05c2057a0dcc0350d8209b450f8005149e136c04b86d1111a167457f8981012627743618a5b0d8e3d2c809819b006a1b040028a7326de00d43608005149e260404989dd04da287c26d80970da2223457f8f4b112e1e542ce8a9f112a224447f838b06fe3694288814d14623ac47ee845f124a038e67c86688127025c01a86c104da287c00286c314b62604071809314e606e40e7ce3d269506e65058a4f09b6269c95e82c90da2225c3ca801d09f20dfa049c0350d8226041368005012e038c5058a1f149e136c3618a5b02b6270c16386d1111a1674049819b943e293c26d8a3126de427c7ee867107b24bfa049c0350d8209b450f8005149e136c04b898101c6282c36386c314b6056c4e182c70da2225c3ca8b63111a167457f901316ea249c45d83e50e0a27d423087a70f6e024c168922512a6427a049ca4f134e4af401881510125056e2fe812d859e3b1a071c6c10d86296c1668d55022e038c0af4117a652407a071c6c1014602645278a1f085e045c61a812d169201b405380e3036a01ca096c6c114e61b0c52d86c701460e1414f9013025a2a349b1412d8d82028c4d38099143e136c47f86c31386038c8a18031112a2234448882d15fe360467d882b1636207c096890506b9045e02f86c10146269c3618a5b01320b346aa86511a8e031c0c086f51385025e00286c10d8600d452d86c70e423fa4805907f012e0b340368d550ca2066c051811705aa364c2f281c90326056c811419b859a057e7d08072812f0014363803520fe3fa436086c314b6025c0398193205e01740adc05f1a8d) (ReplayFast.packedGroup 6 0x12dc0028073080e033474a829b1bd212c48bf8061046a05fc0db81c3185e1fbc17584f2819b101c2c78005145e28fc03984b71a8a296407c842f0a4e07040cf81b702fa070c4e0811513b627cc2eb84b90146269405882bf054a1fdc3fd87fd0ff21f3c59987b310224cc45268b0d05d629c45048c2f04f6301419f830f071a033417d84ff17f9175e00289db138228bc51f807302e623ec07c84cd095a3b7c14d829914120c3c15b82f3195a0cfc27384eb0fee1fec3fe8979143a1f3c59987b305f60054717891c838301cc20381c10b1e001421084b702fe36142cf81070a4e3dd437e880708a60cc46fa8499048a1de2203c58f00e612dc0c58179031e16cc2da8d851972101c25c80a3014a0a4c01c806122fe113420f440787e60f64039818f197200145178421099a13ac20384e3134a25e4260884110c6172c229902a8b9701cc0c78005030228bc0b98d4514b223ec07c86210b0e0f2c1df881d0efa02ac2cc859f8c7a29aa2ccc65919723a548b18061177e1c84980867b1945163e0028a2f147e01cc25b8d4514b203e41e284b3095e3d9c2c7818102f216cc6c28659079e3a548159163177e188432987210b0e19ec4308a7915fe3b022c7c4b3000a01cc21084b705363a5422783cf1b0a05f430e8a6a896f001453b9059053a163c50480730e5a12cc0c98f1f07a60f5482b82b7092a36140fb89f313b6067c4e08cad0ff2204404584b68b1f4164039872d0966064c1ea902e83470ae40028a1d145e29344bc8c771622115c45787f90fd2068a279ca4d147e276c5178a7916523c0c53889a512761cc40588c9b15b2328c19e8d0112f912ee7ba872113b629e437e8807066234cc5049111115e0ae43fc87e90a96068e71781a285d70cc476641b9a16229aa07cc0f91a8a06e210ec553000e41bc38d4209a5da20420eccd0d0ac503f65228a010e9205546b683b681f306e42dd800503b2296451780f914f23f3c51f8a710ba229fc69285d70ba6007c07e896b13b600dc0728bf909c61d3c74a833924dd03960028a2f134a02c450482bb149a25e4835893b02aa4cc41db884908ae1ed43ff89151f5900de05182e509d600dc79080e481fb282428585270a3e3a54526906b0976123c4ed8209134903e60dc81d9000a296447d84210e020bac50480f91382175c2ed8a71143a041c74a84f30a1614a465c851f147e0874526911512f203f44f98e1f115a22cc45a87d10f2a1e4c70a858f134a028c14d818f00e5163e99083ac81fb3a5427e80fd00e513f693f807289e706e4210800503b203e42eb8a7114b227042ed8a1d020e3a542e18a630b761bf43248b6b014a0a6c7aa8bbf0b65041e2938647079e456a07cc00503720764175842109e60c3c1938e95067227cc2178527019e03e408385d1079e138c24c81390de2114a083cb0d037103e600289a514120d143808a2f11f6293488a89791276055425e8ae1115e22b445987e90f9e1e5426082fb0abe0f0427e810701f113ce00281b903b20bac5048a2f09e6123c0028a2f0372269421fc0050b1e455c526827513b60b3c855843e8b1f2dac039818b1bd113ce0ec8a090e0216ec53f8fbd0976276c888848f134a13c43fc88af119228fa247c0a320910bae0dc81d9000a28bc2dd84210662123c51f84f30112340c0c28a7114fe1c842eb84bb05d607e44ed89a51276185c0588aae89e7076427985d7165229c2141cb6b0dfe32e41418e6e89e707642478701145e16ec17589a509e61c843b3876914fe25f449d84bb194602c44ed44f383b24d0c5948a7e891f2ca42e84427928a226a1accce114d5097612e85d5126509764df85c314c107662dd8c9526561d7c0ec835909d213b45e28baf00760b9c5f6874b02de109c24785d31496281c5168a6104ea09744ec448f942627e45078a1704ea09744e54427932a174c9af435983b2020400185bb192a4cac3af93410dc22c14064816f05d235642138359181e4d7a213c9b30baa28b21acc35914964d44269833286b317545f28275135507662dd8c9526561b944b28a2703b24d043708b05019229741748c0f12e2274a0ecc5bb192a28049958a450dca25943a4808100061d7c26684e909da28545d7899d09162fb40aa874b14ba14e46888e1e837316ec0dc86c503b2416424789d309e60b9c5e18bed160a2cc450a84cd09ca45b44ce835919be48cc4b88a5c86b31b14522872120b2295c245857d159614e46368bfd076e1fa40a58857115e12144bf8359084e1f6c44d457d8e42163a279c6c5091e274c82c84f305c60ba44ce857d112645b42c681190b1f2c0c28e458da2da224c3628a0113a6297427887f9115e399c887457d8d8a416427982e9133a0b8c24789d30ada2eb43c68f7714ba25c4513456d8d8a0ba44ce82e31402274c04e90a5148a1d04513851d948a28041048a3689e716ec37084e9175a1f5c5d7448fa0b216ec06484e922da123c5d68879175d123e36285bb019213a450a8c710076267427284cd0d1e1c84169823f14ae171c52983a504b908fe3628a452676337c5298a0102aa394c51b41d98b76123c09681d9091e16ec00289c1047e28742e78a63092b01cc0e18d84891f16ec24784e112721252270c0a305ca066414c4495800a076471e8494896f39c453841a385420a8c0d181a7016a02dc01f4495943a)))) (q (q (ReplayFast.packedGroup 6 0x22ac3f48857115e065417f82ad059a28240aa83e50abe29e47e7906a81ff110c085801b0842033401580ff05fe0ad415680bd00f23dfc10d807302fe0a44146818f09721bf40908f8e85ff00ac07f8ee3019a00ac00d810b08420ac416682ff0ca503fe47880ff0569101e002810b134a108400d80cd014e02c44ed802b1f6e0ad415882cd05fe101c07f86539a8a01cc0bf8291051a063c65c916b0dfa12e437d8613089e100c030865309460484949838102ba1de2203c005021610848af864514d50bfe002810b0842006c6a280cd1816098410d832700b2029411a8cb907a229aa11ac3270469086e6a28c0b05fe0a6c052821b00c208d611a917e8437017c29383d104350bfe1478e951bea149c67084b90d5a3da200dc10b019a001482c85e90bd617944e08a71080e26940958073032628fc51786cb06c60a64817829b20ae0adc504906705e60c3c4f9827b00564d6410182331c8e12e41e2801b014e0ad40f4c33d1c0a0e3a00dc00513e60c3c8338a0902e628740188a7101f21b3406a8e650292293437a8841108a21243e78b33105a1e4c17f8c0503d20fec00d80f5078200fa37ac4c7098a23641ec852d20262fac3428fa68d9b1f043df87cf0b3a0bfc27f84c48d97001482c86af814a12cc18086499d4a29aa2c6cdcb14f1101e002810b019a41642f28a710bd629dc05181cf046e0adc17090671382282413d89db00e6064c617830f06c63a5c4f9808b1e4e204410187f9171a4d621b1c3d50972114418042378146057a085c0cd01f210842f385f30bea17b411b86df0e42042c8928363014610349a5845b017600ac60583ab055a01cc589833d226e05bc32280b3176a29b438386c5116226e491e8a0086c71b7c56083631ee21b2a1b1cac10dbe1b2c560907d05460c74417829718160c2c1b18eee854705bc8b6800305461b144d38a1f200e135c9aa42a3933a26e44e98a151fda25d2085c2370dbe1c8406685f50bce17cc01e85ed000a02043b8874b0ec2000c6a6816f1582315c6eb85d71ac2101c6998437115e22c445987f90fd222443ca8b9105461e3c17b80b1197602dc4ce8993132a042c267854b1291101e0b78d61007a1dc46a68081000610842c68d33115e22c43fc88911722101c32c89170c2e32e440c44078bae03e4203869f1336122c4ca4237819a17b42fa85f30bce1b5417182d305d208dc04084b199c23dd43108003075200142eb858d0dc6163c8948a4b140e1374258458f9336264c3a4935e8b1b175c05989a1080f101c5258a2d07ae281c50d84cf23fd101e2c68a0f142228544d889f914264cc42038cd28b1b03e407e858d144a288c4fd89b31c6613e42c745d78bae27422c6c4d7016216344ff89fd17be101c455458d97ae1fec4488bdf17e626da07ec9d301fa289a11bc2e905a60b8c06685ed0be6179c89282370d8a26744e98a01142a45b426b80fd023205bc7338c6a81fb291424580fc846f03342f98a1f05c6282c16989dd05d2269c2f681230bce44948b684d70cf204640b7808518d5048e7f881192081033606681230c921abc36d86e101923c6c15b82e31e320ba436682368afb1b144e9899d22da15f42c64237a24a1c848b686cb046e1b142c6899d13a615f608c857c846f45b452d89a713ba282c4e186f5023205bc04282368deb269c4ee80b11416290447f80f9149e01949b792bd09a64cc428883b71082212423e845710c61ed43ff841f1cca0a9448a83c503aa24f42c346cd85d20b8c064856d04711b2e8b686c9023205bc2c68a1f134e2774042924914151636362858d13391b26892916d0e4219e4362899d0afa274a357c6490246033427486af00e6361425686b782f20a62357c4ed09ca13a426682e305a60b9c357856d01511abe16982e309ca1a6689290410d2745b427684e509d219e43628b03133a14744e946898d8a377a324c6490cfb12ac3964649819a00d449c829d0c42100409180f908421b6c37080c90e420adc17180731b0a1cb40bc819f07aa12cc82b829b0006090432a8f8d0cb219ec0b78dd705ee2d7c4e489d91356372c4e746478eee1a3c23f46458cfa187a321c9711339176e26989a089631d7c258458f84f61e421ebd35114590cce2458ded17bd082631090f68307265c4fd8be9141d048e0668073024631c41eb4123819a3254066858f09d207dc2768c5700e636140bc819f095a12a42668d4526561d7c07c800501020a6c14c8003061e3a5436b842f19c21bdc0598621066605bc28d9299024608242eb8183084612c63a48713010d108e4c989fd176227ea104cc571496284c95d899b13fe26dc0188cf083071d7c059800309da13a426680050bae060c0438713140d060e62b80f903061fac65687fb0ff222444088bdf2545060e62b807302e6060c463899323a226642118cac830703e40c189fd13f212c44fd4183867e060c0aa820917b5175e4e989c913b2263c4d58ebd1c66272a199cc570e0234d46b0907b0e12252c1998b5f11622244357458f819a4cac3af80f926821b6c370816f1ac21c843b182b7160a020417480031bae34cc17b88af116a1fe43c98cbb172213cc81389c889e747f415088c7132626644c6819f034e3ad413d85b3062219644988382896f28dc67189d289632f7c9988407912221121c6c91d0a0507060028a6a819b) (q (ReplayFast.packedGroup 6 0x276c0668127143a298c07c8073145e0f840ea89c109c226946c680b1198a3a7c422819f15564d645a686590d5e276c53183e109c2269466288490ffe064c14c829b21660adc974830316ba083c8888fe10e3d07565318a2f07c201cc0c989db1dd634fc4d288730146139c11b87ff05360d8c1708e9725d1049e00281d4819b38f4002810b13b6006c531812707a60f5450e81f901460a648179057056e28244f980cd145d07e6093800507a628741ea83c5149a042c4ed8d450036298c07c89a51a4e28bc05883e11dd637e44e0848b14e217f40028a4d14ee1a441de902f20fe0f6a093c0051a8a29dc6af810b01fe006c00289db14c60c04093800512f228bc18080f909720a6c266830f03f2287427b924b09c206ac4e041f9899a18845178a770d9e13ac37686ef1349042e07f80051a8a29dc00d810b149a357c71e934b134a07e418089791276188411a84b905320a6c27b82cd061e1b3c4528a08846b0c04002812683f34d2c4d28a771abe293451f8a6307a60f5450e8d27203e282483f815518aa28ba085ce3d01fe001408581d587a6138c25c8301024f0294324410b88420014085904d059e433c0528a6b228239f41ea8eca8217001400d89c1024e042c5354127800a28749a589a50062108451f801b14c603e41e283d5096628bc6c6829b20ae0f841fd830f13e629ac41488270f9e2b342ce8b4d16f6196427f91670c3d03fe2578e3d000a03fc2cb804f0535042e2cb8dc30b2903fe05286490b2d03361f0833f16ba43044d284e11381006e0668421003603fc08585e70be61b6436985f50bda075409341e9874e2e6c11d8cb883ab2b04272931d095612a42568b9b052e0a647c8831d18160a8c0ea864f0cf61ea20eac61d08a6129c69e8b788347188430e8bb4824f042c06685e70bea03fc00d8ac109ca17b436985f3024e020434c412789ca12c434c410b800a03fc4d288fb00361334066859b01f228bc08586e51a8a296403984ad02e628fc0d1802b23e228240dc89c1024e0fcc2f784e314e21024526897920d609ec32c81d5108a21243f488910f26215c3538db717e61acc48981510c4e250418d41d5898a130405583e88373062c83a41a3803612b42548073021635140028a2f01fe269406689db03462c3427182eb0c2628240c581b700b20a6c0bf89f3061e080c5eb833f190d068e0028a2f01fe26944ed80b1147e042c00d84ad00e63d9c25484ab0842351426680cd149a13dc99883f3082617bc2fb88411092270443187ff057e0a940cf84090b32114c2e582991dbe0bca093c4f7161a184a085c005019a41642f28a710bd6270407f801b0bd213dc53b84cd01f201cc25584a9095a064c7d08a3f06020a6c15b8621021600ac1669359141209ec09381a3245e29aa0d1c20314ee224c504830f048241644f9903d0caa18547b281e91805049e53b8893141229c45178a790eea372c32c897d17d648bc8c591ef1f464592085c2f31efa0c747e28c9a81ff006c066800509da028c27384eb145e293450e80ff14ee41642f28a711fd2042c50480730956064c51f8d5f06020a6c7678621061e417442a410b800a028c21090fb05c20a642c581b881ff0334002801b099a13b427584e712f2351407f80cf143a28bc4e086131f9e3de4594916b0d6212ec19b832705a24d2c33a819c81ff351405180050a16149c65c8e95003e27043098fcf165229e488a8a0901fe316c4ed40ff8696068a00fc2e51fad006e066810b003610846a2801f01fe00140518a3f01f201cc0678f67145e270465c84b9024e17bc20183cf14e23a54030902b22c63e5414d93010c421c845048f5502f6187c6e986590b19049e4e08a2f143a3b0c3098fcf161a358480d84ba81ff028c1688c5b23e23a5419c80cf0a4e12e41e7803d0c262c34759401f8216001451780050216269400d80cd003e24ec6c6851f161a0bac2fb8a7114122704162827b01fe276c179812713e60cfc5eb8a3f0ff2204445781d5061e3a5419c838f09321c8409c41d5800a042c00d851f05d622f45fc872110a229e2093cd45024d03fe002810b019a007c6c685f71382006c49d851f05d628245868a7101f2108407f8327100e28fc45e8bf90c421c8453c8dcb0cb21a744be401f880e006c08580cd000a007c19381d5005628fc0fc916b0df61c8410d8a7919462b644be833d0b55086e1ba92b116ad07e6193850b0a4e32e428f8a4d12f222ac42087d10a0603ac18582352571075600d801f064e001408589a513b607542858cb90a3e28fc5268979266221043e8850301d613f20eac0050216276c00d801f064e101c4d28d4514b20334403916b0c42075417581f912f227045fe82bf10921ffc554833d14d63cac54c831f0c7a302c42d902e83ab1bec390800513b6075453c911115b228fa0eac005134a282415d8a7101f22fe451f8a4d12f24cc40aa884110920edc43187b50ffe115c24580d5122a0a9407281d5103a0f2c2c3401f800a042c4d2801b1a8a27cc51f821b13b6007c17f8a0923fe14b44bc8543161a29e44a3874f0ae90bfe5cd87ef0885007e00289db13e6269428f897923fe282417f89c12686007c221c72119350bfe002851f12f247fc5048c0d14f20a4696a8a6a84370014085801b147e27cc20389a5005603fc28585271972147c74a8a4d12f2) (ReplayFast.packedGroup 6 0x376418881ad00d103b6613875f14063cec4cf8a470ebe22cc45a87950f261acc4dd8bc3145240142698800808b03e445788ad182a1f3c2d185a105f20bec22f83c1049e05dc07a80f311361f6c3c08045084903968568380815f0044072874b151602bc3108f74815f03b400d801101ca024c6a2810711720cf43a5875f016603e404080030f0e2cfc34784cd09d2183c0ea812714964d7c51683d7015e2982093c01109d21334059801b01f2049c0eb87eb03f607b451c852f148d07ee508852f142507b61f08f3110d621c43e787b3098e029c58581ed20120c3c17d84ff146a1d2438641d781f2075c0fd412789d213345128a231bc627ec507874917be220c09341fb9406285c52391c503d320044418bde83af03e47fd41d594a6289c6b68c5d142903b600880e5020e03b456841d394c227644df8aad2339039600880e5020f13943b087c707510396008816f0ebe02cc6a2801b01f200146b080e5020e41ec88288af0ff230540408bc30006042c5c585a303aa292c9af8a2d140e021c8cf89bf02aa1cd426982d3058a074c0eb880483ab000c0b78a3b140a26844de827b0e6a29220e0cee31cf1042e5e184e90ebe4a2c7c5410789d21dc2072c01101ca1d8c07fcacf01db1d8c08181e881cb00446b0816f0ebe02cc6a2801b20f644144578c15259d03761e9891f0bfe3a6425c818d01b903368668a24815f3c5c50d4093823222e43a5875f043a2dcc8dc4011800a10840669059002202bc5388fcf165229e45048093020e3a5424789a5087e28ba049c005019a41640578a711f9e2ca45048f790e42024c37986f10215024e008848f01f2001451f80cd20b202bc5388fcf14f22c3452685331ef21c8400d8a63143a21bc5948a090022269469380e513b6024c73940e5859e065414b8cb9014a2dac37e4093982a1fe40028a0902aa29e429988fb01f2276c8888f4b0576024c45988b506b61e543c9889b1c1205441c88395044a1e0a057c011019a41640028a3f015e03b452680e51eea2b4450481d5134a03fc2858cb90de606544ed90cb145d03fe00280cd20b202bc0728ad1141203b452681d5134a055407f8691002228fc21086fd2056201c18781c1143a0f3c2298a2f12f224ec7bd847d09260b3c0c88563055e215c05387e91155070607280cd20b21bf400281d5134a02bc5688a0901da293407f8691002228fc00d8a6301f20fcc26e860b0076049c42b8859182a22440e085a31dfa067c13581fb051a07fa0e0c00501ca10840e041d581ca001407680110036298c07c8421145e25e401b8a1d203631740e0c6590c2e29aa00fc0a319721bcc00f40e581da02bc00880cd20b2039416f87ef0ea2083a072c621000a03b452680ff0022033452c8a3f0036298c07c8a0901ca28bc4bc8037143a406c24583e11d6221143f48b931122215c1fe83f717ba24a42b140e5800a28240ea80ed0022033482c8a3f07e6001434881d101ca276c0e081b900e507060528a9b0381075600289a501da293407f8a3f0036298c50e8d27024e215c3f48eb1145d049e245905e81db02bc0669059000a049a057c0ff000a28fc00d8a6301f229e432d80af182e28ba057c005019a416411d81d51412155c00d8a6314f203fc0088a59147e23ec07c8421143a00dc4d280ed0c4228bc32d85431d8222bc45888b3182a02bc46140ed8a3e40ac1e78aa2815f0f0422f88910cb61a84124869f04f210c424688391076208c3d3878307ce03b40a4834f015e1eba11dc0050d22033482c823b0ef20d6211dc0cd20b20cc4002801104761bf42cf80768477149c03b420f9c861f2a07fc005019a03fc82c4011819a4164002801101ff1c841ac4011800a033482c823b1f9e29c41078a09145e270452c8a3f0036298c2108011048228741758f3110e230543d988811d62334c52686211ed90046002820f14122704066905904763f3c538827b03f228bc039817314b228fc00d8a6311f603e42108e9520562fe43108a4d12f20bfc07f86a118b6220444389a512761e54162815503420544704801085ff07e48158e950cb229ac30f8a9b181637a2120c005019a4164210824105d71964535863d0c2d09061e78005041e28244e080cd20b208ec7e78a7104f6006c3068a6301f20904310844d0d42220460a85a107b210542758418848300144e080cd20b208ec7e78a7103f2083c50480ff079e09ec039801b14c603e421086fd1eda114c1878a4d08fa124c3538881111230543c985a31b3e067c4d282d1098508ee002820f1412033482c81f9145e270451f801b14c603e42108a7904763a541208a711f7a09ec32d82350706305c310847d0cde2872120c005041e282453c80cd20b208ec19389f3068a3a5400d8a6308422c3408391151fdd08ee0028a79041e2824066905903f228bc4e08a3f0036298c07c86fb0dfa1c843108dd1046b196c6e5420f819a41640fc8005145e01cc0b989c114b228fc00d8a6311f603e459483311e06075453889a5127625e45cd87ef0e4229e432d884f00d2313c0d480af015624420fcc81b00e5075628f82ea824f1d3c1ac410b819a4164586800514f2006c53184212056201c08389f3068a3fba07fc27b000a276c0668a5920b2006c53180f9183a2aec4398c150b061ffc440927123021c8493389f2819b001400d80ff0216))) (q (ReplayFast.packedGroup 6 0x105c52a861d089a3c72046c3d31d31003600880fd044a03f4008808d000a0684091800d053e075c00d803b24a226344dd8c57135e26c44df89b3265e2d7442b834b02de04644da8d37136d03f6008808d000a068400681d7003644948d98023178606c4362899d142a280415d829f01fa45b408c8b5d069605ba0d8c011000a00340118bc3003646cc0d0829f03ae269c5058a1f057606c408c928716ba45b20d8c00503ae0234892801102460a7c33c8a3083430234006829f03ae0014008801b1ee2074c89291b300462f0c0f68ab1000a293c0eb89a7143e137404691250916006c8d9801101f21d5c520916d22724dbc05893311d3e37e40d08c4f0fd206c41df8433084a196441b887b0e321e2c001833d029603cc3d641eda36644947b886c5223226745228a1509ba45b41f0849b0fd2215c6b68b031b59074e00882e31ee20234006829f03ae001400d8421123e00ec92889c3136e26fc4d889bb131a26cc1f08d71198a05bc42287571556083c915408d801a0014008808d19be118c011408d801a075c0028011003602342fc835d127200ec128898d138626ec4d789b3136e26c43a0815509a60b22046c29f22da008c4b0923302de11fc3628642801b0a7c0eb80050022006c0e8800d03a6023436281ed1402315c501835d0356108c4ff41ed8ae2118c8d9899d12be45b2046c9a7141629942b8808d143d074e00681d7000a004400d80f903a6269c5058a65057e06ac51880b11dd60a9450f87fb09d22aac60e907d1939074e0e9800d03a20a7c0eb801100361b140f68a01023e395495041ed83da075c0028011003608ac530899f236628a46528f71142e291c51c93310a1e3134769422b83da074c0e880050022006c07c842104561dbc3ab816f0476047c30b86591ac2256211dc6c5223e45b48df914d247108ae94d820f96da2bdc171860f023e18740ef90b1053212d42cb41ed83ae0014008801b0e42083c36281ed0e7a1c940b78119148e266c5228a25253a3bac509420f80220014091872103ae006c07c89a714ca06ac5b684cd09d244e46148a3083db048c390912526be298494e8f7114363bac78541d38022074c0eb89a1035603e40598c1d10e61ffc15f82a5016228aa0e9c01b14bd003600d81d314be03e400d800503a607b40088385024602cc10781d7053e345c0d58c1d10e221cc3d987ff154e2d441a4834702de0464112832d183a305444088730fda06ac14f8d1704f630145f98abb0d4e10dc1158457001a08ec61a8a1e847721cc3c98e85134108962ff8938841f44948d98bb510d230720f6c1d3000a07b481641ff8ea62af4250846d1f7507b600885f9127207b433e924683db00440b7834b03a2006c14f81d703a6345c76e92c90ff5074e008801b03a607b408f85f9053907b60e981d7053e345c1c281d1000a004400d80f9084246cc0f687f70ff61f3c5558c1d0cb2185c31a86331a0a02940ff820f02321d4c58a87190a3634a2107c16f069607fc001820f061e0be4101861e841f0a6c605861e83ff2b0c74b8d2c83db06ac5538b51067a441c0b741d383ae0e1400280110036108409181d3224a07b48d9861d053e345c0d5844b02de046431081ff14b647dc32c861e83ff0e143628b03133a14748b641ed800a074c892827b00220e1409181d1053e075c00d820303be000c0f690f302de04643fa41d380220e14002812303ae0a7c68b801b01f2108408f86171caa187432c81d3134e29945398a1f03563074018858483a7080c1c281d1053e077c00181d304f607b618a8f2683af0014008801b038202ba0eac1ab249507061748236815f028c7a982e909da1f1c05791250ed630b46748107807a3532057c2e9166213b405186910c1e3a8414c892f047a012c25c91bd0b5e40b2025c2e916620f3c208934e800b004400d8d45015e0014022c10b1c36028c7a98908800b00440578ac70ebe006c2108c27008a292c5038a610102338400187210e9605bc1a280050cb2041c02587f9115e3cea025cf8d0095041e3af8bc3145a22dc50d404b8106467a002c011015e1d7c0228ce10e9605bc39080810006006c5308ac7140e4d7c47b8c27149603e40028c73115e22b445988b5182a1f443ca85a30b42067c22f83c101da26fc0e981a915ae021c053900102aa238402540ed8ebe2f0c877404b91361f6c21484251c2a012c21a83ac808b004461380af1a8a006c022833d158e020467080030e421d2c0b7912f21aa423c32d8e79033e2df455588b11ac21c12022c011184e02bc563801b01f2020467087210e9605bc076865b0e0e22bc3fc8c150b46067c0228a251976020e0e08ad6808b00440578ce10e9605bc00d8ac70e4203b432d80f90e0e22bc60a85a3033e1fa402289fd13f6264c269933100d23a3c4e44045803600446a280af19c21d2c0b78721158e03b432d8707115e03e460a85a10782117c4588891115a1f440408003184e35840838999133a231c0228e151b6e0c4404141078022309c0578ce10e96006c6a2816f0e422b1c076865b0e0e22bc07c8c151ac2168c0cf88b30f2a1fa40408003020e2f0c0ea88b709a6049c5088b0f00d1075650781ad89ba060a093c4d31e69041e32d8707116a1e4c359815501f222bc60a85a10782117c4598795116222444dc88cb136a26cc6db804509a6) (q (ReplayFast.packedGroup 6 0x1f143888e65014e2cd45dc42598c02019c574412f8cb23b5206ac1c1244e26d41a48a4102861c844718999058a03543b58a3d04f6096451c85c90cb60d3c70587070e0a0ea459987e71026220474292710d4e389c3148783025d0ea64cc9227136a050c1c2803901aa09641ac8a1100621dac51e8a390cb61c841a78707067a0b1415485c923f230121acc5ff09d202321a7c1430e420e141a49227136a266416280d50ed628f412c82a91472196c2e4827b1482238c45788b1116a1f9c60a88910f2638ec9388e271d0a18a43d187df02861dac51e8581030e0b4c615920b14210aa64e786ab238d09662f3829d01aa139459085e7244e26d40a18999058a0e143908259139e15bc1f5859507aa28ec63380a500e6361482b8f831772067c32c82a884b30354100c4e505a62c8206ac3490e020e140a18777080226641c2814306921c043bb85f9146a055491389b5058a290406a89cf0136288a06aca39136a1c0436382d301923c7c00c84cd193e288c6b080a700620f8406a8b390f7d07f60cc860105ce07f410082591d7639245f0920486930d24300819923d628ea1a4c1430e420e1404091d70ec228d451184bd116a1e4c3638087136a1acc4cc91d31211092e60a91f28287092c0a1816f06b20d3c51c83a9196e0d221d4c34f14720ea44cc83590286092c52083ad147a17e436e82e7136a288c04d8eeb0f1a28421d6c14302de092c4fe8a410e520d3c51c83590752266415d834b0cb61c1c45787f9154e32dc4da434f875226641ac814302de092c4fe8aeb144609d41a743a99b9247541ac829f08190d262cd89fd136a0ae436380870e660d241b4c08100050d664e783591472179c3474359828605bc4e79245136a1b1c1ac8a41010e4a74508824b13fa1ccc32d836900063f9c51a8dcf14750da61ac802d14810d664e7906102864a741698b3f1e724d941a7c4e51469050e51d811904960d6c08f8359065a0d3c83b871502862cd2196d30b162a0cb21acc35b06b2273a1adc5e706b60e621acca23023228d412589fd156a29043a08a3906b22c5438b871b147a1a0410e837900060c549548d6b133247544da4359823e28e45118119146a092c4fe8ab514821d04296834f0cb219b451e929d1422133c2e383e10916470c54e827b04f2214c413848517310d3e38c85370c2d092e68589b5069e046451a83591422323c51c85cf06d228ec08f8a23099e0f841c089cf0356092c7cb861708e6154a125c52d0cb2092a1c0c11906d62afa1b4c34f001628ea1b1c5e7163d0d6e78888f886b30d3c2ff8b1e869f0d3c2318a3c869f323c51c8d0b136a4a74508810313322db47b884cd146a288c6b083e11d2634ba1a4c353238d0cce245831e865b2e9c38b80e50e350c7e953890680fb01f403c8552863711cc23b84a282cb410c0b29078861713bc8e2875f14c10c0e32d8efe85ff463c1ea807685d71f4442042df85da2272164c75320c108ee3628b03140228dc3a0815518a907ce4cc852f1335075e39e833280af015c5a641a3939626545078a13255227e2093d11f22da3a2426786890151044e5328a47133e26ec7a38a0282031d7c169864d0ec60e9c0f9836881fb1d8c08140f98ff247f206dc0b10ff21fa427889f91b4627f200dc3bf086620cc1e64011824e3cd42678994801b044c4d3400581f2006c008800503ae003406d81012426068c11d8a1f134e293c26e82d3236645b407e9007049f492c124c19f1dd103f650f89a7149e137407e8241833e190211dc101000a068c06d800d2426006c00880f90232139475f820f02de048c9b041a3800a040400692130022006c8d980db03ae03e43628a15034608ec522811909ca3afc0b791bf22da048c60b8a36847744943628a152366155c39e8a37160645b4115ce451da5068e362899d2366068c0b7820f148a13740f6916c841f13943b58b3e83db1c9c29c88b7232e492a0d1c99d05a646cc08c8a4509ba45b46b6924b033e18b2080c00d0346275c06d800d0346272c0eb898f0022273426b801b13aa0f8401d9251135603e4210811f0c2e0c0432c83c50201068e008801b084201cc0d1811f1e4a42c42cb84b303a5039607286810321074e1698fa08347004403980db03ae001400d80f914da489c0d180b305a6064c7d08295014a12b425986df0b2e3e7c31081d303da46ec991816e83db0b4c19d877716260dd40be81b083a7004416986df0e420294059801b01b6075c00280f902323afc0b7833b10da3a0c0be81b1067a3e6c4588891229106c69368b34834700440d0c5f9028301cc1698f1e81fb299450f8a3126de492a06dc00d03ae0014008801b09d203f44ee8f870072036c2ff808c81b701cc008800d000a03f44ee81d701060014008800d01fa277427480c90c0a449459f872105a6296c7c389c3003629940eb89a701f210840cf817902fa2f8414c81a3061e046c520916d109e05bc08c8757257a282c162827b0d36196406d8ac3231503f600884e9001a075c002801b01f2108436282252366274c4ce8bc3167e032401187210c0a44948b68073146e03f456b8b3502f205f419e8be103460c3c1cd8a0120720b1411a838f02de203c08c889f16061bb207ec01b0022075c210800d044a1b144e98bc300e613a401c82d3017a01ec0a083f1055a05e40be82ab0966) (ReplayFast.packedGroup 6 0x12418a83170632058400187831d7a3a6c21782a7245207ca024c3211ac21d4c1eb87eb07960cb413f83bd0a5a033432c871f067a0bf41d081c7023e185c21081870a8215141cc865f0f4e1f5430c82690a5e239c08a8377042e0124077880f04de06ba077c7d10a0e03bc1ad421786ee09ec3c182170c524c121bbc27b008e18ac982821685fb35841de83a1079614b40e3811f019a196430c82030e3e0cf413f81870a821514190875307ae0e6432f87a70faa09a429788e70fd60cb413d811509f6144c28a8783062e085c40787cf05fa0d6e0ef8002842f0e3c1c982c502b103360c3852d1ac20f2c1de83a1038e047c13f852f182a0c843a9835b1caa03320e3c5e70cf63f6c9758b27191234246878617122e187c7c182171f32071a1adc3d7065a16ec2e482c10e460e620d7c1c103e5061e1bb83211ac21d4c1eb83cb077a0fc433d935d1ace196413f8a250a6214d437286730742160460a87e70fd60cb413d811506b60c5c0b083871d7a06ac0d7834703c2061c3e9889a86b709ec1f5891306b50dde1de8d6107e21a0c340800706421d4c1eb83cb1ace1c443728673144a0e843fc832d0fd604541bb8ebd258605844cb83eb1b3d0fc61908d610ea60f5c3f583cb065a1b94339852d0e3e0cf451283a107d61acc1ad43eb902a1e541f4c225038225a450743e7882212e21ebc3d71495074e1e984e903a50f6e088813a87970f2c3628d6d0c020efc0969252879b047c2c94161861e0c5422d800306ea2d5c0b08b348797358403383bc87830f043eb43218a5a0c841de8b151ac10f06200856c8733291c1d48a28865b26dc1d489b2864314b41de832107323582190cd61077a0f2c1d483d707820c8408a86e50a5a0cb45f684a487971fac1e08003062a0c8408a852d149635940b7871b0e2e0e6434180e5148e3af46b58bed136d0f062968d610e361c5c1bc821d0d020ef65248a2b075314bc13f4321864235821adc1c1132d0c86190852d04fe14bc8e687eb06420ef4001827f0a1e14bc2dd81150a5a0f5c1e08a0f09160ea41e68623145635b41ad860107950f3666c90d287971b9439f832d14550f0637285ff22d90ef613f852f0a5a1c6c38b8379130e0872190cd61077a0c8452343bd8bce0e863628d6c86432894372852d0b36447c11281c10c02284c0f989b71dd63af41968a48822b1b94296811506421fac44991170e822c5452443219ac20454296800b14560454296800b194209fa08ac6c112f101de50992d7148d016696a81851ade2b1c5948059064232e41068d01022a0e840658ba880b335bc31b8a9b0c7a35540528077074201646058f2a875b02647c243a58d8e24ec05184cd15023d3c26883ad074a12e21d6c1f90d82416a1d2c3d306931b0c522431b8d86289a13fc27f14750bc659f868f1afa13a4560860e84ff021c1a489f71481096e6bd860f1ad103560058757163e0b8c83e809b09d2183c47c836f0636233204dc75702322c7413f83f910f5021e12d8087146a1d842928a3a810f035451b86c70136021c8bc409b81aa28dc04d9178855302ec206409b81362b1c51d409b8aae27f415489cf01360204178409b813626d4162899909da35f4945890885e305bc8eb80030552273c04d89b513fa09ec39880d5174228dc47182f11472196c1a68c73116222d4448879324e21a9c313893085e305bc3988557017626646b082f0855327f40b78731013626d414f82b90552020406980031332473c511434f8f4e24f464942f193fa026c4da800323ae3ff470f425b8692290204dc0d5146e026c4cc92a504b60d3c51a425b813626641df8607147a353c51c82f1077a035451b825b02de4ce4511425b8136266406a8a37254a1d2c8bc40338916133c1f0856317260ff40a680330f321eaa04dc3ad0a16035451b80c10782026c6778a1104b628e41738ca90dbe28f451183cb02de0e941e680b319c245e21e6ca3d01aa28dc2ab850b0d8e3cc438688710ab23d143ca8cc90fde29021d2c0d5146e188431186f71481096e84e809b81820b9c5e1803b01360f3499d85f51f720e945de825b1f550f3606a8a371472288c1ed91788137288c06a8a3705ce0ef41e68a390b82273c1e084dd17861c841d688e307b6290428b851901361d5c91989fd147a0554997848b0c46215c440852b17c622a4490409b8aae035451b816f1ac2026c3de936487b71b1c043874b079605ba1e6c0c1178600ec17385f5187d0f2e1e080d5146e4ce450883bd1f0e0bb44e7827513f90f0606a8a37146a0d3c2729332877f0bc459843bd8d8e284464f8cdc875b035451b83ad0ebe45e21d6c3ad01aa28dc1a78a3d14460eb45e18a11146a133c2458349148202043a58763000605bc6b0894313f90eb61a48a4119c228ea1d4c6590e2d0d3e3b091788693035499241439b02310c1aa40d5828603544fe876f146a1d8c52087570eda0eec1a485e726c90d260a183490dae103a1a4c0d513fa0b8c37041d3a4c6164420f81d3177619520e9c591083e106c31c8e1881ab03541128a1081ab489c0a180d502de1d4c51e83491472046451a81c1133213740aa89b500620b141a789cf144634bc41887b500e6035c04c81d2869f3bac511434981aa05bc08c8a350382266426e83f30076050c3a98a3d09160e142f38ebb136a00c4162885d0d2a))))) (q (q (q (ReplayFast.packedGroup 6 0xbc7308103149e1c843b68a7316fa2aac4588820805f034c56a8019002a29ec206860521e5006600c808d215e023400c84e50bce0324046801906ba29cc518802f143e269c26b80711416179c04e89c310ba22c40918015250e3cf204eca31005e287c4d384d7011a00642728b2100e20d74091801514f60b6c4ee92870162025e56c8a40811b0054038808d250e00bc53291390032287c53d835d14e6048c661408d946200bc50f808d09ae07044d3408d802a29ec0428071011a1c848308ff0811b00bc5329139003200545188a1f09822114555808d1e8616ec2fc8c9d1699023600c802f002a0d749b140518fd22dea00cc071011a4af4518802f143e293c2678015222e401c53d8087003231542af809714c9006600a808700e2023495e847f134e28c40178a1f149e133c0288a0b14f604b432382d31e3e02744e18019058a00c405388ee811b01440468c7113b9023600a8071141629ec1a5801500e2445c0288a4f146200bc50f8a7b170a1ddc20088b714c901c60178015011a29947b8805100e2379c66f876d13ba270c36e82ef206502362f391df0bce2b7c518802f143e293c26780d1138602344ee85e7002a021c53d8a73207e17845bb89a7266202c44228069105a19645b08fca81a3179c16a409790ae214c3f48aff188a449c760408d805e179c24a4071956229ca028c02f002a17e42f3936b14e500be274805123a6005401784e900cb17fc5928157077500be00a8cb308fd005608c802f022a03440388015012e1d4c3ab8a7323a60192038c50b09d2037200ac02f01a201c408a801509d23e1c01c808c81a300bc7bb802f002a34ac01784e9002a2c1408a80150db61d5c0a08a6514b629cc2de80f70232034413f4141815e04560178115002a1e7c8fa8a6d0cf616cc2d883ed1e92046e12f92fa822b04543ab8a0b0ea629cc07b8015005e0464527827f134e4af49b78a3109a62f0c274892b138600e406482b713ba1fd499883b7109211f43da8793083e2e043598d9f079e0f4c04c833d061e48ec82b411588ca00ba07bc721012f0054571802e802b00bc30489c30be6299404b89dd0356181453985ff14b616ec08c8a4f04fe23fc07b8a0b02460ae49b78a31002a00bc2f985ff015d0346518936f1386277450582b90356293c47f8015934e4af40329331076e144421d88451092120c59987ff002a034207bc02f0c12270c2f98a65012e27740d58119149e09fc3ab8a3101ee31445d282ef1762269a07bc4e9005d025e01785f30c0a025c3ab80f7020f0e0400540f786d61d5c08c9092812f29b401785f3012e1b5430485ff0c0a046412380f581ea2f8414c80cd02360dd45898b35039204ec87e40f5981603bc73c87110c3e1864223865681df05e40e440cd97c20a6408d903d23160cec78e86810466320204bc02f0c0a18242ff82f0805f00bc9198097005e1d4c06680ef256a2cac95b9187073a3452077c02f0ea6299436e8af905de42f2066c097023200bc06680ef071247945db81fe81df00bc3a98b84819b046433892b500fa07fa04bc119149e287c51884cf26de00bc3a985bb0c0e17b44e18a65213e44e49258849189e067c0d587b50cb2277402a8a0b05a62b5c05380971706269a04bc0311cc900be0778757005e033452d809714e6287c2e98119149e269c26e827f11fe4dbc5188f171d62492c32c865d18662104422887b06d61f44416800313ba1ec41e380050a1203cc07a887c81df025c08c8a4f143e00bc4d384dd186a048c95e8a4f26de0c7c518409794ca287c01780cd012e29b4532802f019a296c539811900ce4dbc9474097934e0464527827f0eae29b433d80ef108a1c641b5809713b903be03389c3006229cc52d85d30232293c26e8c35166620b41fe83d91ba6067c06a8c07141500be0178c4b141500be50f8a7301de29942e38119149e0e1461a827f146244e42678eb1108a20b41fe802f1a9903be08c83851a9e041a066c9a714e603344e18a1f0232293c13f80ef14ca37cc51840ef8bce033450f8119149e2c7c0e089a709ba050405440cd946204649b78a4f143e18041df89a709ba0b7c066909f0fd2215c0778cb6819b18041df80cc81df0464527827f0e421d4c69b8a72819b28c416f8601023208146c28a73097e06f433c4057877a0126024852d00163582024c6e504fe015c287911f04fe015c28786e50ce6012444088110fd60f2c19683211ac21d4c1eb827b022a14b40e080cd03e61ba411282c5071e0b0419e88ed17e503361e5832d0fd61b9402b8673038207cc162827f0a1e239c2a085450a2a144c0248811064235843a983d704f6045431586eb077a1e6c1c787a7067a0d1c1a08ebd0006077c0d840578092215c3f583211ac21d4c1eb805707521b141f48d6c80af1fac08a8049114609fc440884d10220f2c19683211ac21d4c1eb827b11ce289406690a701de07ec16080050382141c0f980eb058a3a1426b80570dda434c5f9830f00061624059405784fe15042a2804910221fac1e5832d064235843a983d704f60454296862b0dce0ef43c4879b071e0e5c0e387cd0f4e09541cc834101ee015a077c225214d03363728629223e08940fd848712e501261908d610ea60f5c1e5832d04fe1fac29687f9077a0e840c3852f0a8a239c0e38399019a09a432c871f067a) (q (ReplayFast.packedGroup 6 0x69410b89dd005e274439889df043a01bc5bc847308ee128c4eb42178e4a1cf44ef811913a10816102867f139608140ff81fb13b208144e68f711d7a274424581b1131e137417180111356178401888cf2152179c78f8b1f1bf6277c1ec83fd104e20b46108aff1e82216444088bb1a922432102c1fb040a06be10b89cb005e27640d781b1131e273426b8119005e277c3728011135627244e78851116221749094217805e13942b790a8840b07ec4ec80111356272413d81b1131e27440e989dd040a17cc2749341139a277c04089c71bae364417a420583f6004410281b10bad08160fd81f383a635144ee41d393a200440d889c913b200e44d5898f0dca42a42f381d3139613740f983ae83f71d7c1e089dc8397274439085bf0e4e3ccc4ef4011802207ec0e58bc31395072e008909d0022072c75e81b1131e27444e684d3040a122c10b89dd24f227240aa856310a62bfc3a589df05ea0da210bc6e5242600d40084205839600443908b2d0b7d07ee99d89d8802300444e881cb805e139437281ca802300440fd81f303ff06f44ee41fb978606c44c789cd09a6155c75e89c902aa06944ea89cb03f61d7c19989d883f700444ee81f38a1e09fa0e5d20d242500460d8898f002227240aa81a50aae3af44e684d30abe215c3f48bc31e6900460e589dd0aae06c44c782ed19be01c44ec8ebd139a272c008873d189a36b20e5c1b1131e273426985571d7a1d7c4ec89d5037a27240d2815517860ccc4e541bd8ec635bc4eb41b183824d34069840d0216484a0d7c5e7215106964e485bf005e046439489de831f046c30c4187a21a2aca0b0cbf50ce22cac2f88477032105663908f7882af453c984414186de4312013c2cb1b8900765018a610232291c0e0899f004e1d2c0168ab5253a02cc50b8141003a215c42c87f911220b5c4dd924512d905063a5850b0c961bda013c119148e28e4532850f0232291c532802709a628a2013c119148e055401380570abd009e530885710b21f9c610889114be0464523811f1caa483c50b89bb0916009a098c5fb07a6138c24f818d224104b648f8f8906b104567758a5281ef48541f740f1920643e206ec1cb039a4b841338b9c81a3108479240978ea6146c8d191ac811b12dc513408782c24822042c9ff222e387a017c0150ec227b46138014803302340ac4015802a0064042802f09d215c43028238802b287c00c89dd010e299401789a71462005477589c2802b0064042802f002a337c303823909ca11fa00cc0850032083c5274019810a00bc4d38019099a13747ac8a1e8033155c0438a65002a02140178019222e2be42b885bb2272401c04b884515561694041c19f0105025e2608a30803328c40438a65012e13a400a8a7b227203440cf801881a32b5c73c833d118100660438a650032296c04b84e9143e170400a8a7b0a72492a04bc01514f614e40438a65010a025c4298b391eb244e204bc02f134e02148258a0b0aae00542ad89c3058a021c532801914b6170c95e8a7b0a72157c2858097143e44e40188b390f7e209c06b83ad1c1d025e7ac8084810f0214043887913b9021e04285ed053e2b7c04290a5005e005423f4085802a021481f8f711fe102160438f71010902363d087d8810b02340178ac101a2270c5398a0b04f6005453d8a31011a00bc4d389dd14da4a1c05880850be6287c26b8096810b0054943802f134e270c50582c5146229ec06e81df010a09945a3830f101a0e3a06ec015250e2774505802f134e000c5eb87f9115e3cf2068c08709ca3c6c0464087811a021c4e185f501a20bb403881f681a300bc00a87771e5a11fa043c015200e0234539802f0032296c0e880870eee1194947409d95923622043c08d0d8e005453d8a31200e02744be8a730cc2198c32c802f134e293c269801914b623fc04380d113ba0b644958a1f186a03746ce83d91c3903762ea88450fd2224442b894d0c4e38fa068ca31002a021c0e8802f134e293c269900714f60a7c058935515b20cf439d409d805e269c04e89dd0162293c2698843002a488204eca730032296c2ea802f134e293c00a8a7b011a23fc16c892b143e30d426980871d820e0c63688b304ee09c43ca894c811b29cc01789a70032296c00a8a7b11fe299464e85bd010e02344e1809d146239ec42788af035206ac0d28c1513ba199490e8b230766293c2698068813b00bc00a809d07e64d8a04ec08d1386005400c8a5b14f62994505834d14e609ec04385bd193a00bc4d388ff013a38ec5188dcd1cf60e0c11a8665243a22d421e83b300d2134c24688390f4e1df407881490261027653d8a65069a29cc13d85bd193a2aac60a88b1110220842a3892719a61a9c3d386251c9d0136246804d107902365e1802f002a4d8a038c4e919b900be00c802f1a9e02ba017c08d14ca0054038802f1afa1c8416e84ed003229ec051934b125e063c0bc8ad71cf228c404280a7067a3cf445787e9099644e472e804b06690236038802f1afa0b7463884ed003200542f985ed007a1ddc15480a326963c1c7898c3d125e302c09d8573061a12e489b8ec31ec229b2038c02f18e201c42f990fb055101c60178b23149e13b48258c710b7635f416e8019002a29ec5328c9d01463a845ba892f07560aac4ad402f9386006452d801514f627740698a650356) (ReplayFast.packedGroup 6 0x22b2068c1e3002a01240a8805d00e643f4672811101f604cc075830f03fe085409b865900823b5c74b81cd0e3605bc4ab88ad113e1f4411d80d10a11073602e807319ca3a5c10a8ed703c643f411f8111026e01040e68d051d4a113c3bb867b04b212e4051829322e603745aa86c884b313a427686c8839b1c8402e807319ca0c8c10a8ed703c60054024815121fa044407d807b01d6010479281fb0842142442687d10fd221540e684cd09d213b425686d70da60fbc54482991eaa16d479a86732679073602e807321fa03ac0a881e300923c942108509109a30543f48ce5022203ec03d8eab047e07ec03c81370cb2010425c828f01460a4c37091730b5a07345aa80770d8a02320f1c05d00e643f4672811101f604cc11f81ff09ca15dc74b844d08823c920e3cb51054a49ac4fd41b188f611bc2bb41378e76017602e8137263a39da02ec137060a39dc02e8b6f027a01040d88f4903c6169c58a81df24c2047c12c81c6847f085402786a283bf1d2c1944137826e0c742c4413782a2020400a833d008201cc0ef8d43061e3a5c1928d970cb23f0c0d8813706f205bc38788ad113e1f4411d86a31e4a07ec2108441047e0124280850f223d08fe2728576847700543108d050c72114422681230dda1b148928b030d2615da0d8d2dd1ded068600a927322da08fc744418f899a05ae88f927322da46cc11d8e88808301cc02083751cf22cd40be81b119d90106020813b8102005209ac0150ebe09744b28a530b9226e2020c13b008104b609a816a808304b402086e502a205bc831818f034235cc956911f0eee143c6be926502aa45b4269855f10ae214c3f48aff11b2377479d41a1831e068480c427f8fa209de2878005800a1402138c4cf09ba265a0d0c2d3034218cc0dece971e45068603981df1ec244dc0de8b34831f04b40d08073031e064c6c741a18dca010409681a1077608060b78151149214cc28786e50eee35f4831910511661e544258a68825b0104372887902761ddc6be8ac080831b940b781510d8e139459186c500824c1c85281230402280413b89b914ae0b4c7128a271b9619644be88fd03be49843d4827080831b9402084e51e9a2b4c591812d23c6048c0a8816f05a607040c780b300e6064c14a81fb0c4228ac4368a691b9628120c7c11f03be01cc037935880832c8c36284e50dca05bc0a88a0114a6083c064872914ae16ec02089b9031e08d48b6418f8c42406403981df17f63d840c7868c8083083c52b8a5302de0104067899d21b645b213bc62111fa40620c7c371031d09c677d830684df000c4f9426982de29e20eec1dd135d09960cf8dd2825f33cc6cf833d1282158c097894e84c706ac334425f84f61d1c26f815519e6367c18789410d521594310850b0df908e633688f4843b1d447868b791755085e2448e28840b2a6c3788de883ff339487e813f022203ea0fdce9703e70f5418041d398c201ca0e5c59d1c5e0f8454e84c90cba24da0a8c151148209fc4c28a3e837b0dcc0d8c3db061904ee1af8b17166e04ec54c41af859a3f041d88db5026a45420d2c16709ce1ad47c88f02831f098c1338ef9060e0f6c15a415184fe1b0451f40c38bd224e2037c61d0c3242b423a8982804b275c00889db004a26ac03786c309c2274a037c01100de13dc01289ab0022276c0a886030185054600889db0d862a1c4e940c38d86274a037c06f13ba1d3c670406f80221b044ed402580de274c012866d03a218bc30c811b18f6275400889db18fe272c4e680c31d7a274448387b3112e11744e486c125aa2772061c75906da1c5c2b5822e804b01bc4e9801113b6030c31b8024818700444ed80c31eda0092086c3c51c1d030e4e7806f13a6276406184cd13b200444ed89d10e86272c0e889cf139a3af408687e90f66215c44b8ed308ba1b04285890f15ea2772086c9cd139e00444ed8fdd21fe0f6433d818f0b71030e00889db0bbe074426688cf09d60f4c271898f1aa227444e68ebd0e861b4444a888d112e2ccc2ce8795002e22ac7ee81510156043463e859713aa060456d83e3111607840f2827104ee030c46e8562821b00444ed863725bd01be00886c313b50046008921300de277c3a58ce113ad024e28d809280df01bc4ee875f13b200bc4e88701266e1cc40868081037904360ff806fa152004608689df1a8a277400881a50e4e3dc44e84011836200440378d45035e272c4c789cd09ae27544ee81cb13b217e41ae8adf13a227240aa8e5304fd072e0d8801100de04340d789cb131e273426b89df13aa352c13f41af80720d62086c06f0362004401c810d06b2272a086cd4513ba04644e889cf0a1e160403789d5002226ac0d8898f0062173c26e89cd1d7a0f847588841108a1f4441685011216006c707406f80de00bc85284e513b2085c75f81ae80df00440d881cb0d22043403781d313ba1d2c23281f30bad01be086806f06de1d5c7ea410d83961a440fd810d03fe07ca0dec9c913be00444d581b1131e271c6eb8ffd199904360fd89dd13be072c0868ebd13a200444d581b1131e02040de85671392375c7fe8d32837b1a4400881b1037a175a0fdc6e52426072c34881d30bce275c98e8c66839707ec4ec410d821a27643af85ed13ba072c4eb410d93a21cc44ef806f034a1c840868f9680df07ec4ec82050e42))) (q (ReplayFast.packedGroup 6 0x335465d87f9115e025a03bc023133604446a7802301a6266c08891f50ebe27fc0168003148e03440b78def068a36cc79d88af182a0d9c03b4019902222bc084839516a6249c00c4119a5a62922088c0d30046266c07ccaa51211034e069801481b731c42768023005a3534051934b007a116c74383e681a7008c4cd81c1214d0346011899b0e964a943a5875f0b36008c0688041156a3e2a068c74b0ebe166c12d8ab51491007634887491c66007452940ad8cb63f9a049c27b005a000c36386b312260cf41a2830f062a39e41348be1002a03bc1338c58805f1b145008a451372267467f8f46804700bc37280230e42044409190a512c21e3427286df05d20b4c9504023805a000c017811902de139401190a506ba1dac4b086df056e083c1748dd701021fe44578ccd0d8a399a040c02d0006004476e8d891b8e42fa011c0230102139401786e5241a45b2040c02d000600bc372811902de1394011920d1e364ab45e18e8902a2012c26b935f0d8a0c0c529404b868a232445787e90dca3a242b490e88047024c0168003023205bc04083450046012c27280d1015a4d7c50d84d701a6004406485e71fee20240a840d3823205bc0168479000503460e0811902de00b4001834509ca26c44c684d701a2032400880b115b20542068c02f0dca04640b785e710d902b60e0811902de00b4001802f062a0d14272827b015a03242f38151119222d43c9838f058a2654181899e815b00b4001802f062a04640b7834500223ad44068aff012f23240a84093805a000c08c82f702dd020601185810096139408c816f13f2281c4d781510382264c4fd802d0006150c18184d71b5e30340648010804700bc9048093004600b4001802f023205bc04b8081013702ec560408182a200b40018119005e05bc0118093012e0d1402586e500223dcc46488af0552036c9394023805e4824025802f0dca008c016802f09ca0adc370860f0dca0ae41628011017649ca025c4e5005e1b940168cb301024ab457682b9058a0044939934b18b6028c743823d009612e2040c02f0dca04640b78cb3010224ac956802d0006449404bc315068a2bb4362827b14a60e3c8df90dc810302046598093a1ce00ba040c119005a0b4c00882e91966000c01786e502de3dcc362802314021b14045899d01f22042024c29f0232002c51589b300920a1402e4049801628ac4d98049158e0b7c8b6404980160a7c51589b3005a012408f8601079a16448588eab08e64d5a024ca2b001626cc02492a50e9645b2024ca2d023228944fd8a0f053e265c26e804913ee0052024c7490092071a020c02d0e96024a005ca2b008214b408c802d0006002c58a83d7144a27ec02b87491ad6020400a404183a2046414f802d000628ac020805d144a27ec51687491ad61294040c30f0e96340a02ec119005a2c543368096808328ac0d581d1005a000c0a88119053e0e145638757189600544cb8a0f0ce6289423582bf0062010402e86910cda3e5c38c8f6f067a115476d87fb16662aac0f381e5044609f412685a280bb28947858a2d1b5a09fc42a4041829602b41a880f3054a1fe43d6402d80823dc40164041808200b43af801500ba118c80c402d805a0342020c02d00ba281404081370276347c020819901a60542020c01500ae017409b816f05c643ec020891f2031010602e80b301360104008886d12ba478c4ac4137813601743ab81368277026c02e87210276020481f813786ca424a016c385005a04dc09dc081024504de0168385022237bc04d804100221d7c00a8741253e28947bb9233081a442c5094111823200bc394816e805b00b40408136805b1b1c09d826902a20e1408c802d002a017452481ef03820442016c05d0e9600b452a413b843204ea11dc4911451086602e8a55070a0104008834b047622b411f88af043213943fc804100220d2c04d805d038248342b7839f12b90866020805d002228ac5248275043108fe02e86c712fa29541ae8057149209fc0a8423b8136010402e8f9b21f229541ae8056843329540e089a083c71d7c09bc6c50029044602e8a5481a70174059801502de07fc88f40d180ba281204dc05d01020054068809b02a1034631090190bce0a7204dc0410022026c08c816f026e034c7b88c5701024294091805d043243e445787f903c603442f381111b0903460f1805d0102026c7b890a5024604640b780410022086487c88b11122034445787f9140a08ec278935e8477010404d811902de017409b8081214a3dc40598123043243e44588891140a078c5d791468433026c08c816f00ba240a068c08101363dc4852812300ba02cc09b89fb136628b41368bf28137020400a805d01a2026c171816f0e7202cc7fa8151149207fe299827f1b0d034602e8a4902a2020406880150082445c0b7805d0a6643e407dc27f1159034609b804101a6020400a815101a2048c07d81ef8a1e01740208057140a086451541e38102017400a80c32031077e4c693311365073602b8d3b1449071e0a8827f0a1e118442a8132826f17d45e181f6826715742af848b1cc504460cf81c681f7017452440d18bda19c495a875322123cfc6128fbb256e1af423b81ef0b6d0176020805d026e19640a8807319ca43f408880eb03c603441948ac703be2a6c390816f1ac23c9433384211c22) (q (ReplayFast.packedGroup 6 0x10e0168003005e33843a5816f0e421d7c02280350056008c021801118ae375c05d87dd083a0cb41eb80ad0731010e3af8d4505a6183c03986e1095a1adc774402f804600b40178def02460174169807300860332017c09f008a00b4017804b00ba0b4c039864102f20332025c04b002a00ac0a8850f0046015c01a802d000600740688b3f0022068c9558d95009100760158a031376285c530801d133d0346266802b0a1e024c4fd8a0f1bc628b408e89b2812700ac287802300ae00d40688a1b132a27e44d88963026638c404940d18056143c6ca8e53140e05549af404b802a008c01a82e7196e063c36f402f802a008c04f802d000600d40b7802f05ce32dc81b92ad22da13340258150805f00d40b780150046015c0168003008a00ac05d802f02262cfc8278151099a034a04fc0150e42027c01a80230eee011401d802f04a2034481b84cd034100be00a802300ae00d40b7802d0006011401581130176054401783e503ba27ec4c989f90b9e134c0f6402f802a00ac0a8803502de00b4001802300ae044c06880d3099a1b842fc802e81a722d43c988b30f2a22bc3f4850f22ee3ac491f899512de27e205dc16f005a375c62b80ba8103306404040d182de00b401a8023056e0b9c1698dd700ae02ee92d8080813f1c8400a8045006a00ac011802d000605443a9809f05ce0b4c0d192ab094a015c69b84cf1d16215a04fc753006a027c05d86e11c7a01d430740bb808a00d42668e3d002a008c0b5409f85320a54052802d207a0cec78e823316dd011601182e9008a35340518b830e96019c7a9803c80cf028c27682e91662008c6a6802d08223a8414c8e87097101160e0803500ce0114174802309da40da033c02300ce03e406d406785d2019c04f8ce90819027e01a80230eee3e2a033c0350089014604f9344806b00d4363806704d2008c3a5802d25a601445154097805a01da033c02d00a200d403389b3012e01dc4cb409793f600ac3af8a2d005a000c13d873502a1021615d81550e92488c213896680cf00d484e874b02de3c6c266875f00a200ac01680771786358c4fd802b145a1d2401680030306214c57f8d310e16004432c8b3a806b01440158023005a000c00a8085141e27ec02b807700ce1d0418a8997145a13740c1885f0f261b146cf8a27006a26ca046c16f005a000c011802e810b4a3400a892b08ca030c03382d30af9014601680770056008c001815100a202140088067011a00d42f380c30ac2005409192ab034634dc42b885f0fd21e4c99880bb03bd02360288023005a023439092d31bdd0236042801100a20544016807700560ea4001809719c21d2c0b78dd7170e22bc45688b111661fe43f487d111221e545c8808d266238544c988c701a21f742678da50a9614ec4a440d182a20214008802b005a000c5c388af0fd24cc445a87930ff201dc5e185f318ae303c2794097810a014401680770046005404b857d25a502ee0458992812f0214016807700461ddc84e8465024d0216016809a80a300b4028807781761122028c02b0bb62b040288ff90021019e04287d680a3054401583a9004622ac3f4885700a2427499d8bc30e42490a028cac102a200ac45588490ffe00b4001801118ae2f54502402b804600b400189ff00ee030403389b7005601445258a2505a6004465d87f91022022c00a80d10e96046404b40d180560b4c0088023005a000c03b80c1144a32ec3fc88af02de37bc6b08d30810b1d7c00a82d307810146011875f002a00ac03b80c1005a289402b8051115e02147bb8a1305a6135c4a54085804600b4001808502dd01460118a25005a00ac03b80c10ff20b4c65d402b8046014401580d3149500ae011802b1bde05bc016800313fe0d140688d610e110346033805100462f944ff89b7005a000c015816f04f628941a28def00ee0b1406088af116a1f9c3fc879319760e3c1878be1030209240f04051805605bc011802d000627fc1a28def00ee019c4db82c511ce16040688a4700a2292c6d98f3b04f6172445888b511221e4c93886a7071e0424116843d062a21da028c02301a2291c015816f144a37bc4ff802d00061d7c2fc80150dc2015c2668e1f1cba22bc0288a1281a3008c06887d71495034659084cd1e72179c015816f004600b44ff8def00ce26dc03b86910eee13a42b08a1321322174458402b80ee008c4ff8067136e0b14060802d144a034495b892b14960b0450980310222067c60287e5153e00ac65d411181a24adc0118a4b00ee289409b811107b24bda09bc0a701620ac400841118046289403b892b1426135c4ff8067136e0b14263884510922ccc3da8c2b236a32f2068c023144a019c4db8077018227fc52380d1123e284c14080311dd60f8400882c91496090416283c881a3008c88f80670ebe1d2c178809680cf01dc060806701a20b9c038811100760942088c02301a2034e3af911e81a3008c06880d3022200543a58ce11491044616d86c51f262912069c15100ce05bc0118def01a2292c5238a2500ee436c7c38a1281a3019c0118a2500ee03040168ee119761fe445780d102de37bc79d40d180ee03040168023144a32ec3fe87b30022019c0688097002903460e68bc31425025e3a58ce10081019e011809700ce292204bc023144a05bc016800313fe0d146f780770182) (ReplayFast.packedGroup 6 0xb8c004802d0006135c1f0804502de010c19e8353002239e4157819f014e131c3f488af00ba005402b802f000a3dc481f816f001231bc525804b00cb1704925405d800a3dc40808c94809705bc2cd802f000a3dc40048015207e35c491c910505fe26fa022c00909ae00147b8859b0052005402b8b7b108205443e88277000a3dc42cd8029136e0b7c88f4029800a00a458f4043801200bc0028f71008a292c02190db02a1010e380802f000a3dc402140458e0200bc0028f71001222dc021c721226240fa017c00505c61f5c3af8463236600143af846322da00bc0028c2d099a2b7c2dd8f710ebe005402b82e300120fcc6208043049e0042021c009000a3dc43af83f318821db46548463005a0a7c151402f800a0b8c3eb800907e631043b68ca908c63dc465a8011005e078c4ce8115137100be002800907e63dc465a801105c61f5c0174041839a266a01cc21d002900d600a8ac714bd008e00282d9055e04b462940098012008c01a84e900720014032916c80733dac002403589d241f40024023941e0026002800900463dc4509402389d20014171800512361b7c584876f223d0026002802305b200d42b884e9123624ac5798af123761c840b78151008200e4004404182a200142748af305b2246c49591bb15e21c840b780150ae2499403984d31dd205e40be8be107360abc05380bd00d201ec8568f49016500e600a81ff0cb646ca01ac005006a1d8c6c14035806a025c5608022806b3a240028023006a1d5c0838a18806b005400280231bce286c39e803523c626c450b88db02de196c46288af115a22c460a87d11122487471d82171c4e05441d4802d0006143c1c64035800a008c16c8f931d11008e002802301fa00d420684e11d1100d600280fd250648dc05740238022155c002802d00061b1c020802309d200e456387631612119415b8043067a0d4c01a404382a2411c008403989d200142b880390022010c1ac907d002a155c016800302de40fc93980b110ea0272021c67f0009008e0088041005a000c1d480050d8e26c4011899501620afc0a888ab181a212413487ff0eae2aa4152833d0356285c47c8a18808300141768071004626540588151000a337c1768071143600b400188ab0fd222bc020816f0e622e1a020c00505da01c478482df23b628543628029002900d645c8268805f0124514402b804601744cb4023899e011200ec7491b3d001600282e9006a0074715810b00cd007600280231a9a033c01e4005800a010c01d803500460074015875f1d22133412881a0805700740178035009600b40b78081212222cc3ca88af0fd2010c0158023016628140a88083010a285c4ca8a15141e2f142698040810b09c451585691001020e00282e7008600ec3008f1f03f902066b1802a80970074021802f0056008c0a88a050096005402b850f04fe21544d081550abe134c02ec4dd141d012e0178005246602cc01a80230086281400e82e700561d2c5f686df0b7613347ba862114560ea40208a1703d22982020c3a91ff500760028043005e00d401580230e4232a45f680b302461b8c2c785bb140a0c2c3a48a2d07ae3c5a002c02f006a00ac0208015003a472c002823b14050016011802b006a010c0208015003a004402581510a1e015c0028048803b00d4021801d00820054025875300460b240c78b3e8097010400a802300ae00bc016816f1bde4364848401d8046010400e8035002a00bc0218201009500760218035004601741cc801c80bb010400a802b02a2143c021812300ba281c9af8a1b02aa137462a8a2c80bb010400a802b0a1e010c017805d140a283c4d9811d132d017602080150056143c09180430752024c6ca804589a62652020c02f006a0114020804502a200d4015802302de37bc29980ba808b1d7c01a8023005a0174390874b02de2e2c0a8805d0e961c8402180350ebe478c022405d808600d43af868f1a8a183a021c225006a00bc52f8151005e00ac0118043178613a459f80c90e4216ec30280450e9600545da850f010e1bb445387930d8a4b8a022c02f016600d4015802d02de14cc82788af182a020c2d14043978600bc4de80450ebe3ddc0214045802200d401780b300ba011460e85c9224901760178035005a46ac00140458dca1d7c0598135183900be0228035005a00bc5e184e900720d6402e82d3167e032403986051dd205e40be81bf05322f8405287a901ca2cd405e90ad0e9603d202ec035005e01145e1805d008a00bc5e18c57006a008c016875f19c21c843a5816f1bae020479d405d8056008c016801500ae012c0a88f770a1e048c95584a5000b0174426800480bb0044015802d00061fe43f4896d03be4cc465789928097008c02b8def0175010e0468014805f00b40178ce10e9605bc390875f008a00d401580231ac6413c45987950086280c50b8a29099e2002021c02b006a00bc02180450ebe3384390874b009600b40b782e71f26358c82788af0fd2021402e90d7142a09245f8408599c21d2c0b7875f26be03b451684d31bfd017632d904f115e22cc125879500b9012e016800302de00ec01a802b004600449288dd70fba3cec45788b1116622d43fc88910f2a1e4c5c8896d0cb6171c02587bb00bb06b44cb404b8056008c0168003075214f429f87eb1fda237c4cb8db70109)))) (q (q (ReplayFast.packedGroup 6 0x5ae08190ec82cb1d340c3414b8a8a37620a1c0db21bd009e2f1802680431d0c01041418bba0e2a000c001076504ee02f92b8826f17dc4b5413589d622fa099c4e319cd038627380e0825b45d4033412b92f6010a093c63b25b5048e3a7832a823f082c03941018202036a08ed05b00cd04669608066822b2e2402141138b8a168a001c0030bb1044600189788217000c14841078006324201fc003007d040e0018fbc8203000c29040ff8006174207ec0031b1903e6001812a81ef000c83540f580061062076c0030485039e001918081cb000c88840db8006419a06ac00320a1034e001905481a3000c80540cd80060592064c003201d02fe00190148177000c2bc40b3800630ba057c0031fd102b6001901a8153000c7af409f8006388204dc0031b4d025e0018d268127000c49d408d80061022044c00305e5021e00189c0810b000c5264083800623ea040c003141101f6001877880ef000c4ed4071800629c2034c0030ee5019e0018a7680bb000c3bd40578006287202ac003145d012e00189a48093000c30840458006298a021c00314b1010600186128073000c53f403581ee16c200dc00300364164318874d0cda1be46d58e95088a185a017c4210a0900b600190588047000c7c089db2622282200dc66d00461d641b680230eb219b4317801b045e125c30b849d0855008e011866d005718bc014cbfb00e5008e015866d00461d6c38b40238cda18bc30b801b005e1afc2cb8eab005a17ec23485fd0b76008c0158029074a05441178ab30e421fcc446859d0d82066a017c66d0c5e185c00d802d0bf611a401185fd00520e941308247211208e436080a8805b18bc01640238cda18bc30b801b004617ec016c5930f4a385a011c66d0c5e185c00d846904ae19b4317861708d200ac00d85fd007a008c862875b00aa42240a090170d761afc1d18597017e039c25a80de804717f4336862f0c2e008c2348029003608bc3a686c123f64d2c12386be805719b43178617003611cc03e8eab230500a6395866d0c5e185c234802b000628745268421145e25e40118a63120e0bac014402b803618bc336874d011208ba014c00302a225e453b8d5f0a01008e97f85e501ed006e317880a802b29b43608011800629aa005c003121e2822004cf4f00e622ac0da9152800b000c5178e6d17f9000e3638005005e002c00d800304d23c241b180d4800700a4008800500362b1c00a802d001601dc011802f1ee20024001870106a640fc38488af0fd201040158029002200bc002801b158e3dc4380903f004600b400183530e1222cc3ca88af0fd200540a880090a1e4cc460d935e805700a4008802f000a006c5638f710e0240fc011802d00060d4c38488b30f2a00540a8800b00ee00241f98a25145a00ac5974029805a026c005401b801600a484e8029006a00b4005807700120fcc00d802b005e02cc0a88023175e00e400a8bb50a1e075c5344039800a3dc407f4029803600bc0598151000a1c843b187570052005201ac01b005e02cc0a8800b000a0b8c6a285e71e72005458f8721005307fc0b7401b800a3dc4524400b82a200140058035001643a40058a29000a3dc45238009099e00bc530848b00460fcc2c081c100ba35144cf91e3137600540188ee70a1e3b4c42b885518421f446dd890b00361402011c52d001600147b88057073200e4022400b805e00147b8800907e600b4001859b00460744021860f1a8a00a40058701207e0bda005c02900120fcc011859b000a1b1c1348757001600440838a2a805300bc00483f3004607442cd80430c1e351400a80290b9e00147b886c709ae015c02482690eae3bac5bd8011108a01b41b581071556067c6198ffe809300147b8802f00120fcc01181d10b36010c3078d45002a015c1f0802909ae00c42e78701207e2ce441383fb078a01244579105023e0c02024c009005e0fcc01181d10b36010c3078d45002a012c6b883e10052135c024404b8b3600147b8802f1b66292c38080090046173c7f9805712a9010e00480230b9e166c01780051ee22c7c57b8c9502de1c8400a80570086012c6d989548097002402180051ee2325400a82e300ae2c7c2cd86e1099a2bdc390816f0046173c017802d1ae2012c45781ed21a1012e004804307c2001417186e1099a2c7c0b7802f00931fa46ff4043800a3dc464a801505c6015c58f86e1099a2bdc390816f0046002401480310b9e00bc0168003145a237c512865b09161c140a188af116222cc61088910f2a0f7c713890c8053019c014816f0092166c00287630096010c0a84067805e0024014816f26be00147b88049133600546b889968093008c0e8859b005e00241f9800516ee07043074023800a008c0248de30ee2019a024c151004600a4022816f005e4d7c0028f710012010c390876318de133c4cd81c1223d010e014816f005e4d7c0028f710012040c5b6899b099a1cc46a54029801200bc9af859b000a3dc40a88c4b20fa00a44cd8de3002a015c39e850f1b29008e060859b000a3dc400483f3008601a43ab8b1f009200444d9806d06d607c498e802280d3010c060859b02de012c033c005136645b402ec60105a9012e01780051ee200240168003158e32541d3805d0b7609ac0088a2d144a0d4c2458731210901160028f711ac1010e06080051ee2) (q (ReplayFast.packedGroup 6 0x2c6c4648a248067408400e401fa5961b4200ec0510102007c0088ce100be0c3c1938e950de63514378826f00660f3c02a8065012e05447e78d99010a0444049806300e605cc0178045009605540388083010e00744a888110ac61fa423e84c107b203d204bce9519c21bcc032804b00aa0f3c193826f0de20cdc1878269011a021420584e300e612e41478ee9108e070c037408d868a425c25e4065814602fa019c0430106015c04681511f9e366403880ff010a122c02a8111015a018c022822b07c23ac4032818f0a22313c42287e904a605540a6865d1122215c1a78032811b09bc1348345011a102c04b934b0146139c25c8e392161025e02a807100ae012c07e815115b2436c05380451f6e0272046c26f04d20d140428055022202b425e88af116a1fa43c9896700964d2c1688073098a05e48a9405f8022338400f808100be147c2058d990dfa0f44701807104d201cc310863d014a06e40a88205010e000c6058055030e066c32c80450113187c940842a80bf025c00f80110102014404c8d45023e010c7e7807118b6012c042815501061bf41e886210c7e18f4052829b052e06041678e810222021c0018f551816022413d821b08fa09bc02f86b31022204c43288910b0e2fcc1e286590972187c046842b08e203d204cc01119c201f4318811f0df9025e00f8c5b00960044040805100ae025c03880990a3e36641e88e0304d2029414d829700aa06041678087008230ac3f2849515fe054473d80448133316c6a2811f00e9025e02b8c5b0096102c7e78631010a025c13486fd02aa142c0a88cb90a6606542af808710ae214c01887c315fe035c1f28709013209bc19e9112813b010424a40898ac6220c649405f867a426c38f86590d3625040ec402f859e043a00fc08100a23514021801119c2007c038802f0a3e1d3c13480e500be028c27380cf09720544043800300aa0f14464827b115e22d44328793071e0c3c37e820917ed017e0088ce1005e1d3c07282690a3e01dc040804b00e600dc193826f05ee05445ca84f0806f0f44052829b006b0a5c0c58088805f007c0088ce11a8a0204028807d005e047c0518ce100ee00dc18783271d2a1bc413780bf00e2033c04380411ad60114122867b006900de0518701010a01c402180770dfa188402f84eb006e2fdc25c8087000606041e2827b0b0e219c43187ed0f2621fc7978bc71926334c0d381ab090619a202fc6fd07a2016c088808500e201dc02b80ff015a122c02f826f00ae188402a8071091e2fdc750808700823d544b988810ff23614076405f80ae015402f848f008a0754043402f8022047c0088077010200bc137804b00aa024c08891fe80eb0f4437e80a51d86041a017c327100e0f4431e81bd014a022403a9056803f00446708077010201442058fcf0c62021413480e50282028c04e850b02a232e429486f3003e3d2c2998087115e22b43fc87d1005e09bc073866b1c6e08c4059402f841a04ec92a80eb005e186a04ec0a3010a01dc403902b0dfa09bc05f830f00aa044417a809d115e22b445988b5016a1fe43f487cf0f2a1e4c1508cd105f20e441c7817702a6087c0b0812482833f3c134801108160214040804b00ee09d402a405f81463f3c0a0848f00be3d540208d848197032c03940bf879e2a42028c05102b202fc0e786c31312280205fc2b702b20144087815680a301443908ce1002101460ac8d45056e0144053819d2696316c11e80bf1eaa0ac20d6c2b7021d067615b81590102012c162819c80a302040ac8051017e021c162804b2696028c62d84eb047a3a5465c9188817f0adc087815880a3056415b80bf00a20676043810f80e6033c065c1b51dd101467e7807101fe015c0408159056e0744162803d0082012c9a580a318b6014411e819d1d2a32e40d68055008a0f8406584b9099a139c74f84c7010a076c422848b19ed032e255844f1eda3aca05fc05504d2010c0408159056e054406584cd015a03f428f80cf2696028c62d84b918163a5471c844f0c3a02fa065cad9067a0d14137832706120a5c14a810f01960f4400841598046033c0df40f782b203da0dfc1bf150a02020eec1c31dd1053e0a78920836f029498685eb18ea0f540308073036e08a20ebc50f0455073600d8010800f001c1089292838f019c02b8071010a02bc08880ad0916143c13f867683771a1c0dd417f852e0a6c0cc808882c3015c042808300aa02b47178da5123905061938bf68123073c07e408f811e18840a0817f06d606441bd816114d205fc0478141002206443428ed106fa0dec1b5859b0c4205444798a0514920594515930d012214bc4de8a19058e04d20b2d021002105860b0874d02ca2d3c143417f8282023c310807303860ab484d81f9191a1bf4403828d1bea05fa0a0c015011f188433d802900c719ec30c824502820644047842b00c6426a0a0c245250201ca09ac4db0e8e177436888970f2a0dfc0a681410a16122c99381511b4a22643c9888d0b3a225444887011fba0f7449689250cd2095441f4131826204d40e0c65118fd06fe54180770572021a0d6c1c31321068e350843d0d4d066e2e4819a83431c9c0ff414b8292052a02fc05f0d7105863a6816083371ccc11a418f899e0c7a0c3c7331b9501e603c8288825704ac345418381ee4b8a0b7c0db257d) (ReplayFast.packedGroup 6 0x10c0018071009a011432d8055000e0cc40428041010e14e438288af0fd230548968e3b243a199478181510126012c00088d880bf00cc08580068067001c0198d450d2d00ce02f8007066200cc3aa8e2c80bf00cc064404d859a017c03140339a8a4c3c810804d000e19341988033019a01943618115133a01bc00189b900c60b2c5298fed0da2196c8b8406f809a001c8f88331032a029465c83d080bf017c7e08cbe80cb001c1988c5b0099018e166805f1f8206bc0e28fa480bf302c7b080d71a8101360268051800e0cc4781404d809a01046a880030066033436189d3022a27ac368888d15fe3fb4698404da04201640034041800e0cc466040339a8a007a012c8e5000d007e0038185204100761678d1a802719ac63d400f83460134353400b8682396a003c0070e4233840058fcf002228143a28a688017001c07b8b0d0205001e028801d000e3a5419b83390a4e351400780a300ca002c7e78013003e4d2c1688025014e0c6c07f80ad0da222342ce815118260d22012c2af05620df47aa816d03d6037a00fc01d00a2001c74a85271a8a003c032800b1f9e03fc00980ad0da2225c3ca888d0b3a2a7c44a8891111e1f440a880c1085e0c9c00f88d713c227ec4fc8a0713fe1fac4e48fdd091638541bf812907ba24044128cf9044d007e00e8051000e3a542938d45001e01940058fcf01fe004c05686d1112a2aac4468327004a3b84019801f139a0cfc4f2401f8b3a0544297801f067e233c4e58eb10269009600e8d4506360144003830f003a3a542938d45001e01940058fcf01fe004c05686d111321e4c1c8838f204222342ce8a9f02a210bc1a48153029a3f74012827304f21b0c92e83dd142900961ec929104ca3fda00fc1510a5e234c4f889c713c6072c09a401381063db2005c00b000e3a54293801d001e01940518d45064e0c3c028801f015a00941688013111a226457f859d0f26018c670807d02a2017c19e8041013a0abc0538c1300f5017e056805f072228845198a51028e3ac44558a67014e317c966406380a200740038e950a4e35140078065003e02b40128013111a167457f82d1064e0544031833d00820274037807b9466387c4f2406f9af222aa020ca51068a27a2009c01300e500960038e950a4e003c032801d003e02b46a2832700a2375c0a880bf0da2033c381401f800e3a54293801d001e01940518d45066e0c9c187805109ce033c0a8808300e612e47a78b41007a38e400f934b05a205e485880e9055a29bc0a3833d102e026200fc0411bae007c30b861d0cb2211c6c290f502d606c46678147102d007e537809709aa02d2007c051003a001c6a2800f1f9e009400f807b011a024c03786d0811b000c09b803880df0074003830f1a8a003c7e78025003e01ba03dc007004a003c00f80931f9e3514187801d00a203fc368806f91321e4c01a86c3030500d616780ca803f3a5429383390e9e3db4091844d027205c42bd854f0aa206444c1909a801f002c00780071a8a0c9c187801d00a21b0c064899d148a289c04689ea8027007c36881c30b763612007c025000e3a54293800f079e138c009807309722c3431e828f1dd2070c0be806e801f2c340038d45064e007480680071d2a351407f842f061e007402880fd0da2223444b889915fe2d8c3c9800f02a200d406280e100f6283446489fa80f70e3c03d839081c31b444468aff16a60322062c997119226a203dc149029d01d61ee8541098100d653a88c9145900960038d45064e00740a8802506921b0c513852f025500ce85a89f0804b00cc7e780071d2a149c6a28339064e0074028874f1eda3384226801313de04e401280ff099a1b444468a9f21c24662019c007064e351400e81511e9e031406440139d2a149c19c83cf09c6126409c86f108a610b4239807b02d204ca003c1f9000e028c6a2848f00263f3c0018bf90e020a6c0c08c5b003a014437e8f4f074a188436886c3112a22345008a4513a6295c4dc903911222ccc2ce853b17e60784233825304c5004e0fc8075000e028c14d848f006635142758c5b19c2007437e83d1097201cc7a781510c4218c40bc807d00061b0c0b18a0114ba295c4dc81210336061c7ef8a530cb2038420285b8800f07e4019801d00a21bf41e88e030c4218c4052800717f200d414d8297059e000c60580930da239fc4478895112e226443188910f2a1e4c00986c3133a28045228a571372097c4f540898cf6022201bc42b0c3d00d601b8032800f00cc1e880a50dfa18c431e86211c06338400e807d00e63d3c0a88205006a06e40bd80070d86280452e8a571372066c529400781ae10ac003815d024223c409e8cca81af4a04322403580e600d46f440c58a861b0c095407583f201d205fc88d15fe017c06440b58d86285204ec52f0a6628ca03ac0331c0602745fc8075013a2fe40a880331c061bf431880ff19c2007402880ad0da222342ce8073040a033c0bc80411b0a0d243618a15144e3ac4529409d8066380c37e863101fe0f440528ce1003a014403e808301fa1b4444a8b33013a0a6c14b8181059e010424a81511e9e0314361899d142a297486d8a56813b00cc70186fd19c218c403e8083006f00dc03940339a8a00ca04cca2b2116232204bc0ff0da2223457f80f08107028c273872e80c7223457f8a6f00bf))) (q (ReplayFast.packedGroup 6 0x13401681050082002401380c9008d005e360804d002e010c016804100fa430c0278050808f1b4402784d500a101060e7802c805319ec014403987aa3a5a006c02700724b4449f800d021d00ce1728d1a804f032c003802d004205443608059005a041404b806301b6014402680f109aa20240e780de8043028c4a98e9703a5007606e8ef2802f138404e400d8b8a3eba003c017000e003400382b70146057c04e401982ce02e200bc007019e005c3608012802f06b4003401380fa0b0c037400d8d82010c165806e801301ec15e807c800f00243608007001a03d406480991ec6000a006c0070d82002400980c4800f1b040208083001200640a8802d009a011c02884d5000e01942ee86d1111a225c44c8a9f0b3a1e543c9800d00fa01d400b807b011a03dc5eb8bd5033e01bc05b801d008609ec75a81a702120c443d389350f361434769401d8bd64c340cc81bb05164bf200bc00d0afe000c03e805109aa01942ee86d1111a167454f889511220544380859b00f23d8c310805f01d23f7429d8021020e0f74334400d80a2135403285dd0da222342ce8895166622440a8859b053e0074047803301aa073c02884d508ce010c032807b04f61774037800d002e00c40138175049a25da023c009005a0064360800f0005001e3608007003100ce0858151169200cc0538c1300bd0066360804100b203d403280d100a2177400c80af008e013426a90f0808f01f42ee8059009a1354368888f111a1f3c57f8a9f1e820d5408180531b121e8403587cd0fe2011a00cc02d0d8203d403280d100a2177402c80410012166c14f801d0086054404a807b013600640488c48803309ec2ee888d15fe0d545a980ff163601ac3f1889516b62ccc56e8018812b016402680910a861b444468aff0b3a2f343844047812a05dc1038221008e480a07ac6c10012004e01680130005034e061802c81a300b4061800880671d74019409f85c208da03cc2450cf6186408d8e571ba500de4a98f910bca00d69168061014a074a009c5e5245a13d4423801280670b341b5806d00f233f200fc0c50066027a007c5e90cf6049c6848c790b62211c1f6803680131b0403180f501e20144068806f009a136400780d300ca1714004801f019232142aa8895016220b403e8003005a01bc01a80e1021a010a00fc06300a2013400f807d1dd6010c01682ff000503d6360802d07a6000c070c0a10601034606986c100ca018c2e281050192013406d805109aa1b444468a9f005a13840e780d081b7013c01640098d82036c00780d3008201bc07a811301c201ec03180650b8a026436888990f26225c3ca888d0b3a2254448805f02a204540328151023e010c1678008823f020c097411380c601942e280990da222342ce805f02a2044c08ac07d26620132089c05f02a22d240538c130099036e069809902a21b04031806500be1714016804f00a2136c368888d0b3a3ac4026404f87a6028c27584b900e60c040278c6081a7003c065c01b016b1b04001400f805a02d404b86c100c6010402c809b01a603b403280cb0b8a235445788b1116a30545ad88910f26044c2d080db00ca171403d8083008603544a78fd104f606a4116845907ea0c4c498800e81a71b0400181150d8202d401680a1168631fc06941158d82016405a809b0082025c016800300c6056c02185cd0d22028463f804d00a203c404888b71892376c44a888d039e20b45558aff00de322c0818438817f2d0c00140b58d82018c05a80650b8a03b40628059008200b405f807d015e36c45af88af03562d6c02180db831a13840288c8500dd02fe01686c100b2054405a80c500c601942e281cf00de013473d84d9151d02d6360802d0b52010c03180b50262069408c804d00a201bc775807c816b1b0401685a90086054402c804100c602fc02f8533016a01f43bf8c191a6102d6360805902a2017c29980bf00c600b42d480430b9a036c08a86d1180202d208bc117023b0f5431c830082330b346aa865103e6045a08ac2cd1aaa0702087c197137d016e166805b065e45bc8ee903a82170dac63140ff86ae03fa083ccf919e9040e2a683570e1104066f28f110e2d03fe2a48708800300040e340f7800244aa07ac001025900560008014801b000400640f1800244e2076c001193903ae000810081d3000461a40e180024af206fc001250d036e000811c81ab00040b740d3800247ea068c00123c103360008118819700040a140c98002036a016c0010059031600080d48183000406940bf8002034205ac001213d02be0008ef0813b0004808409b8002423204cc001015d025e000809a811b00047804083800223fa034c00100d101f600089dc80cf0004033407b8002282a02ec00100b901be00089a680cb000453940638002299202fc001149d01660008a7a80a3000450f404d800228c2021c0011385010600089f4800f000400340338002006c7b180da804b150c68c401f8eba362c0014007803629b2001ca6d00030004012800700021da42918011003e00060038b290066014402581110006001c0218b29006609a4066805904de000403b8d31115e1fe40208353010e0afc5548054808735140b24003800e2ca402f40018002001c166800706621d9c7818d55050500066a2805f0066004401982690082001c3268331019a) (q (ReplayFast.packedGroup 6 0x6fc043827b00aa054403b88e9116a1e4c1c7830f005a38f4059400f80160014000802d0186007403980a9245d003600380050006002c0a8800d00ee0154000802d003e43ec02580f901622b6419e8012801b000418e835f0b550006002800b0006001c0068009005a0044043801f04de00643808151001e015c2f08023004e02040008077037e022c408880f10261fe43e78891003625cc5f9848101c5000600280030016001c00c8151005a003c000867b1f9a008431c826f004e020418a8011010e073c039804b017a02246658203067a38140124021801600b400c800f0cf609140108e571c39009e0058003000a00b400c800f02a22e5c0004023801600b400c800f0022188404780788043002c0168019001e004403c4019800a002c0048007000609bc0168011010e007c134801900ee008404081bf062a09ec0458f271022080c3fc83ff16a10086001826904de006403b81510006002c0168011010e027c02580f9028a015200cc00700060014005826f003209a40408345062a05440088087005a007c0e7804b004a203457f88c900a900660088023004200f400582cd003207740394023800a000c1378069004602040048003000e02140108057091609a40a8850f0a6602b44a14023800a00b402d811700590086069800a803b12540054011801600b42f580c303ed00362cd800b8006004400280070006002c014800d01760074016400d800600b40058029033213840258023031a015c02a800d04de00d40bf8295014a319c08e8ea500c207d40c48072801b000c02280290102002c8638076801700b4013800b002a00d4020400b800a000c003800900520204137831502a2011401080570b8e00b40648073005e05cc0c98055010e073c02483e1009603f42c98595058a00c431083c51c1e20a44138831113e16743c990d315b6131c00580ab0019009e0018269000a000c004802100ae00b401480c9008a01540e7815101fa352a012c0050006002404080c9076900860048003004200b4014808101b2013c1e98087009609ec162802b004a138c0138010804b0014003800302a20204042805d0a1e0554019826f004a0052019c0050006001c04080c9062a01fc869402b8c420c02014c0030022000c0158151008a00dc01680550052015c5cb8003000a001c00480850132075a014c00300ee0544001800700aa00a402780850222012c049803317f900de00280070012000c0158151008a03ac1668ceb00da0214287802d05fe0154123822b0392015c78f913f0d4900ae0018011000a0024001802b00ee0544022802100ae171c134865b0182031417f80870356311c02a402b8006004400280030042030417f8049059a35546334021800600440018021018200a61e984e3004f0c046de8ea51bee029425c40218012001c001804504d2196c04281a102a10026002800300e10016004802d0bca00ac00286710eb20402002c003005a00242f2805502a2009c04080c300ae09a404b8543005201dc47488af0ff21fa4002804b09c200840df8d85171a09ba015c009005a030c01581510ce24bfc1ec8003000e021402a8111015a1304019c27f108100ae0018007004e02140408269005201dc0a88f4b0a6603ea014c02d001217940618494804f002401b802c8013000c0e680088037001c18a834301e60bea006c00307c20fec41388310b3a052c5bd803f09f20f0a004c0030022000c0048097001a00b4019808702a209a4022862f18fe015c2e780550a8600ac32c89548013000c0048010801b000c1378151005a09a402280110c5e2d0c63f808700ae00240408097068a01541f088c9101222bc07e87f9039e039a004c003005a011402a80030c5e31fc02b8b43010e027c08c804b1dd601da003c0670007000c360800700ca03342ef80090085001e01686c1001a000c00380c3006601442f180428013001c0cc800d261a31d422790570012030c01d81b6801b00b400186c100c617142e68065017e010a001c02d0006001c0068015002f01cc0c980290c72009c7524003816a0024360806f000601ec0318007001a00b4050801b01920134782888d0b3a005c03e8ee50d4a014200bc0e100720102001c6c1000e003400b800280830dd42d54035823a3a5a012c3752616234403992dd027e43f200bc36500270c742d5400d8d820164004806f005a003407c801700fa004c012807b012e1b444468a9f09e20132012c6c10012005c009807d005a003407c8059006a0314368888d0b3a0024037804d004a054201ac007063a17944a98034802f1b04006801700050036360804101da003404b807b00b20024037804d1e0a223457f8ec102a10106360802d0082000c003803300390106360800302a21b04016800d012e01ec0318059001201bc0508c7f009a03c40488f050a86366a006c6c1005a00340014033833217f406383b90ca2009e0529056801b001c66d801d000e003418e8009203a0b341af8fc701de23c41594017800e002403982150386077406b9173051a0dca006c36104263b5a004c0270d82019400480cd001a177c01980428013009c3608065020a01ec0648007005a010400488951122005c03180330086324c051804f00e6318402881931d2e03a41ea81b2802f005c0044041805a001c31080a300e607ec63040098d82) (ReplayFast.packedGroup 1 0x2a002c0168001002e00140058003000e0024134800d0102007c00780e50022)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h53 h58 h90 h105 h106 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1003,Z4095,Z1003,Z1003⟩,Z1827,Z2688⟩,⟨⟨Z315,Z3828,Z315,Z315⟩,Z1202,Z2017,Z2846⟩,⟨⟨Z633,Z3936,Z633,Z633⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2297 u41 41) u61 61),Z3211⟩,⟨⟨Z845,Z4009,Z845,Z845⟩,Z1584,Z2541,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3641,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1065 6),Z4112,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1852,Z2753⟩,⟨⟨(R u106 Z460 106),Z3875,(R u106 Z460 106),(R u106 Z460 106)⟩,(R (R Z1344 u25 25) u59 59),Z2059,Z2881⟩,⟨⟨Z682,Z3955,Z682,Z682⟩,Z1511,(R u106 Z2368 106),Z3264⟩,⟨⟨Z899,(R Z4027 u53 53),Z899,Z899⟩,Z1620,(R (R Z2615 u49 49) u59 59),Z3376⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3718,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1103 70),(R Z4138 u109 109),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1935 70),Z2790⟩,⟨⟨Z527,Z3900,Z527,Z527⟩,Z1384,(R (R Z2191 u41 41) u59 59),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u71 Z729 71),Z3973,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1536,Z2393,Z3280⟩,⟨⟨Z937,Z4045,Z937,Z937⟩,(R u1 Z1653 1),Z2650,Z3433⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3775,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1150 71),Z4154,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1974 7),Z2814⟩,⟨⟨Z575,(R Z3920 u107 107),Z575,Z575⟩,(R u90 Z1413 90),Z2243,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z777,Z3991,Z777,Z777⟩,Z1562,Z2459,Z3302⟩,⟨⟨Z973,Z4077,Z973,Z973⟩,Z1754,Z2666,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3610,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z1035,Z4099,Z1035,Z1035⟩,Z1833,Z2693⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3832,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1212,Z2025,Z2855⟩,⟨⟨(R u6 Z647 6),Z3941,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2302 u41 41) u61 61),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z872,Z4013,Z872,Z872⟩,Z1595,Z2579,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3653,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1074 6),(R Z4126 u107 107),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1878 u5 5) u53 53),Z2767⟩,⟨⟨Z477,Z3880,Z477,Z477⟩,(R (R Z1348 u25 25) u59 59),(R u106 (R u105 Z2144 105) 106),Z2885⟩,⟨⟨(R u7 Z694 7),(R Z3961 u109 109),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1516,(R u106 Z2374 106),Z3268⟩,⟨⟨Z905,Z4031,Z905,Z905⟩,Z1625,(R (R Z2620 u49 49) u59 59),Z3384⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3724,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1116 7),(R Z4142 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1944 70),Z2794⟩,⟨⟨Z537,Z3904,Z537,Z537⟩,Z1394,(R Z2195 u59 59),(R u58 Z3064 58)⟩,⟨⟨Z745,Z3977,Z745,Z745⟩,Z1540,Z2398,Z3284⟩,⟨⟨Z947,Z4064,Z947,Z947⟩,Z1705,Z2654,Z3439⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3784,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1156 71),(R Z4158 u53 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1988 71),(R Z2832 u53 53)⟩,⟨⟨Z579,Z3924,Z579,Z579⟩,(R u90 Z1417 90),(R u106 Z2263 106),(R u58 Z3177 58)⟩,⟨⟨Z786,(R Z3997 u109 109),Z786,Z786⟩,Z1566,Z2464,Z3306⟩,⟨⟨Z977,Z4082,Z977,Z977⟩,Z1769,Z2676,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3616,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1043,(R Z4104 u109 109),Z1043,Z1043⟩,Z1841,Z2698⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3860,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1309 90),Z2035,Z2859⟩,⟨⟨(R u70 Z667 70),Z3945,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1483,Z2333,Z3246⟩,⟨⟨Z878,Z4018,Z878,Z878⟩,Z1610,(R (R Z2588 u113 113) u122 122),Z3337⟩⟩,⟨⟨⟨Z161,Z3660,Z161,Z161⟩,⟨(R u70 Z1089 70),(R Z4130 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1909 6),Z2781⟩,⟨⟨Z484,Z3884,Z484,Z484⟩,(R (R Z1372 u89 89) u123 123),(R u106 (R u105 Z2150 105) 106),Z2896⟩,⟨⟨Z709,Z3965,Z709,Z709⟩,(R u90 Z1520 90),Z2384,Z3272⟩,⟨⟨Z916,Z4036,Z916,Z916⟩,Z1634,(R (R Z2641 u113 113) u123 123),Z3390⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3756,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1127 7),Z4146,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1951 70),Z2801⟩,⟨⟨Z550,Z3910,Z550,Z550⟩,(R u90 Z1404 90),Z2229,(R Z3077 u59 59)⟩,⟨⟨Z752,Z3981,Z752,Z752⟩,Z1546,Z2418,Z3294⟩,⟨⟨Z951,Z4069,Z951,Z951⟩,Z1731,Z2658,Z3465⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3791,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1170,Z4162,Z1170,Z1170⟩,(R u71 Z1997 71),Z2837⟩,⟨⟨Z593,Z3928,Z593,Z593⟩,Z1421,Z2267,Z3199⟩,⟨⟨Z791,Z4001,Z791,Z791⟩,Z1571,Z2476,Z3310⟩,⟨⟨Z984,Z4086,Z984,Z984⟩,(R (R Z1798 u97 97) u107 107),Z2680,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3620,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1053 u69 69),(R Z4108 u53 53),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1848,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z421,Z3864,Z421,Z421⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2048,Z2869⟩,⟨⟨(R u70 Z674 70),Z3951,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1497,Z2345,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u90 Z886 90),(R Z4023 u109 109),(R u90 Z886 90),(R u90 Z886 90)⟩,Z1614,(R Z2593 u122 122),Z3353⟩⟩,⟨⟨⟨Z188,Z3689,Z188,Z188⟩,⟨(R u70 Z1097 70),(R Z4134 u109 109),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1918 6),Z2785⟩,⟨⟨Z495,Z3896,Z495,Z495⟩,Z1380,(R (R u106 Z2169 106) u122 122),Z2908⟩,⟨⟨(R u71 Z721 71),(R Z3969 u53 53),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u90 Z1526 90),Z2388,Z3276⟩,⟨⟨Z929,Z4041,Z929,Z929⟩,Z1638,(R (R Z2646 u113 113) u123 123),Z3413⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3761,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1142 71),Z4150,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1965 7),Z2806⟩,⟨⟨Z557,Z3914,Z557,Z557⟩,Z1408,Z2233,Z3098⟩,⟨⟨Z761,Z3987,Z761,Z761⟩,Z1552,Z2438,Z3298⟩,⟨⟨Z958,Z4073,Z958,Z958⟩,Z1746,Z2662,Z3472⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3823,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1178,Z4166,Z1178,Z1178⟩,(R u71 Z2003 71),Z2841⟩,⟨⟨(R Z602 u5 5),Z3932,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1450 u25 25) u61 61),Z2278,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z821 65),(R Z4005 u53 53),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2484,Z3315⟩,⟨⟨Z999,Z4090,Z999,Z999⟩,Z1821,Z2684,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3593,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1004,Z4096,Z1004,Z1004⟩,Z1828,Z2689⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3829,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1204,Z2019,Z2847⟩,⟨⟨(R u6 Z635 6),Z3937,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1456,(R (R Z2299 u41 41) u61 61),Z3231⟩,⟨⟨Z849,Z4010,Z849,Z849⟩,Z1585,(R u58 Z2559 58),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3642,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1069 6),(R (R Z4123 u107 107) u109 109),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1863,Z2764⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3876,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,(R (R Z1345 u25 25) u59 59),Z2060,Z2882⟩,⟨⟨Z686,Z3956,Z686,Z686⟩,(R u90 Z1512 90),Z2369,Z3265⟩,⟨⟨Z900,Z4028,Z900,Z900⟩,Z1621,(R (R Z2616 u49 49) u59 59),Z3378⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3719,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1105,(R Z4139 u109 109),Z1105,Z1105⟩,(R u70 Z1938 70),Z2791⟩,⟨⟨Z532,Z3901,Z532,Z532⟩,Z1385,(R Z2192 u41 41),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u71 Z730 71),Z3974,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1537,Z2394,Z3281⟩,⟨⟨Z939,Z4046,Z939,Z939⟩,(R (R Z1661 u41 41) u49 49),Z2651,Z3434⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3776,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1152 71),Z4155,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1976 7),Z2815⟩,⟨⟨Z576,(R Z3921 u109 109),Z576,Z576⟩,(R u90 Z1414 90),(R u106 Z2260 106),(R Z3104 u122 122)⟩,⟨⟨Z778,Z3992,Z778,Z778⟩,Z1563,Z2460,Z3303⟩,⟨⟨Z974,Z4078,Z974,Z974⟩,Z1760,Z2667,Z3505⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z1037,Z4100,Z1037,Z1037⟩,Z1837,Z2694⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3854,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1213,Z2028,Z2856⟩,⟨⟨(R u6 Z648 6),Z3942,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1479 u89 89) u125 125),Z2329,(R Z3235 u61 61)⟩,⟨⟨(R u90 Z873 90),Z4014,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1598,Z2580,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3654,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1076 6),(R (R Z4127 u53 53) u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2768⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,Z1356,(R u106 (R u105 Z2145 105) 106),Z2887⟩,⟨⟨(R u7 Z697 7),(R Z3962 u109 109),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1517,(R Z2379 u109 109),Z3269⟩,⟨⟨Z907,Z4033,Z907,Z907⟩,Z1626,Z2626,Z3385⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3735,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1118 7),Z4143,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1946 70),Z2796⟩,⟨⟨Z544,Z3905,Z544,Z544⟩,Z1395,(R (R Z2196 u41 41) u59 59),(R u58 Z3065 58)⟩,⟨⟨Z746,Z3978,Z746,Z746⟩,Z1541,Z2399,Z3291⟩,⟨⟨Z948,Z4065,Z948,Z948⟩,(R Z1715 u42 42),Z2655,Z3445⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3786,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1163,(R Z4159 u53 53),Z1163,Z1163⟩,(R u71 Z1991 71),Z2833⟩,⟨⟨Z580,Z3925,Z580,Z580⟩,Z1418,(R u106 Z2264 106),Z3178⟩,⟨⟨Z787,(R Z3998 u109 109),Z787,Z787⟩,Z1567,Z2466,Z3307⟩,⟨⟨Z980,Z4083,Z980,Z980⟩,Z1772,Z2677,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3617,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1045,Z4105,Z1045,Z1045⟩,Z1842,Z2699⟩,⟨⟨(R u1 Z370 1),Z3861,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u90 Z1312 90),Z2038,Z2861⟩,⟨⟨(R u70 Z668 70),Z3946,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1484,Z2337,Z3247⟩,⟨⟨(R u90 Z880 90),Z4019,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1611,(R (R Z2589 u113 113) u122 122),Z3339⟩⟩,⟨⟨⟨Z162,Z3661,Z162,Z162⟩,⟨(R u70 Z1091 70),(R Z4131 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1912 6),Z2782⟩,⟨⟨Z487,Z3885,Z487,Z487⟩,(R Z1373 u123 123),(R u106 (R u105 Z2152 105) 106),Z2897⟩,⟨⟨(R u71 Z714 71),Z3966,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1522,Z2385,Z3273⟩,⟨⟨Z924,(R Z4038 u107 107),Z924,Z924⟩,Z1635,(R (R Z2642 u113 113) u123 123),Z3403⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3758,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1129 7),Z4147,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1952,Z2802⟩,⟨⟨Z551,Z3911,Z551,Z551⟩,(R u90 Z1405 90),Z2230,Z3095⟩,⟨⟨Z755,Z3982,Z755,Z755⟩,Z1547,(R (R Z2430 u107 107) u109 109),Z3295⟩,⟨⟨Z952,Z4070,Z952,Z952⟩,(R u106 Z1733 106),Z2659,Z3467⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3792,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1172,Z4163,Z1172,Z1172⟩,(R u71 Z1999 71),Z2838⟩,⟨⟨Z596,(R Z3929 u53 53),Z596,Z596⟩,Z1426,Z2268,Z3200⟩,⟨⟨Z792,Z4002,Z792,Z792⟩,Z1572,Z2477,Z3311⟩,⟨⟨Z990,Z4087,Z990,Z990⟩,Z1799,Z2681,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3623,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1054 u69 69),Z4109,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1849,(R Z2750 u125 125)⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3866,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2049,Z2875⟩,⟨⟨(R u70 Z676 70),Z3952,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1506 u26 26),(R Z2354 u42 42),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u90 Z889 90),Z4024,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1617,Z2594,Z3372⟩⟩,⟨⟨⟨Z189,Z3690,Z189,Z189⟩,⟨(R u70 Z1099 70),(R (R Z4135 u53 53) u109 109),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1920 6),Z2786⟩,⟨⟨Z506,Z3897,Z506,Z506⟩,Z1381,Z2175,Z2909⟩,⟨⟨(R u71 Z723 71),(R Z3970 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1531,Z2389,Z3277⟩,⟨⟨Z931,Z4042,Z931,Z931⟩,Z1639,Z2647,Z3415⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3762,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1144 71),Z4151,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1967 7),Z2811⟩,⟨⟨Z565,Z3915,Z565,Z565⟩,Z1410,Z2240,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z763,Z3988,Z763,Z763⟩,Z1553,Z2446,Z3299⟩,⟨⟨Z959,Z4074,Z959,Z959⟩,Z1748,Z2663,Z3489⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3825,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1181,Z4167,Z1181,Z1181⟩,(R u71 Z2004 71),Z2843⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3933,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R (R Z1451 u25 25) u61 61),Z2280,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z824 65),(R Z4006 u53 53),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,Z2485,Z3316⟩,⟨⟨Z1000,(R Z4092 u107 107),Z1000,Z1000⟩,Z1823,Z2685,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,(R Z4097 u53 53),Z1009,Z1009⟩,Z1829,Z2690⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3830,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1207,Z2022,Z2849⟩,⟨⟨(R u6 Z641 6),Z3938,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1468,(R Z2300 u61 61),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z858,Z4011,Z858,Z858⟩,Z1587,Z2560,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1071 6),(R Z4124 u107 107),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1875 u5 5) u53 53),Z2765⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3878,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,(R (R Z1346 u25 25) u59 59),Z2061,Z2883⟩,⟨⟨(R u7 Z688 7),(R Z3959 u107 107),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u90 Z1513 90),Z2371,Z3266⟩,⟨⟨Z902,Z4029,Z902,Z902⟩,Z1622,(R (R Z2618 u49 49) u59 59),Z3380⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3721,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1110,Z4140,Z1110,Z1110⟩,(R u70 Z1940 70),Z2792⟩,⟨⟨Z533,Z3902,Z533,Z533⟩,Z1392,(R (R Z2193 u41 41) u59 59),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u71 Z732 71),Z3975,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1538,Z2395,Z3282⟩,⟨⟨Z942,Z4047,Z942,Z942⟩,Z1693,Z2652,Z3436⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3778,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1153 71),Z4156,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1977 7),Z2823⟩,⟨⟨Z577,(R Z3922 u109 109),Z577,Z577⟩,(R u90 Z1415 90),(R u106 Z2261 106),Z3158⟩,⟨⟨Z781,(R Z3995 u107 107),Z781,Z781⟩,Z1564,Z2461,Z3304⟩,⟨⟨Z975,(R Z4080 u107 107),Z975,Z975⟩,Z1763,Z2674,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3614,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1039,Z4101,Z1039,Z1039⟩,Z1839,Z2695⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3858,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u90 Z1306 90),Z2033,Z2857⟩,⟨⟨(R u6 Z650 6),Z3943,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1480 u89 89) u125 125),Z2331,(R Z3236 u59 59)⟩,⟨⟨Z875,Z4015,Z875,Z875⟩,Z1608,Z2583,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3656,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1077 6),(R Z4128 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R (R Z1904 u69 69) u97 97) u109 109),(R Z2778 u53 53)⟩,⟨⟨Z480,Z3882,Z480,Z480⟩,(R (R Z1370 u89 89) u123 123),(R u106 (R u105 Z2147 105) 106),Z2890⟩,⟨⟨(R u7 Z703 7),Z3963,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u90 Z1518 90),Z2382,Z3270⟩,⟨⟨Z911,Z4034,Z911,Z911⟩,Z1628,Z2627,Z3386⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3737,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1120 7),Z4144,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1947 70),Z2797⟩,⟨⟨Z545,Z3906,Z545,Z545⟩,(R u90 Z1402 90),Z2223,(R u58 Z3066 58)⟩,⟨⟨Z749,Z3979,Z749,Z749⟩,Z1543,Z2401,Z3292⟩,⟨⟨Z949,(R Z4067 u107 107),Z949,Z949⟩,(R Z1718 u42 42),Z2656,Z3446⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3787,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1167,(R Z4160 u53 53),Z1167,Z1167⟩,(R u71 Z1993 71),Z2834⟩,⟨⟨Z584,Z3926,Z584,Z584⟩,Z1419,(R u106 Z2265 106),(R Z3182 u61 61)⟩,⟨⟨Z789,Z3999,Z789,Z789⟩,Z1569,Z2468,Z3308⟩,⟨⟨Z981,Z4084,Z981,Z981⟩,Z1778,Z2678,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3618,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1048,Z4106,Z1048,Z1048⟩,Z1846,Z2730⟩,⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2042,Z2863⟩,⟨⟨(R u70 Z670 70),Z3949,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1485,Z2339,Z3257⟩,⟨⟨(R u90 Z882 90),Z4020,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1612,(R (R Z2591 u113 113) u122 122),Z3341⟩⟩,⟨⟨⟨Z164,Z3663,Z164,Z164⟩,⟨(R u70 Z1093 70),(R Z4132 u109 109),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1914 6),Z2783⟩,⟨⟨Z490,Z3886,Z490,Z490⟩,(R (R Z1374 u89 89) u123 123),(R u106 Z2158 106),Z2906⟩,⟨⟨(R u71 Z717 71),Z3967,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1523,Z2386,Z3274⟩,⟨⟨Z926,(R Z4039 u109 109),Z926,Z926⟩,Z1636,(R (R Z2644 u113 113) u123 123),Z3405⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3759,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1130 7),(R Z4148 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1958,Z2803⟩,⟨⟨Z552,Z3912,Z552,Z552⟩,Z1406,Z2231,Z3096⟩,⟨⟨Z758,Z3985,Z758,Z758⟩,Z1549,(R (R Z2434 u107 107) u109 109),Z3296⟩,⟨⟨Z954,Z4071,Z954,Z954⟩,(R u106 Z1736 106),Z2660,Z3469⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3813,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1174,Z4164,Z1174,Z1174⟩,(R u71 Z2000 71),Z2839⟩,⟨⟨Z599,(R Z3930 u53 53),Z599,Z599⟩,Z1428,Z2269,Z3204⟩,⟨⟨(R u1 Z795 1),Z4003,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1573,Z2482,Z3312⟩,⟨⟨Z995,Z4088,Z995,Z995⟩,Z1804,Z2682,Z3572⟩⟩⟩,⟨⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨Z1057,Z4110,Z1057,Z1057⟩,Z1850,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z447 u26 26) u42 42),Z3868,(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,(R (R u90 Z1321 90) u122 122),Z2051,Z2878⟩,⟨⟨(R u70 Z677 70),Z3953,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u90 Z1508 90),(R u106 Z2366 106),(R Z3262 u123 123)⟩,⟨⟨Z894,Z4025,Z894,Z894⟩,Z1618,Z2600,Z3373⟩⟩,⟨⟨⟨Z190,Z3696,Z190,Z190⟩,⟨(R u70 Z1100 70),(R Z4136 u109 109),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1921 6),Z2787⟩,⟨⟨(R (R Z522 u73 73) u107 107),Z3898,(R (R Z522 u73 73) u107 107),(R (R Z522 u73 73) u107 107)⟩,Z1382,Z2177,Z2910⟩,⟨⟨(R u71 Z726 71),Z3971,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2390,Z3278⟩,⟨⟨Z933,(R Z4043 u53 53),Z933,Z933⟩,(R u1 Z1644 1),Z2648,Z3424⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3763,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1146 71),Z4152,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1968 7),Z2812⟩,⟨⟨Z567,Z3916,Z567,Z567⟩,Z1411,Z2241,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z769,Z3989,Z769,Z769⟩,Z1555,Z2456,Z3300⟩,⟨⟨Z961,Z4075,Z961,Z961⟩,Z1751,Z2664,Z3491⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3826,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1187,Z2011,Z2844⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3934,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,(R Z1452 u61 61),Z2285,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4007,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1579,Z2486,Z3317⟩,⟨⟨Z1001,(R Z4093 u109 109),Z1001,Z1001⟩,Z1824,Z2686,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4098,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1830,Z2691⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3831,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1210,Z2023,Z2850⟩,⟨⟨(R u6 Z642 6),Z3940,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2301 u41 41) u61 61),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R Z870 u26 26),Z4012,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1588,(R Z2564 u49 49),Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3652,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1073 6),(R Z4125 u107 107),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1876 u5 5) u53 53),Z2766⟩,⟨⟨Z474,Z3879,Z474,Z474⟩,(R Z1347 u59 59),Z2062,Z2884⟩,⟨⟨(R u7 Z691 7),(R Z3960 u107 107),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u90 Z1514 90),(R u106 Z2372 106),Z3267⟩,⟨⟨Z903,Z4030,Z903,Z903⟩,Z1623,(R Z2619 u59 59),Z3382⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3722,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1113 7),Z4141,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1941 70),Z2793⟩,⟨⟨Z534,Z3903,Z534,Z534⟩,Z1393,(R (R Z2194 u41 41) u59 59),Z3052⟩,⟨⟨Z739,Z3976,Z739,Z739⟩,Z1539,Z2396,Z3283⟩,⟨⟨Z945,Z4063,Z945,Z945⟩,Z1696,Z2653,Z3437⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3783,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1155 71),Z4157,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1978 7),Z2824⟩,⟨⟨Z578,Z3923,Z578,Z578⟩,(R u90 Z1416 90),(R u106 Z2262 106),(R u58 Z3176 58)⟩,⟨⟨Z784,(R Z3996 u107 107),Z784,Z784⟩,Z1565,Z2462,Z3305⟩,⟨⟨Z976,(R Z4081 u109 109),Z976,Z976⟩,Z1768,Z2675,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3615,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1041,(R Z4103 u107 107),Z1041,Z1041⟩,Z1840,Z2696⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3859,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1307 90),Z2034,Z2858⟩,⟨⟨(R u70 Z664 70),Z3944,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,Z2332,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u90 Z876 90),Z4017,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1609,Z2586,Z3335⟩⟩,⟨⟨⟨Z141,Z3658,Z141,Z141⟩,⟨(R u70 Z1086 70),(R Z4129 u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1905,Z2780⟩,⟨⟨Z481,Z3883,Z481,Z481⟩,(R (R Z1371 u89 89) u123 123),(R u106 (R u105 Z2148 105) 106),Z2891⟩,⟨⟨(R u7 Z706 7),Z3964,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u90 Z1519 90),Z2383,Z3271⟩,⟨⟨Z913,Z4035,Z913,Z913⟩,Z1629,Z2630,Z3388⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3746,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1122 7),Z4145,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1950 70),Z2800⟩,⟨⟨Z548,Z3909,Z548,Z548⟩,(R u90 Z1403 90),Z2228,(R u58 Z3068 58)⟩,⟨⟨Z751,Z3980,Z751,Z751⟩,Z1544,Z2416,Z3293⟩,⟨⟨Z950,(R Z4068 u109 109),Z950,Z950⟩,(R u106 Z1730 106),Z2657,Z3463⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3789,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1168,(R Z4161 u53 53),Z1168,Z1168⟩,(R u71 Z1994 71),Z2836⟩,⟨⟨Z590,Z3927,Z590,Z590⟩,Z1420,Z2266,Z3198⟩,⟨⟨Z790,Z4000,Z790,Z790⟩,Z1570,Z2475,Z3309⟩,⟨⟨Z982,(R Z4085 u53 53),Z982,Z982⟩,(R (R Z1794 u97 97) u107 107),Z2679,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3619,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1051 u69 69),Z4107,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1847,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3863,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2045,Z2865⟩,⟨⟨(R u70 Z673 70),Z3950,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1496,Z2343,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z884,(R Z4022 u107 107),Z884,Z884⟩,Z1613,(R (R Z2592 u113 113) u122 122),Z3351⟩⟩,⟨⟨⟨Z187,Z3670,Z187,Z187⟩,⟨(R u70 Z1095 70),(R Z4133 u109 109),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1915 6),Z2784⟩,⟨⟨Z493,Z3895,Z493,Z493⟩,Z1375,(R u106 Z2161 106),Z2907⟩,⟨⟨(R u71 Z720 71),Z3968,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u90 Z1525 90),Z2387,Z3275⟩,⟨⟨Z928,Z4040,Z928,Z928⟩,Z1637,(R Z2645 u123 123),Z3412⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3760,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1139 71),Z4149,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1962 7),Z2805⟩,⟨⟨Z553,Z3913,Z553,Z553⟩,Z1407,Z2232,Z3097⟩,⟨⟨Z760,Z3986,Z760,Z760⟩,Z1550,Z2435,Z3297⟩,⟨⟨Z957,(R Z4072 u53 53),Z957,Z957⟩,(R Z1742 u97 97),Z2661,Z3470⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3817,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1176,Z4165,Z1176,Z1176⟩,(R u71 Z2002 71),Z2840⟩,⟨⟨(R Z601 u5 5),Z3931,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1431,(R Z2274 u107 107),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4004,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1575,Z2483,Z3314⟩,⟨⟨Z998,Z4089,Z998,Z998⟩,Z1820,Z2683,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3633,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1060 6),Z4111,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1851,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u90 Z459 90),Z3874,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1322,Z2054,Z2880⟩,⟨⟨(R u70 Z679 70),Z3954,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1509,(R u106 Z2367 106),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z898,Z4026,Z898,Z898⟩,Z1619,Z2613,Z3375⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3716,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1102 70),(R Z4137 u109 109),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1923 6),Z2788⟩,⟨⟨(R (R Z526 u73 73) u107 107),Z3899,(R (R Z526 u73 73) u107 107),(R (R Z526 u73 73) u107 107)⟩,Z1383,Z2188,Z2911⟩,⟨⟨(R u71 Z727 71),Z3972,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1535,Z2392,Z3279⟩,⟨⟨Z935,Z4044,Z935,Z935⟩,(R u1 Z1647 1),Z2649,Z3432⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3764,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1148 71),(R Z4153 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1971 7),Z2813⟩,⟨⟨Z574,(R Z3919 u107 107),Z574,Z574⟩,(R u90 Z1412 90),Z2242,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z775,Z3990,Z775,Z775⟩,Z1561,Z2458,Z3301⟩,⟨⟨Z972,Z4076,Z972,Z972⟩,Z1752,Z2665,Z3495⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3827,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1198,Z2016,Z2845⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z3935,(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,(R (R Z1453 u25 25) u61 61),Z2291,(R Z3210 u122 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4008,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1581,Z2487,Z3318⟩,⟨⟨Z1002,Z4094,Z1002,Z1002⟩,Z1825,Z2687,Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
